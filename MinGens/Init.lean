/-
Copyright (c) 2026 Noah Walker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Noah Walker
-/
module

public import Mathlib
public import MinGens.Basic

/-!
-/

@[expose] public section

open MvPolynomial AddMonoidAlgebra

attribute [local instance] MvPolynomial.gradedAlgebra

variable {F σ : Type*} [Field F] (m : MonomialOrder σ)

/-
TODO: this init stuff can be done better.  Perhaps we could even take in a submodule of some random
type and then prove stuff about that. Regardless, we should provide a better API.
-/

noncomputable
def init (V : Set (MvPolynomial σ F)) : Submodule F (MvPolynomial σ F) :=
  Submodule.span F (m.leadingTerm '' V)

variable {V : Set (MvPolynomial σ F)} {m : MonomialOrder σ}

lemma init_mono : Monotone (fun W : Set (MvPolynomial σ F) ↦ init m W) := by
  intro V W hVW
  simp only [init, ge_iff_le, Submodule.span_le, Set.image_subset_iff]
  intro f hf
  simp only [Set.mem_preimage, SetLike.mem_coe]
  refine Submodule.mem_span_of_mem ?_
  simp only [Set.mem_image]
  use f
  apply hVW at hf
  simp [hf]

lemma init_inf_le_inf_init (W : Set (MvPolynomial σ F)) :
    init m (V ⊓ W) ≤ init m V ⊓ init m W := by
  simp [init_mono Set.inter_subset_left, init_mono Set.inter_subset_right]

variable (V : Submodule F (MvPolynomial σ F)) {m : MonomialOrder σ}

theorem init_monomial (I : Ideal (MvPolynomial σ F)) : ∃ s : Set (σ →₀ ℕ), SetLike.coe (init m I) =
    SetLike.coe (Ideal.span ((fun d ↦ monomial d (1 : F)) '' s)) := by
  use (m.degree '' (SetLike.coe I \ {0}))
  unfold init
  have : Ideal.span ((fun d ↦ (monomial d (1 : F))) '' (m.degree '' (SetLike.coe I \ {0}))) =
      Ideal.span ((fun f : MvPolynomial σ F ↦ monomial (m.degree f) (1 : F)) ''
      (SetLike.coe I \ {0})) := by grind
  rw [this, ← m.span_leadingTerm_eq_span_monomial']
  clear this
  suffices Submodule.span F (m.leadingTerm '' SetLike.coe I) =
      Submodule.restrictScalars F (Ideal.span (m.leadingTerm '' I)) by simp [this]
  refine le_antisymm (Submodule.span_le_restrictScalars F (MvPolynomial σ F) _) ?_
  intro f hf
  rw [Submodule.restrictScalars_mem, Ideal.span, Submodule.mem_span_iff_exists_finset_subset] at hf
  obtain ⟨φ, t, ht, hφt, hf⟩ := hf
  rw [← hf]
  refine Submodule.sum_mem _ ?_
  intro a hat
  rw [as_sum (φ a), smul_eq_mul, Finset.sum_mul]
  refine Submodule.sum_mem _ ?_
  intro b hb
  by_cases! ha0 : a = 0
  · simp [ha0]
  by_cases! hb0 : monomial b (coeff (φ a) b) = 0
  · simp [hb0]
  refine Submodule.mem_span_of_mem ?_
  apply ht at hat
  simp only [Set.mem_image, SetLike.mem_coe] at hat ⊢
  obtain ⟨x, hx, hxa⟩ := hat
  use (monomial b (coeff (φ a) b)) * x
  constructor
  · exact Ideal.mul_mem_left I _ hx
  · simp only [← m.C_mul_leadingCoeff_monomial_degree, MonomialOrder.leadingCoeff_mul,
      MonomialOrder.leadingCoeff_monomial, C_mul]
    conv => rhs; rhs; rw [← hxa, ← m.C_mul_leadingCoeff_monomial_degree]
    have hx0 : x ≠ 0 := by
      contrapose ha0
      simp_all
    rw [m.degree_mul hb0 hx0, ← one_mul 1, ← monomial_mul_monomial, one_mul]
    simp only [ne_eq, monomial_eq_zero] at hb0
    have : Decidable (coeff (φ a) b = 0) := isFalse hb0
    simp only [m.degree_monomial, hb0, ↓reduceIte]
    conv => rhs; lhs; rw [← mul_one (coeff (φ a) b), ← C_mul_monomial]
    ring

lemma init_homogSub {n : ℕ} : init m (homogeneousSubmodule σ F n) ≤ homogeneousSubmodule σ F n := by
  rw [init, Submodule.span_le]
  intro f
  by_cases! hf0 : f = 0
  · simp [hf0]
  simp only [Set.mem_image, SetLike.mem_coe, mem_homogeneousSubmodule, forall_exists_index, and_imp]
  intro g hg hfg
  suffices m.degree g ∈ g.support by
    apply IsHomogeneous.degree_eq_sum_deg_support hg at this
    rw [← hfg, ← m.C_mul_leadingCoeff_monomial_degree, C_mul_monomial]
    refine isHomogeneous_monomial _ ?_
    rw [this]
    rfl
  simp only [mem_support_iff, ne_eq, MonomialOrder.coeff_degree_eq_zero_iff]
  rw [← m.leadingTerm_eq_zero_iff, hfg]
  exact hf0

@[simp]
lemma init_zero : SetLike.coe (init m {0}) = ({0} : Set (MvPolynomial σ F)) := by
  ext x
  simp [init]

lemma init_mul (V W : Submodule F (MvPolynomial σ F)) :
    init m V * init m W ≤ init m (SetLike.coe (V * W)) := by
  rw [Submodule.mul_le]
  intro f hf g hg
  simp only [init] at hf hg ⊢
  rw [Submodule.mem_span_iff_exists_finset_subset] at hf hg
  obtain ⟨φ, s, hs, hφs, hf⟩ := hf
  obtain ⟨ψ, t, ht, hψt, hg⟩ := hg
  rw [← hf, ← hg, Finset.sum_mul_sum]
  refine Submodule.sum_mem _ ?_
  intro a ha
  refine Submodule.sum_mem _ ?_
  intro b hb
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  refine Submodule.smul_mem _ _ ?_
  refine Submodule.smul_mem _ _ ?_
  refine Submodule.mem_span_of_mem ?_
  simp only [Set.mem_image, SetLike.mem_coe]
  apply hs at ha; apply ht at hb
  simp only [Set.mem_image, SetLike.mem_coe] at ha hb
  obtain ⟨x, hx, hxa⟩ := ha
  obtain ⟨y, hy, hyb⟩ := hb
  use (x * y)
  constructor
  · exact Submodule.mul_mem_mul hx hy
  · rw [← hxa, ← hyb, m.leadingTerm_mul]


theorem grading_init (M : Submodule F (MvPolynomial σ F)) {n : ℕ}
    (h : Submodule.IsHomogeneous M (homogeneousSubmodule σ F)) :
    init m (((homogeneousSubmodule σ F n) ⊓ M : Submodule F (MvPolynomial σ F))) =
    (homogeneousSubmodule σ F n) ⊓ (init m M) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.coe_inf]
    exact le_trans (init_inf_le_inf_init _) <| inf_le_inf_right _ init_homogSub
  · suffices ∀ d : σ →₀ ℕ, monomial d (1 : F) ∈ homogeneousSubmodule σ F n ⊓ init m M →
        monomial d (1 : F) ∈ init m (homogeneousSubmodule σ F n ⊓ M) by
      simp only [Submodule.mem_inf, mem_homogeneousSubmodule, and_imp] at this
      intro f
      simp only [Submodule.mem_inf, mem_homogeneousSubmodule, Submodule.coe_inf, and_imp]
      intro hf hfm
      rw [as_sum f]
      refine Submodule.sum_mem _ ?_
      intro d hd
      have hd' := hd
      apply IsHomogeneous.degree_eq_sum_deg_support hf at hd
      specialize this d <| isHomogeneous_monomial _ hd.symm
      rw [← mul_one (coeff f d), ← C_mul_monomial, ← smul_eq_C_mul]
      refine Submodule.smul_mem _ _ ?_
      refine this ?_
      rw [init, Submodule.mem_span_iff_exists_finset_subset] at hfm
      obtain ⟨φ, t, ht, hφt, hf⟩ := hfm
      apply_fun coeff at hf
      rw [Finsupp.ext_iff] at hf
      specialize hf d
      simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_smul, sum_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hf
      rw [mem_support_iff, ← hf] at hd'
      apply Finset.exists_ne_zero_of_sum_ne_zero at hd'
      obtain ⟨g, hgt, hgc⟩ := hd'
      simp only [ne_eq, mul_eq_zero, not_or] at hgc
      apply And.right at hgc
      apply ht at hgt
      rw [Set.mem_image] at hgt
      obtain ⟨x, hx, hxg⟩ := hgt
      classical rw [← hxg, MonomialOrder.leadingTerm, coeff_monomial] at hgc
      simp only [ite_eq_right_iff, m.leadingCoeff_eq_zero_iff, Classical.not_imp, ne_eq] at hgc
      have hxg' := hxg
      rw [MonomialOrder.leadingTerm, ← hgc.1] at hxg
      have h1 : (1 : F) = (m.leadingCoeff x)⁻¹ * m.leadingCoeff x := by
        symm
        refine inv_mul_cancel₀ ?_
        rw [m.leadingCoeff_ne_zero_iff]
        exact hgc.2
      rw [h1, ← C_mul_monomial, ← smul_eq_C_mul]
      refine Submodule.smul_mem _ _ ?_
      rw [hxg, ← hxg']
      refine Submodule.mem_span_of_mem ?_
      grind
    intro c
    simp only [Submodule.mem_inf, mem_homogeneousSubmodule, and_imp]
    intro hch hcm
    rw [init, Submodule.mem_span_iff_exists_finset_subset] at hcm
    obtain ⟨φ, t, ht, hφt, hc⟩ := hcm
    apply_fun coeff at hc
    rw [Finsupp.ext_iff] at hc
    specialize hc c
    classical simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_smul, sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, coeff_monomial, ↓reduceIte] at hc
    have h01 := one_ne_zero' F
    rw [← hc] at h01
    apply Finset.exists_ne_zero_of_sum_ne_zero at h01
    obtain ⟨g, hgt, hgc⟩ := h01
    simp only [ne_eq, mul_eq_zero, not_or] at hgc
    apply And.right at hgc
    apply ht at hgt
    rw [Set.mem_image] at hgt
    obtain ⟨x, hx, hxg⟩ := hgt
    classical rw [← hxg, MonomialOrder.leadingTerm, coeff_monomial] at hgc
    simp only [ite_eq_right_iff, m.leadingCoeff_eq_zero_iff, Classical.not_imp, ne_eq] at hgc
    have hxg' := hxg
    rw [MonomialOrder.leadingTerm, ← hgc.1] at hxg
    have h1 : (1 : F) = (m.leadingCoeff x)⁻¹ * m.leadingCoeff x := by
      symm
      refine inv_mul_cancel₀ ?_
      rw [m.leadingCoeff_ne_zero_iff]
      exact hgc.2
    rw [h1, ← C_mul_monomial, ← smul_eq_C_mul]
    refine Submodule.smul_mem _ _ ?_
    rw [hxg, ← hxg', init]
    have hmx : (m.degree x).degree = c.degree := by rw [hgc.1]
    rw [← leadingTerm_homogeneousComponent hmx]
    refine Submodule.mem_span_of_mem ?_
    simp only [Set.mem_image, Set.mem_inter_iff, SetLike.mem_coe,
      mem_homogeneousSubmodule]
    use homogeneousComponent c.degree x
    constructor
    · constructor
      · have hc : c.degree = n :=
          IsHomogeneous.inj_right (isHomogeneous_monomial _ rfl) hch (by simp)
        rw [hc]
        exact homogeneousComponent_isHomogeneous n x
      · rw [SetLike.mem_coe, Submodule.IsHomogeneous.mem_iff _ h] at hx
        specialize hx c.degree
        rwa [← DirectSum.Decomposition.decompose'_eq, decomposition.decompose'_apply] at hx
    rfl

lemma init_homogSubI {n : ℕ} {I : Ideal (MvPolynomial σ F)}
    (hI : I.IsHomogeneous (homogeneousSubmodule σ F)) :
    init m (homogeneousSubmoduleI n I) = (homogeneousSubmodule σ F n) ⊓ (init m I) := by
  rw [homogeneousSubmoduleI, grading_init _ hI]
  congr 1

-- TODO: upstream?
lemma Finset.apply_sup'_eq_sup'_comp_of_monotone {α β ι : Type*} [LinearOrder α] {s : Finset ι}
    {f : ι → α} [OrderBot α] [SemilatticeSup β] [OrderBot β] {g : α → β} (mono_g : Monotone g)
    (H : s.Nonempty) : g (s.sup' H f) = s.sup' H (g ∘ f) := by
  rw [Finset.sup'_eq_sup, Finset.sup'_eq_sup]
  exact Finset.apply_sup_eq_sup_comp_of_nonempty mono_g H

lemma sum_zero_distinct_degrees' {M : Submodule F (MvPolynomial σ F)}
    {ι : Type*} {v : ι → M} (h : ∀ x y : ι, x ≠ y → m.degree (v x).val ≠ m.degree (v y).val)
    (s : Finset ι) (h0 : ∀ i ∈ s, v i ≠ 0) (h00 : ∃ i₀ : ι, m.degree (v i₀).val = 0) (g : ι → F)
    (hs : ∑ i ∈ s, g i • v i = 0) (i : ι) (hi : i ∈ s) : g i = 0 := by
  let ordi : Ord ι :=
    { compare i j := Ord.compare (m.toSyn (m.degree (v i).val)) (m.toSyn (m.degree (v j).val))}
  let lio : LinearOrder ι := by
    refine LinearOrder.liftWithOrd' (fun i : ι ↦ m.toSyn (m.degree (v i).val)) ?_ ?_
    · intro i j
      simp only [EmbeddingLike.apply_eq_iff_eq]
      contrapose!
      exact h i j
    · intro i j
      rfl
  let boti : Bot ι := { bot := Classical.choose h00 }
  let obi : OrderBot ι := by
    have hi₀ :=  Classical.choose_spec h00
    refine OrderBot.lift (fun i : ι ↦ m.toSyn (m.degree (v i).val)) (fun _ _ a ↦ a) ?_
    rwa [MonomialOrder.bot_eq_zero, EmbeddingLike.map_eq_zero_iff, Bot.bot]
  have hne : s.Nonempty := by use i
  by_cases! hg : ∃ k ∈ s, g k = 0
  · obtain ⟨j, hj, hgj⟩ := hg
    by_cases! hij : i = j
    · rwa [hij]
    · have his : i ∈ s.erase j := by simp [hij, hi]
      have hs' : ∑ k ∈ s.erase j, g k • v k = 0 := by
        rw [Finset.sum_erase_eq_sub hj]
        simp [hs, hgj]
      have h0' : ∀ i ∈ s.erase j, v i ≠ 0 := by grind
      exact sum_zero_distinct_degrees' h (s.erase j) h0' h00 g hs' i his
  let j : ι := s.max' hne
  by_cases! hj0 : m.degree (v j).val = 0
  · suffices s = {j} by
      simp [this, h0 j (Finset.max'_mem s hne)] at hs
      simp_all
    ext k
    constructor
    · intro hk
      rw [Finset.mem_singleton]
      refine le_antisymm (Finset.le_max' _ _ hk) ?_
      suffices j = ⊥ by
        rw [this]
        exact bot_le
      contrapose! hj0
      have hb : m.degree (v ⊥).val = 0 := by
        have hi₀ := Classical.choose_spec h00
        unfold Bot.bot
        simp [boti, hi₀]
      rw [← hb]
      exact h _ _ hj0
    · grind [Finset.max'_mem _ hne]
  have hjss : j ∈ s := Finset.max'_mem s hne
  suffices g j = 0 by
    specialize hg j hjss
    contradiction
  apply_fun (m.degree ∘ Subtype.val) at hs
  simp only [← Finset.sum_erase_add _ _ hjss, Function.comp_apply, Submodule.coe_add,
    AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero,
    MonomialOrder.degree_zero] at hs
  contrapose! hs
  have hgr : IsRegular (g j) := IsRegular.of_ne_zero hs
  rwa [add_comm, m.degree_add_of_lt, m.degree_smul_of_isRegular hgr]
  refine lt_of_le_of_lt (m.degree_sum_le) ?_
  rw [m.degree_smul_of_isRegular hgr]
  by_cases! hsj : s.erase j = ∅
  · simp only [hsj, Finset.sup_empty, MonomialOrder.bot_eq_zero]
    rw [← map_zero m.toSyn]
    exact m.toSyn_strictMono <| pos_of_ne_zero hj0
  suffices (s.erase j).sup (fun x ↦ m.toSyn (m.degree (g x • (v x).val))) =
      m.toSyn (m.degree (v ((s.erase j).max' hsj)).val) by
    rw [this]
    suffices (s.erase j).max' hsj < j by exact this
    refine lt_of_le_of_ne ?_ ?_
    · exact Finset.max'_subset hsj <| Finset.erase_subset j s
    · exact Finset.max'_erase_ne_self hsj
  unfold Finset.max'
  have hmm : Monotone (fun k ↦ m.toSyn (m.degree (v k).val)) := fun _ _ a ↦ a
  rw [Finset.apply_sup'_eq_sup'_comp_of_monotone hmm]
  simp only [Function.comp_apply, id_eq, Finset.sup'_eq_sup]
  refine Finset.sup_congr rfl ?_
  intro k hk
  simp only [Finset.mem_erase, ne_eq] at hk
  simp [m.degree_smul_of_isRegular (IsRegular.of_ne_zero (hg k hk.2))]
  termination_by Finset.card s
  decreasing_by
    simp [Finset.card_erase_of_mem, hj, hne]

lemma sum_zero_distinct_degrees {M : Submodule F (MvPolynomial σ F)}
    {ι : Type*} {v : ι → M} (h : ∀ x y : ι, x ≠ y → m.degree (v x).val ≠ m.degree (v y).val)
    (s : Finset ι) (h0 : ∀ i ∈ s, v i ≠ 0) (g : ι → F) (hs : ∑ i ∈ s, g i • v i = 0) (i : ι)
    (hi : i ∈ s) : g i = 0 := by
  classical
  by_cases! h00 : ∃ i : ι, m.degree (v i).val = 0
  · exact sum_zero_distinct_degrees' h s h0 h00 g hs i hi
  let v' := Function.extend WithBot.some v 0
  let s' : Finset (WithBot ι) := Finset.image WithBot.some s
  let g' := Function.extend WithBot.some g 0
  let i' := WithBot.some i
  have h0' : ∀ i ∈ s', v' i ≠ 0 := by
    simp only [Finset.mem_image, ne_eq, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, s',
      v']
    intro j hj
    rw [Function.Injective.extend_apply WithBot.coe_injective]
    exact h0 j hj
  have hs' : ∑ i ∈ s', g' i • v' i = 0 := by
    simp [s', g', v', Function.Injective.extend_apply WithBot.coe_injective, hs]
  have hi' : i' ∈ s' := by grind
  have h' : ∀ x y : WithBot ι, x ≠ y → m.degree (v' x).val ≠ m.degree (v' y).val := by
    intro i' j' hij'
    by_cases! hib : i' = ⊥
    · have hjb : j' ≠ ⊥ := by
        rw [hib] at hij'
        exact hij'.symm
      rw [WithBot.ne_bot_iff_exists] at hjb
      obtain ⟨j, hj⟩ := hjb
      simp only [hib, WithBot.coe_ne_bot, exists_false, not_false_eq_true, Function.extend_apply',
        Pi.zero_apply, ZeroMemClass.coe_zero, MonomialOrder.degree_zero, ← hj,
        Function.Injective.extend_apply WithBot.coe_injective, ne_eq, v']
      exact (h00 j).symm
    by_cases! hjb : j' = ⊥
    · rw [WithBot.ne_bot_iff_exists] at hib
      obtain ⟨i, hi⟩ := hib
      simp only [hjb, WithBot.coe_ne_bot, exists_false, not_false_eq_true, Function.extend_apply',
        Pi.zero_apply, ZeroMemClass.coe_zero, MonomialOrder.degree_zero, ← hi,
        Function.Injective.extend_apply WithBot.coe_injective, ne_eq, v']
      exact h00 i
    rw [WithBot.ne_bot_iff_exists] at hib hjb
    obtain ⟨i, hi⟩ := hib
    obtain ⟨j, hj⟩ := hjb
    simp only [← hi, Function.Injective.extend_apply WithBot.coe_injective, ← hj, ne_eq, v']
    refine h i j ?_
    rw [← hi, ← hj] at hij'
    exact Ne.intro fun a ↦ hij' (congrArg WithBot.some a)
  have h00' : ∃ i₀ : WithBot ι, m.degree (v' i₀).val = 0 := by
    use ⊥
    simp [v']
  have hig' := sum_zero_distinct_degrees' h' s' h0' h00' g' hs' i' hi'
  rw [← hig']
  unfold g'
  rw [Function.Injective.extend_apply WithBot.coe_injective]

lemma LinearIndependent.of_degree_ne {M : Submodule F (MvPolynomial σ F)}
    {ι : Type*} {v : ι → M} (h : ∀ x y : ι, x ≠ y → m.degree (v x).val ≠ m.degree (v y).val)
    (h0 : ∀ i, v i ≠ 0) :
    LinearIndependent F v := by
  rw [linearIndependent_iff']
  intro s
  have h0' : ∀ i ∈ s, v i ≠ 0 := by grind
  exact sum_zero_distinct_degrees h s h0'



lemma exists_reduced_elts {c : σ →₀ ℕ} (hc : c ∈ m.degree '' (SetLike.coe V \ {0})) :
    ∃ f ∈ V, m.degree f = c ∧ m.leadingCoeff f = 1 := by
  simp only [Set.mem_image, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff, ne_eq] at hc
  obtain ⟨g, ⟨hg, hg0⟩, hgc⟩ := hc
  use C (m.leadingCoeff g)⁻¹ * g
  rw [← m.leadingCoeff_eq_zero_iff] at hg0
  constructor
  · rw [← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ hg
  constructor
  · rwa [← smul_eq_C_mul, m.degree_smul_of_isRegular]
    exact IsRegular.of_ne_zero <| inv_ne_zero hg0
  · simp [inv_mul_cancel₀ hg0]

variable (m : MonomialOrder σ)

private noncomputable def φ : (m.degree '' (SetLike.coe V \ {0})) → V := fun c ↦
    ⟨Classical.choose (exists_reduced_elts _ c.property),
    Classical.choose_spec (exists_reduced_elts _ c.property) |>.1⟩
private noncomputable def ψ : (m.degree '' (SetLike.coe V \ {0})) → init m (SetLike.coe V) :=
  fun c ↦
    ⟨monomial c (1 : F),
    by
    have hc := c.property
    rw [Set.mem_image] at hc
    obtain ⟨f, hf, hfc⟩ := hc
    rw [← hfc]
    simp only [Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff, ne_eq] at hf
    obtain ⟨hf, hf0⟩ := hf
    have h1 : 1 = (m.leadingCoeff f)⁻¹ * (m.leadingCoeff f) := by
      rw [inv_mul_cancel₀]
      rw [MonomialOrder.leadingCoeff_ne_zero_iff]
      exact hf0
    rw [h1, ← C_mul_monomial, ← smul_eq_C_mul]
    refine Submodule.smul_mem _ _ ?_
    refine Submodule.mem_span_of_mem ?_
    rw [Set.mem_image]
    use f
    simp [hf, MonomialOrder.leadingTerm]⟩

variable {m : MonomialOrder σ}

open scoped MonomialOrder

-- TODO: upstream?
lemma reduce_eq_zero_of_degree_eq_zero {f g : MvPolynomial σ F} (hgu : IsUnit (m.leadingCoeff g))
    (hf : m.degree f = 0) (hg : m.degree g = 0) : m.reduce hgu f = 0 := by
  unfold MonomialOrder.reduce
  simp only [hf, hg, tsub_self, Units.val_inv_eq_inv_val, IsUnit.unit_spec, monomial_zero', C_mul]
  rw [MonomialOrder.degree_eq_zero_iff] at hf hg
  nth_rw 1 [hf]
  conv => lhs; rhs; rhs; rw [hg]
  rw [mul_comm, ← mul_assoc, ← C_mul, hgu.mul_inv_cancel, ← C_mul, one_mul, sub_self]

private lemma mem_span_range {f : MvPolynomial σ F} (h : f ∈ V) :
    f ∈ Submodule.span F (Subtype.val '' Set.range (φ V m)) := by
  let p : m.syn → Prop := fun d ↦ ∀ f ∈ V, m.toSyn (m.degree f) = d →
    f ∈ Submodule.span F (Subtype.val '' Set.range (φ V m))
  suffices ∀ d : m.syn, (∀ c < d, p c) → (p d) by
    exact (WellFoundedLT.induction (m.toSyn (m.degree f)) this) f h rfl
  clear h f
  intro d h f hf hfd
  by_cases! hf0 : f = 0
  · simp [hf0]
  have hc : m.degree f ∈ m.degree '' (SetLike.coe V \ {0}) := by
    simp only [Set.mem_image, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff, ne_eq]
    use f
  let g := Classical.choose <| exists_reduced_elts V hc
  let ⟨hg, hgd, hgc⟩ := Classical.choose_spec <| exists_reduced_elts V hc
  have hgu : IsUnit (m.leadingCoeff g) := by
    rw [hgc]
    exact isUnit_one
  have hfr : f - m.reduce hgu f ∈ Submodule.span F (Subtype.val '' Set.range (φ V m)) := by
    unfold MonomialOrder.reduce
    rw [Units.val_inv_eq_inv_val, IsUnit.unit_spec, sub_sub_cancel, hgd, hgc]
    simp only [tsub_self, inv_one, one_mul, monomial_zero']
    rw [← smul_eq_C_mul]
    refine Submodule.smul_mem _ _ ?_
    refine Submodule.mem_span_of_mem ?_
    simp only [Set.mem_image, Set.mem_range, φ, Subtype.exists, Set.mem_sdiff,
      SetLike.mem_coe, Set.mem_singleton_iff, ne_eq, Subtype.mk.injEq, exists_and_left, exists_prop,
      exists_eq_right_right, hg, and_true, g]
    use m.degree f
    use (by use f)
  rw [← Submodule.sub_mem_iff_left _ hfr, sub_sub_cancel]
  have hr : m.reduce hgu f ∈ V := by
    unfold MonomialOrder.reduce
    rw [Submodule.sub_mem_iff_right _ hf, hgd]
    simp only [tsub_self, Units.val_inv_eq_inv_val, IsUnit.unit_spec, monomial_zero', C_mul]
    rw [← C_mul, ← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ hg
  by_cases! hd0 : d = 0
  · rw [hd0, EmbeddingLike.map_eq_zero_iff] at hfd
    conv at hgd => rhs; rw [hfd]
    rw [reduce_eq_zero_of_degree_eq_zero hgu hfd hgd]
    exact Submodule.zero_mem _
  refine (h (m.toSyn (m.degree (m.reduce hgu f))) ?_) _ hr rfl
  rw [← hfd]
  refine MonomialOrder.degree_reduce_lt hgu hgd.le ?_
  contrapose hd0
  rw [← hfd, hd0, map_zero]

private lemma span_range_eq : Submodule.span F (Subtype.val '' Set.range (φ V m)) = V := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    intro f
    simp [φ]
  · intro f hf
    exact mem_span_range V hf

theorem rank_init : Module.rank F (init m (SetLike.coe V)) = Module.rank F V := by
  -- they have pairwise disjoint leading terms (degrees)
  have hlis : LinearIndependent F (φ V m) := by
    refine LinearIndependent.of_degree_ne (m := m) ?_ ?_
    · simp [φ]
      grind
    · simp only [φ, ne_eq, Submodule.mk_eq_zero, Subtype.forall, Set.mem_image,
        Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff, forall_exists_index,
        forall_and_index]
      intro c f hf hf0 hfc
      have hc : c ∈ m.degree '' (SetLike.coe V \ {0}) := by
        simp only [Set.mem_image, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff, ne_eq]
        use f
      obtain ⟨hg, hgc, hg1⟩ := Classical.choose_spec (exists_reduced_elts _ hc)
      contrapose! hg1
      simp [hg1]
  -- distinct monomials are always linearly independent
  have hlit : LinearIndependent F (ψ V m) := by
    refine LinearIndependent.of_degree_ne (m := m) ?_ ?_
    · classical simp [ψ, MonomialOrder.degree_monomial]
    · simp [ψ]
  have hss : Submodule.span F (Set.range (φ V m)) = ⊤ := by
    rw [← Submodule.span_val_image_eq_iff]
    exact span_range_eq V
  -- (up to a constant multiple) the image of ψ is precisely the generating set of init
  have hst : Submodule.span F (Set.range (ψ V m)) = ⊤ := by
    rw [← Submodule.span_val_image_eq_iff]
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      intro f
      simp [ψ]
    · conv_lhs => unfold init
      rw [Submodule.span_le]
      intro f
      simp only [Set.mem_image, SetLike.mem_coe, forall_exists_index, and_imp]
      intro g hg hgf
      subst hgf
      by_cases! hg0 : g = 0
      · simp [hg0]
      unfold MonomialOrder.leadingTerm
      rw [← mul_one (m.leadingCoeff g), ← C_mul_monomial, ← smul_eq_C_mul]
      refine Submodule.smul_mem _ _ ?_
      refine Submodule.mem_span_of_mem ?_
      simp only [Set.mem_image, Set.mem_range, Subtype.exists, Set.mem_sdiff, SetLike.mem_coe,
        Set.mem_singleton_iff, ne_eq, ↓existsAndEq, and_true, exists_and_right, exists_eq_right]
      use (by
        refine Submodule.mem_span_of_mem ?_
        simp only [Set.mem_image, SetLike.mem_coe]
        have h1 : 1 = (m.leadingCoeff g)⁻¹ * m.leadingCoeff g := by
          rw [inv_mul_cancel₀ ?_]
          rw [MonomialOrder.leadingCoeff_ne_zero_iff]
          exact hg0
        use C (m.leadingCoeff g)⁻¹ * g
        constructor
        · rw [← smul_eq_C_mul]
          exact Submodule.smul_mem _ _ hg
        simp only [MonomialOrder.leadingTerm_mul, MonomialOrder.leadingTerm_C, h1]
        rw [← C_mul_monomial]
        congr 2)
      use g
      use (by tauto)
      simp [ψ]
  have hφ : Function.Injective (φ V m) := by
    intro ⟨c, hc⟩ ⟨d, hd⟩ hcd
    simp only [φ, Subtype.mk.injEq] at hcd ⊢
    have ⟨hcV, hmc, hfc⟩ := Classical.choose_spec (exists_reduced_elts _ hc)
    have ⟨hdV, hmd, hfd⟩ := Classical.choose_spec (exists_reduced_elts _ hd)
    rw [← hmc, ← hmd, hcd]
  have hψ : Function.Injective (ψ V m) := by
    intro ⟨c, hc⟩ ⟨d, hd⟩ hcd
    simpa [ψ] using hcd
  conv => rhs; rw [← rank_top, ← hss, rank_span hlis]
  conv => lhs; rw [← rank_top, ← hst, rank_span hlit]
  let φ' := Set.rangeFactorization (φ V m)
  let ψ' := Set.rangeFactorization (ψ V m)
  rw [← Set.rangeFactorization_bijective] at hφ hψ
  let e := φ' ∘ (Equiv.ofBijective ψ' hψ).symm
  have he : Function.Bijective e :=
    Function.Bijective.comp hφ <| Equiv.bijective (Equiv.ofBijective ψ' hψ).symm
  exact Cardinal.mk_congr (Equiv.ofBijective e he)

theorem finrank_init : Module.finrank F (init m (SetLike.coe V)) = Module.finrank F V := by
  simp [Module.finrank, rank_init]

lemma init_eq_bot_iff_eq_bot : init m (SetLike.coe V) = ⊥ ↔ V = ⊥ := by
  rw [← Submodule.rank_eq_zero, rank_init, Submodule.rank_eq_zero]
