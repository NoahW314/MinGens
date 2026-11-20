/-
Copyright (c) 2026 Noah Walker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Noah Walker
-/
import Mathlib
import MinGens.Trunc
import MinGens.InitI
import MinGens.Init

/-!
-/

open MvPolynomial AddMonoidAlgebra

attribute [local instance] MvPolynomial.gradedAlgebra

variable {F σ : Type*} [Field F] {m : MonomialOrder σ}

variable {I : Ideal (MvPolynomial σ F)}

lemma finrank_trunc_initI (hI : IsSingleDegGen I) :
    Module.finrank F (homogeneousSubmoduleI (minDeg I) (trunc (initI m I)))
    = Module.finrank F (homogeneousSubmoduleI (minDeg I) I) := by
  have : Module.finrank F (init m (SetLike.coe (homogeneousSubmoduleI (minDeg I) I))) =
      Module.finrank F (homogeneousSubmoduleI (minDeg I) I) := finrank_init _
  rw [← this]
  clear this
  unfold homogeneousSubmoduleI
  rw [grading_init _ (isHomogeneous_of_isSingleDegGen hI), Submodule.coe_restrictScalars]
  conv => lhs; rw [← minDeg_initI (m := m) (isHomogeneous_of_isSingleDegGen hI),
    ← homogeneousSubmoduleI, homogSubI_trunc, minDeg_initI (isHomogeneous_of_isSingleDegGen hI)]
  rw [homogeneousSubmoduleI, restrictScalars_initI]


lemma monomial_span_eq_homoSubI (s : Set (σ →₀ ℕ))
    (h : I = Ideal.span ((fun d ↦ monomial d (1 : F)) '' s)) :
    Submodule.span F ((fun c ↦ monomial c (1 : F)) '' { a ∈ s | a.degree = minDeg I}) =
    homogeneousSubmoduleI (minDeg I) I := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    intro f
    simp only [Set.mem_image, Set.mem_ofPred_eq, homogeneousSubmoduleI, Submodule.coe_inf,
      Submodule.coe_restrictScalars, Set.mem_inter_iff, SetLike.mem_coe, mem_homogeneousSubmodule,
      forall_exists_index, and_imp]
    intro a ha had haf
    subst haf
    simp only [isHomogeneous_monomial _ had, true_and]
    rw [h]
    refine Submodule.mem_span_of_mem ?_
    simp [ha]
  · unfold homogeneousSubmoduleI
    intro f
    simp only [Submodule.mem_inf, mem_homogeneousSubmodule, Submodule.restrictScalars_mem, and_imp]
    intro hfh hfI
    rw [h, mem_ideal_span_monomial_image] at hfI
    rw [as_sum f]
    refine Submodule.sum_mem _ ?_
    intro c hc
    specialize hfI c hc
    have hcd : c.degree = minDeg I := by
      rw [IsHomogeneous.degree_eq_sum_deg_support hfh hc]
      rfl
    have hcs : c ∈ s := by
      obtain ⟨a, ha, hac⟩ := hfI
      suffices a = c by rw [← this]; exact ha
      suffices a.degree = c.degree by
        obtain ⟨d, hd⟩ := exists_add_of_le hac
        simp [hd, map_add, Finsupp.degree_eq_zero_iff] at this
        grind
      refine le_antisymm (Finsupp.degree_mono hac) ?_
      rw [hcd]
      refine Nat.sInf_le ?_
      simp only [homogeneousSubmoduleI, ne_eq, Submodule.eq_bot_iff, Submodule.mem_inf,
        mem_homogeneousSubmodule, Submodule.restrictScalars_mem, and_imp, not_forall,
        Set.mem_ofPred_eq]
      use (monomial a (1 : F))
      simp only [monomial_eq_zero, one_ne_zero, not_false_eq_true, exists_prop, and_true,
        isHomogeneous_monomial _ (by rfl), true_and]
      rw [h]
      refine Submodule.mem_span_of_mem ?_
      simp [ha]
    have hm : monomial c (coeff f c) = (coeff f c) • monomial c (1 : F) := by
      rw [smul_eq_C_mul, C_mul_monomial, mul_one]
    rw [hm]
    refine Submodule.smul_mem _ _ ?_
    refine Submodule.mem_span_of_mem ?_
    simp [hcs, hcd]

variable [Finite σ] [LinearOrder σ]

open Classical in
theorem exists_singleDeg_finset_of_exists_set
    (h : ∃ s : Set (σ →₀ ℕ), I = Ideal.span ((fun d ↦ monomial d (1 : F)) '' s))
    (hI : IsSingleDegGen I) :
    ∃ t : Finset (σ →₀ ℕ), I = Ideal.span ((fun d ↦ monomial d (1 : F)) '' t) ∧
    (∀ a ∈ t, a.degree = minDeg I) ∧
    t.card = Module.finrank F (homogeneousSubmoduleI (minDeg I) I) := by
  obtain ⟨s, hs⟩ := h
  let t := { a ∈ s | a.degree = minDeg I}
  have hI' := monomial_span_eq_homoSubI s hs
  have : Module.Finite F (Submodule.span F ((fun c ↦ monomial c (1 : F)) '' t)) := by
    rw [hI']
    exact homogSubI_mod_fin (minDeg I) I
  obtain ⟨s', hs, hsr, hsp, hsi⟩ := Submodule.exists_finset_span_eq_linearIndepOn F
    ((fun c ↦ monomial c (1 : F)) '' t)
  have hs' : ∀ x : s', ∃ c, x.1 = monomial c (1 : F) := by
    intro ⟨x, hx⟩
    have hx' := hs hx
    grind
  let φ : s' → (σ →₀ ℕ) := fun x ↦ Classical.choose (hs' x)
  use Finset.image φ Finset.univ
  constructor
  · unfold IsSingleDegGen at hI
    rw [hI]
    conv => rhs; rw [Ideal.span, ← Submodule.span_span_of_tower F _ _, ← Ideal.span]
    congr 1
    rw [← hI', ← hsp]
    congr
    ext f
    simp only [SetLike.mem_coe, Finset.univ_eq_attach, Finset.coe_image, Finset.coe_attach,
      Set.image_univ, Set.mem_image, Set.mem_range, Subtype.exists, ↓existsAndEq, true_and, φ]
    constructor
    · intro hf
      use f, hf
      have hf' := Classical.choose_spec (hs' ⟨f, hf⟩)
      rw [← hf']
    · intro ⟨g, hg, hfg⟩
      have hg' := Classical.choose_spec (hs' ⟨g, hg⟩)
      rw [← hfg, ← hg']
      exact hg
  constructor
  · simp only [Finset.univ_eq_attach, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists, forall_exists_index, φ]
    intro a x hx hxa
    subst hxa
    have hx' := Classical.choose_spec (hs' ⟨x, hx⟩)
    simp only at hx'
    rw [hx'] at hx
    apply hs at hx
    simp only [Set.mem_image, Set.mem_ofPred_eq, ne_eq, one_ne_zero, not_false_eq_true,
      monomial_left_inj, exists_eq_right, t] at hx
    exact hx.2
  · rw [← hI', ← hsr, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      simp only [φ] at hab
      have ha := Classical.choose_spec (hs' a)
      have hb := Classical.choose_spec (hs' b)
      rw [← Subtype.coe_inj, ha, hb, hab]

lemma linearIndependent_of_monomial {M : Submodule F (MvPolynomial σ F)} {b : Finset M}
    (h : ∀ x ∈ b, ∃ d : σ →₀ ℕ, x = monomial d (1 : F)) :
    LinearIndependent F (fun x ↦ x : b → M) := by
  let m : MonomialOrder σ := MonomialOrder.degLex
  refine linearIndependent_of_distinct_degrees (m := m) ?_ ?_
  · intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    simp only [ne_eq, Subtype.mk.injEq] at hxy ⊢
    contrapose hxy
    obtain ⟨c, hc⟩ := h x hx
    obtain ⟨d, hd⟩ := h y hy
    classical simp [hc, hd, m.degree_monomial] at hxy
    simp [← Subtype.coe_inj, hc, hd, hxy]
  · intro ⟨x, hx⟩
    obtain ⟨c, hc⟩ := h x hx
    suffices x.1 ≠ 0 by
      contrapose this
      simp_all
    simp [hc]

theorem minGens_bound_monomial {I J : Ideal (MvPolynomial σ F)} (hIs : IsSingleDegGen I)
    (hJs : IsSingleDegGen J) (hIB : I ≠ ⊥) (hJB : J ≠ ⊥)
    (hI : ∃ s : Set (σ →₀ ℕ), I = Ideal.span ((fun d => monomial d (1 : F)) '' s))
    (hJ : ∃ s : Set (σ →₀ ℕ), J = Ideal.span ((fun d ↦ monomial d (1 : F)) '' s)) :
    minGenSize I + minGenSize J - 1 ≤ minGenSize (I * J) := by
  by_cases! hJT : J = ⊤
  · simp [hJT]
  classical
  have hIJs := isSingleDegGen_mul hIs hJs
  rw [mgs_eq_finrank hIs, mgs_eq_finrank hJs, mgs_eq_finrank hIJs]
  have : Module.Finite F (homogeneousSubmoduleI (minDeg (I * J)) (I * J)) :=
    homogSubI_mod_fin (minDeg (I * J)) (I * J)
  obtain ⟨s, hI, hsd, hsc⟩ := exists_singleDeg_finset_of_exists_set hI hIs
  obtain ⟨t, hJ, htd, htc⟩ := exists_singleDeg_finset_of_exists_set hJ hJs
  have hs : s.Nonempty := by
    contrapose! hIB
    simp [hI, hIB]
  have ht : t.Nonempty := by
    contrapose! hJB
    simp [hJ, hJB]
  let a : Lex (σ →₀ ℕ) := Finset.max' s hs
  let b : Lex (σ →₀ ℕ) := Finset.min' t ht
  let t' : Finset (σ →₀ ℕ) := t \ {ofLex b}
  let φ : s → (homogeneousSubmoduleI (minDeg (I * J)) (I * J)) :=
    fun ⟨c, hc⟩ ↦ ⟨monomial (c + ofLex b) 1, by
      simp only [homogeneousSubmoduleI, Ideal.restrictScalars_mul, Submodule.mem_inf,
        mem_homogeneousSubmodule]
      constructor
      · refine isHomogeneous_monomial 1 ?_
        simp only [map_add, hsd c hc, minDeg_mul_eq_add_minDeg hIs hJs hIB hJB,
          Nat.add_left_cancel_iff]
        exact htd b <| Finset.min'_mem (α := Lex (σ →₀ ℕ)) t ht
      · rw [← mul_one 1, ← monomial_mul_monomial]
        refine Submodule.mul_mem_mul ?_ ?_
        · simp only [hI, Submodule.restrictScalars_mem]
          refine Submodule.mem_span_of_mem ?_
          simp [hc]
        · simp only [hJ, Submodule.restrictScalars_mem]
          refine Submodule.mem_span_of_mem ?_
          have hb : b ∈ t := Finset.min'_mem (α := Lex (σ →₀ ℕ)) t ht
          simp only [Set.mem_image, SetLike.mem_coe, ne_eq, one_ne_zero, not_false_eq_true,
            monomial_left_inj, exists_eq_right]
          exact hb
      ⟩
  let ψ : t' → (homogeneousSubmoduleI (minDeg (I * J)) (I * J)) :=
    fun ⟨c, hc⟩ ↦ ⟨monomial (ofLex a + c) 1, by
      simp only [homogeneousSubmoduleI, Ideal.restrictScalars_mul, Submodule.mem_inf,
        mem_homogeneousSubmodule]
      constructor
      · refine isHomogeneous_monomial 1 ?_
        rw [Finset.mem_sdiff] at hc
        simp only [map_add, htd c hc.1, minDeg_mul_eq_add_minDeg hIs hJs hIB hJB,
          Nat.add_right_cancel_iff]
        exact hsd a <| Finset.max'_mem (α := Lex (σ →₀ ℕ)) s hs
      · rw [← mul_one 1, ← monomial_mul_monomial]
        refine Submodule.mul_mem_mul ?_ ?_
        · simp only [hI, Submodule.restrictScalars_mem]
          refine Submodule.mem_span_of_mem ?_
          have ha : a ∈ s := Finset.max'_mem (α := Lex (σ →₀ ℕ)) s hs
          simp only [Set.mem_image, SetLike.mem_coe, ne_eq, one_ne_zero, not_false_eq_true,
            monomial_left_inj, exists_eq_right]
          exact ha
        · simp only [hJ, Submodule.restrictScalars_mem]
          refine Submodule.mem_span_of_mem ?_
          rw [Finset.mem_sdiff] at hc
          simp [hc.1]
      ⟩
  let u : Finset (homogeneousSubmoduleI (minDeg (I * J)) (I * J)) :=
    (Finset.image φ Finset.univ) ∪ (Finset.image ψ Finset.univ)
  have hu : u.card = Module.finrank F (homogeneousSubmoduleI (minDeg I) I) +
      Module.finrank F (homogeneousSubmoduleI (minDeg J) J) - 1 := by
    unfold u
    rw [Finset.card_union_of_disjoint, Nat.add_sub_assoc]
    · congr
      · rw [← hsc, Finset.card_image_of_injective (f := φ) (Finset.univ : Finset s) ?_]
        · simp
        · intro c d hcd
          simp only [Subtype.mk.injEq, ne_eq, one_ne_zero, not_false_eq_true, monomial_left_inj,
            add_left_inj, SetLike.coe_eq_coe, φ] at hcd
          exact hcd
      · have htt' : t.card - 1 = t'.card := by
          have hbt : ofLex b ∈ t := Finset.min'_mem (α := Lex (σ →₀ ℕ)) t ht
          simp [t', Finset.card_sdiff, Finset.singleton_inter_of_mem hbt]
        rw [← htc, htt',
          Finset.card_image_of_injective (f := ψ) (Finset.univ : Finset t') ?_]
        · simp
        · intro c d hcd
          simp only [Subtype.mk.injEq, ne_eq, one_ne_zero, not_false_eq_true, monomial_left_inj,
            add_right_inj, SetLike.coe_eq_coe, ψ] at hcd
          exact hcd
    · have : Module.Finite F (homogeneousSubmoduleI (minDeg J) J) := homogSubI_mod_fin (minDeg J) J
      rw [Submodule.one_le_finrank_iff]
      refine minDeg_mem ?_
      rw [ne_eq, minDeg_zero_iff]
      · simp [hJB, hJT]
      · exact isHomogeneous_of_isSingleDegGen hJs
    · rw [Finset.disjoint_iff_ne]
      intro f hf g hg
      simp only [Finset.univ_eq_attach, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists, φ, ψ] at hf hg
      obtain ⟨c, hc, hcf⟩ := hf
      obtain ⟨d, hd, hdg⟩ := hg
      subst hcf hdg
      simp only [ne_eq, Subtype.mk.injEq, one_ne_zero, not_false_eq_true, monomial_left_inj]
      rw [← toLex_inj]
      simp only [toLex_add, toLex_ofLex]
      refine ne_of_lt ?_
      apply add_lt_add_of_le_of_lt ?_ ?_
      · refine Finset.le_max' _ _ ?_
        exact hc
      · refine lt_of_le_of_ne ?_ ?_
        · refine Finset.min'_le _ _ ?_
          rw [Finset.mem_sdiff] at hd
          exact hd.1
        · contrapose hd
          rw [Finset.mem_sdiff, hd]
          simp
  rw [← hu]
  refine LinearIndependent.finset_card_le_finrank ?_
  refine linearIndependent_of_monomial ?_
  intro x hx
  simp only [Finset.univ_eq_attach, Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and,
    Subtype.exists, u, φ, ψ] at hx
  rcases hx with hx | hx
  · obtain ⟨c, hc, hcx⟩ := hx
    use (c + ofLex b)
    simp [← hcx]
  · obtain ⟨c, hc, hcx⟩ := hx
    use (ofLex a + c)
    simp [← hcx]

open Classical in
theorem minGens_bound {I J : Ideal (MvPolynomial σ F)} (hI : IsSingleDegGen I)
    (hJ : IsSingleDegGen J) (hIB : I ≠ ⊥) (hJB : J ≠ ⊥) :
    minGenSize I + minGenSize J - 1 ≤ minGenSize (I * J) := by
  let m : MonomialOrder σ := MonomialOrder.lex
  have hI' := isSingleDegGen_trunc (I := initI m I)
  have hJ' := isSingleDegGen_trunc (I := initI m J)
  have hIJ' : IsSingleDegGen ((trunc (initI m I)) * (trunc (initI m J))) :=
    isSingleDegGen_mul hI' hJ'
  have hIBi : initI m I ≠ ⊥ := initI_ne_bot hIB (isHomogeneous_of_isSingleDegGen hI)
  have hJBi : initI m J ≠ ⊥ := initI_ne_bot hJB (isHomogeneous_of_isSingleDegGen hJ)
  have hIB' : trunc (initI m I) ≠ ⊥ := trunc_ne_bot hIBi initI_homog
  have hJB' : trunc (initI m J) ≠ ⊥ := trunc_ne_bot hJBi initI_homog
  have := minGens_bound_monomial hI' hJ' hIB' hJB'
    (trunc_monomial (initI_monomial (m := m) (I := I)))
    (trunc_monomial (initI_monomial (m := m) (I := J)))
  have hIJ := isSingleDegGen_mul hI hJ
  rw [mgs_eq_finrank hI, mgs_eq_finrank hJ, mgs_eq_finrank hIJ, ← finrank_trunc_initI (m := m) hIJ]
  rw [mgs_eq_finrank hI', mgs_eq_finrank hJ', mgs_eq_finrank hIJ',
    minDeg_mul_eq_add_minDeg hI' hJ' hIB' hJB', minDeg_trunc, minDeg_trunc,
    minDeg_initI (isHomogeneous_of_isSingleDegGen hI),
    minDeg_initI (isHomogeneous_of_isSingleDegGen hJ),
    finrank_trunc_initI hI, finrank_trunc_initI hJ,
    ← minDeg_mul_eq_add_minDeg hI hJ hIB hJB] at this
  refine le_trans this ?_
  have : Module.Finite F (homogeneousSubmoduleI (minDeg (I * J)) (trunc (initI m (I * J)))) :=
    homogSubI_mod_fin (minDeg (I * J)) _
  refine Submodule.finrank_mono <| homogSubI_monotone (minDeg (I * J)) ?_
  refine le_trans (trunc_mul initI_homog initI_homog) ?_
  refine trunc_monotone ?_ ?_
  · rw [minDeg_mul_of_homog initI_homog initI_homog hIBi hJBi,
      minDeg_initI (isHomogeneous_of_isSingleDegGen hI),
      minDeg_initI (isHomogeneous_of_isSingleDegGen hJ),
      minDeg_initI (isHomogeneous_of_isSingleDegGen (isSingleDegGen_mul hI hJ)),
      minDeg_mul_eq_add_minDeg hI hJ hIB hJB]
  · exact initI_mul
