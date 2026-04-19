import Mathlib
import SymmetricIdeals.SingleDegGen
import SymmetricIdeals.MinimalGenerating
import SymmetricIdeals.GradedMinimalGenerators
import SymmetricIdeals.Products.Monomial

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable {F σ : Type*} [Field F] {m : MonomialOrder σ}

-- Mathlib?
--  (also add the weight homogeneous version)
--  also make versions for n different from the degree and an if then else version
lemma homogeneousComponent_of_isHomogeneous {n : ℕ} {f : MvPolynomial σ F} (h : f.IsHomogeneous n) :
    homogeneousComponent n f = f := by
  apply homogeneousComponent_of_mem (m := n) at h
  simp_all

-- Mathlib for all five of these

lemma support_homogeneousComponent {n : ℕ} {f : MvPolynomial σ F} :
    (homogeneousComponent n f).support = {c ∈ f.support | c.degree = n} := by
  ext c
  simp [coeff_homogeneousComponent, And.comm]

lemma Finset.sup_eq_sup {α β : Type*} [SemilatticeSup α] [OrderBot α] {s₁ s₂ : Finset β}
    {f : β → α} (h : s₁ ⊆ s₂) (h' : s₂.sup f ∈ f '' s₁) : s₁.sup f = s₂.sup f :=
  le_antisymm (Finset.sup_mono h) (by grind [Finset.le_sup])

-- golf this
@[simp]
lemma degree_homogeneousComponent {n : ℕ} {f : MvPolynomial σ F}
    (h : (m.degree f).degree = n) :
    m.degree (homogeneousComponent n f) = m.degree f := by
  by_cases! hf : f = 0
  · simp [hf]
  unfold MonomialOrder.degree at h ⊢
  rw [support_homogeneousComponent]
  congr 1
  refine Finset.sup_eq_sup (Finset.filter_subset _ _) ?_
  simp only [Finset.coe_filter, mem_support_iff, ne_eq, Set.mem_image, Set.mem_setOf_eq]
  have hfs : f.support.sup ⇑m.toSyn ∈ m.toSyn '' f.support :=
    Finset.sup_mem_of_nonempty (by simp [support_nonempty, hf])
  simp only [Set.mem_image, SetLike.mem_coe, mem_support_iff, ne_eq] at hfs
  obtain ⟨x, hx0, hx⟩ := hfs
  use x
  simp [hx0, hx]
  simp [← h, ← hx]

@[simp]
lemma leadingCoeff_homogeneousComponent {n : ℕ} {f : MvPolynomial σ F}
    (h : (m.degree f).degree = n) :
    m.leadingCoeff (homogeneousComponent n f) = m.leadingCoeff f := by
  simp [MonomialOrder.leadingCoeff, coeff_homogeneousComponent, h]

@[simp]
lemma leadingTerm_homogeneousComponent {n : ℕ} {f : MvPolynomial σ F}
    (h : (m.degree f).degree = n) :
    m.leadingTerm (homogeneousComponent n f) = m.leadingTerm f := by
  simp [MonomialOrder.leadingTerm, h]

-- Mathlib
lemma MonomialOrder.leadingTerm_mul {p q : MvPolynomial σ F} :
    m.leadingTerm (p * q) = m.leadingTerm p * m.leadingTerm q := by
  by_cases! hp0 : p = 0
  · simp [hp0]
  by_cases! hq0 : q = 0
  · simp [hq0]
  simp_rw [← m.C_mul_leadingCoeff_monomial_degree, C_mul_monomial, mul_one,
    m.leadingCoeff_mul, m.degree_mul hp0 hq0, ← monomial_mul]


variable {I : Ideal (MvPolynomial σ F)}

@[simp]
lemma homoSubI_top : homogeneousSubmoduleI 0 (⊤ : Ideal (MvPolynomial σ F)) = 1 := by
  simp [homogeneousSubmoduleI]

-- Mathlib
@[simp]
lemma MonomialOrder.leadingTerm_one : m.leadingTerm (1 : MvPolynomial σ F) = 1 := by
  simp [leadingTerm]

@[simp]
lemma homoSubI_bot : homogeneousSubmoduleI 0 (⊥ : Ideal (MvPolynomial σ F)) = ⊥ := by
  simp [homogeneousSubmoduleI]

lemma minDeg_zero_of_homoSubI_minDeg_eq_bot (h : homogeneousSubmoduleI (minDeg I) I = ⊥) :
    minDeg I = 0 := by
  simp only [Submodule.eq_bot_iff] at h
  contrapose! h
  have hin : {n | homogeneousSubmoduleI n I ≠ ⊥}.Nonempty := by
    contrapose! h
    simp [minDeg, h]
  apply Nat.sInf_mem at hin
  rw [← minDeg] at hin
  simpa [Submodule.eq_bot_iff] using hin

-- Mathlib (generalizes Ideal.mul_eq_bot)
@[simp]
theorem Submodule.mul_eq_bot {R : Type*} [Semiring R] {A : Type*} [Semiring A]
    [NoZeroDivisors A] [Module R A] [IsScalarTower R A A]
    (M N : Submodule R A) : M * N = ⊥ ↔ M = ⊥ ∨ N = ⊥ :=
  ⟨fun hij =>
    or_iff_not_imp_left.mpr fun I_ne_bot =>
      N.eq_bot_iff.mpr fun j hj =>
        let ⟨i, hi, ne0⟩ := M.ne_bot_iff.mp I_ne_bot
        Or.resolve_left (mul_eq_zero.mp ((M * N).eq_bot_iff.mp hij _ (mul_mem_mul hi hj))) ne0,
    fun h => by obtain rfl | rfl := h; exacts [bot_mul _, mul_bot _]⟩


lemma homoSubI_mul {J : Ideal (MvPolynomial σ F)} {n m : ℕ} :
    (homogeneousSubmoduleI n I) * (homogeneousSubmoduleI m J) ≤
    homogeneousSubmoduleI (n + m) (I * J) := by
  simp only [homogeneousSubmoduleI, Ideal.restrictScalars_mul, le_inf_iff, Submodule.mul_le,
    Submodule.mem_inf, mem_homogeneousSubmodule, Submodule.restrictScalars_mem, and_imp]
  constructor
  · exact fun f hf _ g hg _ ↦ IsHomogeneous.mul hf hg
  · exact fun f _ hfi g _ hgi ↦ Submodule.mul_mem_mul hfi hgi

lemma homoSubI_minDeg_span {S : Set (MvPolynomial σ F)} (h : ∀ f ∈ S, ∃ n, f.IsHomogeneous n) :
    homogeneousSubmoduleI (minDeg (Ideal.span S)) (Ideal.span S) =
    Submodule.span F (homogeneousSubmodule σ F (minDeg (Ideal.span S)) ⊓ S) := by
  have : S = ⋃ s : S, {s.1} := Eq.symm (Set.iUnion_of_singleton_coe S)
  conv => lhs; rhs; rw [this, Ideal.span_iUnion]
  rw [homoSubI_iSup]
  · have : ∀ s : S, homogeneousSubmoduleI (minDeg (Ideal.span S)) (Ideal.span {s.1}) =
        if Classical.choose (h s.1 s.2) = minDeg (Ideal.span S)
        then Submodule.span F {s.1} else 0 := by
      intro ⟨s, hs⟩
      by_cases! hs0 : s = 0
      · simp [hs0, homogeneousSubmoduleI]
      split_ifs with hc
      · classical rw [homoSubI_span]
        simp
        have hc' := Classical.choose_spec (h s hs)
        rwa [hc] at hc'
      · simp only [homogeneousSubmoduleI, Submodule.zero_eq_bot, Submodule.eq_bot_iff,
          Submodule.mem_inf, mem_homogeneousSubmodule, Submodule.restrictScalars_mem, and_imp]
        intro f hf hfs
        let d := Classical.choose (h s hs)
        have hsh : s.IsHomogeneous d := Classical.choose_spec (h s hs)
        have hsd : d > minDeg (Ideal.span S) := by
          push Not at hc; symm at hc
          refine lt_of_le_of_ne ?_ hc
          refine Nat.sInf_le ?_
          simp only [homogeneousSubmoduleI, ne_eq, Submodule.eq_bot_iff, Submodule.mem_inf,
            mem_homogeneousSubmodule, Submodule.restrictScalars_mem, and_imp, not_forall,
            Set.mem_setOf_eq]
          use s, hsh
          simp only [hs0, not_false_eq_true, exists_prop, and_true]
          exact Submodule.mem_span_of_mem hs
        rw [Ideal.mem_span_singleton'] at hfs
        obtain ⟨r, hr⟩ := hfs
        subst hr
        rw [eq_zero_iff]
        intro a
        by_cases! ha : a.degree = minDeg (Ideal.span S)
        · by_contra! hars
          rw [← mem_support_iff] at hars
          classical apply support_mul at hars
          classical rw [Finset.mem_add] at hars
          obtain ⟨b, hb, c, hc, hbc⟩ := hars
          apply IsHomogeneous.degree_eq_sum_deg_support hsh at hc
          apply_fun Finsupp.degree at hbc
          simp only [map_add, ha] at hbc
          conv at hbc => lhs; rhs; dsimp [Finsupp.degree]; rw [← hc]
          grind
        · exact IsHomogeneous.coeff_eq_zero hf ha
    simp only [this, Submodule.zero_eq_bot, iSup_ite, Submodule.iSup_span, Set.iUnion_coe_set,
      iSup_bot, bot_le, sup_of_le_left, Set.inf_eq_inter]
    conv => lhs; rw [← Submodule.span_sdiff_singleton_zero]
    conv => rhs; rw [← Submodule.span_sdiff_singleton_zero]
    congr 1
    ext f
    simp only [Set.mem_diff, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, exists_and_right,
      exists_eq_right', ne_eq, Set.mem_inter_iff, SetLike.mem_coe, mem_homogeneousSubmodule,
      and_congr_left_iff]
    intro hf0
    constructor
    · intro ⟨hf, hc⟩
      constructor
      · have hc' := Classical.choose_spec (h f hf)
        rwa [hc] at hc'
      · exact hf
    · intro ⟨hf, hfS⟩
      use hfS
      have hc' := Classical.choose_spec (h f hfS)
      exact IsHomogeneous.inj_right hc' hf hf0
  · intro ⟨s, hs⟩
    refine Ideal.homogeneous_span _ _ ?_
    simp [SetLike.IsHomogeneousElem, h s hs]


lemma minDeg_eq_iff {n : ℕ} (h : I ≠ ⊥) (hI : I.IsHomogeneous (homogeneousSubmodule σ F)) :
    minDeg I = n ↔
    ((∃ f ∈ I, f ≠ 0 ∧ f.IsHomogeneous n) ∧
    ∀ k, ∀ g ∈ I, g ≠ 0 → g.IsHomogeneous k → k ≥ n) := by
  constructor
  · intro hn
    by_cases! h0 : n = 0
    · subst h0
      rw [minDeg_zero_iff hI] at hn
      simp only [h, or_false] at hn
      subst hn
      simp only [Submodule.mem_top, ne_eq, true_and, ge_iff_le, zero_le, implies_true, and_true]
      use 1
      simp [isHomogeneous_one]
    rw [← hn] at h0
    constructor
    · have := nonzero_homo_of_minDeg_nonzero h0
      rw [← hn]
      exact this
    · intro k g hg hg0 hgh
      rw [← hn]
      refine Nat.sInf_le ?_
      simp only [homogeneousSubmoduleI, ne_eq, Submodule.eq_bot_iff, Submodule.mem_inf,
        mem_homogeneousSubmodule, Submodule.restrictScalars_mem, and_imp, not_forall,
        Set.mem_setOf_eq]
      use g
  · intro ⟨⟨f, hf, hf0, hfh⟩, hg⟩
    refine le_antisymm ?_ ?_
    · refine Nat.sInf_le ?_
      simp only [homogeneousSubmoduleI, ne_eq, Submodule.eq_bot_iff, Submodule.mem_inf,
        mem_homogeneousSubmodule, Submodule.restrictScalars_mem, and_imp, not_forall,
        Set.mem_setOf_eq]
      use f
    · refine le_csInf ?_ ?_
      · use n
        simp only [homogeneousSubmoduleI, ne_eq, Submodule.eq_bot_iff, Submodule.mem_inf,
          mem_homogeneousSubmodule, Submodule.restrictScalars_mem, and_imp, not_forall,
          Set.mem_setOf_eq]
        use f
      · simp only [homogeneousSubmoduleI, ne_eq, Submodule.eq_bot_iff, Submodule.mem_inf,
          mem_homogeneousSubmodule, Submodule.restrictScalars_mem, and_imp, not_forall,
          Set.mem_setOf_eq, forall_exists_index]
        intro k g hgh hgI hg0
        exact hg k g hgI hg0 hgh

lemma minDeg_mul_of_homo {J : Ideal (MvPolynomial σ F)}
    (hI : I.IsHomogeneous (homogeneousSubmodule σ F))
    (hJ : J.IsHomogeneous (homogeneousSubmodule σ F))
    (hIB : I ≠ ⊥) (hJB : J ≠ ⊥) :
    minDeg (I * J) = minDeg I + minDeg J := by
  have hIJB : I * J ≠ ⊥ := by simp [hIB, hJB]
  have hIJ : (I * J).IsHomogeneous (homogeneousSubmodule σ F) := Ideal.IsHomogeneous.mul hI hJ
  rw [minDeg_eq_iff hIJB hIJ]
  constructor
  · have ⟨⟨f, hf, hf0, hfh⟩, h⟩ := (minDeg_eq_iff (n := minDeg I) hIB hI).mp (by rfl)
    have ⟨⟨g, hg, hg0, hgh⟩, h'⟩ := (minDeg_eq_iff (n := minDeg J) hJB hJ).mp (by rfl)
    use f * g
    constructor
    · exact Submodule.mul_mem_mul hf hg
    constructor
    · exact (mul_ne_zero_iff_right hg0).mpr hf0
    · exact IsHomogeneous.mul hfh hgh
  · intro k f hf hf0 hfh
    rw [Submodule.mul_eq_span_mul_set, Submodule.mem_span_iff_exists_finset_subset] at hf
    obtain ⟨φ, t, ht, hφt, hf⟩ := hf
    rw [← support_nonempty] at hf0
    obtain ⟨c, hc⟩ := hf0
    have hc' := hc
    apply IsHomogeneous.degree_eq_sum_deg_support hfh at hc'
    rw [hc']
    rw [← hf] at hc
    classical simp only [smul_eq_mul, mem_support_iff, coeff_sum, coeff_mul, ne_eq] at hc
    apply Finset.exists_ne_zero_of_sum_ne_zero at hc
    obtain ⟨a, hat, hc⟩ := hc
    apply Finset.exists_ne_zero_of_sum_ne_zero at hc
    obtain ⟨d, hd, hc⟩ := hc
    apply ht at hat
    rw [Set.mem_mul] at hat
    obtain ⟨x, hx, y, hy, ha⟩ := hat
    simp only [Finset.mem_antidiagonal] at hd
    apply_fun Finsupp.degree at hd
    conv at hd => rhs; dsimp [Finsupp.degree]
    rw [← hd, map_add]
    apply_fun coeff d.2 at ha
    classical rw [coeff_mul] at ha
    simp only [ne_eq, mul_eq_zero, not_or] at hc
    obtain ⟨_, hc⟩ := hc
    rw [← ha] at hc
    apply Finset.exists_ne_zero_of_sum_ne_zero at hc
    simp only [Finset.mem_antidiagonal, ne_eq, mul_eq_zero, not_or, Prod.exists] at hc
    clear hc' hd c ht hf hfh f ha hφt t
    obtain ⟨b, c, hbc, hbx, hcy⟩ := hc
    rw [← hbc, map_add]
    suffices b.degree ≥ minDeg I ∧ c.degree ≥ minDeg J by grind
    constructor
    · refine Nat.sInf_le ?_
      simp only [homogeneousSubmoduleI, ne_eq, Submodule.eq_bot_iff, Submodule.mem_inf,
        mem_homogeneousSubmodule, Submodule.restrictScalars_mem, and_imp, not_forall,
        Set.mem_setOf_eq, exists_prop]
      use homogeneousComponent b.degree x
      constructor
      · exact homogeneousComponent_isHomogeneous (Finsupp.degree b) x
      constructor
      · rw [SetLike.mem_coe, Ideal.IsHomogeneous.mem_iff _ hI] at hx
        specialize hx b.degree
        rwa [← DirectSum.Decomposition.decompose'_eq, decomposition.decompose'_apply] at hx
      · rw [← support_eq_empty]
        push Not
        use b
        simp [coeff_homogeneousComponent, hbx]
    · refine Nat.sInf_le ?_
      simp only [homogeneousSubmoduleI, ne_eq, Submodule.eq_bot_iff, Submodule.mem_inf,
        mem_homogeneousSubmodule, Submodule.restrictScalars_mem, and_imp, not_forall,
        Set.mem_setOf_eq, exists_prop]
      use homogeneousComponent c.degree y
      constructor
      · exact homogeneousComponent_isHomogeneous (Finsupp.degree c) y
      constructor
      · rw [SetLike.mem_coe, Ideal.IsHomogeneous.mem_iff _ hJ] at hy
        specialize hy c.degree
        rwa [← DirectSum.Decomposition.decompose'_eq, decomposition.decompose'_apply] at hy
      · rw [← support_eq_empty]
        push Not
        use c
        simp [coeff_homogeneousComponent, hcy]
