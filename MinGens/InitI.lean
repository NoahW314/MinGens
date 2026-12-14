/-
Copyright (c) 2026 Noah Walker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Noah Walker
-/
module

public import Mathlib
public import SymmetricIdeals
public import MinGens.Basic
public import MinGens.Init

/-!
-/

@[expose] public section

open MvPolynomial AddMonoidAlgebra

attribute [local instance] MvPolynomial.gradedAlgebra

variable {F σ : Type*} [Field F] {m : MonomialOrder σ}

-- TODO: either fold this into the definition of init or make better use of the init lemmas.

noncomputable
def initI (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ F)) :=
  Ideal.span <| SetLike.coe <| init m <| SetLike.coe I

variable {I : Ideal (MvPolynomial σ F)}

@[simp]
lemma initI_bot_eq_bot : initI m (⊥ : Ideal (MvPolynomial σ F)) = ⊥ := by simp [initI]

lemma initI_eq_init : SetLike.coe (initI m I) = SetLike.coe (init m (SetLike.coe I)) := by
  ext f
  constructor
  · intro hf
    rw [initI, Ideal.span, SetLike.mem_coe, Submodule.mem_span_iff_exists_finset_subset] at hf
    obtain ⟨φ, t, ht, hφt, hf⟩ := hf
    subst hf
    refine Submodule.sum_mem _ ?_
    intro f hf
    apply ht at hf
    rw [init, as_sum (φ f), smul_eq_mul, Finset.sum_mul]
    refine Submodule.sum_mem _ ?_
    intro c hc
    rw [init, SetLike.mem_coe, Submodule.mem_span_iff_exists_finset_subset] at hf
    obtain ⟨ψ, s, hs, hψs, hf⟩ := hf
    nth_rw 2 [← hf]
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ ?_
    intro g hg
    rw [Algebra.mul_smul_comm]
    refine Submodule.smul_mem _ _ ?_
    apply hs at hg
    refine Submodule.mem_span_of_mem ?_
    simp only [Set.mem_image, SetLike.mem_coe] at hg ⊢
    obtain ⟨x, hx, hxg⟩ := hg
    use (monomial c (coeff (φ f) c)) * x
    constructor
    · exact Ideal.mul_mem_left _ _ hx
    · simp [m.leadingTerm_mul, hxg]
  · intro hf
    exact Submodule.mem_span_of_mem hf

lemma initI_monomial : ∃ s : Set (σ →₀ ℕ), initI m I =
    Ideal.span ((fun d ↦ monomial d (1 : F)) '' s) := by
  obtain ⟨s, hs⟩ := init_monomial (m := m) I
  use s
  rw [← SetLike.coe_set_eq, ← hs, initI_eq_init]

lemma initI_homog : (initI m I).IsHomogeneous (homogeneousSubmodule σ F) := by
  obtain ⟨s, hs⟩ := initI_monomial (m := m) (I := I)
  rw [hs]
  refine Ideal.homogeneous_span _ _ ?_
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  intro c hc
  use c.degree
  simp [isHomogeneous_monomial]

@[simp]
lemma initI_top_eq_top : initI m (⊤ : Ideal (MvPolynomial σ F)) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  simp only [initI, Submodule.top_coe]
  refine Submodule.mem_span_of_mem ?_
  simp only [init, Set.image_univ, SetLike.mem_coe]
  refine Submodule.mem_span_of_mem ?_
  simp only [Set.mem_range]
  use 1
  exact m.leadingTerm_one

lemma initI_ne_bot (h : I ≠ ⊥) (hI : I.IsHomogeneous (homogeneousSubmodule σ F)) :
    initI m I ≠ ⊥ := by
  by_cases! hm : minDeg I = 0
  · rw [minDeg_eq_zero_iff hI] at hm
    simp_all
  obtain ⟨x, hx, hx0, hxh⟩ := nonzero_homog_of_minDeg_nonzero hm
  rw [ne_eq, Submodule.eq_bot_iff] at ⊢
  push Not at ⊢
  use m.leadingTerm x
  constructor
  · refine Submodule.mem_span_of_mem ?_
    rw [init, SetLike.mem_coe]
    refine Submodule.mem_span_of_mem ?_
    simp only [Set.mem_image, SetLike.mem_coe]
    use x
  · rwa [ne_eq, MonomialOrder.leadingTerm_eq_zero_iff]

lemma initI_mul {J : Ideal (MvPolynomial σ F)} :
    (initI m I) * (initI m J) ≤ initI m (I * J) := by
  unfold initI
  rw [Ideal.span_mul_span, Ideal.span_le]
  refine subset_trans ?_ Ideal.subset_span
  refine subset_trans (Submodule.mul_subset_mul _ _) ?_
  rw [← Submodule.coe_restrictScalars F I, ← Submodule.coe_restrictScalars F J]
  exact init_mul _ _

lemma restrictScalars_initI : Submodule.restrictScalars F (initI m I) = init m I := by
  ext f
  rw [Submodule.restrictScalars_mem, ← SetLike.mem_coe, initI_eq_init, SetLike.mem_coe]

lemma minDeg_initI (hI : I.IsHomogeneous (homogeneousSubmodule σ F)) :
    minDeg (initI m I) = minDeg I := by
  by_cases! hIB : I = ⊥
  · simp [hIB]
  by_cases! hIT : I = ⊤
  · simp [hIT]
  refine le_antisymm ?_ ?_
  · refine minDeg_le ?_
    unfold homogeneousSubmoduleI
    rw [restrictScalars_initI, ← init_homogSubI hI, ne_eq, init_eq_bot_iff_eq_bot]
    exact minDeg_mem hIB hI
  · by_cases! hσ : IsEmpty σ
    · simp
    refine le_minDeg ?_ initI_homog ?_
    · rwa [ne_eq, ← Submodule.restrictScalars_eq_bot_iff F, restrictScalars_initI,
        ← Ideal.coe_restrictScalars (R := F), init_eq_bot_iff_eq_bot,
        Submodule.restrictScalars_eq_bot_iff]
    · rw [homogeneousSubmoduleI, restrictScalars_initI, ← init_homogSubI hI, init_eq_bot_iff_eq_bot]
      by_contra! h
      apply minDeg_le at h
      have hmd : minDeg I = 0 := by lia
      simp [minDeg_eq_zero_iff hI, hIB, hIT] at hmd
