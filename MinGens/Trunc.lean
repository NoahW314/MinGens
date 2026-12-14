/-
Copyright (c) 2026 Noah Walker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Noah Walker
-/
module

public import Mathlib
public import SymmetricIdeals
public import MinGens.Basic

/-!
-/

@[expose] public section

open MvPolynomial AddMonoidAlgebra

attribute [local instance] MvPolynomial.gradedAlgebra

variable {F σ : Type*} [Field F] {m : MonomialOrder σ}

-- TODO: rename this.  Trunc should be used for the graded module consisting of the graded pieces
--   above a certain degree.

noncomputable
abbrev trunc (I : Ideal (MvPolynomial σ F)) :=
  Ideal.span <| SetLike.coe (homogeneousSubmoduleI (minDeg I) I)

variable {I : Ideal (MvPolynomial σ F)}

lemma isSingleDegGen_trunc : IsSingleDegGen (trunc I) := by
  classical rw [isSingleDegGen_iff]
  use minDeg I, homogeneousSubmoduleI (minDeg I) I
  constructor
  · simp [homogeneousSubmoduleI]
  · rfl

lemma trunc_of_isSingleDegGen (h : IsSingleDegGen I) : trunc I = I := by
  rw [isSingleDegGen_iff_eq_span] at h
  nth_rw 2 [h]

lemma trunc_monomial (h : ∃ s : Set (σ →₀ ℕ), I = Ideal.span ((fun d ↦ monomial d (1 : F)) '' s)) :
    ∃ t : Set (σ →₀ ℕ), trunc I = Ideal.span ((fun d ↦ monomial d (1 : F)) '' t) := by
  obtain ⟨s, hs⟩ := h
  use {a ∈ s | a.degree = minDeg I}
  rw [trunc, hs, homogSubI_minDeg_span, Ideal.span, Submodule.span_span_of_tower]
  · congr
    ext f
    simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_homogeneousSubmodule, Set.mem_image,
      Set.mem_ofPred_eq]
    constructor
    · intro ⟨hf, ⟨c, hcs, hcf⟩⟩
      use c
      simp only [hcs, true_and, hcf, and_true]
      rw [← hcf] at hf
      have hc : (monomial c (1 : F)).IsHomogeneous c.degree := isHomogeneous_monomial 1 rfl
      exact IsHomogeneous.inj_right hc hf (by simp)
    · intro ⟨c, ⟨hcs, hcd⟩, hcf⟩
      subst hcf
      simp [hcs, ← hcd, isHomogeneous_monomial]
  · simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    intro a ha
    use a.degree
    exact isHomogeneous_monomial 1 rfl

@[simp]
lemma trunc_top : trunc (⊤ : Ideal (MvPolynomial σ F)) = ⊤ := by
  rw [Ideal.eq_top_iff_one, trunc, minDeg_top, homogSubI_top, Ideal.span]
  refine Submodule.mem_span_of_mem ?_
  use 1
  simp

@[simp]
lemma trunc_bot : trunc (⊥ : Ideal (MvPolynomial σ F)) = ⊥ := by simp [trunc]

lemma trunc_ne_bot (h : I ≠ ⊥) (hI : I.IsHomogeneous (homogeneousSubmodule σ F)) :
    trunc I ≠ ⊥ := by
  by_cases! hIT : I = ⊤
  · simp [hIT]
  rw [trunc, ne_eq, Ideal.span_eq_bot]
  simp only [SetLike.mem_coe]
  rw [← Submodule.eq_bot_iff]
  exact minDeg_mem h hI

lemma trunc_le : trunc I ≤ I := by
  rw [trunc, Ideal.span_le, homogeneousSubmoduleI]
  intro f
  simp

lemma minDeg_trunc : minDeg (trunc I) = minDeg I := by
  by_cases! htb : trunc I = ⊥
  · suffices minDeg I = 0 by
      rw [htb, minDeg_bot, this]
    simp only [trunc, Ideal.span_eq_bot, SetLike.mem_coe, ← Submodule.eq_bot_iff] at htb
    contrapose! htb
    exact minDeg_mem' htb
  unfold trunc
  refine minDeg_homog ?_ ?_
  · rw [ne_eq, trunc, Ideal.span_eq_bot] at htb
    push Not at htb
    exact htb
  · simp

lemma homogSubI_trunc : homogeneousSubmoduleI (minDeg I) (trunc I) =
    homogeneousSubmoduleI (minDeg I) I := by
  refine le_antisymm (homogSubI_monotone _ trunc_le) ?_
  intro f hf
  simp only [homogeneousSubmoduleI, Submodule.mem_inf, mem_homogeneousSubmodule,
    Submodule.restrictScalars_mem]
  constructor
  · simp only [homogeneousSubmoduleI, Submodule.mem_inf, mem_homogeneousSubmodule,
    Submodule.restrictScalars_mem] at hf
    exact hf.1
  · exact Submodule.mem_span_of_mem hf

lemma trunc_mul {J : Ideal (MvPolynomial σ F)}
    (hI : I.IsHomogeneous (homogeneousSubmodule σ F))
    (hJ : J.IsHomogeneous (homogeneousSubmodule σ F)) :
    trunc I * trunc J ≤ trunc (I * J) := by
  by_cases! hIB : I = ⊥
  · simp [hIB]
  by_cases! hJB : J = ⊥
  · simp [hJB]
  unfold trunc
  rw [Ideal.span_mul_span, minDeg_mul_of_homog hI hJ hIB hJB]
  refine Ideal.span_mono ?_
  refine le_trans ?_ homogSubI_mul
  rw [Submodule.mul_eq_span_mul_set]
  intro f hf
  exact Submodule.mem_span_of_mem hf

lemma trunc_monotone {J : Ideal (MvPolynomial σ F)} (h : minDeg I = minDeg J) (hIJ : I ≤ J) :
    trunc I ≤ trunc J := by
  unfold trunc
  refine Ideal.span_mono ?_
  exact h ▸ homogSubI_monotone _ hIJ
