/-
Copyright (c) 2026 Naveen Raj Govindaraj. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Naveen Raj Govindaraj
-/

module

public import CSLibExt.MachineLearning.ImplicitBias.DirectionalConvergence
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Implicit bias of gradient descent for almost every dataset

For almost every dataset (for the volume on `Fin n → V`), dual weights of a max-margin direction
are positive on every support vector. So, by `exists_norm_smul_gdGenFrom_sub_le_of_pos_dual` and
`exists_norm_normalize_gdGenFrom_sub_le_of_pos_dual`, gradient descent on almost every separable
dataset has a bounded remainder and converges in direction at rate `O(1 / log t)`: Theorems 3
and 5 of Soudry, Hoffer, Nacson, Gunasekar and Srebro, *The Implicit Bias of Gradient Descent on
Separable Data* (JMLR 2018).

## Main statements

* `ae_pos_dual_weights`: for almost every dataset, dual weights of a max-margin direction are
  positive on the support vectors.
* `ae_exists_norm_smul_gdGenFrom_sub_le_and_rate`: for almost every separable dataset, a bounded
  remainder and the rate `O(1 / log t)`.

## Proof outline

A support vector with zero weight in some dual certificate makes the dataset exceptional at that
sample. For fixed other samples, the samples that make a dataset exceptional form a null set, so
by Fubini the exceptional datasets form a null set.

## References

* [D. Soudry, E. Hoffer, M. S. Nacson, S. Gunasekar and N. Srebro, *The Implicit Bias of Gradient
  Descent on Separable Data*][soudry2018implicit]
-/

open Filter Topology MeasureTheory
open scoped RealInnerProductSpace

public section

namespace Cslib.MachineLearning.ImplicitBias

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}

private theorem sum_mul_neg (α x : Fin n → ℝ) : ∑ i, α i * (-x i) = -∑ i, α i * x i := by
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- With `u₀ = -∑ α i • z i`: `⟪u, u₀⟫ = -∑ α i ⟪u, z i⟫`. -/
private theorem inner_cert (z : Fin n → V) {u₀ : V} {α : Fin n → ℝ}
    (hrep : u₀ = -∑ i, α i • z i) (u : V) : inner ℝ u u₀ = -∑ i, α i * inner ℝ u (z i) := by
  rw [hrep, inner_neg_right, inner_sum]
  simp only [real_inner_smul_right]

end

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}

/-- With a certificate, `(∑ α) · margin u₀ = 1`. -/
private theorem sum_mul_margin_cert [NeZero n] (z : Fin n → V) {u₀ : V} {α : Fin n → ℝ}
    (hunit : ‖u₀‖ = 1) (hrep : u₀ = -∑ i, α i • z i)
    (hsl : ∀ i, α i * (-inner ℝ u₀ (z i) - margin z u₀) = 0) :
    (∑ i, α i) * margin z u₀ = 1 := by
  have h1 := inner_cert z hrep u₀
  rw [real_inner_self_eq_norm_sq, hunit, one_pow, ← sum_mul_neg] at h1
  have hsum : ∑ i, α i * (-inner ℝ u₀ (z i)) = (∑ i, α i) * margin z u₀ := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => by linear_combination hsl i)
  rw [← hsum]
  exact h1.symm

end

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- The dataset `z` is exceptional at the sample `j`. -/
private def IsBad (z : Fin n → V) (j : Fin n) : Prop :=
  ∃ β : Fin n → ℝ, (∀ k, 0 ≤ β k) ∧ ∑ k, β k = 1 ∧ β j = 0
    ∧ (∀ k, ‖-∑ i, β i • z i‖ ^ 2 ≤ -inner ℝ (-∑ i, β i • z i) (z k))
    ∧ -inner ℝ (-∑ i, β i • z i) (z j) = ‖-∑ i, β i • z i‖ ^ 2

/-- A support vector with weight zero in some dual certificate makes the dataset
exceptional. -/
private theorem isBad_of_cert_zero (z : Fin n → V) (hsep : Separable z) {u₀ : V}
    (hu₀ : IsMaxMarginDir z u₀) {α : Fin n → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hrep : u₀ = -∑ i, α i • z i)
    (hsl : ∀ i, α i * (-inner ℝ u₀ (z i) - margin z u₀) = 0) {j : Fin n}
    (hj : IsSupportVector z u₀ j) (hαj : α j = 0) : IsBad z j := by
  obtain ⟨v, hv1, hvpos⟩ := exists_pos_margin z hsep
  have hγ0 : 0 < margin z u₀ := lt_of_lt_of_le hvpos (hu₀.2 v hv1)
  have hsum0 := sum_mul_margin_cert z hu₀.1 hrep hsl
  have hj0 : -inner ℝ u₀ (z j) = margin z u₀ := hj
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ, γ = margin z u₀ := ⟨_, rfl⟩
  rw [← hγdef] at hγ0 hsum0 hj0
  have hm : -∑ i, (γ * α i) • z i = γ • u₀ := by
    have h1 : ∑ i, (γ * α i) • z i = γ • ∑ i, α i • z i := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => (smul_smul γ (α i) (z i)).symm
    rw [h1, ← smul_neg, ← hrep]
  have hn : ‖γ • u₀‖ ^ 2 = γ ^ 2 := by
    rw [norm_smul, hu₀.1, mul_one, Real.norm_eq_abs, abs_of_pos hγ0]
  have hin : ∀ k, inner ℝ (γ • u₀) (z k) = γ * inner ℝ u₀ (z k) :=
    fun k => real_inner_smul_left u₀ (z k) γ
  unfold IsBad
  refine ⟨fun k => γ * α k, fun k => ?_, ?_, ?_, fun k => ?_, ?_⟩
  · change 0 ≤ γ * α k
    exact mul_nonneg hγ0.le (hα k)
  · change ∑ k, γ * α k = 1
    rw [← Finset.mul_sum, mul_comm]
    exact hsum0
  · change γ * α j = 0
    rw [hαj, mul_zero]
  · change ‖-∑ i, (γ * α i) • z i‖ ^ 2 ≤ -inner ℝ (-∑ i, (γ * α i) • z i) (z k)
    rw [hm, hn, hin k]
    have hk := margin_le z u₀ k
    rw [← hγdef] at hk
    nlinarith [mul_le_mul_of_nonneg_left hk hγ0.le]
  · change -inner ℝ (-∑ i, (γ * α i) • z i) (z j) = ‖-∑ i, (γ * α i) • z i‖ ^ 2
    rw [hm, hn, hin j]
    have h := congrArg (fun r => γ * r) hj0
    have h' : γ * -inner ℝ u₀ (z j) = γ * γ := h
    linarith [h']

/-- If the dataset is exceptional at no sample, every dual certificate is
positive on every support vector. -/
private theorem cert_pos_of_not_isBad (z : Fin n → V) (hbad : ∀ j, ¬ IsBad z j) (hsep : Separable z)
    {u₀ : V} (hu₀ : IsMaxMarginDir z u₀) {α : Fin n → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hrep : u₀ = -∑ i, α i • z i)
    (hsl : ∀ i, α i * (-inner ℝ u₀ (z i) - margin z u₀) = 0) (i : Fin n)
    (hi : IsSupportVector z u₀ i) : 0 < α i :=
  lt_of_le_of_ne (hα i)
    (fun h0 => hbad i (isBad_of_cert_zero z hsep hu₀ hα hrep hsl hi h0.symm))

end

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
/-- `⟪x, -∑ β i • z i⟫ = ∑ β i (-⟪x, z i⟫)`. -/
private theorem inner_neg_sum_smul (β : Fin n → ℝ) (z : Fin n → V) (x : V) :
    inner ℝ x (-∑ i, β i • z i) = ∑ i, β i * (-inner ℝ x (z i)) := by
  rw [inner_neg_right, inner_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_right, mul_neg]

omit [NeZero n] in
/-- If `β` is in the simplex and `c ≤ -⟪x, z i⟫` wherever `β i ≠ 0`, then
`c ≤ ⟪x, -∑ β i • z i⟫`. -/
private theorem le_inner_neg_sum_smul {β : Fin n → ℝ} (hβ : ∀ i, 0 ≤ β i) (hs : ∑ i, β i = 1)
    (z : Fin n → V) (x : V) {c : ℝ} (h : ∀ i, β i = 0 ∨ c ≤ -inner ℝ x (z i)) :
    c ≤ inner ℝ x (-∑ i, β i • z i) := by
  rw [inner_neg_sum_smul]
  have hc : ∑ i, β i * c = c := by rw [← Finset.sum_mul, hs, one_mul]
  refine le_trans (le_of_eq hc.symm) (Finset.sum_le_sum fun i _ => ?_)
  rcases h i with h0 | hle
  · rw [h0, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left hle (hβ i)

/-- The exceptional datasets that agree with `z` outside `j` have their `j`-th
sample in one affine hyperplane `⟪m₀, x⟫ = -‖m₀‖²`, `m₀ ≠ 0`. -/
private theorem slice_subset_hyperplane (z : Fin n → V) (j : Fin n) (hbad : IsBad z j)
    (hsep : Separable z) :
    ∃ m₀ : V, m₀ ≠ 0 ∧ ∀ z' : Fin n → V, (∀ k, k ≠ j → z' k = z k) → IsBad z' j →
      inner ℝ m₀ (z' j) = -‖m₀‖ ^ 2 := by
  obtain ⟨β₀, hβ₀, hs₀, hj₀, ha₀, _⟩ := hbad
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : V, m₀ = -∑ i, β₀ i • z i := ⟨_, rfl⟩
  rw [← hm₀] at ha₀
  refine ⟨m₀, ?_, ?_⟩
  · -- `m₀ ≠ 0` by separability
    obtain ⟨v, _, hvpos⟩ := exists_pos_margin z hsep
    intro h0
    have h1 : margin z v ≤ inner ℝ v (-∑ i, β₀ i • z i) :=
      le_inner_neg_sum_smul hβ₀ hs₀ z v (fun i => Or.inr (margin_le z v i))
    rw [← hm₀, h0, inner_zero_right] at h1
    exact absurd hvpos (not_lt.mpr h1)
  · intro z' hz' hbad'
    obtain ⟨β, hβ, hs, hj, ha, hb⟩ := hbad'
    have hsum : -∑ i, β i • z' i = -∑ i, β i • z i := by
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i = j
      · rw [hi, hj, zero_smul, zero_smul]
      · rw [hz' i hi]
    obtain ⟨m, hm⟩ : ∃ m : V, m = -∑ i, β i • z i := ⟨_, rfl⟩
    rw [hsum, ← hm] at ha hb
    -- `‖m‖² ≤ ⟪m, m₀⟫`
    have h1 : ‖m‖ ^ 2 ≤ inner ℝ m (-∑ i, β₀ i • z i) := by
      refine le_inner_neg_sum_smul hβ₀ hs₀ z m (fun i => ?_)
      by_cases hi : i = j
      · left
        rw [hi]
        exact hj₀
      · right
        have h := ha i
        rw [hz' i hi] at h
        exact h
    -- `‖m₀‖² ≤ ⟪m₀, m⟫`
    have h2 : ‖m₀‖ ^ 2 ≤ inner ℝ m₀ (-∑ i, β i • z i) := by
      refine le_inner_neg_sum_smul hβ hs z m₀ (fun i => ?_)
      by_cases hi : i = j
      · left
        rw [hi]
        exact hj
      · right
        exact ha₀ i
    rw [← hm₀] at h1
    rw [← hm, real_inner_comm] at h2
    have hsq : ‖m - m₀‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real]
      linarith
    have hzero : ‖m - m₀‖ ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
    have heq : m = m₀ :=
      sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hzero))
    rw [heq] at hb
    linarith

end

section
open scoped RealInnerProductSpace
variable {n : ℕ}

/-- The standard simplex of `Fin n → ℝ`, written out. -/
private def simplexSet (n : ℕ) : Set (Fin n → ℝ) :=
  {β | (∀ k, 0 ≤ β k) ∧ ∑ k, β k = 1}

private theorem isCompact_simplexSet (n : ℕ) : IsCompact (simplexSet n) := by
  have hclosed : IsClosed (simplexSet n) := by
    have h : simplexSet n
        = (⋂ k : Fin n, {β : Fin n → ℝ | 0 ≤ β k}) ∩ {β : Fin n → ℝ | ∑ k, β k = 1} := by
      ext β
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      exact Iff.rfl
    rw [h]
    exact (isClosed_iInter fun k => isClosed_le continuous_const (continuous_apply k)).inter
      (isClosed_eq (continuous_finsetSum _ fun k _ => continuous_apply k) continuous_const)
  have hsub : simplexSet n ⊆ Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1) := by
    intro β hβ
    obtain ⟨h0, h1⟩ := hβ
    refine Set.mem_univ_pi.mpr fun k => ⟨h0 k, ?_⟩
    have hle : β k ≤ ∑ i, β i :=
      Finset.single_le_sum (f := fun i => β i) (fun i _ => h0 i) (Finset.mem_univ k)
    rw [h1] at hle
    exact hle
  exact IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ => isCompact_Icc) hclosed hsub

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [NeZero n]

omit [NeZero n] in
/-- **`{z | IsBad z j}` is closed.** -/
private theorem isClosed_setOf_isBad (j : Fin n) : IsClosed {z : Fin n → V | IsBad z j} := by
  have : CompactSpace (simplexSet n) := isCompact_iff_compactSpace.mp (isCompact_simplexSet n)
  have hm : Continuous (fun p : (Fin n → V) × simplexSet n => -∑ i, p.2.1 i • p.1 i) := by
    refine (continuous_finsetSum _ fun i _ => ?_).neg
    exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).smul
      ((continuous_apply i).comp continuous_fst)
  have hC : IsClosed
      (({p : (Fin n → V) × simplexSet n | p.2.1 j = 0}
        ∩ (⋂ k : Fin n, {p : (Fin n → V) × simplexSet n |
            ‖-∑ i, p.2.1 i • p.1 i‖ ^ 2 ≤ -inner ℝ (-∑ i, p.2.1 i • p.1 i) (p.1 k)}))
        ∩ {p : (Fin n → V) × simplexSet n |
            -inner ℝ (-∑ i, p.2.1 i • p.1 i) (p.1 j) = ‖-∑ i, p.2.1 i • p.1 i‖ ^ 2}) := by
    refine ((isClosed_eq ?_ continuous_const).inter
      (isClosed_iInter fun k => isClosed_le ?_ ?_)).inter (isClosed_eq ?_ ?_)
    · exact (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
    · exact hm.norm.pow 2
    · exact (hm.inner ((continuous_apply k).comp continuous_fst)).neg
    · exact (hm.inner ((continuous_apply j).comp continuous_fst)).neg
    · exact hm.norm.pow 2
  have himg := isClosedMap_fst_of_compactSpace _ hC
  convert himg using 1
  ext z
  constructor
  · intro hz
    obtain ⟨β, hβ, hs, hj, ha, hb⟩ := hz
    exact ⟨(z, ⟨β, And.intro hβ hs⟩), ⟨⟨hj, Set.mem_iInter.mpr ha⟩, hb⟩, rfl⟩
  · rintro ⟨⟨z', β⟩, ⟨⟨hj, ha⟩, hb⟩, rfl⟩
    change IsBad z' j
    unfold IsBad
    exact ⟨β.1, β.2.1, β.2.2, hj, Set.mem_iInter.mp ha, hb⟩

omit [NeZero n] in
/-- **`{z | Separable z}` is open.** -/
private theorem isOpen_setOf_separable : IsOpen {z : Fin n → V | Separable z} := by
  have h : {z : Fin n → V | Separable z}
      = ⋃ u : V, ⋂ i : Fin n, {z : Fin n → V | inner ℝ u (z i) < 0} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    exact Iff.rfl
  rw [h]
  exact isOpen_iUnion fun u => isOpen_iInter_of_finite fun i =>
    isOpen_lt (continuous_const.inner (continuous_apply i)) continuous_const

omit [NeZero n] in
/-- **The exceptional set at `j`, among separable datasets, is measurable.** -/
private theorem measurableSet_bad_separable [FiniteDimensional ℝ V] [MeasurableSpace V]
    [BorelSpace V] (j : Fin n) : MeasurableSet {z : Fin n → V | IsBad z j ∧ Separable z} :=
  (isClosed_setOf_isBad j).measurableSet.inter isOpen_setOf_separable.measurableSet

end

section
open MeasureTheory
open scoped RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- A hyperplane `{x | ⟪m₀, x⟫ = -‖m₀‖²}` with `m₀ ≠ 0` is null. -/
private theorem volume_hyperplane_eq_zero {m₀ : V} (hm₀ : m₀ ≠ 0) :
    (volume : Measure V) {x : V | inner ℝ m₀ x = -‖m₀‖ ^ 2} = 0 := by
  have hs : (Submodule.span ℝ {m₀})ᗮ ≠ ⊤ := by
    intro htop
    have hmem : m₀ ∈ (Submodule.span ℝ {m₀})ᗮ := by
      rw [htop]
      exact Submodule.mem_top
    have h0 : inner ℝ m₀ m₀ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hmem
    exact hm₀ (inner_self_eq_zero.mp h0)
  have hnull := Measure.addHaar_submodule (volume : Measure V) _ hs
  have hpre := measure_preimage_add_right (volume : Measure V) m₀
    ((Submodule.span ℝ {m₀})ᗮ : Set V)
  refine measure_mono_null (fun x hx => ?_) (hpre.trans hnull)
  change x + m₀ ∈ (Submodule.span ℝ {m₀})ᗮ
  have hx' : inner ℝ m₀ x = -‖m₀‖ ^ 2 := hx
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_add_right,
    real_inner_self_eq_norm_sq, hx']
  ring

/-- The dataset whose `j`-th sample is `x` and whose other samples are `r`. -/
private def insertSample {k : ℕ} (j : Fin (k + 1)) (x : V) (r : Fin k → V) : Fin (k + 1) → V :=
  Fin.insertNth (α := fun _ : Fin (k + 1) => V) j x r

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] in
private theorem insertSample_same {k : ℕ} (j : Fin (k + 1)) (x : V) (r : Fin k → V) :
    insertSample j x r j = x :=
  Fin.insertNth_apply_same (α := fun _ : Fin (k + 1) => V) j x r

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] in
private theorem insertSample_succAbove {k : ℕ} (j : Fin (k + 1)) (x : V) (r : Fin k → V)
    (i : Fin k) :
    insertSample j x r (j.succAbove i) = r i :=
  Fin.insertNth_apply_succAbove (α := fun _ : Fin (k + 1) => V) j x r i

/-- The separable datasets that are exceptional at `j` form a null set. -/
private theorem volume_bad_separable_eq_zero {k : ℕ} (j : Fin (k + 1)) :
    (volume : Measure (Fin (k + 1) → V))
      {z : Fin (k + 1) → V | IsBad z j ∧ Separable z} = 0 := by
  obtain ⟨e, he_def⟩ : ∃ e : (Fin (k + 1) → V) ≃ᵐ V × (Fin k → V),
      e = MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => V) j := ⟨_, rfl⟩
  have he : MeasurePreserving e (volume : Measure (Fin (k + 1) → V))
      (volume : Measure (V × (Fin k → V))) := by
    rw [he_def]
    exact volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => V) j
  have hsymm : ∀ (x : V) (r : Fin k → V), e.symm (x, r) = insertSample j x r := by
    intro x r
    rw [he_def]
    rfl
  have hS : MeasurableSet {z : Fin (k + 1) → V | IsBad z j ∧ Separable z} :=
    measurableSet_bad_separable j
  have hT : MeasurableSet (e.symm ⁻¹' {z : Fin (k + 1) → V | IsBad z j ∧ Separable z}) :=
    e.symm.measurable hS
  -- transport to the product `V × (Fin k → V)`
  have hset : e ⁻¹' (e.symm ⁻¹' {z : Fin (k + 1) → V | IsBad z j ∧ Separable z})
      = {z : Fin (k + 1) → V | IsBad z j ∧ Separable z} := by
    ext z
    simp only [Set.mem_preimage, MeasurableEquiv.symm_apply_apply]
  have hpre := he.measure_preimage_equiv
    (e.symm ⁻¹' {z : Fin (k + 1) → V | IsBad z j ∧ Separable z})
  rw [hset] at hpre
  rw [hpre]
  -- swap the factors, then use Fubini for null sets
  change ((volume : Measure V).prod (volume : Measure (Fin k → V)))
    (e.symm ⁻¹' {z : Fin (k + 1) → V | IsBad z j ∧ Separable z}) = 0
  rw [← Measure.prod_swap, Measure.map_apply measurable_swap hT,
    Measure.measure_prod_null (measurable_swap hT)]
  refine Filter.Eventually.of_forall fun r => ?_
  change (volume : Measure V)
    {x : V | IsBad (e.symm (x, r)) j ∧ Separable (e.symm (x, r))} = 0
  by_cases hne : ∃ x₀ : V,
      IsBad (insertSample j x₀ r) j ∧ Separable (insertSample j x₀ r)
  · obtain ⟨x₀, hb₀, hs₀⟩ := hne
    obtain ⟨m₀, hm₀, hH⟩ := slice_subset_hyperplane (insertSample j x₀ r) j hb₀ hs₀
    refine measure_mono_null (fun x hx => ?_) (volume_hyperplane_eq_zero hm₀)
    have hx' : IsBad (e.symm (x, r)) j ∧ Separable (e.symm (x, r)) := hx
    rw [hsymm] at hx'
    have hagree : ∀ i, i ≠ j → insertSample j x r i = insertSample j x₀ r i := by
      intro i hi
      obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi
      rw [insertSample_succAbove, insertSample_succAbove]
    have h := hH (insertSample j x r) hagree hx'.1
    rw [insertSample_same] at h
    exact h
  · refine measure_mono_null (fun x hx => ?_) measure_empty
    have hx' : IsBad (e.symm (x, r)) j ∧ Separable (e.symm (x, r)) := hx
    rw [hsymm] at hx'
    exact absurd ⟨x, hx'⟩ hne

end

section
open MeasureTheory
open scoped RealInnerProductSpace
variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- For almost every dataset, no sample is exceptional among separable datasets. -/
private theorem ae_not_isBad (n : ℕ) [NeZero n] :
    ∀ᵐ z : Fin n → V ∂(volume : Measure (Fin n → V)), ∀ j, ¬ (IsBad z j ∧ Separable z) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [ae_all_iff]
  intro j
  exact measure_eq_zero_iff_ae_notMem.mp (volume_bad_separable_eq_zero (V := V) j)

end

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Dual weights of a unit vector force separability: if `‖u₀‖ = 1`, `α ≥ 0`,
`u₀ = -∑ α i • z i` and complementary slackness holds, then `u₀` separates the data. -/
private theorem separable_of_dual_weights' {n : ℕ} [NeZero n] {z : Fin n → V} {u₀ : V}
    (hu : ‖u₀‖ = 1) {α : Fin n → ℝ} (hα : ∀ i, 0 ≤ α i) (hrep : u₀ = -∑ i, α i • z i)
    (hsl : ∀ i, α i * (-⟪u₀, z i⟫ - margin z u₀) = 0) : Separable z := by
  have hin : ⟪u₀, u₀⟫ = ∑ i, α i * (-⟪u₀, z i⟫) := by
    rw [show ⟪u₀, u₀⟫ = ⟪u₀, -∑ i, α i • z i⟫ by rw [← hrep],
      inner_neg_right, inner_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right]
    ring
  have h1 : (1 : ℝ) = margin z u₀ * ∑ i, α i := by
    have hn : ⟪u₀, u₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
    rw [← hn, hin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination hsl i
  have hS : 0 ≤ ∑ i, α i := Finset.sum_nonneg fun i _ => hα i
  have hγ : 0 < margin z u₀ := by
    by_contra hle
    push Not at hle
    nlinarith
  exact ⟨u₀, fun i => by linarith [margin_le z u₀ i]⟩

end

section

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **Positive dual weights for almost every dataset.** Let $V$ be a finite-dimensional real inner
product space and $n \ge 1$. The statement holds for almost every $(z_1, \dots, z_n) \in V^n$, for
the volume of $V^n$ (Lebesgue measure in orthonormal coordinates). Write
$\gamma(u) = \min_i \bigl(-\langle u, z_i \rangle\bigr)$. Let $u_0$ be a max-margin direction,
$\|u_0\| = 1$ with $\gamma(u) \le \gamma(u_0)$ for every $u$ with $\|u\| \le 1$, and let
$\alpha_1, \dots, \alpha_n \ge 0$ with $u_0 = -\sum_i \alpha_i z_i$ and
$\alpha_i \bigl(-\langle u_0, z_i \rangle - \gamma(u_0)\bigr) = 0$ for every $i$. Then
$\alpha_i > 0$ for every $i$ with $-\langle u_0, z_i \rangle = \gamma(u_0)$.

Source: [D. Soudry, E. Hoffer, M. S. Nacson, S. Gunasekar and N. Srebro, *The Implicit Bias of
Gradient Descent on Separable Data* (Theorem 3)][soudry2018implicit], whose bounded residual for
almost every dataset rests on this condition. -/
theorem ae_pos_dual_weights (n : ℕ) [NeZero n] :
    ∀ᵐ z : Fin n → V ∂(volume : Measure (Fin n → V)),
      ∀ u₀ : V, IsMaxMarginDir z u₀ → ∀ α : Fin n → ℝ, (∀ i, 0 ≤ α i) →
        u₀ = -∑ i, α i • z i → (∀ i, α i * (-⟪u₀, z i⟫ - margin z u₀) = 0) →
          ∀ i, IsSupportVector z u₀ i → 0 < α i := by
  filter_upwards [ae_not_isBad V n] with z hz u₀ hu₀ α hα hrep hsl i hi
  have hsep := separable_of_dual_weights' hu₀.1 hα hrep hsl
  exact cert_pos_of_not_isBad z (fun j hb => hz j ⟨hb, hsep⟩) hsep hu₀ hα hrep hsl i hi

/-- **Bounded remainder and rate $O(1 / \log t)$ for almost every dataset.** Let $V$ be a
finite-dimensional real inner product space and $n \ge 1$. The statement holds for almost every
$(z_1, \dots, z_n) \in V^n$, for the volume of $V^n$ (Lebesgue measure in orthonormal coordinates).
Suppose some $u \in V$ has $\langle u, z_i \rangle < 0$ for every $i$. Let
$\varphi, \varphi' : \mathbb{R} \to \mathbb{R}$ and
$\beta, c, a, \mu_+, \mu_-, u_+, u_- \in \mathbb{R}$ be such that $\varphi$ is positive and
differentiable with derivative $\varphi' > 0$, $\varphi(s) \to 0$ as $s \to -\infty$,
$\varphi(s + \delta) \le \varphi(s) + \varphi'(s)\,\delta + \tfrac{\beta}{2}\,\delta^2$ for all
$s, \delta$, for every $S$ some $m > 0$ has $\varphi'(s) \ge m$ for all $s \ge S$, and
$u \mapsto \varphi'(-u)$ has a tight exponential tail with constants $c, a, \mu_+, \mu_-, u_+, u_-$.
Let $L$ be such that $\frac{1}{n} \sum_i \langle v, z_i \rangle^2 \le L \|v\|^2$ for every
$v \in V$, let $w_0 \in V$ and $\eta > 0$ with $\eta \beta L < 2$, let $w(0) = w_0$ and
$w(t+1) = w(t) - \eta\, \frac{1}{n} \sum_i \varphi'\bigl(\langle w(t), z_i \rangle\bigr)\, z_i$, and
let $u_0$ be a max-margin direction with margin $\gamma(u_0)$, where
$\gamma(u) = \min_i \bigl(-\langle u, z_i \rangle\bigr)$. Then there is $D$ with
$$\bigl\| a\,\gamma(u_0)\, w(t) - (\log t)\, u_0 \bigr\| \le D$$
for every integer $t \ge 1$, and there is $C$ with
$$\left\| \frac{w(t)}{\|w(t)\|} - u_0 \right\| \le \frac{C}{\log t}$$
for every large enough integer $t$. Here $w / \|w\|$ is read as $0$ when $w = 0$.

The source's samples $(x_i, y_i)$ correspond to $z_i = -y_i x_i$ and its loss $\ell$ to
$\ell(u) = \varphi(-u)$; the loss here is averaged over the samples rather than summed, and the step
condition $\eta \beta L < 2$ stands in for the source's $\eta < 2 \beta^{-1} \sigma_{\max}^{-2}(X)$.

Source: [D. Soudry, E. Hoffer, M. S. Nacson, S. Gunasekar and N. Srebro, *The Implicit Bias of
Gradient Descent on Separable Data* (Theorem 3 for the bounded residual, Theorem 5 for the
rate)][soudry2018implicit]. -/
theorem ae_exists_norm_smul_gdGenFrom_sub_le_and_rate (n : ℕ) [NeZero n] :
    ∀ᵐ z : Fin n → V ∂(volume : Measure (Fin n → V)),
      Separable z →
        ∀ {φ φ' : ℝ → ℝ} {β c a μp μm up um : ℝ}, IsSmoothTailLoss φ φ' β c a μp μm up um →
          ∀ {L : ℝ}, (∀ v : V, (n : ℝ)⁻¹ * ∑ i, ⟪v, z i⟫ ^ 2 ≤ L * ‖v‖ ^ 2) →
            ∀ (w₀ : V) {η : ℝ}, 0 < η → η * β * L < 2 →
              ∀ {u₀ : V}, IsMaxMarginDir z u₀ →
                (∃ D : ℝ, ∀ t : ℕ, 1 ≤ t →
                  ‖(a * margin z u₀) • gdGenFrom φ' z η w₀ t - Real.log (t : ℝ) • u₀‖ ≤ D) ∧
                ∃ C : ℝ, ∀ᶠ t : ℕ in atTop,
                  ‖‖gdGenFrom φ' z η w₀ t‖⁻¹ • gdGenFrom φ' z η w₀ t - u₀‖
                    ≤ C / Real.log (t : ℝ) := by
  filter_upwards [ae_pos_dual_weights V n] with z hz hsep φ φ' β c a μp μm up um h L hL w₀ η
    hη hηβ u₀ hu₀
  obtain ⟨α, hα, hrep, hsl⟩ := exists_dual_weights z hsep hu₀
  have hpos := hz u₀ hu₀ α hα hrep hsl
  exact ⟨exists_norm_smul_gdGenFrom_sub_le_of_pos_dual z h hL w₀ hη hηβ hu₀ hα hrep hsl hpos,
    exists_norm_normalize_gdGenFrom_sub_le_of_pos_dual z h hL w₀ hη hηβ hu₀ hα hrep hsl hpos⟩

end

end Cslib.MachineLearning.ImplicitBias

end
