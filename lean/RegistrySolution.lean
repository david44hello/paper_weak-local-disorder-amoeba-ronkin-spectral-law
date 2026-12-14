/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The spectral law of a locally closed pair of opposite shifts

Order one orbital chain forward and the other backward. Only the two turns
of the resulting cycle mix orbitals, each at a single end of the chain.
This deterministic model extends the two-band example of Section 8.
It does not assert the full random lattice law of Theorem 1.
-/

@[expose] public section
noncomputable section

namespace LoopSpectrum
open Filter
open scoped Topology

/-- Two oppositely ordered chains of length L+1. -/
abbrev Site (L : ℕ) := Fin (2 * (L + 1))

/-- Diagonal potential v and directed hopping weights w, including both turns. -/
def loopMatrix {L : ℕ} (v w : Site L → ℂ) : Matrix (Site L) (Site L) ℂ :=
  Matrix.diagonal v + Matrix.of fun i j => if j = finRotate (2 * (L + 1)) i then w i else 0

/-- Geometric mean of the hopping moduli, zero if any link is missing. -/
def radius {L : ℕ} (w : Site L → ℂ) : ℝ :=
  ‖∏ i, w i‖ ^ ((2 * ((L : ℝ) + 1))⁻¹)

/-- Average over the eigenvalues with algebraic multiplicities. -/
def spectralMean {L : ℕ} (A : Matrix (Site L) (Site L) ℂ) (f : ℂ → ℂ) : ℂ :=
  (A.charpoly.roots.map f).sum / (2 * ((L : ℂ) + 1))

end LoopSpectrum
end
end

noncomputable section
namespace LoopSpectrum
open Filter
open scoped Topology ComplexConjugate

/-- A moving index forces its successor to move. Iterating covers the cycle. -/
private lemma two_permutations {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n))
    (h : ∀ i, σ i = i ∨ σ i = finRotate n i) : σ = 1 ∨ σ = finRotate n := by
  by_cases hs : ∀ i, σ i = i
  · exact Or.inl (Equiv.ext hs)
  push Not at hs
  obtain ⟨i, hi⟩ := hs
  have moves (k : ℕ) : σ ((finRotate n)^[k] i) ≠ (finRotate n)^[k] i := by
    induction k with
    | zero => exact hi
    | succ k ih =>
      rw [Function.iterate_succ', Function.comp_apply]
      have eq := (h _).resolve_left ih
      exact fun fix => ih (eq.trans (σ.injective (fix.trans eq.symm)))
  right
  apply Equiv.ext
  intro j
  apply (h j).resolve_left
  simpa [← finCycle_eq_finRotate_iterate, finCycle_apply] using moves (j - i : Fin n).val

private lemma eval_loop {L : ℕ} (v w : Site L → ℂ) (z : ℂ) :
    (loopMatrix v w).charpoly.eval z = (∏ i, (z - v i)) - ∏ i, w i := by
  classical
  let ρ := finRotate (2 * (L + 1))
  have hρ (i : Site L) : ρ i ≠ i := by
    apply Equiv.Perm.mem_support.mp
    unfold ρ
    rw [support_finRotate_of_le (by omega)]
    exact Finset.mem_univ _
  have hne : (1 : Equiv.Perm (Site L)) ≠ ρ :=
    fun eq => hρ 0 (congrArg (fun σ : Equiv.Perm (Site L) => σ 0) eq.symm)
  rw [Matrix.eval_charpoly, ← Matrix.det_transpose, Matrix.det_apply',
    ← Finset.sum_subset (Finset.subset_univ {1, ρ}) _, Finset.sum_pair hne]
  · have sign : Equiv.Perm.sign ρ = -1 := by
      unfold ρ
      rw [sign_finRotate, show 2 * (L+1) - 1 = 2*L+1 by omega,
        pow_succ, pow_mul]
      simp
    simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.scalar_apply, loopMatrix,
      Matrix.add_apply, Matrix.of_apply, Equiv.Perm.one_apply, map_one, sign]
    have diag (i : Site L) : i ≠ ρ i := (hρ i).symm
    simp [← show ρ = finRotate (2 * (L+1)) from rfl, diag,
      Finset.prod_neg, Site, pow_mul, sub_eq_add_neg]
  · intro σ _ hout
    have ex : ∃ i, ¬ (σ i = i ∨ σ i = ρ i) := by
      by_contra! bad
      exact hout (by simpa using two_permutations σ bad)
    obtain ⟨i, hi⟩ := ex
    rw [not_or] at hi
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [Matrix.transpose_apply]
    simp [loopMatrix, Matrix.scalar_apply, -finRotate_apply, Ne.symm hi.1,
      show σ i ≠ finRotate (2 * (L+1)) i from hi.2]

/-- Bound every root, even if the product of all directed weights vanishes. -/
private lemma root_bound {L : ℕ} (v w : Site L → ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hv : ∀ i, ‖v i‖ ≤ δ) {z : ℂ} (hz : z ∈ (loopMatrix v w).charpoly.roots) :
    |‖z‖ - radius w| ≤ δ := by
  have hz' := (Polynomial.mem_roots (loopMatrix v w).charpoly_monic.ne_zero).mp hz
  rw [Polynomial.IsRoot.def, eval_loop, sub_eq_zero] at hz'
  have hp : radius w ^ (2 * (L + 1)) = ∏ i, ‖z - v i‖ := by
    rw [← norm_prod, hz']
    unfold radius
    convert Real.rpow_inv_natCast_pow (norm_nonneg (∏ i, w i))
      (show 2 * (L + 1) ≠ 0 by omega) using 2
    push_cast
    rfl
  have hn : 0 ≤ radius w := Real.rpow_nonneg (norm_nonneg _) _
  have hc (a : ℝ) : (∏ _ : Site L, a) = a ^ (2 * (L+1)) := by simp [Site]
  rw [abs_sub_le_iff]
  constructor
  · by_cases hl : 0 ≤ ‖z‖ - δ
    · suffices ‖z‖ - δ ≤ radius w by linarith
      apply (pow_le_pow_iff_left₀ hl hn (show 2 * (L + 1) ≠ 0 by omega)).mp
      rw [hp, ← hc]
      exact Finset.prod_le_prod₀ (fun _ _ => hl)
        (fun i _ => (sub_le_sub_left (hv i) _).trans (norm_sub_norm_le z (v i)))
    · linarith
  · suffices radius w ≤ ‖z‖ + δ by linarith
    apply (pow_le_pow_iff_left₀ hn (by positivity) (show 2 * (L + 1) ≠ 0 by omega)).mp
    rw [hp, ← hc]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => (norm_sub_le z (v i)).trans (add_le_add_right (hv i) _))

private lemma radial_limit (v w : ∀ L, Site L → ℂ) {r : ℝ}
    (hv : ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, ∀ i, ‖v L i‖ ≤ ε)
    (hw : Tendsto (fun L => radius (w L)) atTop (𝓝 r)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop,
      ∀ z ∈ (loopMatrix (v L) (w L)).charpoly.roots, |‖z‖ - r| ≤ ε := by
  intro ε he
  filter_upwards [hv (ε/2) (by positivity), (Metric.tendsto_nhds.mp hw) (ε/2)
    (by positivity)] with L hL hR z hz
  rw [Real.dist_eq] at hR
  exact (abs_sub_le _ (radius (w L)) _).trans
    ((add_le_add (root_bound _ _ (by positivity) hL hz) hR.le).trans (by linarith))

private lemma enumerate {L : ℕ} (A : Matrix (Site L) (Site L) ℂ) :
    ∃ x : Site L → ℂ, A.charpoly.roots = Finset.univ.val.map x := by
  have hc : A.charpoly.roots.toList.length = 2 * (L + 1) := by
    rw [Multiset.length_toList, ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have aux (s : Multiset ℂ) (n : ℕ) (h : s.toList.length = n) :
      ∃ x : Fin n → ℂ, s = Finset.univ.val.map x := by
    subst n
    refine ⟨s.toList.get, ?_⟩
    rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  exact aux _ _ hc

section Moments
open Polynomial

/-- Weight each partial product in the product rule by the omitted root to power k.
The coefficient in degree n-1 recovers the kth power sum, including multiplicities. -/
private def weighted {n : ℕ} (x : Fin n → ℂ) (k : ℕ) : ℂ[X] :=
  ∑ i, C (x i ^ k) * ∏ j ∈ Finset.univ.erase i, (X - C (x j))

private lemma weighted_top {n : ℕ} (x : Fin n → ℂ) (k : ℕ) :
    (weighted x k).coeff (n - 1) = ∑ i, x i ^ k := by
  rw [weighted, finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := (monic_prod_X_sub_C x (Finset.univ.erase i)).coeff_natDegree
  rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin] at h
  rw [coeff_C_mul, h, mul_one]

private lemma weighted_step {n : ℕ} (x : Fin n → ℂ) (k : ℕ) :
    weighted x (k+1) = X * weighted x k -
      C (∑ i, x i ^ k) * ∏ j, (X - C (x j)) := by
  rw [weighted, weighted, Finset.mul_sum, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun j => X - C (x j)) (Finset.mem_univ i),
    pow_succ, map_mul]
  ring

/-- Subtracting a constant from a monic degree-n polynomial leaves its first
n−1 power sums unchanged. At step m, all coefficients of the two weighted
polynomials from degree m up still agree. -/
private lemma power_sum {n : ℕ} (x y : Fin n → ℂ) (c : ℂ)
    (hp : (∏ i, (X - C (x i))) = (∏ i, (X - C (y i))) - C c)
    {k : ℕ} (hk : k < n) : ∑ i, x i ^ k = ∑ i, y i ^ k := by
  have aux (m : ℕ) (hm : m < n) (j : ℕ) (hj : m ≤ j) :
      (weighted x m).coeff j = (weighted y m).coeff j := by
    induction m generalizing j with
    | zero =>
      have hd := congrArg derivative hp
      simp only [derivative_prod_finset, derivative_X, mul_one, map_sub, derivative_C,
        sub_zero] at hd
      simp only [weighted, pow_zero, map_one, one_mul, hd]
    | succ m ih =>
      obtain _ | j := j
      · omega
      have hs := ih (by omega) (n-1) (by omega)
      rw [weighted_top, weighted_top] at hs
      rw [weighted_step, weighted_step, hs, hp]
      simp only [coeff_sub, coeff_X_mul, coeff_C_mul, coeff_C_succ, sub_zero,
        ih (by omega) j (by omega)]
  simpa only [weighted_top] using aux k hk (n-1) (by omega)

private lemma factorization {L : ℕ} (A : Matrix (Site L) (Site L) ℂ)
    (x : Site L → ℂ) (hx : A.charpoly.roots = Finset.univ.val.map x) :
    A.charpoly = ∏ i, (X - C (x i)) := by
  have h := (IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic A.charpoly_monic
  rw [hx, Multiset.map_map] at h
  exact h

private lemma loop_moment {L : ℕ} (v w : Site L → ℂ) {k : ℕ} (hk : k < 2 * (L+1)) :
    spectralMean (loopMatrix v w) (fun z => z ^ k) =
      (∑ i, v i ^ k) / (2 * ((L : ℂ) + 1)) := by
  obtain ⟨x, hx⟩ := enumerate (loopMatrix v w)
  rw [spectralMean, hx, Multiset.map_map]
  congr 1
  apply power_sum x v (∏ i, w i) _ hk
  rw [← factorization _ _ hx]
  apply Polynomial.funext
  intro z
  simp only [eval_loop, eval_sub, eval_prod, eval_X, eval_C]

end Moments

private lemma estimate {L : ℕ} (x : Site L → ℂ) {ε : ℝ} (h : ∀ i, ‖x i‖ ≤ ε) :
    ‖(∑ i, x i) / (2 * ((L : ℂ)+1))‖ ≤ ε := by
  have hD : ‖2 * ((L : ℂ)+1)‖ = 2 * ((L : ℝ)+1) := by
    simpa using Complex.norm_natCast (2 * (L+1))
  rw [norm_div, hD, div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans ?_)
  simp [Site, nsmul_eq_mul, mul_comm ε]

private lemma mean_dist {L : ℕ} (A : Matrix (Site L) (Site L) ℂ)
    {f g : ℂ → ℂ} {δ : ℝ} (h : ∀ z ∈ A.charpoly.roots, ‖f z - g z‖ ≤ δ) :
    dist (spectralMean A f) (spectralMean A g) ≤ δ := by
  obtain ⟨x,hx⟩ := enumerate A
  rw [dist_eq_norm, spectralMean, spectralMean, hx, Multiset.map_map, Multiset.map_map]
  change ‖(∑ i, f (x i)) / _ - (∑ i, g (x i)) / _‖ ≤ δ
  rw [← sub_div, ← Finset.sum_sub_distrib]
  apply estimate
  intro i
  exact h _ (by rw [hx]; exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)

private lemma mean_eq {L : ℕ} (A : Matrix (Site L) (Site L) ℂ)
    {x : Site L → ℂ} (hx : A.charpoly.roots = Finset.univ.val.map x) (f : ℂ → ℂ) :
    spectralMean A f = (∑ i, f (x i)) / (2 * ((L : ℂ)+1)) := by
  rw [spectralMean, hx, Multiset.map_map]
  rfl

private lemma mean_add {L : ℕ} (A : Matrix (Site L) (Site L) ℂ) (f g : ℂ → ℂ) :
    spectralMean A (fun z => f z + g z) = spectralMean A f + spectralMean A g := by
  obtain ⟨x,hx⟩ := enumerate A
  simp only [mean_eq A hx,
    Finset.sum_add_distrib, add_div]

private lemma mean_mul {L : ℕ} (A : Matrix (Site L) (Site L) ℂ) (c : ℂ) (f : ℂ → ℂ) :
    spectralMean A (fun z => c * f z) = c * spectralMean A f := by
  obtain ⟨x,hx⟩ := enumerate A
  simp only [mean_eq A hx,
    ← Finset.mul_sum, mul_div_assoc]

private lemma mean_conj {L : ℕ} (A : Matrix (Site L) (Site L) ℂ) (f : ℂ → ℂ) :
    spectralMean A (fun z => conj (f z)) = conj (spectralMean A f) := by
  obtain ⟨x,hx⟩ := enumerate A
  simp only [mean_eq A hx, map_div₀, map_sum, map_mul, map_add, map_natCast, map_one,
    map_ofNat]

section Convergence
open Metric

variable {A : ∀ L, Matrix (Site L) (Site L) ℂ} {r : ℝ} {f g : ℂ → ℂ}

private def Good (A : ∀ L, Matrix (Site L) (Site L) ℂ) (r : ℝ) (f : ℂ → ℂ) : Prop :=
  Continuous f ∧ Tendsto (fun L => spectralMean (A L) f) atTop (𝓝 (Real.circleAverage f 0 r))

private def Radial (A : ∀ L, Matrix (Site L) (Site L) ℂ) (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, ∀ z ∈ (A L).charpoly.roots, |‖z‖ - r| ≤ ε

private lemma Good.add (hf : Good A r f) (hg : Good A r g) (hr : 0 ≤ r) :
    Good A r (fun z => f z + g z) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  simp only [mean_add, Real.circleAverage_fun_add
    (hf.1.continuousOn.circleIntegrable hr) (hg.1.continuousOn.circleIntegrable hr)]
  exact hf.2.add hg.2

private lemma Good.scale (hf : Good A r f) (c : ℂ) : Good A r (fun z => c * f z) := by
  refine ⟨continuous_const.mul hf.1, ?_⟩
  have hc : Real.circleAverage (fun z => c * f z) 0 r = c * Real.circleAverage f 0 r :=
    Real.circleAverage_fun_smul (a := c)
  simp only [mean_mul, hc]
  exact tendsto_const_nhds.mul hf.2

private lemma Good.conjugate (hf : Good A r f) (hr : 0 ≤ r) :
    Good A r (fun z => conj (f z)) := by
  refine ⟨Complex.continuous_conj.comp hf.1, ?_⟩
  have hc : Real.circleAverage (fun z => conj (f z)) 0 r = conj (Real.circleAverage f 0 r) :=
    Complex.conjCLE.toContinuousLinearMap.circleAverage_comp_comm
      (hf.1.continuousOn.circleIntegrable hr)
  simp only [mean_conj, hc]
  exact (Complex.continuous_conj.tendsto _).comp hf.2

private lemma pure_moment (v w : ∀ L, Site L → ℂ) (r : ℝ)
    (hv : ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, ∀ i, ‖v L i‖ ≤ ε) (k : ℕ) :
    Good (fun L => loopMatrix (v L) (w L)) r (fun z => z ^ k) := by
  refine ⟨continuous_id.pow k, ?_⟩
  have hd : Differentiable ℂ (fun z : ℂ => z ^ k) := differentiable_id.pow k
  rw [hd.diffContOnCl.circleAverage]
  by_cases hk : k = 0
  · subst k
    have he (L : ℕ) : spectralMean (loopMatrix (v L) (w L)) (fun z => z ^ 0) = 1 := by
      rw [loop_moment _ _ (by omega)]
      simp only [pow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Site,
        nsmul_eq_mul, mul_one]
      push_cast
      exact div_self (by exact_mod_cast (show 2 * (L+1) ≠ 0 by omega))
    simp only [he]
    rw [pow_zero]
    exact tendsto_const_nhds
  rw [zero_pow hk, Metric.tendsto_nhds]
  intro ε he
  filter_upwards [hv (min 1 (ε/2)) (by positivity), eventually_ge_atTop k] with L hL hK
  rw [dist_zero_right, loop_moment _ _ (by omega)]
  refine lt_of_le_of_lt (estimate _ ?_) (half_lt_self he)
  intro i
  rw [norm_pow]
  exact (pow_le_of_le_one (norm_nonneg _) (le_min_iff.mp (hL i)).1 hk).trans
    (le_min_iff.mp (hL i)).2

/-- Strict bounds on the circle persist on the spectra. Compactness separates
the closed set of exceptions from the limiting radius, even when r is zero. -/
private lemma Radial.lift_bound (hA : Radial A r) (hf : Continuous f) {δ : ℝ}
    (hb : ∀ z ∈ sphere (0 : ℂ) r, ‖f z‖ < δ) :
    ∀ᶠ L in atTop, ∀ z ∈ (A L).charpoly.roots, ‖f z‖ ≤ δ := by
  have hc := (isCompact_closedBall (0 : ℂ) (r+1)).inter_right
    (isClosed_le (continuous_const (y := δ)) hf.norm)
  have hsep : ∀ z ∈ closedBall (0 : ℂ) (r+1) ∩ {z | δ ≤ ‖f z‖}, 0 < |‖z‖ - r| := by
    intro z hz
    apply abs_pos.mpr
    exact sub_ne_zero.mpr fun eq =>
      (hb z (mem_sphere_zero_iff_norm.mpr eq)).not_ge hz.2
  obtain ⟨η, hη, hmin⟩ := hc.exists_forall_le'
    (continuous_norm.sub continuous_const).abs.continuousOn hsep
  filter_upwards [hA 1 zero_lt_one, hA (η / 2) (by positivity)] with L hL hL' z hz
  have hball : z ∈ closedBall (0 : ℂ) (r+1) := by
    rw [mem_closedBall, dist_zero_right]
    linarith [(abs_le.mp (hL z hz)).2]
  by_contra! hbad
  have := hmin z ⟨hball, hbad.le⟩
  exact (half_lt_self hη).not_ge (this.trans (hL' z hz))

private lemma approximate (hA : Radial A r) (hr : 0 ≤ r) (hf : Continuous f)
    (h : ∀ δ > 0, ∃ g, Good A r g ∧ ∀ z ∈ sphere (0 : ℂ) r, ‖f z - g z‖ < δ) :
    Good A r f := by
  refine ⟨hf, Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  have he' : 0 < ε / 3 := by positivity
  obtain ⟨g, hg, hb⟩ := h _ he'
  have hc : dist (Real.circleAverage g 0 r) (Real.circleAverage f 0 r) ≤ ε/3 := by
    rw [dist_comm, dist_eq_norm, ← Real.circleAverage_fun_sub
      (hf.continuousOn.circleIntegrable hr) (hg.1.continuousOn.circleIntegrable hr)]
    apply Real.norm_circleAverage_le_circleAverage_norm.trans
    apply Real.circleAverage_mono_on_of_le_circle
      ((hf.sub hg.1).norm.continuousOn.circleIntegrable hr)
    rw [abs_of_nonneg hr]
    exact fun z hz => (hb z hz).le
  filter_upwards [hA.lift_bound (hf.sub hg.1) hb, Metric.tendsto_nhds.mp hg.2 _ he']
      with L hL hlim
  refine (dist_triangle4 _ (spectralMean (A L) g) (Real.circleAverage g 0 r) _).trans_lt ?_
  linarith [mean_dist (A L) (f := f) (g := g) hL]

private lemma Good.replace (hg : Good A r g) (hA : Radial A r) (hr : 0 ≤ r)
    (hf : Continuous f) (he : Set.EqOn f g (sphere (0 : ℂ) r)) : Good A r f := by
  refine approximate hA hr hf fun δ hδ => ⟨g, hg, fun z hz => ?_⟩
  rwa [he hz, sub_self, norm_zero]

/-- All mixed moments follow from the holomorphic ones. On the circle each
matched pair of factors is exactly the constant r squared. -/
private lemma mixed (hA : Radial A r) (hr : 0 ≤ r)
    (hp : ∀ k : ℕ, Good A r (fun z => z ^ k)) (i j : ℕ) :
    Good A r (fun z => z ^ i * conj z ^ j) := by
  induction i generalizing j with
  | zero =>
    simpa only [pow_zero, one_mul, map_pow] using (hp j).conjugate hr
  | succ i ih =>
    cases j with
    | zero => simpa only [pow_zero, mul_one] using hp (i+1)
    | succ j =>
      refine ((ih j).scale ((r ^ 2 : ℝ) : ℂ)).replace hA hr
        ((continuous_id.pow _).mul (Complex.continuous_conj.pow _)) ?_
      intro z hz
      have he : z * conj z = ((r ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.mp hz]
      rw [← he]
      ring

/-- Multipliers preserving the convergence of all mixed moments of a test
form an algebra. This avoids assuming multiplicativity of the spectral mean. -/
private def Moments (A : ∀ L, Matrix (Site L) (Site L) ℂ) (r : ℝ) (h : ℂ → ℂ) : Prop :=
  ∀ i j : ℕ, Good A r (fun z => z ^ i * conj z ^ j * h z)

private def Multiplier (A : ∀ L, Matrix (Site L) (Site L) ℂ) (r : ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ h : ℂ → ℂ, Moments A r h → Moments A r (fun z => f z * h z)

private lemma Multiplier.good (hf : Multiplier A r f) (hA : Radial A r) (hr : 0 ≤ r)
    (hp : ∀ k : ℕ, Good A r (fun z => z ^ k)) : Good A r f := by
  have ho : Moments A r (fun _ => 1) := fun i j => by
    simpa only [mul_one] using mixed hA hr hp i j
  simpa only [pow_zero, one_mul, mul_one] using hf _ ho 0 0

private lemma constant_multiplier (A : ∀ L, Matrix (Site L) (Site L) ℂ) (r : ℝ) (c : ℂ) :
    Multiplier A r (fun _ => c) := by
  intro h hh i j
  simpa only [mul_left_comm c] using (hh i j).scale c

private lemma coordinate_multiplier (A : ∀ L, Matrix (Site L) (Site L) ℂ) (r : ℝ) :
    Multiplier A r (fun z => z) := by
  intro h hh i j
  convert hh (i+1) j using 1
  funext z
  ring

private lemma conjugate_multiplier (A : ∀ L, Matrix (Site L) (Site L) ℂ) (r : ℝ) :
    Multiplier A r (fun z => conj z) := by
  intro h hh i j
  convert hh i (j+1) using 1
  funext z
  ring

private lemma Multiplier.add (hf : Multiplier A r f) (hg : Multiplier A r g) (hr : 0 ≤ r) :
    Multiplier A r (fun z => f z + g z) := by
  intro h hh i j
  simpa only [add_mul, mul_add] using (hf h hh i j).add (hg h hh i j) hr

private lemma Multiplier.mul (hf : Multiplier A r f) (hg : Multiplier A r g) :
    Multiplier A r (fun z => f z * g z) := by
  intro h hh
  simpa only [mul_assoc] using hf _ (hg _ hh)

private lemma all_tests (hA : Radial A r) (hr : 0 ≤ r)
    (hp : ∀ k : ℕ, Good A r (fun z => z ^ k)) (hf : Continuous f) : Good A r f := by
  let s := sphere (0 : ℂ) r
  have : CompactSpace s := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let B : Set C(s, ℂ) := {F | ∃ g, Multiplier A r g ∧ ∀ z : s, F z = g z}
  have dense (F : C(s, ℂ)) : F ∈ closure B := by
    induction F using ContinuousMap.induction_on_of_compact with
    | const c => exact subset_closure ⟨_, constant_multiplier A r c, fun _ => rfl⟩
    | id => exact subset_closure ⟨_, coordinate_multiplier A r, fun _ => rfl⟩
    | star_id => exact subset_closure ⟨_, conjugate_multiplier A r, fun _ => rfl⟩
    | add F G hF hG =>
      refine map_mem_closure₂ continuous_add hF hG ?_
      rintro F ⟨u, hu, eu⟩ G ⟨v, hv, ev⟩
      exact ⟨_, hu.add hv hr, fun z => congrArg₂ (· + ·) (eu z) (ev z)⟩
    | mul F G hF hG =>
      refine map_mem_closure₂ continuous_mul hF hG ?_
      rintro F ⟨u, hu, eu⟩ G ⟨v, hv, ev⟩
      exact ⟨_, hu.mul hv, fun z => congrArg₂ (· * ·) (eu z) (ev z)⟩
    | frequently F hF =>
      rw [← closure_closure]
      exact mem_closure_iff_frequently.mpr hF
  let F : C(s, ℂ) := (⟨f, hf⟩ : C(ℂ, ℂ)).restrict s
  refine approximate hA hr hf fun δ hδ => ?_
  obtain ⟨G, ⟨g, hg, he⟩, hd⟩ := Metric.mem_closure_iff.mp (dense F) δ hδ
  refine ⟨g, hg.good hA hr hp, fun z hz => ?_⟩
  have hb := (ContinuousMap.dist_apply_le_dist (f := F) (g := G) ⟨z,hz⟩).trans_lt hd
  rw [dist_eq_norm, he] at hb
  exact hb

end Convergence

private lemma circle_log (E : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    Real.circleAverage (fun z => Real.log ‖z - E‖) 0 r = Real.log (max r ‖E‖) := by
  by_cases hin : ‖E‖ ≤ r
  · rw [max_eq_left hin]
    exact circleAverage_log_norm_sub_const_of_mem_closedBall
      (by rwa [Metric.mem_closedBall, dist_zero_right, abs_of_nonneg hr])
  have hout := lt_of_not_ge hin
  rw [max_eq_right hout.le]
  rcases hr.eq_or_lt with he | hp
  · subst r
    simp
  have hn := hr.trans_lt hout
  rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hp.ne', zero_sub, norm_neg,
    Real.posLog_eq_log, Real.log_mul (inv_ne_zero hp.ne') hn.ne', Real.log_inv]
  · ring
  · rw [abs_of_pos (by positivity), le_inv_mul_iff₀ hp, mul_one]
    exact hout.le

private def clipped (δ : ℝ) (E z : ℂ) := Real.log (max δ ‖z - E‖)

private lemma log_mean {L : ℕ} (A : Matrix (Site L) (Site L) ℂ)
    {δ : ℝ} (hδ : 0 < δ) (E : ℂ) (h : ∀ z ∈ A.charpoly.roots, δ ≤ ‖z - E‖) :
    spectralMean A (fun z => (clipped δ E z : ℂ)) =
      ((Real.log ‖A.charpoly.eval E‖ / (2 * ((L : ℝ) + 1)) : ℝ) : ℂ) := by
  obtain ⟨x,hx⟩ := enumerate A
  have hb (i : Site L) : δ ≤ ‖x i - E‖ :=
    h _ (by rw [hx]; exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  have hn (i : Site L) (_ : i ∈ Finset.univ) : ‖E - x i‖ ≠ 0 :=
    (hδ.trans_le ((hb i).trans_eq (norm_sub_rev _ _))).ne'
  rw [mean_eq A hx, factorization _ _ hx, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, norm_prod, Real.log_prod hn,
    Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [clipped, max_eq_right (hb i), norm_sub_rev]

/-- Clip distance before taking logs. The positive gap to the limiting
circle ensures that clipping is eventually inactive at every eigenvalue. -/
private lemma potential {A : ∀ L, Matrix (Site L) (Site L) ℂ} {r : ℝ}
    (hA : Radial A r) (hr : 0 ≤ r) (hw : ∀ f, Continuous f → Good A r f)
    (E : ℂ) (he : ‖E‖ ≠ r) :
    Tendsto (fun L => Real.log ‖(A L).charpoly.eval E‖ / (2 * ((L : ℝ)+1)))
      atTop (𝓝 (Real.log (max r ‖E‖))) := by
  let δ := |‖E‖ - r| / 2
  have hδ := half_pos (abs_pos.mpr (sub_ne_zero.mpr he))
  have hc : Continuous (clipped δ E) :=
    (continuous_const.max (continuous_id.sub continuous_const).norm).log
      (fun z => (lt_of_lt_of_le hδ (le_max_left _ _)).ne')
  have gap (z : ℂ) (hz : |‖z‖ - r| ≤ δ) : δ ≤ ‖z - E‖ := by
    have ht := abs_sub_le ‖E‖ ‖z‖ r
    rw [norm_sub_rev]
    unfold δ at *
    linarith [abs_norm_sub_norm_le E z]
  have hlim := (hw _ (Complex.continuous_ofReal.comp hc)).2
  have hcircle : Real.circleAverage (Complex.ofReal ∘ clipped δ E) 0 r =
      (Real.log (max r ‖E‖) : ℂ) := by
    have eq : Real.circleAverage (clipped δ E) 0 r =
        Real.circleAverage (fun z => Real.log ‖z - E‖) 0 r := by
      apply Real.circleAverage_congr_sphere
      intro z hz
      rw [abs_of_nonneg hr, mem_sphere_zero_iff_norm] at hz
      rw [clipped, max_eq_right (gap z (by rw [hz, sub_self, abs_zero]; exact hδ.le))]
    exact (Complex.ofRealCLM.circleAverage_comp_comm
      (hc.continuousOn.circleIntegrable hr)).trans
        (congrArg Complex.ofReal (eq.trans (circle_log E hr)))
  rw [hcircle] at hlim
  have hreal := (Complex.continuous_re.tendsto _).comp hlim
  rw [Complex.ofReal_re] at hreal
  refine hreal.congr' ?_
  filter_upwards [hA δ hδ] with L hL
  exact (congrArg Complex.re (log_mean (A L) hδ E (fun z hz => gap z (hL z hz)))).trans
    (Complex.ofReal_re _)

end LoopSpectrum
end

@[expose] public section
noncomputable section
namespace LoopSpectrum
open Filter
open scoped Topology

/-- For arbitrary complex hopping weights with limiting geometric mean r ≥ 0
and uniformly vanishing diagonal, all eigenvalue moduli converge uniformly to r.
The empirical spectral measures converge against every continuous test to
uniform measure on that circle (the point mass at zero when r = 0).
Off the limiting circle the normalized log determinant tends to
log(max(r, ‖E‖)), the per-orbital two-band Ronkin minimum for r = 1. -/
theorem local_loop_spectral_law (v w : ∀ L, Site L → ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hv : ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, ∀ i, ‖v L i‖ ≤ ε)
    (hw : Tendsto (fun L => radius (w L)) atTop (𝓝 r)) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop,
      ∀ z ∈ (loopMatrix (v L) (w L)).charpoly.roots, |‖z‖ - r| ≤ ε) ∧
    (∀ f : ℂ → ℂ, Continuous f →
      Tendsto (fun L => spectralMean (loopMatrix (v L) (w L)) f)
        atTop (𝓝 (Real.circleAverage f 0 r))) ∧
    (∀ E : ℂ, ‖E‖ ≠ r →
      Tendsto (fun L => Real.log ‖(loopMatrix (v L) (w L)).charpoly.eval E‖ /
        (2 * ((L : ℝ) + 1))) atTop (𝓝 (Real.log (max r ‖E‖)))) := by
  let A := fun L => loopMatrix (v L) (w L)
  have hA : Radial A r := radial_limit v w hv hw
  have htest : ∀ f, Continuous f → Good A r f :=
    fun _ hf => all_tests hA hr (pure_moment v w r hv) hf
  exact ⟨hA, fun f hf => (htest f hf).2, potential hA hr htest⟩

end LoopSpectrum
