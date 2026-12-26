/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import AmoebaRonkin.Defs.Model
public import AmoebaRonkin.Paper.Statements
public import AmoebaRonkin.Pipeline.WP1_Ronkin
public import AmoebaRonkin.Pipeline.WP3_LocalVolume
public import AmoebaRonkin.Pipeline.WP4_TorusCutting
public import AmoebaRonkin.Pipeline.WP6_ProjectionDPP
public import AmoebaRonkin.Pipeline.WP7_CollarMatching
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # WP5: Section 4 & Section 5 Bridge (Smoothed Ronkin, Mean Patch Charge, Simultaneous Minor)

Combines Lemma 3.1 (WP4), Section 4 smoothing `S_r = R_E * κ_r` and convex ball minimization,
Lemma 4.1 (cone-ramp piecewise-affine `g`), and Lemma 5.1 (WP6 projection DPP) to produce,
for every `H, E` with `0 ∈ conv(supp P_E)`, `P : RadialProfile d`, and `w` (default or `d = 2`
planar), a SINGLE allowed core minor `I_L` per large `L` satisfying simultaneously:
1. `minorDetNorm H E I_L 0 > 0` and `Real.log (minorDetNorm H E I_L 0) ≥ |A_L| φ(E) - o(N_L)`, AND
2. The exact small patch-imbalance hypothesis of `WP7_CollarMatching.lemma_6_1_bounded_range_matching`! -/

@[expose] public section
noncomputable section

namespace AmoebaRonkin.Pipeline.WP5_MeanCharge

open Matrix Finset Filter BigOperators MeasureTheory
open scoped Topology Classical
open AmoebaRonkin.Pipeline.WP1_Ronkin
open AmoebaRonkin.Pipeline.WP3_LocalVolume
open AmoebaRonkin.Pipeline.WP4_TorusCutting
open AmoebaRonkin.Pipeline.WP6_ProjectionDPP
open AmoebaRonkin.Pipeline.WP7_CollarMatching

/-! ## Section 1: Euclidean Geometry, Radial Bounds, and Integer Box Counting -/

private lemma prod_le_prod_of_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
      have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
      have hft : 0 ≤ ∏ i ∈ t, f i :=
        Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have iht : ∏ i ∈ t, f i ≤ ∏ i ∈ t, g i :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
           (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
      exact mul_le_mul hga iht hft (hfa.trans hga)

private lemma euclidNorm_nonneg {d : ℕ} (u : Fin d → ℝ) : 0 ≤ euclidNorm u :=
  Real.sqrt_nonneg _

private lemma euclidNorm_sq {d : ℕ} (u : Fin d → ℝ) :
    (euclidNorm u) ^ 2 = ∑ i : Fin d, (u i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma euclidNorm_zero {d : ℕ} : euclidNorm (0 : Fin d → ℝ) = 0 := by
  simp [euclidNorm]

private lemma euclidNorm_neg {d : ℕ} (u : Fin d → ℝ) : euclidNorm (-u) = euclidNorm u := by
  simp [euclidNorm]

private lemma euclidNorm_smul {d : ℕ} (c : ℝ) (u : Fin d → ℝ) :
    euclidNorm (c • u) = |c| * euclidNorm u := by
  unfold euclidNorm
  have h1 : ∑ i : Fin d, ((c • u) i) ^ 2 = c ^ 2 * ∑ i : Fin d, (u i) ^ 2 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [h1, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma euclidDot_comm {d : ℕ} (u v : Fin d → ℝ) : euclidDot u v = euclidDot v u := by
  simp only [euclidDot, mul_comm]

private lemma euclidDot_add_left {d : ℕ} (u v w : Fin d → ℝ) :
    euclidDot (u + v) w = euclidDot u w + euclidDot v w := by
  simp only [euclidDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma euclidDot_add_right {d : ℕ} (u v w : Fin d → ℝ) :
    euclidDot u (v + w) = euclidDot u v + euclidDot u w := by
  simp only [euclidDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma euclidDot_sub_left {d : ℕ} (u v w : Fin d → ℝ) :
    euclidDot (u - v) w = euclidDot u w - euclidDot v w := by
  simp only [euclidDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma euclidDot_sub_right {d : ℕ} (u v w : Fin d → ℝ) :
    euclidDot u (v - w) = euclidDot u v - euclidDot u w := by
  simp only [euclidDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma euclidDot_smul_left {d : ℕ} (c : ℝ) (u v : Fin d → ℝ) :
    euclidDot (c • u) v = c * euclidDot u v := by
  simp only [euclidDot, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

private lemma euclidDot_smul_right {d : ℕ} (c : ℝ) (u v : Fin d → ℝ) :
    euclidDot u (c • v) = c * euclidDot u v := by
  rw [euclidDot_comm, euclidDot_smul_left, euclidDot_comm]

private lemma euclidDot_self {d : ℕ} (u : Fin d → ℝ) :
    euclidDot u u = (euclidNorm u) ^ 2 := by
  rw [euclidNorm_sq]; simp only [euclidDot, sq]

private lemma abs_euclidDot_le {d : ℕ} (u v : Fin d → ℝ) :
    |euclidDot u v| ≤ euclidNorm u * euclidNorm v := by
  have hsq : (euclidDot u v) ^ 2 ≤ (euclidNorm u * euclidNorm v) ^ 2 := by
    rw [mul_pow, euclidNorm_sq, euclidNorm_sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hnn : 0 ≤ euclidNorm u * euclidNorm v := mul_nonneg (euclidNorm_nonneg _) (euclidNorm_nonneg _)
  exact abs_le_of_sq_le_sq hsq hnn

private lemma euclidNorm_add_le {d : ℕ} (u v : Fin d → ℝ) :
    euclidNorm (u + v) ≤ euclidNorm u + euclidNorm v := by
  have hnn : 0 ≤ euclidNorm u + euclidNorm v := add_nonneg (euclidNorm_nonneg _) (euclidNorm_nonneg _)
  refine le_of_sq_le_sq ?_ hnn
  rw [euclidNorm_sq]
  have h1 : ∑ i : Fin d, ((u + v) i) ^ 2 =
      (euclidNorm u) ^ 2 + 2 * euclidDot u v + (euclidNorm v) ^ 2 := by
    rw [euclidNorm_sq, euclidNorm_sq, euclidDot]
    have hexp : ∀ i : Fin d, ((u + v) i) ^ 2 = (u i) ^ 2 + 2 * (u i * v i) + (v i) ^ 2 := by
      intro i; simp only [Pi.add_apply]; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcs : euclidDot u v ≤ euclidNorm u * euclidNorm v :=
    (le_abs_self _).trans (abs_euclidDot_le u v)
  nlinarith

private lemma euclidNorm_eq_zero_iff {d : ℕ} (u : Fin d → ℝ) :
    euclidNorm u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have hsq : ∑ i : Fin d, (u i) ^ 2 = 0 := by rw [← euclidNorm_sq, h]; ring
    ext i
    have hi : (u i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (u j)).mp hsq i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  · rintro rfl; exact euclidNorm_zero

private lemma abs_apply_le_euclidNorm {d : ℕ} (u : Fin d → ℝ) (i : Fin d) :
    |u i| ≤ euclidNorm u := by
  refine abs_le_of_sq_le_sq ?_ (euclidNorm_nonneg u)
  rw [euclidNorm_sq]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)

private lemma norm_le_euclidNorm {d : ℕ} (u : Fin d → ℝ) : ‖u‖ ≤ euclidNorm u := by
  rw [pi_norm_le_iff_of_nonneg (euclidNorm_nonneg u)]
  intro i
  simpa [Real.norm_eq_abs] using abs_apply_le_euclidNorm u i

private lemma euclidNorm_le_sqrt_mul_norm {d : ℕ} (u : Fin d → ℝ) :
    euclidNorm u ≤ Real.sqrt (d : ℝ) * ‖u‖ := by
  have hnn : 0 ≤ Real.sqrt (d : ℝ) * ‖u‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  refine le_of_sq_le_sq ?_ hnn
  rw [euclidNorm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  calc ∑ i : Fin d, (u i) ^ 2
      ≤ ∑ _i : Fin d, ‖u‖ ^ 2 := Finset.sum_le_sum fun i _ => by
          have h1 : |u i| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm u i
          nlinarith [sq_abs (u i), abs_nonneg (u i), norm_nonneg u]
    _ = (d : ℝ) * ‖u‖ ^ 2 := by simp

private lemma continuous_euclidNorm {d : ℕ} : Continuous (euclidNorm : (Fin d → ℝ) → ℝ) := by
  unfold euclidNorm
  exact Continuous.sqrt (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)

private lemma isCompact_euclidBall {d : ℕ} (V : ℝ) :
    IsCompact {w : Fin d → ℝ | euclidNorm w ≤ V} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact isClosed_le continuous_euclidNorm continuous_const
  · rw [Metric.isBounded_iff_subset_closedBall (0 : Fin d → ℝ)]
    refine ⟨max V 0, fun w hw => ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_euclidNorm w).trans (hw.trans (le_max_left _ _))

/-! ### Radial profile norm bounds and integer box counting -/

private lemma norm_radialMap_le {d : ℕ} (P : RadialProfile d) (z : Fin d → ℝ) :
    ‖radialMap P.ρ z‖ ≤ P.M * ‖z‖ := by
  unfold radialMap
  split_ifs with hz
  · subst hz; simp
  · have hσ : ‖‖z‖⁻¹ • z‖ = 1 := by
      have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hpos)),
        inv_mul_cancel₀ (ne_of_gt hpos)]
    have hlo := lt_of_lt_of_le P.hm (P.hlo _ hσ)
    have hhi := P.hhi _ hσ
    rw [norm_smul, Real.norm_of_nonneg (le_of_lt hlo)]
    exact mul_le_mul_of_nonneg_right hhi (norm_nonneg z)

private lemma radialMapInv_eq_smul {d : ℕ} (P : RadialProfile d) {y : Fin d → ℝ} (hy : y ≠ 0) :
    ∃ lam : ℝ, (P.M)⁻¹ ≤ lam ∧ lam ≤ (P.m)⁻¹ ∧ radialMapInv P.ρ y = lam • y := by
  have hσ : ‖‖y‖⁻¹ • y‖ = 1 := by
    have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hpos)),
      inv_mul_cancel₀ (ne_of_gt hpos)]
  have hlo := P.hlo _ hσ
  have hhi := P.hhi _ hσ
  have hρpos : 0 < P.ρ (‖y‖⁻¹ • y) := lt_of_lt_of_le P.hm hlo
  refine ⟨(P.ρ (‖y‖⁻¹ • y))⁻¹, ?_, ?_, ?_⟩
  · exact inv_anti₀ hρpos hhi
  · exact inv_anti₀ P.hm hlo
  · simp [radialMapInv, hy]

private lemma norm_sub_center_le_of_mem_latticeCells {d : ℕ} (P : RadialProfile d) (L : ℕ)
    {x : Fin d → ℤ} (hx : x ∈ latticeCells P L) :
    ‖siteToReal x - (L : ℝ) • P.c‖ ≤ P.M * (L : ℝ) := by
  have hlt : ‖radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)‖ < (L : ℝ) := by
    simp only [latticeCells, Finset.mem_filter] at hx
    exact hx.2
  have hinv := (radial_bijection_bilipschitz P.ρ P.m P.M P.D P.hm P.hD P.hlo P.hhi P.hlip).2.1
    (siteToReal x - (L : ℝ) • P.c)
  calc ‖siteToReal x - (L : ℝ) • P.c‖
      = ‖radialMap P.ρ (radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c))‖ := by rw [hinv]
    _ ≤ P.M * ‖radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)‖ := norm_radialMap_le P _
    _ ≤ P.M * (L : ℝ) := mul_le_mul_of_nonneg_left (le_of_lt hlt)
        (le_of_lt (lt_of_lt_of_le P.hm P.hM))

private lemma holeStrip_radial_annulus {d : ℕ} (P : RadialProfile d) (r0 : ℕ) (w : ℕ → ℝ) (L : ℕ)
    (hw : 0 ≤ w L) {x : Fin d → ℤ} (hx : x ∈ holeStrip P r0 w L) :
    (L : ℝ) - w L - (3 / P.m + 2 * P.D / P.m ^ 2) * (r0 : ℝ) ≤
      ‖radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)‖ ∧
    ‖radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)‖ < (L : ℝ) - w L := by
  simp only [holeStrip, Finset.mem_filter] at hx
  rcases hx with ⟨hxA, δ, hδ_mem, hxd_notA⟩
  have hx_lt : ‖radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)‖ < (L : ℝ) - w L := by
    simp only [coreCells, Finset.mem_filter] at hxA; exact hxA.2
  refine ⟨?_, hx_lt⟩
  have hxd_ge : (L : ℝ) - w L ≤ ‖radialMapInv P.ρ (siteToReal (x + δ) - (L : ℝ) • P.c)‖ := by
    by_contra hlt
    push Not at hlt
    have hltL : ‖radialMapInv P.ρ (siteToReal (x + δ) - (L : ℝ) • P.c)‖ < (L : ℝ) := by linarith
    have hxd_box : x + δ ∈ latticeCells P L := by
      simp only [latticeCells, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
      refine ⟨fun i => ?_, hltL⟩
      have hinv := (radial_bijection_bilipschitz P.ρ P.m P.M P.D P.hm P.hD P.hlo P.hhi P.hlip).2.1
        (siteToReal (x + δ) - (L : ℝ) • P.c)
      have hnorm : ‖siteToReal (x + δ) - (L : ℝ) • P.c‖ ≤ P.M * (L : ℝ) := by
        calc ‖siteToReal (x + δ) - (L : ℝ) • P.c‖
            = ‖radialMap P.ρ (radialMapInv P.ρ (siteToReal (x + δ) - (L : ℝ) • P.c))‖ := by rw [hinv]
          _ ≤ P.M * ‖radialMapInv P.ρ (siteToReal (x + δ) - (L : ℝ) • P.c)‖ := norm_radialMap_le P _
          _ ≤ P.M * (L : ℝ) := mul_le_mul_of_nonneg_left (le_of_lt hltL)
              (le_of_lt (lt_of_lt_of_le P.hm P.hM))
      have hi1a : |(siteToReal (x + δ) - (L : ℝ) • P.c) i| ≤ ‖siteToReal (x + δ) - (L : ℝ) • P.c‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (siteToReal (x + δ) - (L : ℝ) • P.c) i
      have hi1 : |((x + δ) i : ℝ) - (L : ℝ) * P.c i| ≤ P.M * (L : ℝ) := by
        simpa [Pi.sub_apply, siteToReal, Pi.smul_apply, smul_eq_mul] using hi1a.trans hnorm
      have hi2 : |P.c i| ≤ ‖P.c‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm P.c i
      have hxi : |((x + δ) i : ℝ)| ≤ (P.M + ‖P.c‖) * (L : ℝ) := by
        have htri := abs_add_le (((x + δ) i : ℝ) - (L : ℝ) * P.c i) ((L : ℝ) * P.c i)
        have heq : (((x + δ) i : ℝ) - (L : ℝ) * P.c i) + (L : ℝ) * P.c i = ((x + δ) i : ℝ) := by ring
        rw [heq] at htri
        have habsL : |(L : ℝ) * P.c i| = (L : ℝ) * |P.c i| := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg L)]
        rw [habsL] at htri
        nlinarith [Nat.cast_nonneg (α := ℝ) L]
      have hceil : (P.M + ‖P.c‖) * (L : ℝ) ≤ (Int.ceil ((P.M + ‖P.c‖) * (L : ℝ)) : ℝ) :=
        Int.le_ceil _
      have habs_int : |((x + δ) i : ℝ)| ≤ ((Int.ceil ((P.M + ‖P.c‖) * (L : ℝ)) + 2 : ℤ) : ℝ) := by
        push_cast; linarith
      have hle_both := abs_le.mp habs_int
      exact ⟨by exact_mod_cast hle_both.1, by exact_mod_cast hle_both.2⟩
    apply hxd_notA
    simp only [coreCells, Finset.mem_filter]
    exact ⟨hxd_box, hlt⟩
  have hlip := (radial_bijection_bilipschitz P.ρ P.m P.M P.D P.hm P.hD P.hlo P.hhi P.hlip).2.2.2.2
    (siteToReal (x + δ) - (L : ℝ) • P.c) (siteToReal x - (L : ℝ) • P.c)
  have hsub : (siteToReal (x + δ) - (L : ℝ) • P.c) - (siteToReal x - (L : ℝ) • P.c) =
      siteToReal δ := by
    ext i; simp [siteToReal]
  rw [hsub] at hlip
  have hδ_norm : ‖siteToReal δ‖ ≤ (r0 : ℝ) := by
    refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg r0)).mpr fun i => ?_
    simp only [Fintype.mem_piFinset, Finset.mem_Icc] at hδ_mem
    have hi := hδ_mem i
    rw [Real.norm_eq_abs, siteToReal, abs_le]
    exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩
  have hCinv_nn : 0 ≤ 3 / P.m + 2 * P.D / P.m ^ 2 := by
    have hm := P.hm; have hD := P.hD; positivity
  have hdiff_le : ‖radialMapInv P.ρ (siteToReal (x + δ) - (L : ℝ) • P.c)‖ -
      ‖radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)‖ ≤
      (3 / P.m + 2 * P.D / P.m ^ 2) * (r0 : ℝ) := by
    calc ‖radialMapInv P.ρ (siteToReal (x + δ) - (L : ℝ) • P.c)‖ -
          ‖radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)‖
        ≤ ‖radialMapInv P.ρ (siteToReal (x + δ) - (L : ℝ) • P.c) -
            radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)‖ := norm_sub_norm_le _ _
      _ ≤ (3 / P.m + 2 * P.D / P.m ^ 2) * ‖siteToReal δ‖ := hlip
      _ ≤ (3 / P.m + 2 * P.D / P.m ^ 2) * (r0 : ℝ) := mul_le_mul_of_nonneg_left hδ_norm hCinv_nn
  linarith

private lemma card_int_subset_Icc (S : Finset ℤ) {a b : ℝ} (hab : a ≤ b)
    (hS : ∀ z ∈ S, a ≤ (z : ℝ) ∧ (z : ℝ) ≤ b) :
    (S.card : ℝ) ≤ b - a + 1 := by
  have hsub : S ⊆ Finset.Icc ⌈a⌉ ⌊b⌋ := by
    intro z hz
    rw [Finset.mem_Icc]
    exact ⟨Int.ceil_le.mpr (hS z hz).1, Int.le_floor.mpr (hS z hz).2⟩
  have hle : (S.card : ℝ) ≤ ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  refine hle.trans ?_
  by_cases hord : ⌈a⌉ ≤ ⌊b⌋
  · rw [Int.card_Icc]
    have hnn : 0 ≤ ⌊b⌋ + 1 - ⌈a⌉ := by omega
    have hcast : (((⌊b⌋ + 1 - ⌈a⌉).toNat : ℕ) : ℝ) = ((⌊b⌋ + 1 - ⌈a⌉ : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnn
    rw [hcast]
    push_cast
    linarith [Int.le_ceil a, Int.floor_le b]
  · have hemp : Finset.Icc ⌈a⌉ ⌊b⌋ = ∅ := Finset.Icc_eq_empty hord
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    linarith

private lemma card_pi_subset_box {d : ℕ} (S : Finset (Fin d → ℤ))
    (a b : Fin d → ℝ) (hab : ∀ i, a i ≤ b i)
    (hS : ∀ x ∈ S, ∀ i, a i ≤ (x i : ℝ) ∧ (x i : ℝ) ≤ b i) :
    (S.card : ℝ) ≤ ∏ i : Fin d, (b i - a i + 1) := by
  let B : Finset (Fin d → ℤ) := Fintype.piFinset fun i => Finset.Icc ⌈a i⌉ ⌊b i⌋
  have hsub : S ⊆ B := by
    intro x hx
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    exact ⟨Int.ceil_le.mpr (hS x hx i).1, Int.le_floor.mpr (hS x hx i).2⟩
  calc (S.card : ℝ)
      ≤ (B.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ = ∏ i : Fin d, ((Finset.Icc ⌈a i⌉ ⌊b i⌋).card : ℝ) := by
        rw [Fintype.card_piFinset, Nat.cast_prod]
    _ ≤ ∏ i : Fin d, (b i - a i + 1) := by
        refine prod_le_prod_of_nonneg _ (fun _ _ => Nat.cast_nonneg _) fun i _ => ?_
        exact card_int_subset_Icc (Finset.Icc ⌈a i⌉ ⌊b i⌋) (hab i) fun z hz => by
          rw [Finset.mem_Icc] at hz
          exact ⟨(Int.le_ceil _).trans (by exact_mod_cast hz.1),
            (by exact_mod_cast hz.2 : (z : ℝ) ≤ (⌊b i⌋ : ℝ)).trans (Int.floor_le _)⟩

/-! ## Section 2: Smooth Product Mollifier `S_r` and Convex Ball Minimizer -/

private def bump1D (t : ℝ) : ℝ :=
  if |t| ≤ 1 then (15 / 16 : ℝ) * (1 - t ^ 2) ^ 2 else 0

private def bump1D' (t : ℝ) : ℝ :=
  if |t| ≤ 1 then -(15 / 4 : ℝ) * t * (1 - t ^ 2) else 0

private lemma bump1D_nonneg (t : ℝ) : 0 ≤ bump1D t := by
  unfold bump1D; split_ifs <;> positivity

private lemma bump1D_eq_zero_of_one_lt_abs {t : ℝ} (ht : 1 < |t|) : bump1D t = 0 := by
  unfold bump1D; exact ite_eq_right (not_le.mpr ht)

private lemma bump1D'_eq_zero_of_one_lt_abs {t : ℝ} (ht : 1 < |t|) : bump1D' t = 0 := by
  unfold bump1D'; exact ite_eq_right (not_le.mpr ht)

private lemma bump1D_le_one (t : ℝ) : bump1D t ≤ 1 := by
  unfold bump1D
  split_ifs with h
  · have ht2 : 0 ≤ 1 - t ^ 2 := by
      have : t ^ 2 ≤ 1 := by nlinarith [abs_le.mp h]
      linarith
    have hle1 : 1 - t ^ 2 ≤ 1 := by nlinarith [sq_nonneg t]
    nlinarith
  · norm_num

private lemma abs_bump1D'_le (t : ℝ) : |bump1D' t| ≤ 15 / 4 := by
  unfold bump1D'
  split_ifs with h
  · have ht1 : |t| ≤ 1 := h
    have h1 : 0 ≤ 1 - t ^ 2 := by nlinarith [abs_le.mp h]
    have h2 : 1 - t ^ 2 ≤ 1 := by nlinarith [sq_nonneg t]
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 15 / 4),
      abs_of_nonneg h1]
    nlinarith [abs_nonneg t]
  · simp; norm_num

private lemma hasDerivAt_bump1D (t : ℝ) : HasDerivAt bump1D (bump1D' t) t := by
  by_cases hlt : |t| < 1
  · have hpoly : HasDerivAt (fun s : ℝ => (15 / 16 : ℝ) * (1 - s ^ 2) ^ 2)
        (-(15 / 4 : ℝ) * t * (1 - t ^ 2)) t := by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-(2 * t)) t := by
        simpa using (hasDerivAt_pow 2 t).const_sub (1 : ℝ)
      have h2 := (h1.pow 2).const_mul (15 / 16 : ℝ)
      convert h2 using 1; ring
    have hev : bump1D =ᶠ[𝓝 t] fun s => (15 / 16 : ℝ) * (1 - s ^ 2) ^ 2 := by
      filter_upwards [IsOpen.mem_nhds (isOpen_lt continuous_abs continuous_const) hlt] with s hs
      simp [bump1D, le_of_lt hs]
    rw [show bump1D' t = -(15 / 4 : ℝ) * t * (1 - t ^ 2) by simp [bump1D', le_of_lt hlt]]
    exact hpoly.congr_of_eventuallyEq hev
  · by_cases hgt : 1 < |t|
    · have hev : bump1D =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [IsOpen.mem_nhds (isOpen_lt continuous_const continuous_abs) hgt] with s hs
        exact bump1D_eq_zero_of_one_lt_abs hs
      rw [bump1D'_eq_zero_of_one_lt_abs hgt]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    · have habs : |t| = 1 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      have ht2 : t ^ 2 = 1 := by rw [← sq_abs, habs]; norm_num
      have hval : bump1D t = 0 := by simp [bump1D, habs, ht2]
      have hder : bump1D' t = 0 := by simp [bump1D', habs, ht2]
      rw [hder, hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
      intro ε hε
      have hδ : 0 < min (1 : ℝ) (ε / 16) := lt_min one_pos (by linarith)
      refine Filter.eventually_iff_exists_mem.mpr ⟨Set.Ioo (-(min 1 (ε / 16))) (min 1 (ε / 16)),
        nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ), fun s hs => ?_⟩
      simp only [Real.dist_eq, sub_zero, smul_eq_mul, hval]
      by_cases hs0 : s = 0
      · subst hs0; simpa using hε
      · have hs_abs : |s| < min 1 (ε / 16) := abs_lt.mpr hs
        have hs1 : |s| < 1 := lt_of_lt_of_le hs_abs (min_le_left _ _)
        have hse : |s| < ε / 16 := lt_of_lt_of_le hs_abs (min_le_right _ _)
        unfold bump1D
        split_ifs with hts
        · have hfac : 1 - (t + s) ^ 2 = -s * (2 * t + s) := by nlinarith [ht2]
          have h2t : |2 * t + s| ≤ 3 := by
            have := abs_add_le (2 * t) s
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), habs] at this
            linarith
          have hcalc : |s⁻¹ * ((15 / 16 : ℝ) * (1 - (t + s) ^ 2) ^ 2)| =
              (15 / 16 : ℝ) * |s| * |2 * t + s| ^ 2 := by
            rw [hfac, mul_pow, neg_sq]
            have : s⁻¹ * ((15 / 16 : ℝ) * (s ^ 2 * (2 * t + s) ^ 2)) =
                (15 / 16 : ℝ) * s * (2 * t + s) ^ 2 := by
              field_simp [hs0]
            rw [this, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 15 / 16), abs_pow]
          rw [hcalc]
          have hsq9 : |2 * t + s| ^ 2 ≤ 9 := by nlinarith [abs_nonneg (2 * t + s)]
          nlinarith [abs_nonneg s]
        · simpa using hε

private lemma continuous_bump1D : Continuous bump1D :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_bump1D t).continuousAt

private lemma continuous_bump1D' : Continuous bump1D' := by
  have h1 : Continuous (fun t : ℝ => -(15 / 4 : ℝ) * t * (1 - t ^ 2)) := by fun_prop
  refine continuous_iff_continuousAt.mpr fun t => ?_
  by_cases hlt : |t| < 1
  · exact h1.continuousAt.congr (by
      filter_upwards [IsOpen.mem_nhds (isOpen_lt continuous_abs continuous_const) hlt] with s hs
      simp [bump1D', le_of_lt hs])
  · by_cases hgt : 1 < |t|
    · exact continuousAt_const.congr (by
        filter_upwards [IsOpen.mem_nhds (isOpen_lt continuous_const continuous_abs) hgt] with s hs
        exact (bump1D'_eq_zero_of_one_lt_abs hs).symm)
    · have habs : |t| = 1 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      have ht2 : t ^ 2 = 1 := by rw [← sq_abs, habs]; norm_num
      have h0 : bump1D' t = 0 := by simp [bump1D', habs, ht2]
      rw [ContinuousAt, h0, Metric.tendsto_nhds]
      intro ε hε
      have h10 : Tendsto (fun s : ℝ => -(15 / 4 : ℝ) * s * (1 - s ^ 2)) (𝓝 t) (𝓝 0) := by
        have := (h1.continuousAt (x := t)).tendsto
        simpa [ht2] using this
      filter_upwards [(Metric.tendsto_nhds.mp h10) ε hε] with s hs
      simp only [Real.dist_eq, sub_zero] at hs ⊢
      unfold bump1D'
      split_ifs
      · exact hs
      · simpa using hε

private lemma integral_bump1D : ∫ t : ℝ, bump1D t = 1 := by
  have hsupp : Function.support bump1D ⊆ Set.Icc (-1 : ℝ) 1 := by
    intro t ht
    by_contra hnot
    apply ht
    apply bump1D_eq_zero_of_one_lt_abs
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with h1 | h2
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  rw [← Set.indicator_eq_self.mpr hsupp,
    integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have heq : Set.EqOn bump1D (fun t : ℝ => (15 / 16 : ℝ) * (1 - 2 * t ^ 2 + t ^ 4))
      (Set.uIcc (-1) 1) := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have habs : |t| ≤ 1 := abs_le.mpr ht
    simp only [bump1D, habs, ↓reduceIte]; ring
  rw [intervalIntegral.integral_congr heq]
  have hF : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun s : ℝ => (15 / 16 : ℝ) * (s - (2 / 3 : ℝ) * s ^ 3 + (1 / 5 : ℝ) * s ^ 5))
        ((15 / 16 : ℝ) * (1 - 2 * t ^ 2 + t ^ 4)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => s - (2 / 3 : ℝ) * s ^ 3 + (1 / 5 : ℝ) * s ^ 5)
        (1 - (2 / 3 : ℝ) * (3 * t ^ 2) + (1 / 5 : ℝ) * (5 * t ^ 4)) t := by
      have ha := (hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ))
      have hb := ha.add ((hasDerivAt_pow 5 t).const_mul (1 / 5 : ℝ))
      have hfun : (((fun x : ℝ => x) - fun y : ℝ => (2 / 3 : ℝ) * y ^ 3) +
          fun y : ℝ => (1 / 5 : ℝ) * y ^ 5) =
          fun s : ℝ => s - (2 / 3 : ℝ) * s ^ 3 + (1 / 5 : ℝ) * s ^ 5 := by
        ext s; simp
      have hder : (1 - (2 / 3 : ℝ) * ((3 : ℕ) * t ^ (3 - 1)) +
          (1 / 5 : ℝ) * ((5 : ℕ) * t ^ (5 - 1))) =
          1 - (2 / 3 : ℝ) * (3 * t ^ 2) + (1 / 5 : ℝ) * (5 * t ^ 4) := by
        norm_num
      rwa [hfun, hder] at hb
    have h2 := h1.const_mul (15 / 16 : ℝ)
    convert h2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num

private lemma integral_abs_bump1D'_le : ∫ t : ℝ, |bump1D' t| ≤ 15 / 2 := by
  have hle : ∀ t : ℝ, |bump1D' t| ≤ Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ => (15 / 4 : ℝ)) t := by
    intro t
    by_cases h : t ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem h]; exact abs_bump1D'_le t
    · rw [Set.indicator_of_notMem h]
      have habs : 1 < |t| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
        rcases h with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      simp [bump1D'_eq_zero_of_one_lt_abs habs]
  have hint1 : Integrable (fun t : ℝ => |bump1D' t|) := by
    refine Continuous.integrable_of_hasCompactSupport continuous_bump1D'.abs ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun t ht => ?_
    by_contra hnot
    apply ht
    have habs : 1 < |t| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simp [bump1D'_eq_zero_of_one_lt_abs habs]
  have hint2 : Integrable (Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ => (15 / 4 : ℝ))) :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  calc ∫ t : ℝ, |bump1D' t|
      ≤ ∫ t : ℝ, Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ => (15 / 4 : ℝ)) t :=
        integral_mono hint1 hint2 hle
    _ = 15 / 2 := by
        rw [integral_indicator measurableSet_Icc, setIntegral_const]
        simp [Measure.real, Real.volume_Icc, smul_eq_mul]; norm_num

private def bumpCoord (d : ℕ) (t : ℝ) : ℝ := (d : ℝ) * bump1D ((d : ℝ) * t)

private def bumpCoord' (d : ℕ) (t : ℝ) : ℝ := (d : ℝ) ^ 2 * bump1D' ((d : ℝ) * t)

private def mollKernel (d : ℕ) (ξ : Fin d → ℝ) : ℝ := ∏ i : Fin d, bumpCoord d (ξ i)

private lemma bumpCoord_nonneg (d : ℕ) (t : ℝ) : 0 ≤ bumpCoord d t :=
  mul_nonneg (Nat.cast_nonneg d) (bump1D_nonneg _)

private lemma hasDerivAt_bumpCoord (d : ℕ) (t : ℝ) :
    HasDerivAt (bumpCoord d) (bumpCoord' d t) t := by
  have h1 : HasDerivAt (fun s : ℝ => (d : ℝ) * s) (d : ℝ) t := by
    simpa using (hasDerivAt_id t).const_mul (d : ℝ)
  have h2 : HasDerivAt (fun s : ℝ => (d : ℝ) * bump1D ((d : ℝ) * s))
      ((d : ℝ) * (bump1D' ((d : ℝ) * t) * (d : ℝ))) t :=
    ((hasDerivAt_bump1D ((d : ℝ) * t)).comp t h1).const_mul (d : ℝ)
  have hder : (d : ℝ) * (bump1D' ((d : ℝ) * t) * (d : ℝ)) = bumpCoord' d t := by
    unfold bumpCoord'; ring
  rw [hder] at h2
  exact h2

private lemma continuous_bumpCoord (d : ℕ) : Continuous (bumpCoord d) := by
  unfold bumpCoord; exact continuous_const.mul (continuous_bump1D.comp (continuous_const.mul continuous_id))

private lemma continuous_bumpCoord' (d : ℕ) : Continuous (bumpCoord' d) := by
  unfold bumpCoord'; exact continuous_const.mul (continuous_bump1D'.comp (continuous_const.mul continuous_id))

private lemma integral_bumpCoord {d : ℕ} (hd : 1 ≤ d) : ∫ t : ℝ, bumpCoord d t = 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  unfold bumpCoord
  rw [integral_const_mul]
  have hcov : ∫ t : ℝ, bump1D ((d : ℝ) * t) = (d : ℝ)⁻¹ * ∫ s : ℝ, bump1D s := by
    simpa [smul_eq_mul, abs_of_pos hd_pos] using
      Measure.integral_comp_mul_left (g := bump1D) (d : ℝ)
  rw [hcov, integral_bump1D, mul_one, mul_inv_cancel₀ (ne_of_gt hd_pos)]

private lemma integral_abs_bumpCoord'_le {d : ℕ} (hd : 1 ≤ d) :
    ∫ t : ℝ, |bumpCoord' d t| ≤ (15 / 2 : ℝ) * (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have heq : ∀ t : ℝ, |bumpCoord' d t| = (d : ℝ) ^ 2 * |bump1D' ((d : ℝ) * t)| := by
    intro t; unfold bumpCoord'; rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  simp_rw [heq, integral_const_mul]
  have hcov : ∫ t : ℝ, |bump1D' ((d : ℝ) * t)| = (d : ℝ)⁻¹ * ∫ s : ℝ, |bump1D' s| := by
    simpa [smul_eq_mul, abs_of_pos hd_pos] using
      Measure.integral_comp_mul_left (g := fun s => |bump1D' s|) (d : ℝ)
  rw [hcov]
  have hsimp : (d : ℝ) ^ 2 * ((d : ℝ)⁻¹ * ∫ s : ℝ, |bump1D' s|) = (d : ℝ) * ∫ s : ℝ, |bump1D' s| := by
    field_simp [ne_of_gt hd_pos]
  rw [hsimp]
  have := mul_le_mul_of_nonneg_left integral_abs_bump1D'_le (le_of_lt hd_pos)
  linarith

private lemma mollKernel_nonneg (d : ℕ) (ξ : Fin d → ℝ) : 0 ≤ mollKernel d ξ :=
  Finset.prod_nonneg fun _ _ => bumpCoord_nonneg d _

private lemma continuous_mollKernel (d : ℕ) : Continuous (mollKernel d) :=
  continuous_finsetProd _ fun i _ => (continuous_bumpCoord d).comp (continuous_apply i)

private lemma mollKernel_eq_zero_of_one_lt_euclidNorm {d : ℕ} (hd : 1 ≤ d)
    {ξ : Fin d → ℝ} (hξ : 1 < euclidNorm ξ) : mollKernel d ξ = 0 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hex : ∃ i : Fin d, 1 < (d : ℝ) * |ξ i| := by
    by_contra hall
    push Not at hall
    have hsq : ∑ i : Fin d, (ξ i) ^ 2 ≤ 1 := by
      calc ∑ i : Fin d, (ξ i) ^ 2
          ≤ ∑ _i : Fin d, (1 / (d : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ => by
              have hi : |ξ i| ≤ 1 / (d : ℝ) := by
                rw [le_div_iff₀ hd_pos]; linarith [hall i]
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) hi 2
        _ = (d : ℝ) * (1 / (d : ℝ)) ^ 2 := by simp
        _ = 1 / (d : ℝ) := by field_simp [ne_of_gt hd_pos]
        _ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hd) (le_of_lt hd_pos)
    have : euclidNorm ξ ≤ 1 := by
      unfold euclidNorm
      exact Real.sqrt_le_one.mpr hsq
    linarith
  rcases hex with ⟨i, hi⟩
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  unfold bumpCoord
  have habs : 1 < |(d : ℝ) * ξ i| := by rw [abs_mul, abs_of_pos hd_pos]; exact hi
  rw [bump1D_eq_zero_of_one_lt_abs habs, mul_zero]

private lemma hasCompactSupport_mollKernel {d : ℕ} (hd : 1 ≤ d) :
    HasCompactSupport (mollKernel d) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_euclidBall 1) fun ξ hξ => ?_
  by_contra hnot
  have hgt : 1 < euclidNorm ξ := not_le.mp hnot
  exact hξ (mollKernel_eq_zero_of_one_lt_euclidNorm hd hgt)

private lemma integral_mollKernel {d : ℕ} (hd : 1 ≤ d) :
    ∫ ξ : Fin d → ℝ, mollKernel d ξ = 1 := by
  unfold mollKernel
  rw [MeasureTheory.integral_fintype_prod_volume_eq_pow (bumpCoord d), integral_bumpCoord hd, one_pow]

private def smoothFunc {d : ℕ} (R : (Fin d → ℝ) → ℝ) (r : ℝ) (v : Fin d → ℝ) : ℝ :=
  ∫ ξ : Fin d → ℝ, R (v + r • ξ) * mollKernel d ξ

private def smoothGrad {d : ℕ} (R : (Fin d → ℝ) → ℝ) (r : ℝ) (v : Fin d → ℝ) (j : Fin d) : ℝ :=
  -(1 / r) * ∫ ξ : Fin d → ℝ,
    R (v + r • ξ) * (bumpCoord' d (ξ j) * ∏ i ∈ Finset.univ.erase j, bumpCoord d (ξ i))

private lemma integrable_R_mul_mollKernel {d : ℕ} (hd : 1 ≤ d)
    {R : (Fin d → ℝ) → ℝ} (hR_cont : Continuous R) (r : ℝ) (v : Fin d → ℝ) :
    Integrable (fun ξ : Fin d → ℝ => R (v + r • ξ) * mollKernel d ξ) := by
  have hc : Continuous (fun ξ : Fin d → ℝ => R (v + r • ξ) * mollKernel d ξ) :=
    (hR_cont.comp (by fun_prop)).mul (continuous_mollKernel d)
  exact hc.integrable_of_hasCompactSupport (hasCompactSupport_mollKernel hd).mul_left

private lemma smoothFunc_ge {d : ℕ} (hd : 1 ≤ d)
    {R : (Fin d → ℝ) → ℝ} (hR_cont : Continuous R) {φ : ℝ} (hR_lb : ∀ u, φ ≤ R u)
    (r : ℝ) (v : Fin d → ℝ) : φ ≤ smoothFunc R r v := by
  have hint1 : Integrable (fun ξ : Fin d → ℝ => φ * mollKernel d ξ) :=
    ((continuous_mollKernel d).integrable_of_hasCompactSupport (hasCompactSupport_mollKernel hd)).const_mul φ
  have hint2 := integrable_R_mul_mollKernel hd hR_cont r v
  calc φ = φ * ∫ ξ : Fin d → ℝ, mollKernel d ξ := by rw [integral_mollKernel hd, mul_one]
    _ = ∫ ξ : Fin d → ℝ, φ * mollKernel d ξ := (integral_const_mul _ _).symm
    _ ≤ ∫ ξ : Fin d → ℝ, R (v + r • ξ) * mollKernel d ξ :=
        integral_mono hint1 hint2 fun ξ => mul_le_mul_of_nonneg_right (hR_lb _) (mollKernel_nonneg d ξ)

private lemma smoothFunc_convex {d : ℕ} (hd : 1 ≤ d)
    {R : (Fin d → ℝ) → ℝ} (hR_cont : Continuous R) (hR_conv : ConvexOn ℝ Set.univ R) (r : ℝ) :
    ConvexOn ℝ Set.univ (smoothFunc R r) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
  unfold smoothFunc
  have hu := integrable_R_mul_mollKernel hd hR_cont r u
  have hv := integrable_R_mul_mollKernel hd hR_cont r v
  have huv := integrable_R_mul_mollKernel hd hR_cont r (a • u + b • v)
  calc ∫ ξ : Fin d → ℝ, R (a • u + b • v + r • ξ) * mollKernel d ξ
      ≤ ∫ ξ : Fin d → ℝ, (a * (R (u + r • ξ) * mollKernel d ξ) +
            b * (R (v + r • ξ) * mollKernel d ξ)) := by
        refine integral_mono huv ((hu.const_mul a).add (hv.const_mul b)) fun ξ => ?_
        have hcomb : a • u + b • v + r • ξ = a • (u + r • ξ) + b • (v + r • ξ) := by
          rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
        rw [hcomb]
        have hcv := hR_conv.2 (Set.mem_univ (u + r • ξ)) (Set.mem_univ (v + r • ξ)) ha hb hab
        simp only [smul_eq_mul] at hcv
        have := mul_le_mul_of_nonneg_right hcv (mollKernel_nonneg d ξ)
        linarith
    _ = a * (∫ ξ : Fin d → ℝ, R (u + r • ξ) * mollKernel d ξ) +
          b * (∫ ξ : Fin d → ℝ, R (v + r • ξ) * mollKernel d ξ) := by
        rw [integral_add (hu.const_mul a) (hv.const_mul b), integral_const_mul, integral_const_mul]

private lemma continuous_of_euclidLip {d : ℕ} {R : (Fin d → ℝ) → ℝ} {L_lip : ℝ}
    (hR_lip : ∀ u v, |R v - R u| ≤ L_lip * euclidNorm (v - u)) : Continuous R := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.continuousAt_iff.mpr fun ε hε => ?_
  refine ⟨ε / (max L_lip 0 * Real.sqrt (d : ℝ) + 1), by positivity, fun y hy => ?_⟩
  rw [Real.dist_eq]
  have h1 := hR_lip x y
  have h2 : euclidNorm (y - x) ≤ Real.sqrt (d : ℝ) * ‖y - x‖ := euclidNorm_le_sqrt_mul_norm _
  have h3 : ‖y - x‖ < ε / (max L_lip 0 * Real.sqrt (d : ℝ) + 1) := by rwa [dist_eq_norm] at hy
  have h4 : L_lip * euclidNorm (y - x) ≤ max L_lip 0 * (Real.sqrt (d : ℝ) * ‖y - x‖) := by
    calc L_lip * euclidNorm (y - x)
        ≤ max L_lip 0 * euclidNorm (y - x) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (euclidNorm_nonneg _)
      _ ≤ max L_lip 0 * (Real.sqrt (d : ℝ) * ‖y - x‖) :=
          mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
  have hden : 0 < max L_lip 0 * Real.sqrt (d : ℝ) + 1 := by positivity
  have h5 : (max L_lip 0 * Real.sqrt (d : ℝ)) * ‖y - x‖ < ε := by
    calc (max L_lip 0 * Real.sqrt (d : ℝ)) * ‖y - x‖
        ≤ (max L_lip 0 * Real.sqrt (d : ℝ) + 1) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (max L_lip 0 * Real.sqrt (d : ℝ) + 1) * (ε / (max L_lip 0 * Real.sqrt (d : ℝ) + 1)) :=
          mul_lt_mul_of_pos_left h3 hden
      _ = ε := mul_div_cancel₀ _ (ne_of_gt hden)
  linarith

private lemma smoothFunc_lip {d : ℕ} (hd : 1 ≤ d)
    {R : (Fin d → ℝ) → ℝ} {L_lip : ℝ}
    (hR_lip : ∀ u v, |R v - R u| ≤ L_lip * euclidNorm (v - u)) (r : ℝ) (u v : Fin d → ℝ) :
    |smoothFunc R r v - smoothFunc R r u| ≤ L_lip * euclidNorm (v - u) := by
  have hR_cont : Continuous R := continuous_of_euclidLip hR_lip
  have hu := integrable_R_mul_mollKernel hd hR_cont r u
  have hv := integrable_R_mul_mollKernel hd hR_cont r v
  have hint_m : Integrable (fun ξ : Fin d → ℝ => (L_lip * euclidNorm (v - u)) * mollKernel d ξ) :=
    ((continuous_mollKernel d).integrable_of_hasCompactSupport (hasCompactSupport_mollKernel hd)).const_mul _
  unfold smoothFunc
  rw [← integral_sub hv hu]
  calc |∫ ξ : Fin d → ℝ, (R (v + r • ξ) * mollKernel d ξ - R (u + r • ξ) * mollKernel d ξ)|
      ≤ ∫ ξ : Fin d → ℝ, |R (v + r • ξ) * mollKernel d ξ - R (u + r • ξ) * mollKernel d ξ| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ξ : Fin d → ℝ, (L_lip * euclidNorm (v - u)) * mollKernel d ξ := by
        refine integral_mono (hv.sub hu).abs hint_m fun ξ => ?_
        rw [← sub_mul, abs_mul, abs_of_nonneg (mollKernel_nonneg d ξ)]
        have hsub : (v + r • ξ) - (u + r • ξ) = v - u := by abel
        have hlip := hR_lip (u + r • ξ) (v + r • ξ)
        rw [hsub] at hlip
        exact mul_le_mul_of_nonneg_right hlip (mollKernel_nonneg d ξ)
    _ = L_lip * euclidNorm (v - u) := by
        rw [integral_const_mul, integral_mollKernel hd, mul_one]

private lemma smoothFunc_zero_le {d : ℕ} (hd : 1 ≤ d)
    {R : (Fin d → ℝ) → ℝ} (hR_cont : Continuous R) {L_lip : ℝ} (hL : 0 ≤ L_lip)
    (hR_lip : ∀ u v, |R v - R u| ≤ L_lip * euclidNorm (v - u))
    {r : ℝ} (hr : 0 < r) :
    smoothFunc R r 0 ≤ R 0 + L_lip * r := by
  have hint1 := integrable_R_mul_mollKernel hd hR_cont r 0
  have hint2 : Integrable (fun ξ : Fin d → ℝ => (R 0 + L_lip * r) * mollKernel d ξ) :=
    ((continuous_mollKernel d).integrable_of_hasCompactSupport (hasCompactSupport_mollKernel hd)).const_mul _
  calc smoothFunc R r 0
      ≤ ∫ ξ : Fin d → ℝ, (R 0 + L_lip * r) * mollKernel d ξ := by
        refine integral_mono hint1 hint2 fun ξ => ?_
        by_cases hξ : euclidNorm ξ ≤ 1
        · have h1 := (le_abs_self _).trans (hR_lip 0 (0 + r • ξ))
          rw [add_sub_cancel_left, euclidNorm_smul, abs_of_pos hr] at h1
          have h2 : L_lip * (r * euclidNorm ξ) ≤ L_lip * r := by
            have : r * euclidNorm ξ ≤ r * 1 := mul_le_mul_of_nonneg_left hξ (le_of_lt hr)
            nlinarith
          exact mul_le_mul_of_nonneg_right (by linarith) (mollKernel_nonneg d ξ)
        · rw [mollKernel_eq_zero_of_one_lt_euclidNorm hd (not_le.mp hξ), mul_zero, mul_zero]
    _ = R 0 + L_lip * r := by rw [integral_const_mul, integral_mollKernel hd, mul_one]

private lemma smoothFunc_eq_change_var {d : ℕ} (R : (Fin d → ℝ) → ℝ) {r : ℝ} (hr : 0 < r)
    (v : Fin d → ℝ) :
    smoothFunc R r v =
      (r ^ d)⁻¹ * ∫ y : Fin d → ℝ, R y * mollKernel d (r⁻¹ • (y - v)) := by
  unfold smoothFunc
  have h1 : (fun ξ : Fin d → ℝ => R (v + r • ξ) * mollKernel d ξ) =
      (fun x : Fin d → ℝ => (fun y : Fin d → ℝ => R y * mollKernel d (r⁻¹ • (y - v))) (v + x)) ∘
        (fun ξ : Fin d → ℝ => r • ξ) := by
    ext ξ
    simp only [Function.comp_apply, add_sub_cancel_left, inv_smul_smul₀ (ne_of_gt hr)]
  rw [h1]
  have hsmul := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Fin d → ℝ)))
    (fun x : Fin d → ℝ => R (v + x) * mollKernel d (r⁻¹ • (v + x - v))) r (hR := le_of_lt hr)
  simp only [Module.finrank_fin_fun, smul_eq_mul] at hsmul
  change ∫ ξ : Fin d → ℝ,
      (fun x : Fin d → ℝ => R (v + x) * mollKernel d (r⁻¹ • (v + x - v))) (r • ξ) = _
  rw [hsmul, MeasureTheory.integral_add_left_eq_self (fun y : Fin d → ℝ => R y * mollKernel d (r⁻¹ • (y - v))) v]

private lemma hasDerivAt_smoothFunc_line {d : ℕ} (hd : 1 ≤ d)
    {R : (Fin d → ℝ) → ℝ} (hR_cont : Continuous R) {r : ℝ} (hr : 0 < r)
    (v δ : Fin d → ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => smoothFunc R r (v + t • δ))
      (euclidDot (smoothGrad R r (v + t₀ • δ)) δ) t₀ := by
  have hrew : (fun t : ℝ => smoothFunc R r (v + t • δ)) =
      fun t : ℝ => (r ^ d)⁻¹ * ∫ y : Fin d → ℝ,
        R y * mollKernel d (r⁻¹ • (y - (v + t • δ))) := by
    ext t; exact smoothFunc_eq_change_var R hr (v + t • δ)
  rw [hrew]
  let F : ℝ → (Fin d → ℝ) → ℝ := fun t y =>
    R y * ∏ i : Fin d, bumpCoord d (r⁻¹ * (y i - (v i + t * δ i)))
  let F' : ℝ → (Fin d → ℝ) → ℝ := fun t y =>
    R y * ∑ j : Fin d, (-(δ j / r)) * bumpCoord' d (r⁻¹ * (y j - (v j + t * δ j))) *
      ∏ i ∈ Finset.univ.erase j, bumpCoord d (r⁻¹ * (y i - (v i + t * δ i)))
  have hF_eq : ∀ t y, R y * mollKernel d (r⁻¹ • (y - (v + t • δ))) = F t y := by
    intro t y; simp [F, mollKernel, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
  simp_rw [hF_eq]
  set Rbox : ℝ := ‖v‖ + (|t₀| + 1) * ‖δ‖ + r + 1
  let K : Set (Fin d → ℝ) := Metric.closedBall (0 : Fin d → ℝ) Rbox
  have hK_comp : IsCompact K := isCompact_closedBall 0 Rbox
  have hK_meas : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  have hR_bdd : ∃ M_R : ℝ, 0 ≤ M_R ∧ ∀ y ∈ K, |R y| ≤ M_R := by
    obtain ⟨M_R, hM⟩ := hK_comp.exists_bound_of_continuousOn hR_cont.continuousOn
    refine ⟨max M_R 0, le_max_right _ _, fun y hy => ?_⟩
    have h1 : |R y| ≤ M_R := by simpa [Real.norm_eq_abs] using hM y hy
    exact h1.trans (le_max_left _ _)
  rcases hR_bdd with ⟨M_R, hMR_nn, hMR⟩
  have hsupp : ∀ t ∈ Set.Ioo (t₀ - 1) (t₀ + 1), ∀ y : Fin d → ℝ, y ∉ K →
      ∃ i : Fin d, 1 < (d : ℝ) * |r⁻¹ * (y i - (v i + t * δ i))| := by
    intro t ht y hy
    simp only [K, Metric.mem_closedBall, dist_zero_right, not_le] at hy
    have hgt : Rbox < ‖y‖ := hy
    have hex : ∃ i : Fin d, Rbox < |y i| := by
      by_contra hall; push Not at hall
      have : ‖y‖ ≤ Rbox := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => by
        simpa [Real.norm_eq_abs] using hall i
      linarith
    rcases hex with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    have hvi : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
    have hδi : |δ i| ≤ ‖δ‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm δ i
    have ht_abs : |t| ≤ |t₀| + 1 := by
      have : t - t₀ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hsub : |t - t₀| ≤ 1 := le_of_lt (abs_lt.mpr this)
      calc |t| = |(t - t₀) + t₀| := by ring_nf
        _ ≤ |t - t₀| + |t₀| := abs_add_le _ _
        _ ≤ 1 + |t₀| := by linarith
        _ = |t₀| + 1 := add_comm _ _
    have hvt : |v i + t * δ i| ≤ ‖v‖ + (|t₀| + 1) * ‖δ‖ := by
      calc |v i + t * δ i| ≤ |v i| + |t * δ i| := abs_add_le _ _
        _ = |v i| + |t| * |δ i| := by rw [abs_mul]
        _ ≤ ‖v‖ + (|t₀| + 1) * ‖δ‖ := by gcongr
    have hdiff : r < |y i - (v i + t * δ i)| := by
      have := abs_sub_abs_le_abs_sub (y i) (v i + t * δ i)
      linarith
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    rw [abs_mul, abs_of_pos (inv_pos.mpr hr)]
    have hstep : 1 < r⁻¹ * |y i - (v i + t * δ i)| := by
      rwa [inv_mul_eq_div, one_lt_div hr]
    nlinarith
  set C_bd : ℝ := M_R * (d : ℝ) * (‖δ‖ / r) * ((d : ℝ) ^ 2 * (15 / 4 : ℝ)) * (d : ℝ) ^ (d - 1)
  let bound : (Fin d → ℝ) → ℝ := Set.indicator K (fun _ => C_bd)
  have hbound_int : Integrable bound :=
    (integrableOn_const (by exact hK_comp.measure_lt_top.ne)).integrable_indicator hK_meas
  have hF_diff : ∀ y : Fin d → ℝ, ∀ t ∈ Set.Ioo (t₀ - 1) (t₀ + 1),
      HasDerivAt (fun s => F s y) (F' t y) t := by
    intro y t _
    have hcomp : ∀ i : Fin d,
        HasDerivAt (fun s : ℝ => bumpCoord d (r⁻¹ * (y i - (v i + s * δ i))))
          ((-(δ i / r)) * bumpCoord' d (r⁻¹ * (y i - (v i + t * δ i)))) t := by
      intro i
      have h1 : HasDerivAt (fun s : ℝ => v i + s * δ i) (δ i) t := by
        simpa using ((hasDerivAt_id t).mul_const (δ i)).const_add (v i)
      have h2 : HasDerivAt (fun s : ℝ => r⁻¹ * (y i - (v i + s * δ i))) (-(δ i / r)) t := by
        have h2a := (h1.const_sub (y i)).const_mul r⁻¹
        have hval : r⁻¹ * -δ i = -(δ i / r) := by ring
        rw [hval] at h2a
        exact h2a
      have hc := HasDerivAt.comp (h₂ := bumpCoord d) t
        (hasDerivAt_bumpCoord d (r⁻¹ * (y i - (v i + t * δ i)))) h2
      have hcomm : bumpCoord' d (r⁻¹ * (y i - (v i + t * δ i))) * -(δ i / r) =
          -(δ i / r) * bumpCoord' d (r⁻¹ * (y i - (v i + t * δ i))) := mul_comm _ _
      rw [hcomm] at hc
      exact hc
    have hp := HasDerivAt.finsetProd (u := (Finset.univ : Finset (Fin d)))
      (f := fun i s => bumpCoord d (r⁻¹ * (y i - (v i + s * δ i))))
      (fun i _ => hcomp i)
    have hp' : HasDerivAt
        (fun s : ℝ => ∏ i : Fin d, bumpCoord d (r⁻¹ * (y i - (v i + s * δ i))))
        (∑ j : Fin d, (-(δ j / r)) * bumpCoord' d (r⁻¹ * (y j - (v j + t * δ j))) *
          ∏ i ∈ Finset.univ.erase j, bumpCoord d (r⁻¹ * (y i - (v i + t * δ i)))) t := by
      have hfun : (∏ i : Fin d, fun s : ℝ => bumpCoord d (r⁻¹ * (y i - (v i + s * δ i)))) =
          (fun s : ℝ => ∏ i : Fin d, bumpCoord d (r⁻¹ * (y i - (v i + s * δ i)))) := by
        ext s; simp [Finset.prod_apply]
      rw [hfun] at hp
      simp only [smul_eq_mul] at hp
      have hder : (∑ i : Fin d,
          (∏ j ∈ Finset.univ.erase i, bumpCoord d (r⁻¹ * (y j - (v j + t * δ j)))) *
            ((-(δ i / r)) * bumpCoord' d (r⁻¹ * (y i - (v i + t * δ i))))) =
          (∑ j : Fin d, (-(δ j / r)) * bumpCoord' d (r⁻¹ * (y j - (v j + t * δ j))) *
            ∏ i ∈ Finset.univ.erase j, bumpCoord d (r⁻¹ * (y i - (v i + t * δ i)))) :=
        Finset.sum_congr rfl fun j _ => by ring
      rwa [hder] at hp
    exact hp'.const_mul (R y)
  have hF'_le : ∀ y : Fin d → ℝ, ∀ t ∈ Set.Ioo (t₀ - 1) (t₀ + 1), ‖F' t y‖ ≤ bound y := by
    intro y t ht
    rw [Real.norm_eq_abs]
    by_cases hyK : y ∈ K
    · rw [show bound y = C_bd by simp [bound, hyK]]
      simp only [F', abs_mul]
      have hsum : |∑ j : Fin d, (-(δ j / r)) * bumpCoord' d (r⁻¹ * (y j - (v j + t * δ j))) *
          ∏ i ∈ Finset.univ.erase j, bumpCoord d (r⁻¹ * (y i - (v i + t * δ i)))| ≤
          (d : ℝ) * ((‖δ‖ / r) * ((d : ℝ) ^ 2 * (15 / 4 : ℝ)) * (d : ℝ) ^ (d - 1)) := by
        calc |∑ j : Fin d, _|
            ≤ ∑ j : Fin d, |(-(δ j / r)) * bumpCoord' d (r⁻¹ * (y j - (v j + t * δ j))) *
                ∏ i ∈ Finset.univ.erase j, bumpCoord d (r⁻¹ * (y i - (v i + t * δ i)))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin d, ((‖δ‖ / r) * ((d : ℝ) ^ 2 * (15 / 4 : ℝ)) * (d : ℝ) ^ (d - 1)) := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul, abs_mul, abs_neg, abs_div, abs_of_pos hr,
                abs_of_nonneg (Finset.prod_nonneg fun _ _ => bumpCoord_nonneg d _)]
              have hδj : |δ j| / r ≤ ‖δ‖ / r :=
                div_le_div_of_nonneg_right (by simpa [Real.norm_eq_abs] using norm_le_pi_norm δ j) (le_of_lt hr)
              have hb' : |bumpCoord' d (r⁻¹ * (y j - (v j + t * δ j)))| ≤ (d : ℝ) ^ 2 * (15 / 4 : ℝ) := by
                unfold bumpCoord'
                rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
                exact mul_le_mul_of_nonneg_left (abs_bump1D'_le _) (sq_nonneg _)
              have hpr : ∏ i ∈ Finset.univ.erase j, bumpCoord d (r⁻¹ * (y i - (v i + t * δ i))) ≤
                  (d : ℝ) ^ (d - 1) := by
                calc ∏ i ∈ Finset.univ.erase j, bumpCoord d (r⁻¹ * (y i - (v i + t * δ i)))
                    ≤ ∏ _i ∈ Finset.univ.erase j, (d : ℝ) :=
                      prod_le_prod_of_nonneg _ (fun _ _ => bumpCoord_nonneg d _) fun i _ => by
                        unfold bumpCoord
                        have := mul_le_mul_of_nonneg_left
                          (bump1D_le_one ((d : ℝ) * (r⁻¹ * (y i - (v i + t * δ i)))))
                          (Nat.cast_nonneg d)
                        linarith
                  _ = (d : ℝ) ^ (d - 1) := by
                      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
                        Finset.card_univ, Fintype.card_fin]
              have hmul1 : |δ j| / r * |bumpCoord' d (r⁻¹ * (y j - (v j + t * δ j)))| ≤
                  (‖δ‖ / r) * ((d : ℝ) ^ 2 * (15 / 4 : ℝ)) :=
                mul_le_mul hδj hb' (abs_nonneg _) (by positivity)
              exact mul_le_mul hmul1 hpr (Finset.prod_nonneg fun _ _ => bumpCoord_nonneg d _) (by positivity)
          _ = (d : ℝ) * ((‖δ‖ / r) * ((d : ℝ) ^ 2 * (15 / 4 : ℝ)) * (d : ℝ) ^ (d - 1)) := by simp
      calc |R y| * |∑ j : Fin d, _|
          ≤ M_R * ((d : ℝ) * ((‖δ‖ / r) * ((d : ℝ) ^ 2 * (15 / 4 : ℝ)) * (d : ℝ) ^ (d - 1))) :=
            mul_le_mul (hMR y hyK) hsum (abs_nonneg _) hMR_nn
        _ = C_bd := by ring
    · rw [show bound y = 0 by simp [bound, hyK]]
      rcases hsupp t ht y hyK with ⟨i₀, hi₀⟩
      have hzero_i0 : bumpCoord d (r⁻¹ * (y i₀ - (v i₀ + t * δ i₀))) = 0 := by
        unfold bumpCoord
        have habs : 1 < |(d : ℝ) * (r⁻¹ * (y i₀ - (v i₀ + t * δ i₀)))| := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]; exact hi₀
        rw [bump1D_eq_zero_of_one_lt_abs habs, mul_zero]
      have hzero_i0' : bumpCoord' d (r⁻¹ * (y i₀ - (v i₀ + t * δ i₀))) = 0 := by
        unfold bumpCoord'
        have habs : 1 < |(d : ℝ) * (r⁻¹ * (y i₀ - (v i₀ + t * δ i₀)))| := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]; exact hi₀
        rw [bump1D'_eq_zero_of_one_lt_abs habs, mul_zero]
      have hF'0 : F' t y = 0 := by
        simp only [F']
        have hsum0 : ∑ j : Fin d, (-(δ j / r)) * bumpCoord' d (r⁻¹ * (y j - (v j + t * δ j))) *
            ∏ i ∈ Finset.univ.erase j, bumpCoord d (r⁻¹ * (y i - (v i + t * δ i))) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          by_cases hj : j = i₀
          · subst hj; rw [hzero_i0', mul_zero, zero_mul]
          · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hj, Finset.mem_univ _⟩) hzero_i0,
              mul_zero]
        rw [hsum0, mul_zero]
      simp [hF'0]
  have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (F t) volume := fun t =>
    (hR_cont.mul (continuous_finsetProd _ fun i _ =>
      (continuous_bumpCoord d).comp
        (continuous_const.mul ((continuous_apply i).sub continuous_const)))).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' t₀) volume :=
    (hR_cont.mul (continuous_finsetSum _ fun j _ =>
      (continuous_const.mul ((continuous_bumpCoord' d).comp
        (continuous_const.mul ((continuous_apply j).sub continuous_const)))).mul
        (continuous_finsetProd _ fun i _ =>
          (continuous_bumpCoord d).comp
            (continuous_const.mul ((continuous_apply i).sub continuous_const))))).aestronglyMeasurable
  have hF_int : Integrable (F t₀) volume := by
    have hcomp_eq : F t₀ = fun y => R y * mollKernel d (r⁻¹ • (y - (v + t₀ • δ))) := by
      ext y; exact (hF_eq t₀ y).symm
    rw [hcomp_eq]
    have hcont : Continuous (fun y : Fin d → ℝ => R y * mollKernel d (r⁻¹ • (y - (v + t₀ • δ)))) :=
      hR_cont.mul ((continuous_mollKernel d).comp (by fun_prop))
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact hK_comp fun y hy => ?_
    by_contra hyK
    apply hy
    change R y * mollKernel d (r⁻¹ • (y - (v + t₀ • δ))) = 0
    rw [hF_eq t₀ y]
    rcases hsupp t₀ ⟨by linarith, by linarith⟩ y hyK with ⟨i₀, hi₀⟩
    have hzero_i0 : bumpCoord d (r⁻¹ * (y i₀ - (v i₀ + t₀ * δ i₀))) = 0 := by
      unfold bumpCoord
      have habs : 1 < |(d : ℝ) * (r⁻¹ * (y i₀ - (v i₀ + t₀ * δ i₀)))| := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]; exact hi₀
      rw [bump1D_eq_zero_of_one_lt_abs habs, mul_zero]
    have hp0 : ∏ i : Fin d, bumpCoord d (r⁻¹ * (y i - (v i + t₀ * δ i))) = 0 :=
      Finset.prod_eq_zero (f := fun i => bumpCoord d (r⁻¹ * (y i - (v i + t₀ * δ i))))
        (Finset.mem_univ i₀) hzero_i0
    simp [F, hp0]
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by linarith : t₀ - 1 < t₀) (by linarith : t₀ < t₀ + 1))
    (Filter.Eventually.of_forall hF_meas)
    hF_int hF'_meas
    (Filter.Eventually.of_forall hF'_le)
    hbound_int
    (Filter.Eventually.of_forall hF_diff)).2.const_mul (r ^ d)⁻¹
  convert hmain using 1
  set w := v + t₀ • δ
  have hF'w : ∀ y : Fin d → ℝ, F' t₀ y =
      ∑ j : Fin d, (-(δ j / r)) *
        (R y * (bumpCoord' d (r⁻¹ * (y j - w j)) *
          ∏ i ∈ Finset.univ.erase j, bumpCoord d (r⁻¹ * (y i - w i)))) := by
    intro y
    simp only [F', w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hF'w]
  have hint_j : ∀ j : Fin d,
      Integrable (fun y : Fin d → ℝ =>
        (-(δ j / r)) * (R y * (bumpCoord' d (r⁻¹ * (y j - w j)) *
          ∏ i ∈ Finset.univ.erase j, bumpCoord d (r⁻¹ * (y i - w i))))) := by
    intro j
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact continuous_const.mul (hR_cont.mul
        (((continuous_bumpCoord' d).comp (continuous_const.mul ((continuous_apply j).sub continuous_const))).mul
          (continuous_finsetProd _ fun i _ =>
            (continuous_bumpCoord d).comp (continuous_const.mul ((continuous_apply i).sub continuous_const)))))
    · refine HasCompactSupport.of_support_subset_isCompact hK_comp fun y hy => ?_
      by_contra hyK
      apply hy
      rcases hsupp t₀ ⟨by linarith, by linarith⟩ y hyK with ⟨i₀, hi₀⟩
      have hw_eq : ∀ i, w i = v i + t₀ * δ i := fun i => by simp [w]
      have habs : 1 < |(d : ℝ) * (r⁻¹ * (y i₀ - w i₀))| := by
        rw [hw_eq, abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]; exact hi₀
      by_cases hj : j = i₀
      · subst hj
        have h0 : bumpCoord' d (r⁻¹ * (y j - w j)) = 0 := by
          unfold bumpCoord'; rw [bump1D'_eq_zero_of_one_lt_abs habs, mul_zero]
        simp [h0]
      · have h0 : bumpCoord d (r⁻¹ * (y i₀ - w i₀)) = 0 := by
          unfold bumpCoord; rw [bump1D_eq_zero_of_one_lt_abs habs, mul_zero]
        have hp0 : ∏ i ∈ Finset.univ.erase j, bumpCoord d (r⁻¹ * (y i - w i)) = 0 :=
          Finset.prod_eq_zero (f := fun i => bumpCoord d (r⁻¹ * (y i - w i)))
            (Finset.mem_erase.mpr ⟨Ne.symm hj, Finset.mem_univ _⟩) h0
        simp [hp0]
  rw [MeasureTheory.integral_finsetSum _ fun j _ => hint_j j, Finset.mul_sum]
  unfold euclidDot smoothGrad
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  have hcov : ∫ ξ : Fin d → ℝ,
      R (w + r • ξ) * (bumpCoord' d (ξ j) * ∏ i ∈ Finset.univ.erase j, bumpCoord d (ξ i)) =
      (r ^ d)⁻¹ * ∫ y : Fin d → ℝ,
        R y * (bumpCoord' d (r⁻¹ * (y j - w j)) *
          ∏ i ∈ Finset.univ.erase j, bumpCoord d (r⁻¹ * (y i - w i))) := by
    let G : (Fin d → ℝ) → ℝ := fun y =>
      R y * (bumpCoord' d (r⁻¹ * (y j - w j)) *
        ∏ i ∈ Finset.univ.erase j, bumpCoord d (r⁻¹ * (y i - w i)))
    have hG : ∀ ξ : Fin d → ℝ,
        R (w + r • ξ) * (bumpCoord' d (ξ j) * ∏ i ∈ Finset.univ.erase j, bumpCoord d (ξ i)) =
        G (w + r • ξ) := by
      intro ξ
      simp only [G, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left,
        inv_mul_cancel_left₀ (ne_of_gt hr)]
    simp_rw [hG]
    have hsmul := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Fin d → ℝ)))
      (fun x : Fin d → ℝ => G (w + x)) r (hR := le_of_lt hr)
    simp only [Module.finrank_fin_fun, smul_eq_mul] at hsmul
    rw [hsmul, MeasureTheory.integral_add_left_eq_self G w]
  rw [hcov]
  ring

private lemma euclidNorm_smoothGrad_sub_le {d : ℕ} (hd : 1 ≤ d)
    {R : (Fin d → ℝ) → ℝ} (hR_cont : Continuous R) {L_lip : ℝ} (hL : 0 ≤ L_lip)
    (hR_lip : ∀ u v, |R v - R u| ≤ L_lip * euclidNorm (v - u))
    {r : ℝ} (hr : 0 < r) (u v : Fin d → ℝ) :
    euclidNorm (smoothGrad R r v - smoothGrad R r u) ≤
      ((15 / 2 : ℝ) * (d : ℝ) ^ 2 * L_lip / r) * euclidNorm (v - u) := by
  have hcoord : ∀ j : Fin d,
      |smoothGrad R r v j - smoothGrad R r u j| ≤
        ((15 / 2 : ℝ) * (d : ℝ) * L_lip / r) * euclidNorm (v - u) := by
    intro j
    let K_j : (Fin d → ℝ) → ℝ := fun ξ =>
      bumpCoord' d (ξ j) * ∏ i ∈ Finset.univ.erase j, bumpCoord d (ξ i)
    have hK_supp : HasCompactSupport K_j := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_euclidBall 1) fun ξ hξ => ?_
      by_contra hnot
      apply hξ
      have hgt : 1 < euclidNorm ξ := not_le.mp hnot
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
      have hex : ∃ i : Fin d, 1 < (d : ℝ) * |ξ i| := by
        by_contra hall; push Not at hall
        have hsq : ∑ i : Fin d, (ξ i) ^ 2 ≤ 1 := by
          calc ∑ i : Fin d, (ξ i) ^ 2
              ≤ ∑ _i : Fin d, (1 / (d : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ => by
                  have hi : |ξ i| ≤ 1 / (d : ℝ) := by rw [le_div_iff₀ hd_pos]; linarith [hall i]
                  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hi 2
            _ = 1 / (d : ℝ) := by simp; field_simp [ne_of_gt hd_pos]
            _ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hd) (le_of_lt hd_pos)
        exact absurd (Real.sqrt_le_one.mpr hsq) (not_le.mpr hgt)
      rcases hex with ⟨i₀, hi₀⟩
      have habs : 1 < |(d : ℝ) * ξ i₀| := by rw [abs_mul, abs_of_pos hd_pos]; exact hi₀
      by_cases hj : j = i₀
      · subst hj; simp [K_j, bumpCoord', bump1D'_eq_zero_of_one_lt_abs habs]
      · have h0 : bumpCoord d (ξ i₀) = 0 := by
          unfold bumpCoord; rw [bump1D_eq_zero_of_one_lt_abs habs, mul_zero]
        have hp0 : ∏ i ∈ Finset.univ.erase j, bumpCoord d (ξ i) = 0 :=
          Finset.prod_eq_zero (f := fun i => bumpCoord d (ξ i))
            (Finset.mem_erase.mpr ⟨Ne.symm hj, Finset.mem_univ _⟩) h0
        simp [K_j, hp0]
    have hK_cont : Continuous K_j :=
      ((continuous_bumpCoord' d).comp (continuous_apply j)).mul
        (continuous_finsetProd _ fun i _ => (continuous_bumpCoord d).comp (continuous_apply i))
    have hint_u : Integrable (fun ξ : Fin d → ℝ => R (u + r • ξ) * K_j ξ) := by
      have hc : Continuous (fun ξ : Fin d → ℝ => R (u + r • ξ) * K_j ξ) :=
        (hR_cont.comp (by fun_prop)).mul hK_cont
      exact hc.integrable_of_hasCompactSupport hK_supp.mul_left
    have hint_v : Integrable (fun ξ : Fin d → ℝ => R (v + r • ξ) * K_j ξ) := by
      have hc : Continuous (fun ξ : Fin d → ℝ => R (v + r • ξ) * K_j ξ) :=
        (hR_cont.comp (by fun_prop)).mul hK_cont
      exact hc.integrable_of_hasCompactSupport hK_supp.mul_left
    have hint_absK : Integrable (fun ξ => |K_j ξ|) :=
      hK_cont.abs.integrable_of_hasCompactSupport hK_supp.abs
    have h_int_absK : ∫ ξ : Fin d → ℝ, |K_j ξ| ≤ (15 / 2 : ℝ) * (d : ℝ) := by
      let f : (i : Fin d) → ℝ → ℝ := fun i t => if i = j then |bumpCoord' d t| else bumpCoord d t
      have heq : ∀ ξ : Fin d → ℝ, |K_j ξ| = ∏ i : Fin d, f i (ξ i) := by
        intro ξ
        simp only [K_j, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun _ _ => bumpCoord_nonneg d _)]
        rw [← Finset.mul_prod_erase Finset.univ (fun i => f i (ξ i)) (Finset.mem_univ j)]
        simp only [f, ↓reduceIte]
        congr 1
        refine Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
      simp_rw [heq]
      rw [MeasureTheory.integral_fintype_prod_volume_eq_prod f]
      rw [← Finset.mul_prod_erase Finset.univ (fun i => ∫ t : ℝ, f i t) (Finset.mem_univ j)]
      have hprod1 : ∏ i ∈ Finset.univ.erase j, ∫ t : ℝ, f i t = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        simp only [f, ite_eq_right (Finset.ne_of_mem_erase hi)]
        exact integral_bumpCoord hd
      rw [hprod1, mul_one]
      simp only [f, ↓reduceIte]
      exact integral_abs_bumpCoord'_le hd
    unfold smoothGrad
    rw [← mul_sub, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hr), ← integral_sub hint_v hint_u]
    have hbound_int : |∫ ξ : Fin d → ℝ, (R (v + r • ξ) * K_j ξ - R (u + r • ξ) * K_j ξ)| ≤
        (L_lip * euclidNorm (v - u)) * ((15 / 2 : ℝ) * (d : ℝ)) := by
      calc |∫ ξ, (R (v + r • ξ) * K_j ξ - R (u + r • ξ) * K_j ξ)|
          ≤ ∫ ξ, |R (v + r • ξ) * K_j ξ - R (u + r • ξ) * K_j ξ| := abs_integral_le_integral_abs
        _ ≤ ∫ ξ, (L_lip * euclidNorm (v - u)) * |K_j ξ| := by
            refine integral_mono (hint_v.sub hint_u).abs (hint_absK.const_mul _) fun ξ => ?_
            rw [← sub_mul, abs_mul]
            have hsub : (v + r • ξ) - (u + r • ξ) = v - u := by abel
            have hl := hR_lip (u + r • ξ) (v + r • ξ)
            rw [hsub] at hl
            exact mul_le_mul_of_nonneg_right hl (abs_nonneg _)
        _ = (L_lip * euclidNorm (v - u)) * ∫ ξ, |K_j ξ| := integral_const_mul _ _
        _ ≤ (L_lip * euclidNorm (v - u)) * ((15 / 2 : ℝ) * (d : ℝ)) :=
            mul_le_mul_of_nonneg_left h_int_absK (mul_nonneg hL (euclidNorm_nonneg _))
    calc (1 / r) * |∫ ξ, (R (v + r • ξ) * K_j ξ - R (u + r • ξ) * K_j ξ)|
        ≤ (1 / r) * ((L_lip * euclidNorm (v - u)) * ((15 / 2 : ℝ) * (d : ℝ))) :=
          mul_le_mul_of_nonneg_left hbound_int (le_of_lt (one_div_pos.mpr hr))
      _ = ((15 / 2 : ℝ) * (d : ℝ) * L_lip / r) * euclidNorm (v - u) := by ring
  have hnn_rhs : 0 ≤ ((15 / 2 : ℝ) * (d : ℝ) * L_lip / r) * euclidNorm (v - u) :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg d)) hL) (le_of_lt hr))
      (euclidNorm_nonneg _)
  have hnorm : ‖smoothGrad R r v - smoothGrad R r u‖ ≤
      ((15 / 2 : ℝ) * (d : ℝ) * L_lip / r) * euclidNorm (v - u) := by
    refine (pi_norm_le_iff_of_nonneg hnn_rhs).mpr fun j => ?_
    simpa [Real.norm_eq_abs, Pi.sub_apply] using hcoord j
  have hsqrt_le : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  calc euclidNorm (smoothGrad R r v - smoothGrad R r u)
      ≤ Real.sqrt (d : ℝ) * ‖smoothGrad R r v - smoothGrad R r u‖ := euclidNorm_le_sqrt_mul_norm _
    _ ≤ (d : ℝ) * (((15 / 2 : ℝ) * (d : ℝ) * L_lip / r) * euclidNorm (v - u)) :=
        mul_le_mul hsqrt_le hnorm (norm_nonneg _) (Nat.cast_nonneg d)
    _ = ((15 / 2 : ℝ) * (d : ℝ) ^ 2 * L_lip / r) * euclidNorm (v - u) := by ring

private lemma smoothFunc_taylor_le {d : ℕ} (hd : 1 ≤ d)
    {R : (Fin d → ℝ) → ℝ} (hR_cont : Continuous R) {L_lip : ℝ} (hL : 0 ≤ L_lip)
    (hR_lip : ∀ u v, |R v - R u| ≤ L_lip * euclidNorm (v - u))
    {r : ℝ} (hr : 0 < r) (v δ : Fin d → ℝ) :
    smoothFunc R r (v + δ) - smoothFunc R r v ≤
      euclidDot (smoothGrad R r v) δ +
        ((15 / 2 : ℝ) * (d : ℝ) ^ 2 * L_lip / r) * (euclidNorm δ) ^ 2 := by
  let f : ℝ → ℝ := fun t => smoothFunc R r (v + t • δ)
  have hf_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt f (euclidDot (smoothGrad R r (v + t • δ)) δ) t := fun t _ =>
    hasDerivAt_smoothFunc_line hd hR_cont hr v δ t
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := fun t _ =>
    (hasDerivAt_smoothFunc_line hd hR_cont hr v δ t).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f _ (by norm_num : (0 : ℝ) < 1) hf_cont hf_deriv
  have hdiff : smoothFunc R r (v + δ) - smoothFunc R r v =
      euclidDot (smoothGrad R r (v + c • δ)) δ := by
    have : (f 1 - f 0) / (1 - 0) = smoothFunc R r (v + δ) - smoothFunc R r v := by
      simp [f]
    linarith
  rw [hdiff]
  have hsplit : euclidDot (smoothGrad R r (v + c • δ)) δ =
      euclidDot (smoothGrad R r v) δ + euclidDot (smoothGrad R r (v + c • δ) - smoothGrad R r v) δ := by
    rw [euclidDot_sub_left]; ring
  rw [hsplit]
  have hcs := (le_abs_self _).trans (abs_euclidDot_le (smoothGrad R r (v + c • δ) - smoothGrad R r v) δ)
  have hglip := euclidNorm_smoothGrad_sub_le hd hR_cont hL hR_lip hr v (v + c • δ)
  rw [add_sub_cancel_left, euclidNorm_smul, abs_of_pos hc.1] at hglip
  have hK_nn : 0 ≤ (15 / 2 : ℝ) * (d : ℝ) ^ 2 * L_lip / r := by positivity
  have hglip2 : euclidNorm (smoothGrad R r (v + c • δ) - smoothGrad R r v) ≤
      ((15 / 2 : ℝ) * (d : ℝ) ^ 2 * L_lip / r) * euclidNorm δ := by
    have hmul : c * euclidNorm δ ≤ 1 * euclidNorm δ :=
      mul_le_mul_of_nonneg_right (le_of_lt hc.2) (euclidNorm_nonneg δ)
    nlinarith
  nlinarith [euclidNorm_nonneg δ]

private lemma exists_smoothFunc_ball_minimizer {d : ℕ} (hd : 1 ≤ d)
    {R : (Fin d → ℝ) → ℝ} (hR_cont : Continuous R) (hR_conv : ConvexOn ℝ Set.univ R)
    {L_lip φ : ℝ} (hL : 0 ≤ L_lip) (hR_lb : ∀ u, φ ≤ R u)
    (hR_lip : ∀ u v, |R v - R u| ≤ L_lip * euclidNorm (v - u))
    {r V : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hV : 0 < V) :
    ∃ v : Fin d → ℝ,
      euclidNorm v ≤ V ∧
      euclidDot v (smoothGrad R r v) ≤ 0 ∧
      euclidNorm (smoothGrad R r v) ≤ (R 0 + L_lip - φ) / V := by
  let B : Set (Fin d → ℝ) := {w | euclidNorm w ≤ V}
  have hB_ne : B.Nonempty := ⟨0, by simp [B, euclidNorm_zero, le_of_lt hV]⟩
  have hB_comp : IsCompact B := isCompact_euclidBall V
  have hS_cont : Continuous (smoothFunc R r) :=
    continuous_of_euclidLip (smoothFunc_lip hd hR_lip r)
  obtain ⟨v, hvB, hv_min⟩ := hB_comp.exists_isMinOn hB_ne hS_cont.continuousOn
  have hv_norm : euclidNorm v ≤ V := hvB
  refine ⟨v, hv_norm, ?_⟩
  have hS_conv := smoothFunc_convex hd hR_cont hR_conv r
  have hmin_dir : ∀ w : Fin d → ℝ, euclidNorm w ≤ V →
      0 ≤ euclidDot (smoothGrad R r v) (w - v) := by
    intro w hwB
    let f : ℝ → ℝ := fun t => smoothFunc R r (v + t • (w - v))
    have hf_der : HasDerivAt f (euclidDot (smoothGrad R r v) (w - v)) 0 := by
      simpa [f] using hasDerivAt_smoothFunc_line hd hR_cont hr v (w - v) 0
    have hslope_nn : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ (f t - f 0) / t := by
      intro t ht
      refine div_nonneg ?_ (le_of_lt ht.1)
      have hmem : v + t • (w - v) ∈ B := by
        have heq : v + t • (w - v) = (1 - t) • v + t • w := by
          rw [smul_sub, sub_smul, one_smul]; abel
        show euclidNorm (v + t • (w - v)) ≤ V
        rw [heq]
        calc euclidNorm ((1 - t) • v + t • w)
            ≤ euclidNorm ((1 - t) • v) + euclidNorm (t • w) := euclidNorm_add_le _ _
          _ = (1 - t) * euclidNorm v + t * euclidNorm w := by
              rw [euclidNorm_smul, euclidNorm_smul, abs_of_pos (by linarith [ht.2]),
                abs_of_pos ht.1]
          _ ≤ (1 - t) * V + t * V := by nlinarith [ht.1, ht.2, hv_norm, hwB]
          _ = V := by ring
      have : smoothFunc R r v ≤ smoothFunc R r (v + t • (w - v)) := hv_min hmem
      simpa [f] using sub_nonneg.mpr this
    have htend : Tendsto (fun t : ℝ => (f t - f 0) / t) (𝓝[>] 0)
        (𝓝 (euclidDot (smoothGrad R r v) (w - v))) := by
      have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp hf_der).mono_left
        (nhdsWithin_mono 0 fun t (ht : 0 < t) => ne_of_gt ht)
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [smul_eq_mul, div_eq_inv_mul]
    exact ge_of_tendsto htend (by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
      exact hslope_nn t ht)
  have hsubgrad : smoothFunc R r v + euclidDot (smoothGrad R r v) (0 - v) ≤ smoothFunc R r 0 := by
    let f : ℝ → ℝ := fun t => smoothFunc R r (v + t • (0 - v))
    have hf_der : HasDerivAt f (euclidDot (smoothGrad R r v) (0 - v)) 0 := by
      simpa [f] using hasDerivAt_smoothFunc_line hd hR_cont hr v (0 - v) 0
    have hslope_le : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (f t - f 0) / t ≤ smoothFunc R r 0 - smoothFunc R r v := by
      intro t ht
      have heq : v + t • (0 - v) = (1 - t) • v + t • (0 : Fin d → ℝ) := by
        rw [smul_sub, sub_smul, one_smul]; abel
      have h1t : 0 ≤ 1 - t := le_of_lt (by linarith [ht.2])
      have hcv := hS_conv.2 (Set.mem_univ v) (Set.mem_univ 0) h1t (le_of_lt ht.1) (by ring)
      simp only [smul_eq_mul] at hcv
      have hf_le : f t ≤ (1 - t) * smoothFunc R r v + t * smoothFunc R r 0 := by
        show smoothFunc R r (v + t • (0 - v)) ≤ _
        rw [heq]; exact hcv
      have hf0 : f 0 = smoothFunc R r v := by simp [f]
      rw [div_le_iff₀ ht.1, hf0]
      linarith
    have htend : Tendsto (fun t : ℝ => (f t - f 0) / t) (𝓝[>] 0)
        (𝓝 (euclidDot (smoothGrad R r v) (0 - v))) := by
      have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp hf_der).mono_left
        (nhdsWithin_mono 0 fun t (ht : 0 < t) => ne_of_gt ht)
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [smul_eq_mul, div_eq_inv_mul]
    have hle := le_of_tendsto htend (by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
      exact hslope_le t ht)
    linarith
  have hball := smooth_ronkin_ball_minimizer_and_current_exponents.1
    (smoothFunc R r) v (smoothGrad R r v) V φ hV hv_norm
    (smoothFunc_ge hd hR_cont hR_lb r v) hmin_dir hsubgrad
  refine ⟨hball.1, hball.2.trans ?_⟩
  have hS0 := smoothFunc_zero_le hd hR_cont hL hR_lip hr
  exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hV)

/-! ## Section 3: Box Cones, Cone-Ramp `PiecewiseAffineCut`, and Counting Bounds -/

private structure BoxCone (d : ℕ) where
  j0 : Fin d
  sgn : Bool
  lo : Fin d → ℝ
  hi : Fin d → ℝ
  hlo_ge : ∀ i, i ≠ j0 → -1 ≤ lo i
  hhi_le : ∀ i, i ≠ j0 → hi i ≤ 1
  hlo_lt : ∀ i, i ≠ j0 → lo i < hi i

private def BoxCone.signVal {d : ℕ} (bc : BoxCone d) : ℝ :=
  if bc.sgn then 1 else -1

private lemma BoxCone.signVal_sq {d : ℕ} (bc : BoxCone d) : bc.signVal ^ 2 = 1 := by
  unfold BoxCone.signVal; split_ifs <;> norm_num

private abbrev WallIdx (d : ℕ) (j0 : Fin d) := {i : Fin d // i ≠ j0} × Bool

private lemma wallIdx_nonempty {d : ℕ} (hd : 2 ≤ d) (j0 : Fin d) : Nonempty (WallIdx d j0) := by
  by_cases h0 : j0.val = 0
  · refine ⟨(⟨⟨1, by omega⟩, fun heq => ?_⟩, false)⟩
    have hv := congrArg Fin.val heq
    dsimp at hv; omega
  · refine ⟨(⟨⟨0, by omega⟩, fun heq => ?_⟩, false)⟩
    have hv := congrArg Fin.val heq
    dsimp at hv; omega

private def wallNormal {d : ℕ} (bc : BoxCone d) (k : WallIdx d bc.j0) : Fin d → ℝ :=
  if k.2 then
    fun l => (if l = k.1.1 then (-1 : ℝ) else if l = bc.j0 then bc.hi k.1.1 * bc.signVal else 0) /
      Real.sqrt (1 + (bc.hi k.1.1) ^ 2)
  else
    fun l => (if l = k.1.1 then (1 : ℝ) else if l = bc.j0 then -(bc.lo k.1.1 * bc.signVal) else 0) /
      Real.sqrt (1 + (bc.lo k.1.1) ^ 2)

private lemma wallNormal_dot {d : ℕ} (bc : BoxCone d) (k : WallIdx d bc.j0) (y : Fin d → ℝ) :
    euclidDot (wallNormal bc k) y =
      if k.2 then
        (bc.hi k.1.1 * (bc.signVal * y bc.j0) - y k.1.1) / Real.sqrt (1 + (bc.hi k.1.1) ^ 2)
      else
        (y k.1.1 - bc.lo k.1.1 * (bc.signVal * y bc.j0)) / Real.sqrt (1 + (bc.lo k.1.1) ^ 2) := by
  have hne : k.1.1 ≠ bc.j0 := k.1.2
  unfold euclidDot wallNormal
  cases hk : k.2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k.1.1),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ bc.j0⟩)]
    have hrest : ∑ l ∈ (Finset.univ.erase k.1.1).erase bc.j0,
        ((if l = k.1.1 then (1 : ℝ) else if l = bc.j0 then -(bc.lo k.1.1 * bc.signVal) else 0) /
          Real.sqrt (1 + (bc.lo k.1.1) ^ 2)) * y l = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      have hl1 : l ≠ bc.j0 := (Finset.mem_erase.mp hl).1
      have hl2 : l ≠ k.1.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      simp [hl1, hl2]
    rw [hrest, add_zero]
    simp only [↓reduceIte, hne.symm]
    ring
  · simp only [↓reduceIte]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k.1.1),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ bc.j0⟩)]
    have hrest : ∑ l ∈ (Finset.univ.erase k.1.1).erase bc.j0,
        ((if l = k.1.1 then (-1 : ℝ) else if l = bc.j0 then bc.hi k.1.1 * bc.signVal else 0) /
          Real.sqrt (1 + (bc.hi k.1.1) ^ 2)) * y l = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      have hl1 : l ≠ bc.j0 := (Finset.mem_erase.mp hl).1
      have hl2 : l ≠ k.1.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      simp [hl1, hl2]
    rw [hrest, add_zero]
    simp only [↓reduceIte, hne.symm]
    ring

private lemma euclidNorm_wallNormal {d : ℕ} (bc : BoxCone d) (k : WallIdx d bc.j0) :
    euclidNorm (wallNormal bc k) = 1 := by
  have hne : k.1.1 ≠ bc.j0 := k.1.2
  have hs2 := bc.signVal_sq
  unfold euclidNorm wallNormal
  cases hk : k.2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k.1.1),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ bc.j0⟩)]
    have hrest : ∑ l ∈ (Finset.univ.erase k.1.1).erase bc.j0,
        ((if l = k.1.1 then (1 : ℝ) else if l = bc.j0 then -(bc.lo k.1.1 * bc.signVal) else 0) /
          Real.sqrt (1 + (bc.lo k.1.1) ^ 2)) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      have hl1 : l ≠ bc.j0 := (Finset.mem_erase.mp hl).1
      have hl2 : l ≠ k.1.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      simp [hl1, hl2]
    rw [hrest, add_zero]
    simp only [↓reduceIte, hne.symm, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + (bc.lo k.1.1) ^ 2)]
    have hpos : (0 : ℝ) < 1 + (bc.lo k.1.1) ^ 2 := by positivity
    have hnum : 1 ^ 2 + (-(bc.lo k.1.1 * bc.signVal)) ^ 2 = 1 + (bc.lo k.1.1) ^ 2 := by
      calc 1 ^ 2 + (-(bc.lo k.1.1 * bc.signVal)) ^ 2
          = 1 + (bc.lo k.1.1) ^ 2 * bc.signVal ^ 2 := by ring
        _ = 1 + (bc.lo k.1.1) ^ 2 := by rw [hs2, mul_one]
    rw [← add_div, hnum, div_self (ne_of_gt hpos), Real.sqrt_one]
  · simp only [↓reduceIte]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k.1.1),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ bc.j0⟩)]
    have hrest : ∑ l ∈ (Finset.univ.erase k.1.1).erase bc.j0,
        ((if l = k.1.1 then (-1 : ℝ) else if l = bc.j0 then bc.hi k.1.1 * bc.signVal else 0) /
          Real.sqrt (1 + (bc.hi k.1.1) ^ 2)) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      have hl1 : l ≠ bc.j0 := (Finset.mem_erase.mp hl).1
      have hl2 : l ≠ k.1.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      simp [hl1, hl2]
    rw [hrest, add_zero]
    simp only [↓reduceIte, hne.symm, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + (bc.hi k.1.1) ^ 2)]
    have hpos : (0 : ℝ) < 1 + (bc.hi k.1.1) ^ 2 := by positivity
    have hnum : (-1 : ℝ) ^ 2 + (bc.hi k.1.1 * bc.signVal) ^ 2 = 1 + (bc.hi k.1.1) ^ 2 := by
      calc (-1 : ℝ) ^ 2 + (bc.hi k.1.1 * bc.signVal) ^ 2
          = 1 + (bc.hi k.1.1) ^ 2 * bc.signVal ^ 2 := by ring
        _ = 1 + (bc.hi k.1.1) ^ 2 := by rw [hs2, mul_one]
    rw [← add_div, hnum, div_self (ne_of_gt hpos), Real.sqrt_one]

private lemma wallNormal_injective {d : ℕ} (bc : BoxCone d) :
    Function.Injective (wallNormal bc) := by
  intro k₁ k₂ heq
  have hcoord := congrFun heq k₁.1.1
  by_cases h1 : k₁.1 = k₂.1
  · cases hk1 : k₁.2 <;> cases hk2 : k₂.2
    · exact Prod.ext h1 (by rw [hk1, hk2])
    · exfalso
      simp only [wallNormal, hk1, hk2, h1, Bool.false_eq_true, ↓reduceIte] at hcoord
      have hp1 : 0 < (1 : ℝ) / Real.sqrt (1 + (bc.lo k₂.1.1) ^ 2) := by positivity
      have hp2 : (-1 : ℝ) / Real.sqrt (1 + (bc.hi k₂.1.1) ^ 2) < 0 :=
        div_neg_of_neg_of_pos (by norm_num) (by positivity)
      linarith
    · exfalso
      simp only [wallNormal, hk1, hk2, h1, Bool.false_eq_true, ↓reduceIte] at hcoord
      have hp1 : (-1 : ℝ) / Real.sqrt (1 + (bc.hi k₂.1.1) ^ 2) < 0 :=
        div_neg_of_neg_of_pos (by norm_num) (by positivity)
      have hp2 : 0 < (1 : ℝ) / Real.sqrt (1 + (bc.lo k₂.1.1) ^ 2) := by positivity
      linarith
    · exact Prod.ext h1 (by rw [hk1, hk2])
  · exfalso
    have hval_ne : k₁.1.1 ≠ k₂.1.1 := fun h => h1 (Subtype.ext h)
    have hj0_ne : k₁.1.1 ≠ bc.j0 := k₁.1.2
    have hrhs : wallNormal bc k₂ k₁.1.1 = 0 := by
      unfold wallNormal; split_ifs <;> simp [hval_ne, hj0_ne]
    rw [hrhs] at hcoord
    unfold wallNormal at hcoord
    cases hk1 : k₁.2
    · simp only [hk1, Bool.false_eq_true, ↓reduceIte] at hcoord
      have hp : 0 < (1 : ℝ) / Real.sqrt (1 + (bc.lo k₁.1.1) ^ 2) := by positivity
      linarith
    · simp only [hk1, ↓reduceIte] at hcoord
      have hp : (-1 : ℝ) / Real.sqrt (1 + (bc.hi k₁.1.1) ^ 2) < 0 :=
        div_neg_of_neg_of_pos (by norm_num) (by positivity)
      linarith

private def coneDepth {d : ℕ} (hd : 2 ≤ d) (bc : BoxCone d) (y : Fin d → ℝ) : ℝ :=
  haveI : Nonempty (WallIdx d bc.j0) := wallIdx_nonempty hd bc.j0
  Finset.univ.inf' Finset.univ_nonempty (fun k : WallIdx d bc.j0 => euclidDot (wallNormal bc k) y)

private lemma coneDepth_nonneg_iff {d : ℕ} (hd : 2 ≤ d) (bc : BoxCone d) (y : Fin d → ℝ) :
    0 ≤ coneDepth hd bc y ↔
      ∀ i : Fin d, i ≠ bc.j0 →
        bc.lo i * (bc.signVal * y bc.j0) ≤ y i ∧ y i ≤ bc.hi i * (bc.signVal * y bc.j0) := by
  have : Nonempty (WallIdx d bc.j0) := wallIdx_nonempty hd bc.j0
  unfold coneDepth
  rw [Finset.le_inf'_iff]
  constructor
  · intro h i hi
    have h1 := h (⟨i, hi⟩, false) (Finset.mem_univ _)
    have h2 := h (⟨i, hi⟩, true) (Finset.mem_univ _)
    rw [wallNormal_dot] at h1 h2
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    simp only [↓reduceIte] at h2
    have hs1 : 0 < Real.sqrt (1 + (bc.lo i) ^ 2) := by positivity
    have hs2 : 0 < Real.sqrt (1 + (bc.hi i) ^ 2) := by positivity
    exact ⟨by linarith [(div_nonneg_iff.mp h1).resolve_right (fun hc => by linarith [hc.2])],
           by linarith [(div_nonneg_iff.mp h2).resolve_right (fun hc => by linarith [hc.2])]⟩
  · intro h k _
    rw [wallNormal_dot]
    cases hk : k.2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact div_nonneg (sub_nonneg.mpr (h k.1.1 k.1.2).1) (by positivity)
    · simp only [↓reduceIte]
      exact div_nonneg (sub_nonneg.mpr (h k.1.1 k.1.2).2) (by positivity)

private lemma coneDepth_pos_iff {d : ℕ} (hd : 2 ≤ d) (bc : BoxCone d) (y : Fin d → ℝ) :
    0 < coneDepth hd bc y ↔
      ∀ i : Fin d, i ≠ bc.j0 →
        bc.lo i * (bc.signVal * y bc.j0) < y i ∧ y i < bc.hi i * (bc.signVal * y bc.j0) := by
  have : Nonempty (WallIdx d bc.j0) := wallIdx_nonempty hd bc.j0
  unfold coneDepth
  rw [Finset.lt_inf'_iff]
  constructor
  · intro h i hi
    have h1 := h (⟨i, hi⟩, false) (Finset.mem_univ _)
    have h2 := h (⟨i, hi⟩, true) (Finset.mem_univ _)
    rw [wallNormal_dot] at h1 h2
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    simp only [↓reduceIte] at h2
    have hs1 : 0 < Real.sqrt (1 + (bc.lo i) ^ 2) := by positivity
    have hs2 : 0 < Real.sqrt (1 + (bc.hi i) ^ 2) := by positivity
    exact ⟨by linarith [(div_pos_iff.mp h1).resolve_right (fun hc => by linarith [hc.2])],
           by linarith [(div_pos_iff.mp h2).resolve_right (fun hc => by linarith [hc.2])]⟩
  · intro h k _
    rw [wallNormal_dot]
    cases hk : k.2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact div_pos (sub_pos.mpr (h k.1.1 k.1.2).1) (by positivity)
    · simp only [↓reduceIte]
      exact div_pos (sub_pos.mpr (h k.1.1 k.1.2).2) (by positivity)

private lemma signVal_mul_nonneg_of_coneDepth_nonneg {d : ℕ} (hd : 2 ≤ d) (bc : BoxCone d)
    {y : Fin d → ℝ} (h : 0 ≤ coneDepth hd bc y) :
    0 ≤ bc.signVal * y bc.j0 ∧ ‖y‖ = bc.signVal * y bc.j0 := by
  have : Nonempty (WallIdx d bc.j0) := wallIdx_nonempty hd bc.j0
  obtain ⟨⟨i0, hi0⟩, _⟩ := Classical.arbitrary (WallIdx d bc.j0)
  have hbounds := (coneDepth_nonneg_iff hd bc y).mp h
  have hi := hbounds i0 hi0
  have hlt := bc.hlo_lt i0 hi0
  have hsy_nn : 0 ≤ bc.signVal * y bc.j0 := by nlinarith
  refine ⟨hsy_nn, ?_⟩
  have hle : ‖y‖ ≤ bc.signVal * y bc.j0 := by
    refine (pi_norm_le_iff_of_nonneg hsy_nn).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    by_cases hij : i = bc.j0
    · subst hij
      have hs : |bc.signVal| = 1 := by unfold BoxCone.signVal; split_ifs <;> norm_num
      have h1 : |bc.signVal * y bc.j0| = bc.signVal * y bc.j0 := abs_of_nonneg hsy_nn
      rw [abs_mul, hs, one_mul] at h1
      linarith
    · have hb := hbounds i hij
      have hlo := bc.hlo_ge i hij
      have hhi := bc.hhi_le i hij
      rw [abs_le]
      exact ⟨by nlinarith, by nlinarith⟩
  have hge : bc.signVal * y bc.j0 ≤ ‖y‖ := by
    have h1 : |y bc.j0| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y bc.j0
    have hs : |bc.signVal| = 1 := by unfold BoxCone.signVal; split_ifs <;> norm_num
    have h2 : bc.signVal * y bc.j0 = |y bc.j0| := by
      have := abs_of_nonneg hsy_nn
      rw [abs_mul, hs, one_mul] at this
      exact this.symm
    linarith
  exact le_antisymm hle hge

private lemma coneDepth_smul_pos {d : ℕ} (hd : 2 ≤ d) (bc : BoxCone d)
    {c : ℝ} (hc : 0 < c) (y : Fin d → ℝ) :
    coneDepth hd bc (c • y) = c * coneDepth hd bc y := by
  have : Nonempty (WallIdx d bc.j0) := wallIdx_nonempty hd bc.j0
  unfold coneDepth
  apply le_antisymm
  · rw [Finset.inf'_le_iff]
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun k : WallIdx d bc.j0 => euclidDot (wallNormal bc k) y)
    refine ⟨k, Finset.mem_univ k, ?_⟩
    rw [euclidDot_smul_right, ← hk]
  · rw [Finset.le_inf'_iff]
    intro k _
    rw [euclidDot_smul_right]
    exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ k)) (le_of_lt hc)

private abbrev PlaneIdx (d : ℕ) (j0 : Fin d) :=
  WallIdx d j0 ⊕ WallIdx d j0 ⊕ {p : WallIdx d j0 × WallIdx d j0 // p.1 ≠ p.2}

private def conePlaneBound (d : ℕ) : ℕ := 4 * d + 4 * d ^ 2

private lemma card_planeIdx_le {d : ℕ} (j0 : Fin d) :
    Fintype.card (PlaneIdx d j0) ≤ conePlaneBound d := by
  have hw : Fintype.card (WallIdx d j0) ≤ 2 * d := by
    rw [Fintype.card_prod, Fintype.card_bool]
    have hsub : Fintype.card {i : Fin d // i ≠ j0} ≤ d := by
      simp
    omega
  have hp : Fintype.card {p : WallIdx d j0 × WallIdx d j0 // p.1 ≠ p.2} ≤ (2 * d) * (2 * d) := by
    calc Fintype.card {p : WallIdx d j0 × WallIdx d j0 // p.1 ≠ p.2}
        ≤ Fintype.card (WallIdx d j0 × WallIdx d j0) := Fintype.card_subtype_le _
      _ = Fintype.card (WallIdx d j0) * Fintype.card (WallIdx d j0) := Fintype.card_prod _ _
      _ ≤ (2 * d) * (2 * d) := Nat.mul_le_mul hw hw
  simp only [PlaneIdx, Fintype.card_sum, conePlaneBound]
  nlinarith

private def conePlaneNormal {d : ℕ} (bc : BoxCone d) (p : PlaneIdx d bc.j0) : Fin d → ℝ :=
  match p with
  | Sum.inl k => wallNormal bc k
  | Sum.inr (Sum.inl k) => wallNormal bc k
  | Sum.inr (Sum.inr ⟨(k, l), _⟩) =>
      (euclidNorm (wallNormal bc k - wallNormal bc l))⁻¹ • (wallNormal bc k - wallNormal bc l)

private def conePlaneOffset {d : ℕ} (bc : BoxCone d) (t : ℝ) (cShift : Fin d → ℝ)
    (p : PlaneIdx d bc.j0) : ℝ :=
  match p with
  | Sum.inl k => euclidDot (wallNormal bc k) cShift
  | Sum.inr (Sum.inl k) => euclidDot (wallNormal bc k) cShift + t
  | Sum.inr (Sum.inr ⟨(k, l), _⟩) =>
      (euclidNorm (wallNormal bc k - wallNormal bc l))⁻¹ *
        euclidDot (wallNormal bc k - wallNormal bc l) cShift

private def coneArgMin {d : ℕ} (hd : 2 ≤ d) (bc : BoxCone d) (cShift x : Fin d → ℝ) :
    WallIdx d bc.j0 :=
  haveI : Nonempty (WallIdx d bc.j0) := wallIdx_nonempty hd bc.j0
  let eW : WallIdx d bc.j0 ≃ Fin (Fintype.card (WallIdx d bc.j0)) := Fintype.equivFin _
  let S := Finset.univ.filter fun k : WallIdx d bc.j0 =>
    ∀ l : WallIdx d bc.j0, euclidDot (wallNormal bc k) (x - cShift) ≤
      euclidDot (wallNormal bc l) (x - cShift)
  have hSne : S.Nonempty := by
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun k : WallIdx d bc.j0 => euclidDot (wallNormal bc k) (x - cShift))
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, fun l => ?_⟩⟩
    rw [← hk]; exact Finset.inf'_le _ (Finset.mem_univ l)
  eW.symm ((S.image eW).min' (hSne.image eW))

private def coneRampG {d : ℕ} (hd : 2 ≤ d) (bc : BoxCone d) (h t : ℝ) (cShift : Fin d → ℝ)
    (sign : ℝ) (x : Fin d → ℝ) : ℝ :=
  sign * (h * max 0 (min t (coneDepth hd bc (x - cShift))))

private def coneRampGrad {d : ℕ} (hd : 2 ≤ d) (bc : BoxCone d) (h t : ℝ) (cShift : Fin d → ℝ)
    (sign : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  let dval := coneDepth hd bc (x - cShift)
  if 0 ≤ dval ∧ dval < t then (sign * h) • wallNormal bc (coneArgMin hd bc cShift x) else 0

private lemma coneArgMin_eval {d : ℕ} (hd : 2 ≤ d) (bc : BoxCone d) (cShift z : Fin d → ℝ) :
    coneDepth hd bc (z - cShift) = euclidDot (wallNormal bc (coneArgMin hd bc cShift z)) (z - cShift) := by
  have : Nonempty (WallIdx d bc.j0) := wallIdx_nonempty hd bc.j0
  let eW : WallIdx d bc.j0 ≃ Fin (Fintype.card (WallIdx d bc.j0)) := Fintype.equivFin _
  let S := Finset.univ.filter fun k : WallIdx d bc.j0 =>
    ∀ l : WallIdx d bc.j0, euclidDot (wallNormal bc k) (z - cShift) ≤
      euclidDot (wallNormal bc l) (z - cShift)
  have hSne : S.Nonempty := by
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun k : WallIdx d bc.j0 => euclidDot (wallNormal bc k) (z - cShift))
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, fun l => ?_⟩⟩
    rw [← hk]; exact Finset.inf'_le _ (Finset.mem_univ l)
  have hmem : coneArgMin hd bc cShift z ∈ S := by
    have hm := Finset.min'_mem (S.image eW) (hSne.image eW)
    rcases Finset.mem_image.mp hm with ⟨k, hkS, hkEq⟩
    have : coneArgMin hd bc cShift z = k := by
      change eW.symm ((S.image eW).min' (hSne.image eW)) = k
      rw [← hkEq, Equiv.symm_apply_apply]
    rwa [this]
  have hmin := (Finset.mem_filter.mp hmem).2
  apply le_antisymm
  · exact Finset.inf'_le _ (Finset.mem_univ _)
  · rw [coneDepth, Finset.le_inf'_iff]; intro l _; exact hmin l

private lemma conePlaneNormal_unit {d : ℕ} (bc : BoxCone d) (p : PlaneIdx d bc.j0) :
    euclidNorm (conePlaneNormal bc p) = 1 := by
  rcases p with k | k | ⟨⟨k, l⟩, hkl⟩
  · exact euclidNorm_wallNormal bc k
  · exact euclidNorm_wallNormal bc k
  · simp only [conePlaneNormal]
    have hne : wallNormal bc k - wallNormal bc l ≠ 0 :=
      sub_ne_zero.mpr fun heq => hkl (wallNormal_injective bc heq)
    have hpos : 0 < euclidNorm (wallNormal bc k - wallNormal bc l) :=
      lt_of_le_of_ne (euclidNorm_nonneg _) (Ne.symm (mt (euclidNorm_eq_zero_iff _).mp hne))
    rw [euclidNorm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ (ne_of_gt hpos)]

private lemma coneRampG_lip {d : ℕ} (hd : 2 ≤ d) (bc : BoxCone d)
    {h t : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) (cShift : Fin d → ℝ)
    {sign : ℝ} (hsign : sign = 1 ∨ sign = -1) (x y : Fin d → ℝ) :
    |coneRampG hd bc h t cShift sign x - coneRampG hd bc h t cShift sign y| ≤ euclidNorm (x - y) := by
  have : Nonempty (WallIdx d bc.j0) := wallIdx_nonempty hd bc.j0
  have hsign_abs : |sign| = 1 := by rcases hsign with rfl | rfl <;> norm_num
  have hdepth : |coneDepth hd bc (x - cShift) - coneDepth hd bc (y - cShift)| ≤
      euclidNorm (x - y) := by
    have h1 : ∀ a b : Fin d → ℝ,
        coneDepth hd bc (a - cShift) - coneDepth hd bc (b - cShift) ≤ euclidNorm (a - b) := by
      intro a b
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun k : WallIdx d bc.j0 => euclidDot (wallNormal bc k) (b - cShift))
      have ha : coneDepth hd bc (a - cShift) ≤ euclidDot (wallNormal bc k) (a - cShift) :=
        Finset.inf'_le _ (Finset.mem_univ k)
      have hdiff : euclidDot (wallNormal bc k) (a - cShift) -
          euclidDot (wallNormal bc k) (b - cShift) = euclidDot (wallNormal bc k) (a - b) := by
        rw [← euclidDot_sub_right]; congr 1; abel
      have hcs := (le_abs_self _).trans (abs_euclidDot_le (wallNormal bc k) (a - b))
      rw [euclidNorm_wallNormal bc k, one_mul] at hcs
      unfold coneDepth at ha ⊢
      linarith
    rw [abs_le]
    refine ⟨?_, h1 x y⟩
    have h2 := h1 y x
    rw [show y - x = -(x - y) by abel, euclidNorm_neg] at h2
    linarith
  have hmin_lip : ∀ a b : ℝ, |min t a - min t b| ≤ |a - b| := by
    intro a b
    have hab1 : -( |a - b| ) ≤ a - b := neg_abs_le (a - b)
    have hab2 : a - b ≤ |a - b| := le_abs_self (a - b)
    rw [abs_le]
    rcases le_total t a with ha | ha <;> rcases le_total t b with hb | hb
    · rw [min_eq_left ha, min_eq_left hb, sub_self]; exact ⟨by linarith [abs_nonneg (a - b)], abs_nonneg _⟩
    · rw [min_eq_left ha, min_eq_right hb]; constructor <;> linarith
    · rw [min_eq_right ha, min_eq_left hb]; constructor <;> linarith
    · rw [min_eq_right ha, min_eq_right hb]; exact ⟨hab1, hab2⟩
  have hclamp : |max 0 (min t (coneDepth hd bc (x - cShift))) -
      max 0 (min t (coneDepth hd bc (y - cShift)))| ≤
      |coneDepth hd bc (x - cShift) - coneDepth hd bc (y - cShift)| := by
    rw [max_comm 0, max_comm 0]
    exact (abs_max_sub_max_le_abs _ _ _).trans (hmin_lip _ _)
  unfold coneRampG
  rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, hsign_abs, one_mul, abs_of_pos hh0]
  have hstep := hclamp.trans hdepth
  nlinarith [euclidNorm_nonneg (x - y)]

private lemma coneRamp_piecewise {d : ℕ} (hd : 2 ≤ d) (bc : BoxCone d)
    {h t : ℝ} (ht : 0 < t) (cShift : Fin d → ℝ) (sign : ℝ) (x y : Fin d → ℝ)
    (hsameP : ∀ p : PlaneIdx d bc.j0,
      (euclidDot (conePlaneNormal bc p) x - conePlaneOffset bc t cShift p ≥ 0 ↔
       euclidDot (conePlaneNormal bc p) y - conePlaneOffset bc t cShift p ≥ 0)) :
    coneRampG hd bc h t cShift sign x - coneRampG hd bc h t cShift sign y =
      euclidDot (coneRampGrad hd bc h t cShift sign x) (x - y) ∧
    coneRampGrad hd bc h t cShift sign x = coneRampGrad hd bc h t cShift sign y := by
  have hord : ∀ k l : WallIdx d bc.j0,
      euclidDot (wallNormal bc k) (x - cShift) ≤ euclidDot (wallNormal bc l) (x - cShift) ↔
      euclidDot (wallNormal bc k) (y - cShift) ≤ euclidDot (wallNormal bc l) (y - cShift) := by
    intro k l
    by_cases hkl : k = l
    · subst hkl; simp
    · have hp := hsameP (Sum.inr (Sum.inr ⟨(l, k), Ne.symm hkl⟩))
      simp only [conePlaneNormal, conePlaneOffset, euclidDot_smul_left] at hp
      have hne : wallNormal bc l - wallNormal bc k ≠ 0 :=
        sub_ne_zero.mpr fun heq => hkl (wallNormal_injective bc heq).symm
      have hpos : 0 < euclidNorm (wallNormal bc l - wallNormal bc k) :=
        lt_of_le_of_ne (euclidNorm_nonneg _) (Ne.symm (mt (euclidNorm_eq_zero_iff _).mp hne))
      have hinv : 0 < (euclidNorm (wallNormal bc l - wallNormal bc k))⁻¹ := inv_pos.mpr hpos
      have hrew : ∀ z : Fin d → ℝ,
          (euclidNorm (wallNormal bc l - wallNormal bc k))⁻¹ *
            euclidDot (wallNormal bc l - wallNormal bc k) z -
          (euclidNorm (wallNormal bc l - wallNormal bc k))⁻¹ *
            euclidDot (wallNormal bc l - wallNormal bc k) cShift ≥ 0 ↔
          euclidDot (wallNormal bc k) (z - cShift) ≤ euclidDot (wallNormal bc l) (z - cShift) := by
        intro z
        rw [← mul_sub, ← euclidDot_sub_right, ge_iff_le, mul_nonneg_iff_of_pos_left hinv,
          euclidDot_sub_left, sub_nonneg]
      rwa [hrew x, hrew y] at hp
  have hargEq : coneArgMin hd bc cShift x = coneArgMin hd bc cShift y := by
    have : Nonempty (WallIdx d bc.j0) := wallIdx_nonempty hd bc.j0
    set Sx : Finset (WallIdx d bc.j0) := Finset.univ.filter fun k =>
      ∀ l, euclidDot (wallNormal bc k) (x - cShift) ≤ euclidDot (wallNormal bc l) (x - cShift)
    set Sy : Finset (WallIdx d bc.j0) := Finset.univ.filter fun k =>
      ∀ l, euclidDot (wallNormal bc k) (y - cShift) ≤ euclidDot (wallNormal bc l) (y - cShift)
    have hS_eq : Sx = Sy := by
      ext k
      simp only [Sx, Sy, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h l => (hord k l).mp (h l), fun h l => (hord k l).mpr (h l)⟩
    have hmin_eq : ∀ (h1 : (Sx.image (Fintype.equivFin _)).Nonempty)
        (h2 : (Sy.image (Fintype.equivFin _)).Nonempty),
        (Sx.image (Fintype.equivFin _)).min' h1 = (Sy.image (Fintype.equivFin _)).min' h2 := by
      intro h1 h2
      congr 1
      rw [hS_eq]
    unfold coneArgMin
    dsimp only
    exact congrArg (Fintype.equivFin (WallIdx d bc.j0)).symm (hmin_eq _ _)
  set k0 := coneArgMin hd bc cShift x
  have hdx : coneDepth hd bc (x - cShift) = euclidDot (wallNormal bc k0) (x - cShift) :=
    coneArgMin_eval hd bc cShift x
  have hdy : coneDepth hd bc (y - cShift) = euclidDot (wallNormal bc k0) (y - cShift) := by
    rw [coneArgMin_eval hd bc cShift y, ← hargEq]
  have h0_iff : 0 ≤ coneDepth hd bc (x - cShift) ↔ 0 ≤ coneDepth hd bc (y - cShift) := by
    have hp := hsameP (Sum.inl k0)
    simp only [conePlaneNormal, conePlaneOffset, ← euclidDot_sub_right, ge_iff_le] at hp
    rwa [hdx, hdy]
  have ht_iff : t ≤ coneDepth hd bc (x - cShift) ↔ t ≤ coneDepth hd bc (y - cShift) := by
    have hp := hsameP (Sum.inr (Sum.inl k0))
    simp only [conePlaneNormal, conePlaneOffset, ge_iff_le] at hp
    have h1 : ∀ z : Fin d → ℝ,
        0 ≤ euclidDot (wallNormal bc k0) z - (euclidDot (wallNormal bc k0) cShift + t) ↔
        t ≤ euclidDot (wallNormal bc k0) (z - cShift) := by
      intro z; rw [euclidDot_sub_right]; constructor <;> intro h <;> linarith
    rw [h1 x, h1 y] at hp
    rwa [hdx, hdy]
  have hgradEq : coneRampGrad hd bc h t cShift sign x = coneRampGrad hd bc h t cShift sign y := by
    have hargEq' : coneArgMin hd bc cShift x = coneArgMin hd bc cShift y := hargEq
    unfold coneRampGrad
    dsimp only
    rw [hargEq']
    have hcond : (0 ≤ coneDepth hd bc (x - cShift) ∧ coneDepth hd bc (x - cShift) < t) ↔
        (0 ≤ coneDepth hd bc (y - cShift) ∧ coneDepth hd bc (y - cShift) < t) := by
      rw [h0_iff, ← not_le, ← not_le, ht_iff]
    by_cases hc : 0 ≤ coneDepth hd bc (x - cShift) ∧ coneDepth hd bc (x - cShift) < t
    · rw [ite_eq_left hc, ite_eq_left (hcond.mp hc)]
    · rw [ite_eq_right hc, ite_eq_right (mt hcond.mpr hc)]
  refine ⟨?_, hgradEq⟩
  by_cases hneg : coneDepth hd bc (x - cShift) < 0
  · have hnegy : coneDepth hd bc (y - cShift) < 0 := by rwa [← not_le, ← h0_iff, not_le]
    have hgx : coneRampG hd bc h t cShift sign x = 0 := by
      unfold coneRampG
      have : min t (coneDepth hd bc (x - cShift)) ≤ 0 := (min_le_right _ _).trans (le_of_lt hneg)
      rw [max_eq_left this, mul_zero, mul_zero]
    have hgy : coneRampG hd bc h t cShift sign y = 0 := by
      unfold coneRampG
      have : min t (coneDepth hd bc (y - cShift)) ≤ 0 := (min_le_right _ _).trans (le_of_lt hnegy)
      rw [max_eq_left this, mul_zero, mul_zero]
    have hgr : coneRampGrad hd bc h t cShift sign x = 0 := by simp [coneRampGrad, not_le.mpr hneg]
    rw [hgx, hgy, hgr, sub_self]; simp [euclidDot]
  · have hnnx : 0 ≤ coneDepth hd bc (x - cShift) := not_lt.mp hneg
    have hnny : 0 ≤ coneDepth hd bc (y - cShift) := h0_iff.mp hnnx
    by_cases htop : t ≤ coneDepth hd bc (x - cShift)
    · have htopy : t ≤ coneDepth hd bc (y - cShift) := ht_iff.mp htop
      have hgx : coneRampG hd bc h t cShift sign x = sign * (h * t) := by
        unfold coneRampG; rw [min_eq_left htop, max_eq_right (le_of_lt ht)]
      have hgy : coneRampG hd bc h t cShift sign y = sign * (h * t) := by
        unfold coneRampG; rw [min_eq_left htopy, max_eq_right (le_of_lt ht)]
      have hgr : coneRampGrad hd bc h t cShift sign x = 0 := by simp [coneRampGrad, not_lt.mpr htop]
      rw [hgx, hgy, hgr, sub_self]; simp [euclidDot]
    · have hltx : coneDepth hd bc (x - cShift) < t := not_le.mp htop
      have hlty : coneDepth hd bc (y - cShift) < t := by rwa [← not_le, ← ht_iff, not_le]
      have hgx : coneRampG hd bc h t cShift sign x = sign * (h * coneDepth hd bc (x - cShift)) := by
        unfold coneRampG; rw [min_eq_right (le_of_lt hltx), max_eq_right hnnx]
      have hgy : coneRampG hd bc h t cShift sign y = sign * (h * coneDepth hd bc (y - cShift)) := by
        unfold coneRampG; rw [min_eq_right (le_of_lt hlty), max_eq_right hnny]
      have hgr : coneRampGrad hd bc h t cShift sign x = (sign * h) • wallNormal bc k0 := by
        simp [coneRampGrad, hnnx, hltx, k0]
      rw [hgx, hgy, hgr, hdx, hdy, euclidDot_smul_left]
      have hsub : euclidDot (wallNormal bc k0) (x - cShift) -
          euclidDot (wallNormal bc k0) (y - cShift) =
          euclidDot (wallNormal bc k0) (x - y) := by
        rw [← euclidDot_sub_right]; congr 1; abel
      rw [← hsub]; ring

private def coneRampCut {d : ℕ} (hd : 2 ≤ d) (bc : BoxCone d)
    (h t : ℝ) (hh0 : 0 < h) (hh1 : h ≤ 1) (ht : 0 < t)
    (cShift : Fin d → ℝ) (sign : ℝ) (hsign : sign = 1 ∨ sign = -1) :
    PiecewiseAffineCut d :=
  let eP : Fin (Fintype.card (PlaneIdx d bc.j0)) ≃ PlaneIdx d bc.j0 := (Fintype.equivFin _).symm
  { numPlanes := Fintype.card (PlaneIdx d bc.j0)
    normals := fun i => conePlaneNormal bc (eP i)
    offsets := fun i => conePlaneOffset bc t cShift (eP i)
    g := coneRampG hd bc h t cShift sign
    grad := coneRampGrad hd bc h t cShift sign
    hnormal_unit := fun i => conePlaneNormal_unit bc (eP i)
    hlip := coneRampG_lip hd bc hh0 hh1 cShift hsign
    hgrad_bound := fun x => by
      unfold coneRampGrad
      dsimp only
      split_ifs
      · have hsign_abs : |sign| = 1 := by rcases hsign with rfl | rfl <;> norm_num
        rw [euclidNorm_smul, abs_mul, hsign_abs, one_mul, abs_of_pos hh0,
          euclidNorm_wallNormal bc, mul_one]
        exact hh1
      · rw [euclidNorm_zero]; norm_num
    hpiecewise := fun x y hsame =>
      coneRamp_piecewise hd bc ht cShift sign x y fun p => by simpa using hsame (eP.symm p) }

/-! ### Counting bounds for slope region and boundary cone region -/

private lemma card_coreCells_slope_le {d : ℕ} (hd : 2 ≤ d) (P : RadialProfile d)
    (w : ℕ → ℝ) (L : ℕ) (bc : BoxCone d) {t Δ : ℝ} (ht : 0 < t) (hΔ : 0 ≤ Δ)
    (hwidth : ∀ i, i ≠ bc.j0 → bc.hi i - bc.lo i ≤ Δ) :
    (((coreCells P w L).filter fun x =>
        0 ≤ coneDepth hd bc (siteToReal x - (L : ℝ) • P.c) ∧
        coneDepth hd bc (siteToReal x - (L : ℝ) • P.c) < t).card : ℝ) ≤
      (2 * (d : ℝ)) * (P.M * (L : ℝ) + 1) * (Real.sqrt 2 * t + 1) *
        (Δ * (P.M * (L : ℝ)) + 1) ^ (d - 2) := by
  have : Nonempty (WallIdx d bc.j0) := wallIdx_nonempty hd bc.j0
  have hPM_nn : 0 ≤ P.M := le_of_lt (lt_of_lt_of_le P.hm P.hM)
  have hPML_nn : 0 ≤ P.M * (L : ℝ) := mul_nonneg hPM_nn (Nat.cast_nonneg L)
  have hfac_nn : 0 ≤ (Real.sqrt 2 * t + 1) * (Δ * (P.M * (L : ℝ)) + 1) ^ (d - 2) := by positivity
  set S := (coreCells P w L).filter fun x =>
    0 ≤ coneDepth hd bc (siteToReal x - (L : ℝ) • P.c) ∧
    coneDepth hd bc (siteToReal x - (L : ℝ) • P.c) < t
  let piece : WallIdx d bc.j0 → Finset (Fin d → ℤ) := fun k =>
    S.filter fun x => euclidDot (wallNormal bc k) (siteToReal x - (L : ℝ) • P.c) < t
  have hcover : S ⊆ Finset.univ.biUnion piece := by
    intro x hx
    have hlt : coneDepth hd bc (siteToReal x - (L : ℝ) • P.c) < t := (Finset.mem_filter.mp hx).2.2
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun k : WallIdx d bc.j0 => euclidDot (wallNormal bc k) (siteToReal x - (L : ℝ) • P.c))
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_filter.mpr ⟨hx, by rwa [← hk]⟩⟩
  have hpiece_bound : ∀ k : WallIdx d bc.j0,
      ((piece k).card : ℝ) ≤
        (P.M * (L : ℝ) + 1) * (Real.sqrt 2 * t + 1) * (Δ * (P.M * (L : ℝ)) + 1) ^ (d - 2) := by
    intro k
    set Zset : Finset ℤ := (piece k).image (fun x => x bc.j0)
    have hZ_card : (Zset.card : ℝ) ≤ P.M * (L : ℝ) + 1 := by
      by_cases hs : bc.sgn
      · refine (card_int_subset_Icc Zset (a := (L : ℝ) * P.c bc.j0)
            (b := (L : ℝ) * P.c bc.j0 + P.M * (L : ℝ)) (by linarith) ?_).trans (le_of_eq (by ring))
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
        have hxS := (Finset.mem_filter.mp hx).1
        have hxA := (Finset.mem_filter.mp hxS).1
        have hxΛ : x ∈ latticeCells P L := (Finset.mem_filter.mp hxA).1
        have hsy := signVal_mul_nonneg_of_coneDepth_nonneg hd bc (Finset.mem_filter.mp hxS).2.1
        have hnorm := norm_sub_center_le_of_mem_latticeCells P L hxΛ
        simp only [BoxCone.signVal, hs, ↓reduceIte, one_mul, Pi.sub_apply, siteToReal,
          Pi.smul_apply, smul_eq_mul] at hsy
        exact ⟨by linarith [hsy.1], by linarith [hsy.2, hnorm]⟩
      · refine (card_int_subset_Icc Zset (a := (L : ℝ) * P.c bc.j0 - P.M * (L : ℝ))
            (b := (L : ℝ) * P.c bc.j0) (by linarith) ?_).trans (le_of_eq (by ring))
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
        have hxS := (Finset.mem_filter.mp hx).1
        have hxA := (Finset.mem_filter.mp hxS).1
        have hxΛ : x ∈ latticeCells P L := (Finset.mem_filter.mp hxA).1
        have hsy := signVal_mul_nonneg_of_coneDepth_nonneg hd bc (Finset.mem_filter.mp hxS).2.1
        have hnorm := norm_sub_center_le_of_mem_latticeCells P L hxΛ
        simp only [BoxCone.signVal, hs, Bool.false_eq_true, ↓reduceIte, Pi.sub_apply, siteToReal,
          Pi.smul_apply, smul_eq_mul] at hsy
        exact ⟨by linarith [hsy.2, hnorm], by linarith [hsy.1]⟩
    have hfib : ∀ z ∈ Zset,
        (((piece k).filter fun x => x bc.j0 = z).card : ℝ) ≤
          (Real.sqrt 2 * t + 1) * (Δ * (P.M * (L : ℝ)) + 1) ^ (d - 2) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨x0, hx0, rfl⟩
      have hx0S := (Finset.mem_filter.mp hx0).1
      have hx0Λ : x0 ∈ latticeCells P L := (Finset.mem_filter.mp (Finset.mem_filter.mp hx0S).1).1
      set s_y0 : ℝ := bc.signVal * ((x0 bc.j0 : ℝ) - (L : ℝ) * P.c bc.j0)
      have hs_y0_nn : 0 ≤ s_y0 :=
        (signVal_mul_nonneg_of_coneDepth_nonneg hd bc (Finset.mem_filter.mp hx0S).2.1).1
      have hs_y0_le : s_y0 ≤ P.M * (L : ℝ) := by
        have h1 := (signVal_mul_nonneg_of_coneDepth_nonneg hd bc (Finset.mem_filter.mp hx0S).2.1).2
        simp only [Pi.sub_apply, siteToReal, Pi.smul_apply, smul_eq_mul] at h1
        have h2 := norm_sub_center_le_of_mem_latticeCells P L hx0Λ
        linarith
      let aBox : Fin d → ℝ := fun i =>
        if i = bc.j0 then (x0 bc.j0 : ℝ)
        else if i = k.1.1 then
          if k.2 then (L : ℝ) * P.c i + bc.hi i * s_y0 - Real.sqrt 2 * t
          else (L : ℝ) * P.c i + bc.lo i * s_y0
        else (L : ℝ) * P.c i + bc.lo i * s_y0
      let bBox : Fin d → ℝ := fun i =>
        if i = bc.j0 then (x0 bc.j0 : ℝ)
        else if i = k.1.1 then
          if k.2 then (L : ℝ) * P.c i + bc.hi i * s_y0
          else (L : ℝ) * P.c i + bc.lo i * s_y0 + Real.sqrt 2 * t
        else (L : ℝ) * P.c i + bc.hi i * s_y0
      have hab : ∀ i : Fin d, aBox i ≤ bBox i := by
        intro i
        simp only [aBox, bBox]
        split_ifs with h1 h2 h3
        · exact le_rfl
        · linarith [mul_nonneg (Real.sqrt_nonneg 2) (le_of_lt ht)]
        · linarith [mul_nonneg (Real.sqrt_nonneg 2) (le_of_lt ht)]
        · have := bc.hlo_lt i h1; nlinarith
      have hmem_box : ∀ x ∈ (piece k).filter (fun x => x bc.j0 = x0 bc.j0),
          ∀ i : Fin d, aBox i ≤ (x i : ℝ) ∧ (x i : ℝ) ≤ bBox i := by
        intro x hx i
        rcases Finset.mem_filter.mp hx with ⟨hxk, hxj0⟩
        rcases Finset.mem_filter.mp hxk with ⟨hxS, hxk_lt⟩
        have hdepth_nn := (Finset.mem_filter.mp hxS).2.1
        have hbounds := (coneDepth_nonneg_iff hd bc _).mp hdepth_nn
        have hsx_eq : bc.signVal * ((siteToReal x - (L : ℝ) • P.c) bc.j0) = s_y0 := by
          simp [s_y0, hxj0, siteToReal]
        simp only [aBox, bBox]
        by_cases h1 : i = bc.j0
        · subst h1; simp [hxj0]
        · rw [ite_eq_right h1, ite_eq_right h1]
          have hb := hbounds i h1
          simp only [Pi.sub_apply, siteToReal, Pi.smul_apply, smul_eq_mul] at hb hsx_eq
          rw [hsx_eq] at hb
          by_cases h2 : i = k.1.1
          · rw [ite_eq_left h2, ite_eq_left h2]
            rw [wallNormal_dot] at hxk_lt
            simp only [Pi.sub_apply, siteToReal, Pi.smul_apply, smul_eq_mul] at hxk_lt
            rw [hsx_eq] at hxk_lt
            cases hk2 : k.2
            · simp only [hk2, Bool.false_eq_true, ↓reduceIte] at hxk_lt ⊢
              have hsq : Real.sqrt (1 + (bc.lo k.1.1) ^ 2) ≤ Real.sqrt 2 := by
                apply Real.sqrt_le_sqrt
                have hlo1 := bc.hlo_ge k.1.1 k.1.2
                have hlo2 := (bc.hlo_lt k.1.1 k.1.2).le.trans (bc.hhi_le k.1.1 k.1.2)
                nlinarith
              have hpos_sq : 0 < Real.sqrt (1 + (bc.lo k.1.1) ^ 2) := by positivity
              have hmul : (x k.1.1 : ℝ) - (L : ℝ) * P.c k.1.1 - bc.lo k.1.1 * s_y0 <
                  t * Real.sqrt (1 + (bc.lo k.1.1) ^ 2) := (div_lt_iff₀ hpos_sq).mp hxk_lt
              subst h2
              exact ⟨by linarith [hb.1], by nlinarith⟩
            · simp only [hk2, ↓reduceIte] at hxk_lt ⊢
              have hsq : Real.sqrt (1 + (bc.hi k.1.1) ^ 2) ≤ Real.sqrt 2 := by
                apply Real.sqrt_le_sqrt
                have hhi1 := (bc.hlo_ge k.1.1 k.1.2).trans (bc.hlo_lt k.1.1 k.1.2).le
                have hhi2 := bc.hhi_le k.1.1 k.1.2
                nlinarith
              have hpos_sq : 0 < Real.sqrt (1 + (bc.hi k.1.1) ^ 2) := by positivity
              have hmul : bc.hi k.1.1 * s_y0 - ((x k.1.1 : ℝ) - (L : ℝ) * P.c k.1.1) <
                  t * Real.sqrt (1 + (bc.hi k.1.1) ^ 2) := (div_lt_iff₀ hpos_sq).mp hxk_lt
              subst h2
              exact ⟨by nlinarith, by linarith [hb.2]⟩
          · rw [ite_eq_right h2, ite_eq_right h2]
            exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
      calc (((piece k).filter fun x => x bc.j0 = x0 bc.j0).card : ℝ)
          ≤ ∏ i : Fin d, (bBox i - aBox i + 1) := card_pi_subset_box _ aBox bBox hab hmem_box
        _ = (bBox bc.j0 - aBox bc.j0 + 1) *
            ((bBox k.1.1 - aBox k.1.1 + 1) *
              ∏ i ∈ (Finset.univ.erase bc.j0).erase k.1.1, (bBox i - aBox i + 1)) := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ bc.j0),
              ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨k.1.2, Finset.mem_univ k.1.1⟩)]
        _ ≤ 1 * ((Real.sqrt 2 * t + 1) * (Δ * (P.M * (L : ℝ)) + 1) ^ (d - 2)) := by
            have hj0_eq : bBox bc.j0 - aBox bc.j0 + 1 = 1 := by simp [aBox, bBox]
            have hk1_eq : bBox k.1.1 - aBox k.1.1 + 1 = Real.sqrt 2 * t + 1 := by
              simp only [aBox, bBox, ite_eq_right k.1.2, ↓reduceIte]
              cases k.2 <;> simp
            rw [hj0_eq, hk1_eq]
            gcongr
            calc ∏ i ∈ (Finset.univ.erase bc.j0).erase k.1.1, (bBox i - aBox i + 1)
                ≤ ∏ _i ∈ (Finset.univ.erase bc.j0).erase k.1.1, (Δ * (P.M * (L : ℝ)) + 1) := by
                  refine prod_le_prod_of_nonneg _ (fun i _ => by linarith [hab i]) fun i hi => ?_
                  have hi1 : i ≠ k.1.1 := (Finset.mem_erase.mp hi).1
                  have hi2 : i ≠ bc.j0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
                  simp only [aBox, bBox, ite_eq_right hi2, ite_eq_right hi1]
                  have hw := hwidth i hi2
                  have hmul : (bc.hi i - bc.lo i) * s_y0 ≤ Δ * (P.M * (L : ℝ)) :=
                    mul_le_mul hw hs_y0_le hs_y0_nn hΔ
                  linarith
              _ = (Δ * (P.M * (L : ℝ)) + 1) ^ (d - 2) := by
                  rw [Finset.prod_const,
                    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨k.1.2, Finset.mem_univ k.1.1⟩),
                    Finset.card_erase_of_mem (Finset.mem_univ bc.j0),
                    Finset.card_univ, Fintype.card_fin, Nat.sub_sub]
        _ = (Real.sqrt 2 * t + 1) * (Δ * (P.M * (L : ℝ)) + 1) ^ (d - 2) := one_mul _
    have hsum : ((piece k).card : ℝ) =
        ∑ z ∈ Zset, (((piece k).filter fun x => x bc.j0 = z).card : ℝ) := by
      rw [← Nat.cast_sum]
      congr 1
      exact Finset.card_eq_sum_card_image (fun x => x bc.j0) (piece k)
    rw [hsum]
    calc ∑ z ∈ Zset, (((piece k).filter fun x => x bc.j0 = z).card : ℝ)
        ≤ ∑ _z ∈ Zset, ((Real.sqrt 2 * t + 1) * (Δ * (P.M * (L : ℝ)) + 1) ^ (d - 2)) :=
          Finset.sum_le_sum hfib
      _ = (Zset.card : ℝ) * ((Real.sqrt 2 * t + 1) * (Δ * (P.M * (L : ℝ)) + 1) ^ (d - 2)) := by simp
      _ ≤ (P.M * (L : ℝ) + 1) * ((Real.sqrt 2 * t + 1) * (Δ * (P.M * (L : ℝ)) + 1) ^ (d - 2)) :=
          mul_le_mul_of_nonneg_right hZ_card hfac_nn
      _ = (P.M * (L : ℝ) + 1) * (Real.sqrt 2 * t + 1) * (Δ * (P.M * (L : ℝ)) + 1) ^ (d - 2) := by ring
  calc (S.card : ℝ)
      ≤ ((Finset.univ.biUnion piece).card : ℝ) := by exact_mod_cast Finset.card_le_card hcover
    _ ≤ ∑ k : WallIdx d bc.j0, ((piece k).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _k : WallIdx d bc.j0,
          ((P.M * (L : ℝ) + 1) * (Real.sqrt 2 * t + 1) * (Δ * (P.M * (L : ℝ)) + 1) ^ (d - 2)) :=
        Finset.sum_le_sum fun k _ => hpiece_bound k
    _ = (Fintype.card (WallIdx d bc.j0) : ℝ) *
          ((P.M * (L : ℝ) + 1) * (Real.sqrt 2 * t + 1) * (Δ * (P.M * (L : ℝ)) + 1) ^ (d - 2)) := by
        simp
    _ ≤ (2 * (d : ℝ)) *
          ((P.M * (L : ℝ) + 1) * (Real.sqrt 2 * t + 1) * (Δ * (P.M * (L : ℝ)) + 1) ^ (d - 2)) := by
        have hcard : (Fintype.card (WallIdx d bc.j0) : ℝ) ≤ 2 * (d : ℝ) := by
          rw [Fintype.card_prod, Fintype.card_bool]
          have hsub : Fintype.card {i : Fin d // i ≠ bc.j0} ≤ d := by simp
          have hmul : Fintype.card {i : Fin d // i ≠ bc.j0} * 2 ≤ 2 * d := by omega
          exact_mod_cast hmul
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (2 * (d : ℝ)) * (P.M * (L : ℝ) + 1) * (Real.sqrt 2 * t + 1) *
          (Δ * (P.M * (L : ℝ)) + 1) ^ (d - 2) := by ring

private lemma card_fiber_floor_radialMapInv {d : ℕ} (P : RadialProfile d) (L : ℕ)
    (S : Finset (Fin d → ℤ)) (q : Fin d → ℤ) :
    ((S.filter fun x =>
        (fun i => Int.floor (radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c) i)) = q).card : ℝ) ≤
      (2 * (3 * P.M + 2 * P.D) + 1) ^ d := by
  set F := S.filter fun x =>
    (fun i => Int.floor (radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c) i)) = q
  by_cases hne : F.Nonempty
  · rcases hne with ⟨x0, hx0⟩
    have hx0_q := (Finset.mem_filter.mp hx0).2
    set CF : ℝ := 3 * P.M + 2 * P.D
    have hCF_nn : 0 ≤ CF := by
      have := lt_of_lt_of_le P.hm P.hM; have := P.hD; positivity
    have hbox : ∀ x ∈ F, ∀ i : Fin d,
        (x0 i : ℝ) - CF ≤ (x i : ℝ) ∧ (x i : ℝ) ≤ (x0 i : ℝ) + CF := by
      intro x hx i
      have hx_q := (Finset.mem_filter.mp hx).2
      have hdiff_inv : ‖radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c) -
          radialMapInv P.ρ (siteToReal x0 - (L : ℝ) • P.c)‖ ≤ 1 := by
        refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
        rw [Real.norm_eq_abs, Pi.sub_apply]
        have h1 : (q j : ℝ) ≤ radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c) j ∧
            radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c) j < (q j : ℝ) + 1 := by
          have hj := congrFun hx_q j
          rw [← hj]; exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
        have h2 : (q j : ℝ) ≤ radialMapInv P.ρ (siteToReal x0 - (L : ℝ) • P.c) j ∧
            radialMapInv P.ρ (siteToReal x0 - (L : ℝ) • P.c) j < (q j : ℝ) + 1 := by
          have hj := congrFun hx0_q j
          rw [← hj]; exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
        rw [abs_le]; constructor <;> linarith
      have hlip := (radial_bijection_bilipschitz P.ρ P.m P.M P.D P.hm P.hD P.hlo P.hhi P.hlip).2.2.2.1
        (radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c))
        (radialMapInv P.ρ (siteToReal x0 - (L : ℝ) • P.c))
      have hinv := (radial_bijection_bilipschitz P.ρ P.m P.M P.D P.hm P.hD P.hlo P.hhi P.hlip).2.1
      rw [hinv, hinv] at hlip
      have hsub : (siteToReal x - (L : ℝ) • P.c) - (siteToReal x0 - (L : ℝ) • P.c) =
          siteToReal x - siteToReal x0 := by abel
      rw [hsub] at hlip
      have hi : |(x i : ℝ) - (x0 i : ℝ)| ≤ CF := by
        calc |(x i : ℝ) - (x0 i : ℝ)|
            ≤ ‖siteToReal x - siteToReal x0‖ := by
              simpa [Real.norm_eq_abs, siteToReal] using norm_le_pi_norm (siteToReal x - siteToReal x0) i
          _ ≤ CF * ‖radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c) -
              radialMapInv P.ρ (siteToReal x0 - (L : ℝ) • P.c)‖ := hlip
          _ ≤ CF * 1 := mul_le_mul_of_nonneg_left hdiff_inv hCF_nn
          _ = CF := mul_one _
      exact ⟨by linarith [(abs_le.mp hi).1], by linarith [(abs_le.mp hi).2]⟩
    calc (F.card : ℝ)
        ≤ ∏ i : Fin d, (((x0 i : ℝ) + CF) - ((x0 i : ℝ) - CF) + 1) :=
          card_pi_subset_box F (fun i => (x0 i : ℝ) - CF) (fun i => (x0 i : ℝ) + CF)
            (fun i => by linarith) hbox
      _ = (2 * CF + 1) ^ d := by
          have : ∀ i : Fin d, ((x0 i : ℝ) + CF) - ((x0 i : ℝ) - CF) + 1 = 2 * CF + 1 := fun _ => by ring
          simp_rw [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    have := lt_of_lt_of_le P.hm P.hM; have := P.hD; positivity

private lemma card_le_mul_card_floor_radialMapInv {d : ℕ} (P : RadialProfile d) (L : ℕ)
    (T : Finset (Fin d → ℤ)) :
    (T.card : ℝ) ≤ (2 * (3 * P.M + 2 * P.D) + 1) ^ d *
      ((T.image fun x i => Int.floor (radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c) i)).card : ℝ) := by
  let qMap : (Fin d → ℤ) → (Fin d → ℤ) := fun x i =>
    Int.floor (radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c) i)
  have h1 : (T.card : ℝ) = ∑ q ∈ T.image qMap, ((T.filter fun x => qMap x = q).card : ℝ) := by
    rw [← Nat.cast_sum]; congr 1
    exact Finset.card_eq_sum_card_image qMap T
  rw [h1]
  calc ∑ q ∈ T.image qMap, ((T.filter fun x => qMap x = q).card : ℝ)
      ≤ ∑ _q ∈ T.image qMap, (2 * (3 * P.M + 2 * P.D) + 1) ^ d :=
        Finset.sum_le_sum fun q _ => card_fiber_floor_radialMapInv P L T q
    _ = ((T.image qMap).card : ℝ) * (2 * (3 * P.M + 2 * P.D) + 1) ^ d := by simp
    _ = (2 * (3 * P.M + 2 * P.D) + 1) ^ d * ((T.image qMap).card : ℝ) := mul_comm _ _

private lemma holeStrip_cone_z_props {d : ℕ} (hd : 2 ≤ d) (P : RadialProfile d)
    (r0 : ℕ) (w : ℕ → ℝ) (L : ℕ) (hw : 0 ≤ w L)
    (hL_large : 0 < (L : ℝ) - w L - (3 / P.m + 2 * P.D / P.m ^ 2) * (r0 : ℝ))
    (bc : BoxCone d) {x : Fin d → ℤ} (hx : x ∈ holeStrip P r0 w L)
    (hcd : 0 ≤ coneDepth hd bc (siteToReal x - (L : ℝ) • P.c)) :
    let δ0 := (3 / P.m + 2 * P.D / P.m ^ 2) * (r0 : ℝ)
    let A_lo := (L : ℝ) - w L - δ0
    let z := radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)
    A_lo ≤ bc.signVal * z bc.j0 ∧ bc.signVal * z bc.j0 ≤ (L : ℝ) - w L ∧
    0 ≤ coneDepth hd bc z ∧
    (∀ i, i ≠ bc.j0 → bc.lo i * A_lo - δ0 ≤ z i ∧ z i ≤ bc.hi i * A_lo + δ0) ∧
    (∀ t : ℝ, coneDepth hd bc (siteToReal x - (L : ℝ) • P.c) < t → coneDepth hd bc z < t / P.m) := by
  have hann := holeStrip_radial_annulus P r0 w L hw hx
  set δ0 := (3 / P.m + 2 * P.D / P.m ^ 2) * (r0 : ℝ)
  set A_hi := (L : ℝ) - w L
  set A_lo := A_hi - δ0
  have hy_ne : siteToReal x - (L : ℝ) • P.c ≠ 0 := by
    intro hy0
    rw [hy0] at hann
    simp [radialMapInv] at hann
    linarith [hL_large, hann.1]
  rcases radialMapInv_eq_smul P hy_ne with ⟨lam, hlam_lo, hlam_hi, hz_eq⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le (inv_pos.mpr (lt_of_lt_of_le P.hm P.hM)) hlam_lo
  have hcd_z : 0 ≤ coneDepth hd bc (radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)) := by
    rw [hz_eq, coneDepth_smul_pos hd bc hlam_pos]
    exact mul_nonneg (le_of_lt hlam_pos) hcd
  have hnorm_z := (signVal_mul_nonneg_of_coneDepth_nonneg hd bc hcd_z).2
  have hsz_lo : A_lo ≤ bc.signVal * (radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)) bc.j0 := by
    linarith [hann.1, hnorm_z]
  have hsz_hi : bc.signVal * (radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)) bc.j0 ≤ A_hi := by
    linarith [hann.2, hnorm_z]
  have hbounds_z := (coneDepth_nonneg_iff hd bc _).mp hcd_z
  refine ⟨hsz_lo, hsz_hi, hcd_z, ?_, ?_⟩
  · intro i hi
    have hbi := hbounds_z i hi
    have hlo_abs : |bc.lo i| ≤ 1 := abs_le.mpr ⟨bc.hlo_ge i hi, (bc.hlo_lt i hi).le.trans (bc.hhi_le i hi)⟩
    have hhi_abs : |bc.hi i| ≤ 1 := abs_le.mpr ⟨(bc.hlo_ge i hi).trans (bc.hlo_lt i hi).le, bc.hhi_le i hi⟩
    have hdiff_nn : 0 ≤ bc.signVal * (radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)) bc.j0 - A_lo := by
      linarith
    have hdiff_le : bc.signVal * (radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)) bc.j0 - A_lo ≤ δ0 := by
      linarith
    have h1 : bc.lo i * A_lo - δ0 ≤ bc.lo i * (bc.signVal * (radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)) bc.j0) := by
      have := (abs_le.mp hlo_abs).1; nlinarith
    have h2 : bc.hi i * (bc.signVal * (radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)) bc.j0) ≤ bc.hi i * A_lo + δ0 := by
      have := (abs_le.mp hhi_abs).2; nlinarith
    exact ⟨by linarith [hbi.1], by linarith [hbi.2]⟩
  · intro t hlt
    rw [hz_eq, coneDepth_smul_pos hd bc hlam_pos, div_eq_inv_mul]
    calc lam * coneDepth hd bc (siteToReal x - (L : ℝ) • P.c)
        ≤ (P.m)⁻¹ * coneDepth hd bc (siteToReal x - (L : ℝ) • P.c) :=
          mul_le_mul_of_nonneg_right hlam_hi hcd
      _ < (P.m)⁻¹ * t := mul_lt_mul_of_pos_left hlt (inv_pos.mpr P.hm)

private lemma card_holeStrip_cone_le {d : ℕ} (hd : 2 ≤ d) (P : RadialProfile d)
    (r0 : ℕ) (w : ℕ → ℝ) (L : ℕ) (hw : 0 ≤ w L)
    (hL_large : 0 < (L : ℝ) - w L - (3 / P.m + 2 * P.D / P.m ^ 2) * (r0 : ℝ))
    (bc : BoxCone d) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hwidth : ∀ i, i ≠ bc.j0 → bc.hi i - bc.lo i ≤ Δ) :
    let CF := 3 * P.M + 2 * P.D
    let δ0 := (3 / P.m + 2 * P.D / P.m ^ 2) * (r0 : ℝ)
    (((holeStrip P r0 w L).filter fun x =>
        0 ≤ coneDepth hd bc (siteToReal x - (L : ℝ) • P.c)).card : ℝ) ≤
      (2 * CF + 1) ^ d * (δ0 + 2) * (Δ * (L : ℝ) + 2 * δ0 + 2) ^ (d - 1) := by
  set CF := 3 * P.M + 2 * P.D
  set δ0 := (3 / P.m + 2 * P.D / P.m ^ 2) * (r0 : ℝ)
  set A_hi := (L : ℝ) - w L
  set A_lo := A_hi - δ0
  have hδ0_nn : 0 ≤ δ0 := by have := P.hm; have := P.hD; positivity
  have hCF_nn : 0 ≤ CF := by have := lt_of_lt_of_le P.hm P.hM; have := P.hD; positivity
  let qMap : (Fin d → ℤ) → (Fin d → ℤ) := fun x i =>
    Int.floor (radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c) i)
  set T := (holeStrip P r0 w L).filter fun x =>
    0 ≤ coneDepth hd bc (siteToReal x - (L : ℝ) • P.c)
  refine (card_le_mul_card_floor_radialMapInv P L T).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let aBox : Fin d → ℝ := fun i =>
    if i = bc.j0 then (if bc.sgn then A_lo - 1 else -A_hi - 1)
    else bc.lo i * A_lo - δ0 - 1
  let bBox : Fin d → ℝ := fun i =>
    if i = bc.j0 then (if bc.sgn then A_hi else -A_lo)
    else bc.hi i * A_lo + δ0
  have hab : ∀ i : Fin d, aBox i ≤ bBox i := by
    intro i; simp only [aBox, bBox]
    split_ifs with h1 h2
    · linarith
    · linarith
    · have := bc.hlo_lt i h1; nlinarith [hL_large]
  have hmem : ∀ q ∈ T.image qMap, ∀ i : Fin d, aBox i ≤ (q i : ℝ) ∧ (q i : ℝ) ≤ bBox i := by
    intro q hq i
    rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
    rcases Finset.mem_filter.mp hx with ⟨hxH, hcd⟩
    have hzp := holeStrip_cone_z_props hd P r0 w L hw hL_large bc hxH hcd
    have hfl1 : radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c) i - 1 ≤ (qMap x i : ℝ) := by
      linarith [Int.lt_floor_add_one (radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c) i)]
    have hfl2 : (qMap x i : ℝ) ≤ radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c) i :=
      Int.floor_le _
    simp only [aBox, bBox]
    by_cases hi : i = bc.j0
    · subst hi
      simp only [↓reduceIte]
      cases hs : bc.sgn
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have h1 := hzp.1; have h2 := hzp.2.1
        simp only [BoxCone.signVal, hs, Bool.false_eq_true, ↓reduceIte] at h1 h2
        exact ⟨by linarith, by linarith⟩
      · simp only [↓reduceIte]
        have h1 := hzp.1; have h2 := hzp.2.1
        simp only [BoxCone.signVal, hs, ↓reduceIte, one_mul] at h1 h2
        exact ⟨by linarith, by linarith⟩
    · rw [ite_eq_right hi, ite_eq_right hi]
      have hbi := hzp.2.2.2.1 i hi
      exact ⟨by linarith [hbi.1], by linarith [hbi.2]⟩
  calc ((T.image qMap).card : ℝ)
      ≤ ∏ i : Fin d, (bBox i - aBox i + 1) := card_pi_subset_box _ aBox bBox hab hmem
    _ = (bBox bc.j0 - aBox bc.j0 + 1) *
        ∏ i ∈ Finset.univ.erase bc.j0, (bBox i - aBox i + 1) :=
        (Finset.mul_prod_erase _ _ (Finset.mem_univ bc.j0)).symm
    _ ≤ (δ0 + 2) * (Δ * (L : ℝ) + 2 * δ0 + 2) ^ (d - 1) := by
        have hj0_eq : bBox bc.j0 - aBox bc.j0 + 1 = δ0 + 2 := by
          simp only [aBox, bBox, ↓reduceIte]
          cases bc.sgn <;> simp [A_lo, A_hi] <;> ring
        rw [hj0_eq]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ∏ i ∈ Finset.univ.erase bc.j0, (bBox i - aBox i + 1)
            ≤ ∏ _i ∈ Finset.univ.erase bc.j0, (Δ * (L : ℝ) + 2 * δ0 + 2) := by
              refine prod_le_prod_of_nonneg _ (fun i _ => by linarith [hab i]) fun i hi => ?_
              have hi' : i ≠ bc.j0 := (Finset.mem_erase.mp hi).1
              simp only [aBox, bBox, ite_eq_right hi']
              have hAlo_le : A_lo ≤ (L : ℝ) := by linarith
              have hmul : (bc.hi i - bc.lo i) * A_lo ≤ Δ * (L : ℝ) :=
                mul_le_mul (hwidth i hi') hAlo_le (le_of_lt hL_large) hΔ
              linarith
          _ = (Δ * (L : ℝ) + 2 * δ0 + 2) ^ (d - 1) := by
              rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ bc.j0),
                Finset.card_univ, Fintype.card_fin]

private lemma card_holeStrip_slope_piece_le {d : ℕ} (hd : 2 ≤ d) (P : RadialProfile d)
    (r0 : ℕ) (w : ℕ → ℝ) (L : ℕ) (hw : 0 ≤ w L)
    (hL_large : 0 < (L : ℝ) - w L - (3 / P.m + 2 * P.D / P.m ^ 2) * (r0 : ℝ))
    (bc : BoxCone d) {t Δ : ℝ} (ht : 0 < t) (hΔ : 0 ≤ Δ)
    (hwidth : ∀ i, i ≠ bc.j0 → bc.hi i - bc.lo i ≤ Δ)
    (k : WallIdx d bc.j0) :
    let CF := 3 * P.M + 2 * P.D
    let δ0 := (3 / P.m + 2 * P.D / P.m ^ 2) * (r0 : ℝ)
    (((holeStrip P r0 w L).filter fun x =>
        0 ≤ coneDepth hd bc (siteToReal x - (L : ℝ) • P.c) ∧
        euclidDot (wallNormal bc k) (radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)) < t / P.m).card : ℝ) ≤
      (2 * CF + 1) ^ d * (δ0 + 2) * (Real.sqrt 2 * (t / P.m) + 2 * δ0 + 2) *
        (Δ * (L : ℝ) + 2 * δ0 + 2) ^ (d - 2) := by
  set CF := 3 * P.M + 2 * P.D
  set δ0 := (3 / P.m + 2 * P.D / P.m ^ 2) * (r0 : ℝ)
  set A_hi := (L : ℝ) - w L
  set A_lo := A_hi - δ0
  have hδ0_nn : 0 ≤ δ0 := by have := P.hm; have := P.hD; positivity
  have hCF_nn : 0 ≤ CF := by have := lt_of_lt_of_le P.hm P.hM; have := P.hD; positivity
  have htm_pos : 0 < t / P.m := div_pos ht P.hm
  let qMap : (Fin d → ℤ) → (Fin d → ℤ) := fun x i =>
    Int.floor (radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c) i)
  set T := (holeStrip P r0 w L).filter fun x =>
    0 ≤ coneDepth hd bc (siteToReal x - (L : ℝ) • P.c) ∧
    euclidDot (wallNormal bc k) (radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)) < t / P.m
  refine (card_le_mul_card_floor_radialMapInv P L T).trans ?_
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let aBox : Fin d → ℝ := fun i =>
    if i = bc.j0 then (if bc.sgn then A_lo - 1 else -A_hi - 1)
    else if i = k.1.1 then
      if k.2 then bc.hi i * A_lo - δ0 - Real.sqrt 2 * (t / P.m) - 1
      else bc.lo i * A_lo - δ0 - 1
    else bc.lo i * A_lo - δ0 - 1
  let bBox : Fin d → ℝ := fun i =>
    if i = bc.j0 then (if bc.sgn then A_hi else -A_lo)
    else if i = k.1.1 then
      if k.2 then bc.hi i * A_lo + δ0
      else bc.lo i * A_lo + δ0 + Real.sqrt 2 * (t / P.m)
    else bc.hi i * A_lo + δ0
  have hab : ∀ i : Fin d, aBox i ≤ bBox i := by
    intro i; simp only [aBox, bBox]
    have hrtm : 0 ≤ Real.sqrt 2 * (t / P.m) := by positivity
    split_ifs with h1 h2 h3
    · linarith
    · linarith
    · linarith
    · linarith
    · have := bc.hlo_lt i h1; nlinarith [hL_large]
  have hmem : ∀ q ∈ T.image qMap, ∀ i : Fin d, aBox i ≤ (q i : ℝ) ∧ (q i : ℝ) ≤ bBox i := by
    intro q hq i
    rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
    rcases Finset.mem_filter.mp hx with ⟨hxH, hcd, hxk_lt⟩
    have hzp := holeStrip_cone_z_props hd P r0 w L hw hL_large bc hxH hcd
    set z := radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)
    have hfl1 : z i - 1 ≤ (qMap x i : ℝ) := by linarith [Int.lt_floor_add_one (z i)]
    have hfl2 : (qMap x i : ℝ) ≤ z i := Int.floor_le (z i)
    simp only [aBox, bBox]
    by_cases hi : i = bc.j0
    · subst hi
      simp only [↓reduceIte]
      cases hs : bc.sgn
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have h1 := hzp.1; have h2 := hzp.2.1
        simp only [BoxCone.signVal, hs, Bool.false_eq_true, ↓reduceIte] at h1 h2
        exact ⟨by linarith, by linarith⟩
      · simp only [↓reduceIte]
        have h1 := hzp.1; have h2 := hzp.2.1
        simp only [BoxCone.signVal, hs, ↓reduceIte, one_mul] at h1 h2
        exact ⟨by linarith, by linarith⟩
    · rw [ite_eq_right hi, ite_eq_right hi]
      have hbi := hzp.2.2.2.1 i hi
      by_cases h2 : i = k.1.1
      · rw [ite_eq_left h2, ite_eq_left h2]
        rw [wallNormal_dot] at hxk_lt
        have hlo_abs : |bc.lo k.1.1| ≤ 1 :=
          abs_le.mpr ⟨bc.hlo_ge k.1.1 k.1.2, (bc.hlo_lt k.1.1 k.1.2).le.trans (bc.hhi_le k.1.1 k.1.2)⟩
        have hhi_abs : |bc.hi k.1.1| ≤ 1 :=
          abs_le.mpr ⟨(bc.hlo_ge k.1.1 k.1.2).trans (bc.hlo_lt k.1.1 k.1.2).le, bc.hhi_le k.1.1 k.1.2⟩
        have hdiff_nn : 0 ≤ bc.signVal * z bc.j0 - A_lo := by linarith [hzp.1]
        have hdiff_le : bc.signVal * z bc.j0 - A_lo ≤ δ0 := by linarith [hzp.2.1]
        cases hk2 : k.2
        · simp only [hk2, Bool.false_eq_true, ↓reduceIte] at hxk_lt ⊢
          have hsq : Real.sqrt (1 + (bc.lo k.1.1) ^ 2) ≤ Real.sqrt 2 := by
            apply Real.sqrt_le_sqrt; have := abs_le.mp hlo_abs; nlinarith
          have hpos_sq : 0 < Real.sqrt (1 + (bc.lo k.1.1) ^ 2) := by positivity
          have hmul : z k.1.1 - bc.lo k.1.1 * (bc.signVal * z bc.j0) <
              (t / P.m) * Real.sqrt (1 + (bc.lo k.1.1) ^ 2) := (div_lt_iff₀ hpos_sq).mp hxk_lt
          have hlo_shift : bc.lo k.1.1 * (bc.signVal * z bc.j0) ≤ bc.lo k.1.1 * A_lo + δ0 := by
            have := (abs_le.mp hlo_abs).2; nlinarith
          subst h2
          exact ⟨by linarith [hbi.1], by nlinarith⟩
        · simp only [hk2, ↓reduceIte] at hxk_lt ⊢
          have hsq : Real.sqrt (1 + (bc.hi k.1.1) ^ 2) ≤ Real.sqrt 2 := by
            apply Real.sqrt_le_sqrt; have := abs_le.mp hhi_abs; nlinarith
          have hpos_sq : 0 < Real.sqrt (1 + (bc.hi k.1.1) ^ 2) := by positivity
          have hmul : bc.hi k.1.1 * (bc.signVal * z bc.j0) - z k.1.1 <
              (t / P.m) * Real.sqrt (1 + (bc.hi k.1.1) ^ 2) := (div_lt_iff₀ hpos_sq).mp hxk_lt
          have hhi_shift : bc.hi k.1.1 * A_lo - δ0 ≤ bc.hi k.1.1 * (bc.signVal * z bc.j0) := by
            have := (abs_le.mp hhi_abs).1; nlinarith
          subst h2
          exact ⟨by nlinarith, by linarith [hbi.2]⟩
      · rw [ite_eq_right h2, ite_eq_right h2]
        exact ⟨by linarith [hbi.1], by linarith [hbi.2]⟩
  calc ((T.image qMap).card : ℝ)
      ≤ ∏ i : Fin d, (bBox i - aBox i + 1) := card_pi_subset_box _ aBox bBox hab hmem
    _ = (bBox bc.j0 - aBox bc.j0 + 1) *
        ((bBox k.1.1 - aBox k.1.1 + 1) *
          ∏ i ∈ (Finset.univ.erase bc.j0).erase k.1.1, (bBox i - aBox i + 1)) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ bc.j0),
          ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨k.1.2, Finset.mem_univ k.1.1⟩)]
    _ ≤ (δ0 + 2) * ((Real.sqrt 2 * (t / P.m) + 2 * δ0 + 2) *
          (Δ * (L : ℝ) + 2 * δ0 + 2) ^ (d - 2)) := by
        have hj0_eq : bBox bc.j0 - aBox bc.j0 + 1 = δ0 + 2 := by
          simp only [aBox, bBox, ↓reduceIte]
          cases bc.sgn <;> simp [A_lo, A_hi] <;> ring
        have hk1_eq : bBox k.1.1 - aBox k.1.1 + 1 = Real.sqrt 2 * (t / P.m) + 2 * δ0 + 2 := by
          simp only [aBox, bBox, ite_eq_right k.1.2, ↓reduceIte]
          cases k.2 <;> simp <;> ring
        rw [hj0_eq, hk1_eq]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
        calc ∏ i ∈ (Finset.univ.erase bc.j0).erase k.1.1, (bBox i - aBox i + 1)
            ≤ ∏ _i ∈ (Finset.univ.erase bc.j0).erase k.1.1, (Δ * (L : ℝ) + 2 * δ0 + 2) := by
              refine prod_le_prod_of_nonneg _ (fun i _ => by linarith [hab i]) fun i hi => ?_
              have hi1 : i ≠ k.1.1 := (Finset.mem_erase.mp hi).1
              have hi2 : i ≠ bc.j0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
              simp only [aBox, bBox, ite_eq_right hi2, ite_eq_right hi1]
              have hAlo_le : A_lo ≤ (L : ℝ) := by linarith
              have hmul : (bc.hi i - bc.lo i) * A_lo ≤ Δ * (L : ℝ) :=
                mul_le_mul (hwidth i hi2) hAlo_le (le_of_lt hL_large) hΔ
              linarith
          _ = (Δ * (L : ℝ) + 2 * δ0 + 2) ^ (d - 2) := by
              rw [Finset.prod_const,
                Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨k.1.2, Finset.mem_univ k.1.1⟩),
                Finset.card_erase_of_mem (Finset.mem_univ bc.j0),
                Finset.card_univ, Fintype.card_fin, Nat.sub_sub]

private lemma card_holeStrip_slope_le {d : ℕ} (hd : 2 ≤ d) (P : RadialProfile d)
    (r0 : ℕ) (w : ℕ → ℝ) (L : ℕ) (hw : 0 ≤ w L)
    (hL_large : 0 < (L : ℝ) - w L - (3 / P.m + 2 * P.D / P.m ^ 2) * (r0 : ℝ))
    (bc : BoxCone d) {t Δ : ℝ} (ht : 0 < t) (hΔ : 0 ≤ Δ)
    (hwidth : ∀ i, i ≠ bc.j0 → bc.hi i - bc.lo i ≤ Δ) :
    let CF := 3 * P.M + 2 * P.D
    let δ0 := (3 / P.m + 2 * P.D / P.m ^ 2) * (r0 : ℝ)
    (((holeStrip P r0 w L).filter fun x =>
        0 ≤ coneDepth hd bc (siteToReal x - (L : ℝ) • P.c) ∧
        coneDepth hd bc (siteToReal x - (L : ℝ) • P.c) < t).card : ℝ) ≤
      (2 * CF + 1) ^ d * (2 * (d : ℝ)) * (δ0 + 2) *
        (Real.sqrt 2 * (t / P.m) + 2 * δ0 + 2) * (Δ * (L : ℝ) + 2 * δ0 + 2) ^ (d - 2) := by
  have : Nonempty (WallIdx d bc.j0) := wallIdx_nonempty hd bc.j0
  set CF := 3 * P.M + 2 * P.D
  set δ0 := (3 / P.m + 2 * P.D / P.m ^ 2) * (r0 : ℝ)
  have hδ0_nn : 0 ≤ δ0 := by have := P.hm; have := P.hD; positivity
  have hCF_nn : 0 ≤ CF := by have := lt_of_lt_of_le P.hm P.hM; have := P.hD; positivity
  set S := (holeStrip P r0 w L).filter fun x =>
    0 ≤ coneDepth hd bc (siteToReal x - (L : ℝ) • P.c) ∧
    coneDepth hd bc (siteToReal x - (L : ℝ) • P.c) < t
  let piece : WallIdx d bc.j0 → Finset (Fin d → ℤ) := fun k =>
    (holeStrip P r0 w L).filter fun x =>
      0 ≤ coneDepth hd bc (siteToReal x - (L : ℝ) • P.c) ∧
      euclidDot (wallNormal bc k) (radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)) < t / P.m
  have hcover : S ⊆ Finset.univ.biUnion piece := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxH, hcd, hlt⟩
    have hlt_z := (holeStrip_cone_z_props hd P r0 w L hw hL_large bc hxH hcd).2.2.2.2 t hlt
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun k : WallIdx d bc.j0 =>
        euclidDot (wallNormal bc k) (radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)))
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k,
      Finset.mem_filter.mpr ⟨hxH, hcd, by rwa [← hk]⟩⟩
  calc (S.card : ℝ)
      ≤ ((Finset.univ.biUnion piece).card : ℝ) := by exact_mod_cast Finset.card_le_card hcover
    _ ≤ ∑ k : WallIdx d bc.j0, ((piece k).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _k : WallIdx d bc.j0,
          ((2 * CF + 1) ^ d * (δ0 + 2) * (Real.sqrt 2 * (t / P.m) + 2 * δ0 + 2) *
            (Δ * (L : ℝ) + 2 * δ0 + 2) ^ (d - 2)) :=
        Finset.sum_le_sum fun k _ =>
          card_holeStrip_slope_piece_le hd P r0 w L hw hL_large bc ht hΔ hwidth k
    _ = (Fintype.card (WallIdx d bc.j0) : ℝ) *
          ((2 * CF + 1) ^ d * (δ0 + 2) * (Real.sqrt 2 * (t / P.m) + 2 * δ0 + 2) *
            (Δ * (L : ℝ) + 2 * δ0 + 2) ^ (d - 2)) := by simp
    _ ≤ (2 * (d : ℝ)) *
          ((2 * CF + 1) ^ d * (δ0 + 2) * (Real.sqrt 2 * (t / P.m) + 2 * δ0 + 2) *
            (Δ * (L : ℝ) + 2 * δ0 + 2) ^ (d - 2)) := by
        have hcard : (Fintype.card (WallIdx d bc.j0) : ℝ) ≤ 2 * (d : ℝ) := by
          rw [Fintype.card_prod, Fintype.card_bool]
          have hsub : Fintype.card {i : Fin d // i ≠ bc.j0} ≤ d := by simp
          have hmul : Fintype.card {i : Fin d // i ≠ bc.j0} * 2 ≤ 2 * d := by omega
          exact_mod_cast hmul
        have htm_nn : 0 ≤ Real.sqrt 2 * (t / P.m) + 2 * δ0 + 2 := by have := P.hm; positivity
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (2 * CF + 1) ^ d * (2 * (d : ℝ)) * (δ0 + 2) *
          (Real.sqrt 2 * (t / P.m) + 2 * δ0 + 2) * (Δ * (L : ℝ) + 2 * δ0 + 2) ^ (d - 2) := by ring

/-! ## Section 4: Macro-Box / Face-Interval Cones, DPP Matrix Encoding, and Bridge Lemma -/

/-! ### 4A. BoxCones for Macro Boxes and 2D Face Intervals -/

private def macroBoxCone {d : ℕ} (J : ℕ) (hJ : 0 < J)
    (W : (Fin d × Bool) × (Fin d → Fin J)) : BoxCone d where
  j0 := W.1.1
  sgn := W.1.2
  lo := fun i => -1 + 2 * ((W.2 i).val : ℝ) / (J : ℝ)
  hi := fun i => -1 + 2 * (((W.2 i).val + 1 : ℕ) : ℝ) / (J : ℝ)
  hlo_ge := fun i _ => by
    have hJpos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
    have hnn : 0 ≤ 2 * ((W.2 i).val : ℝ) / (J : ℝ) := by positivity
    linarith
  hhi_le := fun i _ => by
    have hJpos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
    have hle : (((W.2 i).val + 1 : ℕ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast (W.2 i).isLt
    have hdiv : 2 * (((W.2 i).val + 1 : ℕ) : ℝ) / (J : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hJpos]; linarith
    linarith
  hlo_lt := fun i _ => by
    have hJpos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
    push_cast
    have : 2 * ((W.2 i).val : ℝ) / (J : ℝ) < 2 * (((W.2 i).val : ℝ) + 1) / (J : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hJpos]; linarith
    linarith

private lemma macroBoxCone_width {d : ℕ} (J : ℕ) (hJ : 0 < J)
    (W : (Fin d × Bool) × (Fin d → Fin J)) (i : Fin d) :
    (macroBoxCone J hJ W).hi i - (macroBoxCone J hJ W).lo i = 2 / (J : ℝ) := by
  simp only [macroBoxCone, Nat.cast_add, Nat.cast_one]
  ring

private lemma faceIndexOf_spec {d : ℕ} (hd : 0 < d) {y : Fin d → ℝ} (_hy : y ≠ 0) :
    let f := faceIndexOf hd y
    |y f.1| = ‖y‖ ∧ (if f.2 then (1 : ℝ) else -1) * y f.1 = ‖y‖ := by
  unfold faceIndexOf
  set S := Finset.univ.filter fun j : Fin d => |y j| = ‖y‖
  have hS : S.Nonempty := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
      (fun j : Fin d => ‖y j‖₊)
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩⟩
    have hnorm : ‖y‖ = ((Finset.univ.sup (fun j : Fin d => ‖y j‖₊) : NNReal) : ℝ) := Pi.norm_def y
    rw [Finset.sup'_eq_sup] at hj
    rw [hnorm, hj]
    exact (Real.norm_eq_abs (y j)).symm
  simp only [hS, ↓reduceDIte]
  set j0 := S.min' hS
  have hj0 : |y j0| = ‖y‖ := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  refine ⟨hj0, ?_⟩
  by_cases hpos : 0 ≤ y j0
  · simp only [hpos, decide_true, ↓reduceIte, one_mul]
    rw [← abs_of_nonneg hpos, hj0]
  · simp only [hpos, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hneg : |y j0| = -y j0 := abs_of_neg (not_le.mp hpos)
    linarith [hj0, hneg]

private lemma faceIndexOf_eq_of_strict {d : ℕ} (hd : 0 < d) {y : Fin d → ℝ}
    (j0 : Fin d) (sgn : Bool)
    (hs : 0 < (if sgn then (1 : ℝ) else -1) * y j0)
    (hstrict : ∀ i : Fin d, i ≠ j0 → |y i| < (if sgn then (1 : ℝ) else -1) * y j0) :
    faceIndexOf hd y = (j0, sgn) ∧ ‖y‖ = (if sgn then (1 : ℝ) else -1) * y j0 := by
  set sv : ℝ := if sgn then 1 else -1
  have hsv_abs : |sv| = 1 := by unfold sv; split_ifs <;> norm_num
  have hyj0_abs : |y j0| = sv * y j0 := by
    have := abs_of_pos hs
    rw [abs_mul, hsv_abs, one_mul] at this
    exact this
  have hnorm : ‖y‖ = sv * y j0 := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (le_of_lt hs)).mpr fun i => ?_
      rw [Real.norm_eq_abs]
      by_cases hi : i = j0
      · subst hi; exact le_of_eq hyj0_abs
      · exact le_of_lt (hstrict i hi)
    · rw [← hyj0_abs]; simpa [Real.norm_eq_abs] using norm_le_pi_norm y j0
  refine ⟨?_, hnorm⟩
  unfold faceIndexOf
  set S := Finset.univ.filter fun j : Fin d => |y j| = ‖y‖
  have hSeq : S = {j0} := by
    ext i
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hi
      by_contra hne
      have := hstrict i hne
      linarith
    · rintro rfl; rw [hyj0_abs, hnorm]
  have hS : S.Nonempty := by rw [hSeq]; exact Finset.singleton_nonempty j0
  simp only [hS, ↓reduceDIte]
  have hmin : S.min' hS = j0 := by
    have hmem : S.min' hS ∈ S := Finset.min'_mem S hS
    rw [← Finset.mem_singleton, ← hSeq]
    exact hmem
  rw [hmin]
  congr 1
  cases hsgn : sgn
  · simp only [sv, hsgn, Bool.false_eq_true, ↓reduceIte] at hs
    have hneg : ¬ (0 ≤ y j0) := by linarith
    simp [hneg]
  · simp only [sv, hsgn, ↓reduceIte, one_mul] at hs
    have hpos : 0 ≤ y j0 := le_of_lt hs
    simp [hpos]

private lemma macroBox_mem_imp_coneDepth_nonneg {d : ℕ} (hd : 2 ≤ d) (P : RadialProfile d)
    (L J : ℕ) (hJ : 0 < J) (W : (Fin d × Bool) × (Fin d → Fin J))
    {x : Fin d → ℤ} (hy_ne : siteToReal x - (L : ℝ) • P.c ≠ 0)
    (hmem : macroBoxOfSite (by omega) P L J hJ x = W) :
    0 ≤ coneDepth hd (macroBoxCone J hJ W) (siteToReal x - (L : ℝ) • P.c) := by
  set y := siteToReal x - (L : ℝ) • P.c
  have hJpos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hny_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  have hface_eq : faceIndexOf (by omega) y = W.1 := congrArg Prod.fst hmem
  have hspec := faceIndexOf_spec (by omega) hy_ne
  rw [hface_eq] at hspec
  have hsy : (macroBoxCone J hJ W).signVal * y W.1.1 = ‖y‖ := hspec.2
  rw [coneDepth_nonneg_iff]
  intro i hi
  change i ≠ W.1.1 at hi
  change (-1 + 2 * ((W.2 i).val : ℝ) / (J : ℝ)) * ((macroBoxCone J hJ W).signVal * y W.1.1) ≤ y i ∧
    y i ≤ (-1 + 2 * (((W.2 i).val + 1 : ℕ) : ℝ) / (J : ℝ)) * ((macroBoxCone J hJ W).signVal * y W.1.1)
  rw [hsy]
  set u : ℝ := y i / ‖y‖
  have hu_abs : |u| ≤ 1 := by
    rw [abs_div, abs_of_pos hny_pos, div_le_one hny_pos]
    simpa [Real.norm_eq_abs] using norm_le_pi_norm y i
  have hu_ge : -1 ≤ u := (abs_le.mp hu_abs).1
  have hu_le : u ≤ 1 := (abs_le.mp hu_abs).2
  have hcoords : (macroBoxOfSite (by omega) P L J hJ x).2 i = W.2 i :=
    congrFun (congrArg Prod.snd hmem) i
  have hval : min (J - 1) (Int.toNat (Int.floor (((u + 1) / 2) * (J : ℝ)))) = (W.2 i).val := by
    have h1 := congrArg Fin.val hcoords
    dsimp only [macroBoxOfSite] at h1
    change (if i = (faceIndexOf (by omega) y).1 then (⟨0, hJ⟩ : Fin J)
      else ⟨min (J - 1) (Int.toNat (Int.floor (((if ‖y‖ = 0 then 0 else y i / ‖y‖) + 1) / 2 * (J : ℝ)))), _⟩).val = (W.2 i).val at h1
    simp only [hface_eq, hi, ne_of_gt hny_pos, ↓reduceIte] at h1
    exact h1
  have hfl_nn : 0 ≤ Int.floor (((u + 1) / 2) * (J : ℝ)) :=
    Int.floor_nonneg.mpr (by nlinarith)
  have htoNat : ((Int.toNat (Int.floor (((u + 1) / 2) * (J : ℝ))) : ℕ) : ℝ) =
      (Int.floor (((u + 1) / 2) * (J : ℝ)) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hfl_nn
  have hlo_u : -1 + 2 * ((W.2 i).val : ℝ) / (J : ℝ) ≤ u := by
    have hle1 : (W.2 i).val ≤ Int.toNat (Int.floor (((u + 1) / 2) * (J : ℝ))) := by
      rw [← hval]; exact Nat.min_le_right _ _
    have hle2 : ((W.2 i).val : ℝ) ≤ (Int.floor (((u + 1) / 2) * (J : ℝ)) : ℝ) := by
      rw [← htoNat]; exact_mod_cast hle1
    have hle3 : ((W.2 i).val : ℝ) ≤ ((u + 1) / 2) * (J : ℝ) := hle2.trans (Int.floor_le _)
    have hdiv : 2 * ((W.2 i).val : ℝ) / (J : ℝ) ≤ u + 1 := by
      rw [div_le_iff₀ hJpos]; linarith
    linarith
  have hhi_u : u ≤ -1 + 2 * (((W.2 i).val + 1 : ℕ) : ℝ) / (J : ℝ) := by
    by_cases htop : (W.2 i).val = J - 1
    · have h1 : (((W.2 i).val + 1 : ℕ) : ℝ) = (J : ℝ) := by
        have : (W.2 i).val + 1 = J := by omega
        exact_mod_cast this
      rw [h1, mul_div_cancel_right₀ _ (ne_of_gt hJpos)]
      linarith
    · have hlt_J : (W.2 i).val < J - 1 := by omega
      have heq_nat : Int.toNat (Int.floor (((u + 1) / 2) * (J : ℝ))) = (W.2 i).val := by
        omega
      have hfl_eq : (Int.floor (((u + 1) / 2) * (J : ℝ)) : ℝ) = ((W.2 i).val : ℝ) := by
        rw [← htoNat, heq_nat]
      have hlt_fl : ((u + 1) / 2) * (J : ℝ) < ((W.2 i).val : ℝ) + 1 := by
        rw [← hfl_eq]; exact Int.lt_floor_add_one _
      have hdiv : u + 1 < 2 * (((W.2 i).val + 1 : ℕ) : ℝ) / (J : ℝ) := by
        rw [lt_div_iff₀ hJpos]; push_cast; linarith
      linarith
  have hy_eq : y i = u * ‖y‖ := by simp only [u]; field_simp [ne_of_gt hny_pos]
  rw [hy_eq]
  exact ⟨mul_le_mul_of_nonneg_right hlo_u (le_of_lt hny_pos),
         mul_le_mul_of_nonneg_right hhi_u (le_of_lt hny_pos)⟩

private lemma coneDepth_pos_imp_macroBox_mem {d : ℕ} (hd : 2 ≤ d) (P : RadialProfile d)
    (L J : ℕ) (hJ : 0 < J) (W : (Fin d × Bool) × (Fin d → Fin J))
    (hW0 : W.2 W.1.1 = ⟨0, hJ⟩)
    {x : Fin d → ℤ}
    (hpos : 0 < coneDepth hd (macroBoxCone J hJ W) (siteToReal x - (L : ℝ) • P.c)) :
    macroBoxOfSite (by omega) P L J hJ x = W := by
  have : Nonempty (WallIdx d W.1.1) := wallIdx_nonempty hd W.1.1
  set y := siteToReal x - (L : ℝ) • P.c
  have hJpos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hstrict := (coneDepth_pos_iff hd (macroBoxCone J hJ W) y).mp hpos
  dsimp only [macroBoxCone, BoxCone.signVal] at hstrict
  obtain ⟨⟨i0, hi0⟩, _⟩ := Classical.arbitrary (WallIdx d W.1.1)
  have hsi0 := hstrict i0 hi0
  have hlt0 : (-1 + 2 * ((W.2 i0).val : ℝ) / (J : ℝ)) < (-1 + 2 * (((W.2 i0).val + 1 : ℕ) : ℝ) / (J : ℝ)) :=
    (macroBoxCone J hJ W).hlo_lt i0 hi0
  have hsy_pos : 0 < (if W.1.2 then (1 : ℝ) else -1) * y W.1.1 := by
    nlinarith only [hsi0, hlt0]
  have habs_strict : ∀ i : Fin d, i ≠ W.1.1 → |y i| < (if W.1.2 then (1 : ℝ) else -1) * y W.1.1 := by
    intro i hi
    have hb := hstrict i hi
    have hlo : -1 ≤ -1 + 2 * ((W.2 i).val : ℝ) / (J : ℝ) := (macroBoxCone J hJ W).hlo_ge i hi
    have hhi : -1 + 2 * (((W.2 i).val + 1 : ℕ) : ℝ) / (J : ℝ) ≤ 1 := (macroBoxCone J hJ W).hhi_le i hi
    rw [abs_lt]
    exact ⟨by nlinarith only [hb, hlo, hsy_pos], by nlinarith only [hb, hhi, hsy_pos]⟩
  have hface := faceIndexOf_eq_of_strict (by omega) W.1.1 W.1.2 hsy_pos habs_strict
  have hny_pos : 0 < ‖y‖ := by linarith only [hface.2, hsy_pos]
  apply Prod.ext
  · exact hface.1
  · ext i
    dsimp only [macroBoxOfSite]
    change (if i = (faceIndexOf (by omega) y).1 then (⟨0, hJ⟩ : Fin J)
      else ⟨min (J - 1) (Int.toNat (Int.floor (((if ‖y‖ = 0 then 0 else y i / ‖y‖) + 1) / 2 * (J : ℝ)))), _⟩).val = (W.2 i).val
    by_cases hi : i = W.1.1
    · subst hi; simp [hface.1, hW0]
    · simp only [hface.1, hi, ne_of_gt hny_pos, ↓reduceIte]
      have hb := hstrict i hi
      rw [← hface.2] at hb
      set u := y i / ‖y‖
      have hu1 : -1 + 2 * ((W.2 i).val : ℝ) / (J : ℝ) < u := by
        rw [lt_div_iff₀ hny_pos]; exact hb.1
      have hu2 : u < -1 + 2 * (((W.2 i).val + 1 : ℕ) : ℝ) / (J : ℝ) := by
        rw [div_lt_iff₀ hny_pos]; exact hb.2
      have hsc1 : ((W.2 i).val : ℝ) < ((u + 1) / 2) * (J : ℝ) := by
        have : 2 * ((W.2 i).val : ℝ) / (J : ℝ) < u + 1 := by linarith only [hu1]
        rw [div_lt_iff₀ hJpos] at this; linarith only [this]
      have hsc2 : ((u + 1) / 2) * (J : ℝ) < ((W.2 i).val : ℝ) + 1 := by
        have : u + 1 < 2 * (((W.2 i).val + 1 : ℕ) : ℝ) / (J : ℝ) := by linarith only [hu2]
        rw [lt_div_iff₀ hJpos] at this; push_cast at this; linarith only [this]
      have hfl : Int.floor (((u + 1) / 2) * (J : ℝ)) = ((W.2 i).val : ℤ) :=
        Int.floor_eq_iff.mpr ⟨by exact_mod_cast le_of_lt hsc1, by exact_mod_cast hsc2⟩
      rw [hfl, Int.toNat_natCast, Nat.min_eq_right (by have := (W.2 i).isLt; omega)]

private def faceIntervalCone2D (Pfine : ℕ) (hPf : 0 < Pfine) (face : Fin 2 × Bool)
    (aIdx bIdx : Fin Pfine) (hab : aIdx ≤ bIdx) : BoxCone 2 where
  j0 := face.1
  sgn := face.2
  lo := fun _ => -1 + 2 * (aIdx.val : ℝ) / (Pfine : ℝ)
  hi := fun _ => -1 + 2 * ((bIdx.val + 1 : ℕ) : ℝ) / (Pfine : ℝ)
  hlo_ge := fun _ _ => by
    have hPpos : (0 : ℝ) < (Pfine : ℝ) := Nat.cast_pos.mpr hPf
    have hnn : 0 ≤ 2 * (aIdx.val : ℝ) / (Pfine : ℝ) := by positivity
    linarith
  hhi_le := fun _ _ => by
    have hPpos : (0 : ℝ) < (Pfine : ℝ) := Nat.cast_pos.mpr hPf
    have hle : ((bIdx.val + 1 : ℕ) : ℝ) ≤ (Pfine : ℝ) := by exact_mod_cast bIdx.isLt
    have hdiv : 2 * ((bIdx.val + 1 : ℕ) : ℝ) / (Pfine : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hPpos]; linarith
    linarith
  hlo_lt := fun _ _ => by
    have hPpos : (0 : ℝ) < (Pfine : ℝ) := Nat.cast_pos.mpr hPf
    have hab_nat : aIdx.val ≤ bIdx.val := hab
    have hlt : (aIdx.val : ℝ) < ((bIdx.val + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : aIdx.val < bIdx.val + 1)
    have hdiv : 2 * (aIdx.val : ℝ) / (Pfine : ℝ) < 2 * ((bIdx.val + 1 : ℕ) : ℝ) / (Pfine : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hPpos]; linarith
    linarith

private lemma faceInterval2D_mem_imp_coneDepth_nonneg (P : RadialProfile 2) (L Pfine : ℕ)
    (hPf : 0 < Pfine) (face : Fin 2 × Bool) (aIdx bIdx : Fin Pfine) (hab : aIdx ≤ bIdx)
    {x : Fin 2 → ℤ} (hy_ne : siteToReal x - (L : ℝ) • P.c ≠ 0)
    (hmem : let box := macroBoxOfSite (by omega) P L Pfine hPf x
            let other : Fin 2 := if face.1 = 0 then 1 else 0
            box.1 = face ∧ aIdx ≤ box.2 other ∧ box.2 other ≤ bIdx) :
    0 ≤ coneDepth (le_refl 2) (faceIntervalCone2D Pfine hPf face aIdx bIdx hab)
      (siteToReal x - (L : ℝ) • P.c) := by
  set y := siteToReal x - (L : ℝ) • P.c
  have hPpos : (0 : ℝ) < (Pfine : ℝ) := Nat.cast_pos.mpr hPf
  have hny_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  have hspec := faceIndexOf_spec (by omega : 0 < 2) hy_ne
  have hface_eq : faceIndexOf (by omega) y = face := hmem.1
  rw [hface_eq] at hspec
  have hsy : (faceIntervalCone2D Pfine hPf face aIdx bIdx hab).signVal * y face.1 = ‖y‖ := hspec.2
  rw [coneDepth_nonneg_iff]
  intro i hi
  rcases face with ⟨f1, f2⟩
  change i ≠ f1 at hi
  set other : Fin 2 := if f1 = 0 then 1 else 0
  have hi_eq : i = other := by
    fin_cases i <;> fin_cases f1 <;> simp_all [other]
  subst hi_eq
  change (-1 + 2 * (aIdx.val : ℝ) / (Pfine : ℝ)) *
      ((faceIntervalCone2D Pfine hPf (f1, f2) aIdx bIdx hab).signVal * y f1) ≤ y other ∧
    y other ≤ (-1 + 2 * ((bIdx.val + 1 : ℕ) : ℝ) / (Pfine : ℝ)) *
      ((faceIntervalCone2D Pfine hPf (f1, f2) aIdx bIdx hab).signVal * y f1)
  rw [hsy]
  set u : ℝ := y other / ‖y‖
  have hu_abs : |u| ≤ 1 := by
    rw [abs_div, abs_of_pos hny_pos, div_le_one hny_pos]
    simpa [Real.norm_eq_abs] using norm_le_pi_norm y other
  have hu_ge : -1 ≤ u := (abs_le.mp hu_abs).1
  have hu_le : u ≤ 1 := (abs_le.mp hu_abs).2
  set idx := Int.toNat (Int.floor (((u + 1) / 2) * (Pfine : ℝ)))
  have hbox_val : (macroBoxOfSite (by omega) P L Pfine hPf x).2 other =
      ⟨min (Pfine - 1) idx, Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hPf Nat.one_pos)⟩ := by
    dsimp only [macroBoxOfSite]
    change (if other = (faceIndexOf (by omega) y).1 then (⟨0, hPf⟩ : Fin Pfine)
      else ⟨min (Pfine - 1) (Int.toNat (Int.floor (((if ‖y‖ = 0 then 0 else y other / ‖y‖) + 1) / 2 * (Pfine : ℝ)))), _⟩) = _
    simp only [hface_eq, hi, ne_of_gt hny_pos, ↓reduceIte, u, idx]
  have ha_le : aIdx.val ≤ min (Pfine - 1) idx := by
    have := hmem.2.1; rw [hbox_val] at this; exact this
  have hb_ge : min (Pfine - 1) idx ≤ bIdx.val := by
    have := hmem.2.2; rw [hbox_val] at this; exact this
  have hfl_nn : 0 ≤ Int.floor (((u + 1) / 2) * (Pfine : ℝ)) :=
    Int.floor_nonneg.mpr (by nlinarith)
  have htoNat : (idx : ℝ) = (Int.floor (((u + 1) / 2) * (Pfine : ℝ)) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hfl_nn
  have hlo_u : -1 + 2 * (aIdx.val : ℝ) / (Pfine : ℝ) ≤ u := by
    have hle1 : aIdx.val ≤ idx := ha_le.trans (Nat.min_le_right _ _)
    have hle2 : (aIdx.val : ℝ) ≤ (Int.floor (((u + 1) / 2) * (Pfine : ℝ)) : ℝ) := by
      rw [← htoNat]; exact_mod_cast hle1
    have hle3 : (aIdx.val : ℝ) ≤ ((u + 1) / 2) * (Pfine : ℝ) := hle2.trans (Int.floor_le _)
    have hdiv : 2 * (aIdx.val : ℝ) / (Pfine : ℝ) ≤ u + 1 := by
      rw [div_le_iff₀ hPpos]; linarith
    linarith
  have hhi_u : u ≤ -1 + 2 * ((bIdx.val + 1 : ℕ) : ℝ) / (Pfine : ℝ) := by
    by_cases htop : bIdx.val = Pfine - 1
    · have h1 : ((bIdx.val + 1 : ℕ) : ℝ) = (Pfine : ℝ) := by
        have : bIdx.val + 1 = Pfine := by omega
        exact_mod_cast this
      rw [h1, mul_div_cancel_right₀ _ (ne_of_gt hPpos)]
      linarith
    · have hlt_P : bIdx.val < Pfine - 1 := by omega
      have hidx_le : idx ≤ bIdx.val := by omega
      have hfl_le : (Int.floor (((u + 1) / 2) * (Pfine : ℝ)) : ℝ) ≤ (bIdx.val : ℝ) := by
        rw [← htoNat]; exact_mod_cast hidx_le
      have hlt_fl : ((u + 1) / 2) * (Pfine : ℝ) < (bIdx.val : ℝ) + 1 :=
        (Int.lt_floor_add_one _).trans_le (by linarith)
      have hdiv : u + 1 < 2 * ((bIdx.val + 1 : ℕ) : ℝ) / (Pfine : ℝ) := by
        rw [lt_div_iff₀ hPpos]; push_cast; linarith
      linarith
  have hy_eq : y other = u * ‖y‖ := by simp only [u]; field_simp [ne_of_gt hny_pos]
  rw [hy_eq]
  exact ⟨mul_le_mul_of_nonneg_right hlo_u (le_of_lt hny_pos),
         mul_le_mul_of_nonneg_right hhi_u (le_of_lt hny_pos)⟩

private lemma coneDepth_pos_imp_faceInterval2D_mem (P : RadialProfile 2) (L Pfine : ℕ)
    (hPf : 0 < Pfine) (face : Fin 2 × Bool) (aIdx bIdx : Fin Pfine) (hab : aIdx ≤ bIdx)
    {x : Fin 2 → ℤ}
    (hpos : 0 < coneDepth (le_refl 2) (faceIntervalCone2D Pfine hPf face aIdx bIdx hab)
      (siteToReal x - (L : ℝ) • P.c)) :
    let box := macroBoxOfSite (by omega) P L Pfine hPf x
    let other : Fin 2 := if face.1 = 0 then 1 else 0
    box.1 = face ∧ aIdx ≤ box.2 other ∧ box.2 other ≤ bIdx := by
  rcases face with ⟨f1, f2⟩
  set y := siteToReal x - (L : ℝ) • P.c
  have hPpos : (0 : ℝ) < (Pfine : ℝ) := Nat.cast_pos.mpr hPf
  have hstrict := (coneDepth_pos_iff (le_refl 2) (faceIntervalCone2D Pfine hPf (f1, f2) aIdx bIdx hab) y).mp hpos
  dsimp only [faceIntervalCone2D, BoxCone.signVal] at hstrict
  set other : Fin 2 := if f1 = 0 then 1 else 0
  have hother_ne : other ≠ f1 := by fin_cases f1 <;> simp [other]
  have hso := hstrict other hother_ne
  have hlt0 : (-1 + 2 * (aIdx.val : ℝ) / (Pfine : ℝ)) < (-1 + 2 * ((bIdx.val + 1 : ℕ) : ℝ) / (Pfine : ℝ)) :=
    (faceIntervalCone2D Pfine hPf (f1, f2) aIdx bIdx hab).hlo_lt other hother_ne
  have hsy_pos : 0 < (if f2 then (1 : ℝ) else -1) * y f1 := by
    nlinarith only [hso, hlt0]
  have habs_strict : ∀ i : Fin 2, i ≠ f1 →
      |y i| < (if f2 then (1 : ℝ) else -1) * y f1 := by
    intro i hi
    have hb := hstrict i hi
    have hlo : -1 ≤ -1 + 2 * (aIdx.val : ℝ) / (Pfine : ℝ) :=
      (faceIntervalCone2D Pfine hPf (f1, f2) aIdx bIdx hab).hlo_ge i hi
    have hhi : -1 + 2 * ((bIdx.val + 1 : ℕ) : ℝ) / (Pfine : ℝ) ≤ 1 :=
      (faceIntervalCone2D Pfine hPf (f1, f2) aIdx bIdx hab).hhi_le i hi
    rw [abs_lt]; exact ⟨by nlinarith only [hb, hlo, hsy_pos], by nlinarith only [hb, hhi, hsy_pos]⟩
  have hface := faceIndexOf_eq_of_strict (by omega) f1 f2 hsy_pos habs_strict
  have hny_pos : 0 < ‖y‖ := by linarith only [hface.2, hsy_pos]
  refine ⟨hface.1, ?_, ?_⟩
  · change aIdx.val ≤ ((macroBoxOfSite (by omega) P L Pfine hPf x).2 other).val
    dsimp only [macroBoxOfSite]
    change aIdx.val ≤ (if other = (faceIndexOf (by omega) y).1 then (⟨0, hPf⟩ : Fin Pfine)
      else ⟨min (Pfine - 1) (Int.toNat (Int.floor (((if ‖y‖ = 0 then 0 else y other / ‖y‖) + 1) / 2 * (Pfine : ℝ)))), _⟩).val
    simp only [hface.1, hother_ne, ne_of_gt hny_pos, ↓reduceIte]
    set u := y other / ‖y‖
    have hb1 : (-1 + 2 * (aIdx.val : ℝ) / (Pfine : ℝ)) * ‖y‖ < y other := by
      rw [hface.2]; exact hso.1
    have hu1 : -1 + 2 * (aIdx.val : ℝ) / (Pfine : ℝ) < u := by
      rw [lt_div_iff₀ hny_pos]; exact hb1
    have hsc1 : (aIdx.val : ℝ) < ((u + 1) / 2) * (Pfine : ℝ) := by
      have : 2 * (aIdx.val : ℝ) / (Pfine : ℝ) < u + 1 := by linarith only [hu1]
      rw [div_lt_iff₀ hPpos] at this; linarith only [this]
    have hfl_ge : (aIdx.val : ℤ) ≤ Int.floor (((u + 1) / 2) * (Pfine : ℝ)) :=
      Int.le_floor.mpr (by exact_mod_cast le_of_lt hsc1)
    have hnat_ge : aIdx.val ≤ Int.toNat (Int.floor (((u + 1) / 2) * (Pfine : ℝ))) := by omega
    exact le_min (by have := aIdx.isLt; omega) hnat_ge
  · change ((macroBoxOfSite (by omega) P L Pfine hPf x).2 other).val ≤ bIdx.val
    dsimp only [macroBoxOfSite]
    change (if other = (faceIndexOf (by omega) y).1 then (⟨0, hPf⟩ : Fin Pfine)
      else ⟨min (Pfine - 1) (Int.toNat (Int.floor (((if ‖y‖ = 0 then 0 else y other / ‖y‖) + 1) / 2 * (Pfine : ℝ)))), _⟩).val ≤ bIdx.val
    simp only [hface.1, hother_ne, ne_of_gt hny_pos, ↓reduceIte]
    set u := y other / ‖y‖
    have hb2 : y other < (-1 + 2 * ((bIdx.val + 1 : ℕ) : ℝ) / (Pfine : ℝ)) * ‖y‖ := by
      rw [hface.2]; exact hso.2
    have hu2 : u < -1 + 2 * ((bIdx.val + 1 : ℕ) : ℝ) / (Pfine : ℝ) := by
      rw [div_lt_iff₀ hny_pos]; exact hb2
    have hsc2 : ((u + 1) / 2) * (Pfine : ℝ) < ((bIdx.val + 1 : ℕ) : ℝ) := by
      have : u + 1 < 2 * ((bIdx.val + 1 : ℕ) : ℝ) / (Pfine : ℝ) := by linarith only [hu2]
      rw [lt_div_iff₀ hPpos] at this; linarith only [this]
    have hfl_lt : Int.floor (((u + 1) / 2) * (Pfine : ℝ)) < ((bIdx.val + 1 : ℕ) : ℤ) :=
      Int.floor_lt.mpr (by exact_mod_cast hsc2)
    have hnat_le : Int.toNat (Int.floor (((u + 1) / 2) * (Pfine : ℝ))) ≤ bIdx.val := by omega
    exact (Nat.min_le_right _ _).trans hnat_le

/-! ### 4B. DPP Matrix Encoding, Determinant Norm Equality, Row-Sum Bound, and Patch Columns -/

private def orbEquiv {d : ℕ} (A : Finset (Fin d → ℤ)) (b : ℕ) :
    Fin (Fintype.card (Orbital A b)) ≃ Orbital A b :=
  (Fintype.equivFin (Orbital A b)).symm

private def dppMatrix {d b : ℕ} (H : Symbol d b) (E : ℂ) (A : Finset (Fin d → ℤ)) :
    Matrix (Fin (Fintype.card (Orbital A b)))
      (Fin (Fintype.card (Orbital A b) + Fintype.card (Orbital A b))) ℂ :=
  let eOrb := orbEquiv A b
  let A_mat := cleanMatrix H A - E • (1 : Matrix _ _ ℂ)
  Matrix.of fun i col =>
    match finSumFinEquiv.symm col with
    | Sum.inl j => if i = j then (1 : ℂ) else 0
    | Sum.inr j => A_mat (eOrb i) (eOrb j)

private def dppForb {d : ℕ} (P : RadialProfile d) (r0 : ℕ) (w : ℕ → ℝ) (L b : ℕ) :
    Finset (Fin (Fintype.card (Orbital (coreCells P w L) b) +
      Fintype.card (Orbital (coreCells P w L) b))) :=
  let eOrb := orbEquiv (coreCells P w L) b
  Finset.univ.filter fun col =>
    match finSumFinEquiv.symm col with
    | Sum.inl j => (eOrb j).1.1 ∉ holeStrip P r0 w L
    | Sum.inr _ => False

private def dppComp {d : ℕ} (P : RadialProfile d) (r0 : ℕ) (w : ℕ → ℝ) (L b : ℕ) :
    Finset (Fin (Fintype.card (Orbital (coreCells P w L) b) +
      Fintype.card (Orbital (coreCells P w L) b))) :=
  let eOrb := orbEquiv (coreCells P w L) b
  Finset.univ.filter fun col =>
    match finSumFinEquiv.symm col with
    | Sum.inl _ => False
    | Sum.inr j => (eOrb j).1.1 ∉ holeStrip P r0 w L

private def dppPatchCols {d : ℕ} (P : RadialProfile d) (w : ℕ → ℝ) (L b : ℕ)
    (Q : Finset (Fin d → ℤ)) :
    Finset (Fin (Fintype.card (Orbital (coreCells P w L) b) +
      Fintype.card (Orbital (coreCells P w L) b))) :=
  let eOrb := orbEquiv (coreCells P w L) b
  Finset.univ.filter fun col =>
    match finSumFinEquiv.symm col with
    | Sum.inl j => (eOrb j).1.1 ∈ Q
    | Sum.inr j => (eOrb j).1.1 ∈ Q

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  have h1 : (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 := by rw [Finset.card_filter]
  have h2 : (s.filter fun x => ¬ p x).card = ∑ x ∈ s, if ¬ p x then 1 else 0 := by rw [Finset.card_filter]
  rw [h1, h2, ← Finset.sum_add_distrib]
  have h3 : ∀ x ∈ s, (if p x then 1 else 0) + (if ¬ p x then 1 else 0) = 1 := fun x _ => by
    by_cases hp : p x <;> simp [hp]
  rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, mul_one]

private lemma admissibleToMinor_hcard {d : ℕ} {P : RadialProfile d} {w : ℕ → ℝ} {L b : ℕ}
    (I : {S : Finset (Fin (Fintype.card (Orbital (coreCells P w L) b) +
        Fintype.card (Orbital (coreCells P w L) b))) //
      S.card = Fintype.card (Orbital (coreCells P w L) b)}) :
    (Finset.univ.filter fun orb : Orbital (coreCells P w L) b =>
        finSumFinEquiv (Sum.inl ((orbEquiv (coreCells P w L) b).symm orb)) ∈ I.1).card =
    (Finset.univ.filter fun orb : Orbital (coreCells P w L) b =>
        finSumFinEquiv (Sum.inr ((orbEquiv (coreCells P w L) b).symm orb)) ∉ I.1).card := by
  let m := Fintype.card (Orbital (coreCells P w L) b)
  let eOrb := orbEquiv (coreCells P w L) b
  let IL := I.1.filter fun col => (finSumFinEquiv.symm col).isLeft = true
  let IR := I.1.filter fun col => ¬ ((finSumFinEquiv.symm col).isLeft = true)
  have hpart : IL.card + IR.card = I.1.card := card_filter_add_not I.1 _
  have hIL : (Finset.univ.filter fun orb => finSumFinEquiv (Sum.inl (eOrb.symm orb)) ∈ I.1).card =
      IL.card := by
    refine Finset.card_bij (fun orb _ => finSumFinEquiv (Sum.inl (eOrb.symm orb))) ?_ ?_ ?_
    · intro orb horb
      have hm := (Finset.mem_filter.mp horb).2
      refine Finset.mem_filter.mpr ⟨hm, ?_⟩
      rw [Equiv.symm_apply_apply]; rfl
    · intro o1 _ o2 _ heq
      exact eOrb.symm.injective (Sum.inl.inj (finSumFinEquiv.injective heq))
    · intro col hcol
      rcases Finset.mem_filter.mp hcol with ⟨hcolI, hleft⟩
      cases hsym : finSumFinEquiv.symm col with
      | inr _ => rw [hsym] at hleft; cases hleft
      | inl j =>
        have hcol_eq : finSumFinEquiv (Sum.inl j) = col :=
          ((Equiv.symm_apply_eq finSumFinEquiv).mp hsym).symm
        refine ⟨eOrb j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [Equiv.symm_apply_apply, hcol_eq]; exact hcolI
        · rw [Equiv.symm_apply_apply, hcol_eq]
  have hIR : (Finset.univ.filter fun orb => finSumFinEquiv (Sum.inr (eOrb.symm orb)) ∈ I.1).card =
      IR.card := by
    refine Finset.card_bij (fun orb _ => finSumFinEquiv (Sum.inr (eOrb.symm orb))) ?_ ?_ ?_
    · intro orb horb
      have hm := (Finset.mem_filter.mp horb).2
      refine Finset.mem_filter.mpr ⟨hm, ?_⟩
      rw [Equiv.symm_apply_apply]; simp
    · intro o1 _ o2 _ heq
      exact eOrb.symm.injective (Sum.inr.inj (finSumFinEquiv.injective heq))
    · intro col hcol
      rcases Finset.mem_filter.mp hcol with ⟨hcolI, hright⟩
      cases hsym : finSumFinEquiv.symm col with
      | inl _ => rw [hsym] at hright; exact absurd rfl hright
      | inr j =>
        have hcol_eq : finSumFinEquiv (Sum.inr j) = col :=
          ((Equiv.symm_apply_eq finSumFinEquiv).mp hsym).symm
        refine ⟨eOrb j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [Equiv.symm_apply_apply, hcol_eq]; exact hcolI
        · rw [Equiv.symm_apply_apply, hcol_eq]
  have hRtot : (Finset.univ.filter fun orb => finSumFinEquiv (Sum.inr (eOrb.symm orb)) ∈ I.1).card +
      (Finset.univ.filter fun orb => finSumFinEquiv (Sum.inr (eOrb.symm orb)) ∉ I.1).card = m := by
    simpa [m] using card_filter_add_not (Finset.univ : Finset (Orbital (coreCells P w L) b))
      (fun orb => finSumFinEquiv (Sum.inr (eOrb.symm orb)) ∈ I.1)
  have hIcard : I.1.card = m := I.2
  dsimp only [eOrb] at hIL hIR hRtot
  omega

private def admissibleToMinor {d : ℕ} {P : RadialProfile d} {r0 : ℕ} {w : ℕ → ℝ} {L b : ℕ}
    (I : {S : Finset (Fin (Fintype.card (Orbital (coreCells P w L) b) +
        Fintype.card (Orbital (coreCells P w L) b))) //
      S.card = Fintype.card (Orbital (coreCells P w L) b)})
    (hcomp : dppComp P r0 w L b ⊆ I.1)
    (hforb : Disjoint (dppForb P r0 w L b) I.1) :
    AllowedCoreMinor P r0 w L b :=
  let eOrb := orbEquiv (coreCells P w L) b
  { HR := Finset.univ.filter fun orb => finSumFinEquiv (Sum.inl (eOrb.symm orb)) ∈ I.1
    HC := Finset.univ.filter fun orb => finSumFinEquiv (Sum.inr (eOrb.symm orb)) ∉ I.1
    hHR_strip := fun orb horb => by
      have hmem := (Finset.mem_filter.mp horb).2
      by_contra hnot
      have hf : finSumFinEquiv (Sum.inl (eOrb.symm orb)) ∈ dppForb P r0 w L b := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [Equiv.symm_apply_apply]; simpa [eOrb] using hnot
      exact Finset.disjoint_left.mp hforb hf hmem
    hHC_strip := fun orb horb => by
      have hnotmem := (Finset.mem_filter.mp horb).2
      by_contra hnot
      have hc : finSumFinEquiv (Sum.inr (eOrb.symm orb)) ∈ dppComp P r0 w L b := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [Equiv.symm_apply_apply]; simpa [eOrb] using hnot
      exact hnotmem (hcomp hc)
    hcard := admissibleToMinor_hcard I }

private lemma minorToAdmissible_hcard {d : ℕ} {P : RadialProfile d} {r0 : ℕ} {w : ℕ → ℝ} {L b : ℕ}
    (I : AllowedCoreMinor P r0 w L b) :
    (Finset.univ.filter fun col : Fin (Fintype.card (Orbital (coreCells P w L) b) +
        Fintype.card (Orbital (coreCells P w L) b)) =>
      match finSumFinEquiv.symm col with
      | Sum.inl j => (orbEquiv (coreCells P w L) b) j ∈ I.HR
      | Sum.inr j => (orbEquiv (coreCells P w L) b) j ∉ I.HC).card =
    Fintype.card (Orbital (coreCells P w L) b) := by
  let m := Fintype.card (Orbital (coreCells P w L) b)
  let eOrb := orbEquiv (coreCells P w L) b
  let S := Finset.univ.filter fun col : Fin (m + m) =>
    match finSumFinEquiv.symm col with
    | Sum.inl j => eOrb j ∈ I.HR
    | Sum.inr j => eOrb j ∉ I.HC
  let SL := S.filter fun col => (finSumFinEquiv.symm col).isLeft = true
  let SR := S.filter fun col => ¬ ((finSumFinEquiv.symm col).isLeft = true)
  have hpart : SL.card + SR.card = S.card := card_filter_add_not S _
  have hSL : SL.card = I.HR.card := by
    refine Finset.card_bij (fun col _ => match finSumFinEquiv.symm col with
        | Sum.inl j => eOrb j | Sum.inr j => eOrb j) ?_ ?_ ?_
    · intro col hcol
      rcases Finset.mem_filter.mp hcol with ⟨hcolS, hleft⟩
      have hcolS' := (Finset.mem_filter.mp hcolS).2
      cases hsym : finSumFinEquiv.symm col with
      | inr _ => rw [hsym] at hleft; cases hleft
      | inl j => rw [hsym] at hcolS'; exact hcolS'
    · intro c1 h1 c2 h2 heq
      have hl1 := (Finset.mem_filter.mp h1).2
      have hl2 := (Finset.mem_filter.mp h2).2
      cases hs1 : finSumFinEquiv.symm c1 with
      | inr _ => rw [hs1] at hl1; cases hl1
      | inl j1 =>
        cases hs2 : finSumFinEquiv.symm c2 with
        | inr _ => rw [hs2] at hl2; cases hl2
        | inl j2 =>
          simp only [hs1, hs2] at heq
          apply finSumFinEquiv.symm.injective
          rw [hs1, hs2, eOrb.injective heq]
    · intro orb horb
      refine ⟨finSumFinEquiv (Sum.inl (eOrb.symm orb)), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [Equiv.symm_apply_apply]; dsimp only; rw [Equiv.apply_symm_apply]; exact horb
        · rw [Equiv.symm_apply_apply]; rfl
      · rw [Equiv.symm_apply_apply]; dsimp only; rw [Equiv.apply_symm_apply]
  have hSR : SR.card = (Finset.univ \ I.HC).card := by
    refine Finset.card_bij (fun col _ => match finSumFinEquiv.symm col with
        | Sum.inl j => eOrb j | Sum.inr j => eOrb j) ?_ ?_ ?_
    · intro col hcol
      rcases Finset.mem_filter.mp hcol with ⟨hcolS, hright⟩
      have hcolS' := (Finset.mem_filter.mp hcolS).2
      cases hsym : finSumFinEquiv.symm col with
      | inl _ => rw [hsym] at hright; exact absurd rfl hright
      | inr j =>
        rw [hsym] at hcolS'
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hcolS'⟩
    · intro c1 h1 c2 h2 heq
      have hr1 := (Finset.mem_filter.mp h1).2
      have hr2 := (Finset.mem_filter.mp h2).2
      cases hs1 : finSumFinEquiv.symm c1 with
      | inl _ => rw [hs1] at hr1; exact absurd rfl hr1
      | inr j1 =>
        cases hs2 : finSumFinEquiv.symm c2 with
        | inl _ => rw [hs2] at hr2; exact absurd rfl hr2
        | inr j2 =>
          simp only [hs1, hs2] at heq
          apply finSumFinEquiv.symm.injective
          rw [hs1, hs2, eOrb.injective heq]
    · intro orb horb
      have hnot : orb ∉ I.HC := (Finset.mem_sdiff.mp horb).2
      refine ⟨finSumFinEquiv (Sum.inr (eOrb.symm orb)), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [Equiv.symm_apply_apply]; dsimp only; rw [Equiv.apply_symm_apply]; exact hnot
        · rw [Equiv.symm_apply_apply]; simp
      · rw [Equiv.symm_apply_apply]; dsimp only; rw [Equiv.apply_symm_apply]
  have hdiff : (Finset.univ \ I.HC).card = m - I.HC.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hHC_le : I.HC.card ≤ m := Finset.card_le_univ _
  have hcard := I.hcard
  have hSeq : S = Finset.univ.filter fun col : Fin (Fintype.card (Orbital (coreCells P w L) b) +
      Fintype.card (Orbital (coreCells P w L) b)) =>
    match finSumFinEquiv.symm col with
    | Sum.inl j => (orbEquiv (coreCells P w L) b) j ∈ I.HR
    | Sum.inr j => (orbEquiv (coreCells P w L) b) j ∉ I.HC := by
    ext col
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, eOrb, m]
    cases finSumFinEquiv.symm col <;> exact Iff.rfl
  rw [← hSeq]
  omega

private def minorToAdmissible {d : ℕ} {P : RadialProfile d} {r0 : ℕ} {w : ℕ → ℝ} {L b : ℕ}
    (I : AllowedCoreMinor P r0 w L b) :
    {S : Finset (Fin (Fintype.card (Orbital (coreCells P w L) b) +
        Fintype.card (Orbital (coreCells P w L) b))) //
      S.card = Fintype.card (Orbital (coreCells P w L) b)} :=
  ⟨Finset.univ.filter fun col =>
    match finSumFinEquiv.symm col with
    | Sum.inl j => (orbEquiv (coreCells P w L) b) j ∈ I.HR
    | Sum.inr j => (orbEquiv (coreCells P w L) b) j ∉ I.HC,
   minorToAdmissible_hcard I⟩

private lemma minorToAdmissible_comp_forb {d : ℕ} {P : RadialProfile d} {r0 : ℕ} {w : ℕ → ℝ} {L b : ℕ}
    (I : AllowedCoreMinor P r0 w L b) :
    dppComp P r0 w L b ⊆ (minorToAdmissible I).1 ∧
    Disjoint (dppForb P r0 w L b) (minorToAdmissible I).1 := by
  constructor
  · intro col hcol
    simp only [dppComp, Finset.mem_filter, Finset.mem_univ, true_and] at hcol
    simp only [minorToAdmissible, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hsym : finSumFinEquiv.symm col with
    | inl j => simp [hsym] at hcol
    | inr j =>
      simp only [hsym] at hcol ⊢
      intro hmem
      exact hcol (I.hHC_strip _ hmem)
  · rw [Finset.disjoint_left]
    intro col hforb hmem
    simp only [dppForb, Finset.mem_filter, Finset.mem_univ, true_and] at hforb
    simp only [minorToAdmissible, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    cases hsym : finSumFinEquiv.symm col with
    | inl j =>
      simp only [hsym] at hforb hmem
      exact hforb (I.hHR_strip _ hmem)
    | inr j => simp [hsym] at hforb

private lemma admissibleToMinor_minorToAdmissible {d : ℕ} {P : RadialProfile d} {r0 : ℕ}
    {w : ℕ → ℝ} {L b : ℕ} (I : AllowedCoreMinor P r0 w L b) :
    admissibleToMinor (minorToAdmissible I)
      (minorToAdmissible_comp_forb I).1 (minorToAdmissible_comp_forb I).2 = I := by
  cases I with
  | mk HR HC hHR hHC hcard =>
    simp only [admissibleToMinor, minorToAdmissible, AllowedCoreMinor.mk.injEq]
    constructor <;> (ext orb; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.symm_apply_apply, Equiv.apply_symm_apply, not_not])

private lemma norm_det_submatrix_perm_eq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (σ τ : Equiv.Perm (Fin n)) :
    ‖(B.submatrix σ τ).det‖ = ‖B.det‖ := by
  have h1 : B.submatrix σ τ = (B.submatrix σ id).submatrix id τ := by
    ext i j; rfl
  rw [h1]
  have hτ : ((B.submatrix σ id).submatrix id τ).det =
      ((Equiv.Perm.sign τ : ℤ) : ℂ) * (B.submatrix σ id).det := by
    rw [← Matrix.det_transpose]
    have ht : ((B.submatrix σ id).submatrix id τ)ᵀ = (B.submatrix σ id)ᵀ.submatrix τ id := by
      ext i j; rfl
    rw [ht, Matrix.det_permute, Matrix.det_transpose]
  have hσ : (B.submatrix σ id).det = ((Equiv.Perm.sign σ : ℤ) : ℂ) * B.det := by
    rw [Matrix.det_permute]
  rw [hτ, hσ, norm_mul, norm_mul]
  have hunit : ∀ u : ℤˣ, ‖((u : ℤ) : ℂ)‖ = 1 := fun u => by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  rw [hunit, hunit, one_mul, one_mul]

private lemma norm_det_dppMatrix_eq_minorDetNorm {d b : ℕ} (H : Symbol d b) (E : ℂ)
    {P : RadialProfile d} {r0 : ℕ} {w : ℕ → ℝ} {L : ℕ}
    (I : {S : Finset (Fin (Fintype.card (Orbital (coreCells P w L) b) +
        Fintype.card (Orbital (coreCells P w L) b))) //
      S.card = Fintype.card (Orbital (coreCells P w L) b)})
    (hcomp : dppComp P r0 w L b ⊆ I.1)
    (hforb : Disjoint (dppForb P r0 w L b) I.1) :
    ‖((dppMatrix H E (coreCells P w L)).submatrix id (I.1.orderEmbOfFin I.2)).det‖ =
      minorDetNorm H E (admissibleToMinor I hcomp hforb) 0 := by
  let A := coreCells P w L
  let m := Fintype.card (Orbital A b)
  let eOrb := orbEquiv A b
  let minor := admissibleToMinor I hcomp hforb
  let retR : Finset (Orbital A b) := Finset.univ \ minor.HR
  let retC : Finset (Orbital A b) := Finset.univ \ minor.HC
  let k := minor.HR.card
  let r := retR.card
  let M_I := (dppMatrix H E A).submatrix id (I.1.orderEmbOfFin I.2)
  let A_mat := cleanMatrix H A - E • (1 : Matrix _ _ ℂ)
  -- Equivalences for HR, retR, retC
  let eHR : Fin k ≃ {o // o ∈ minor.HR} := (Fintype.equivFinOfCardEq (by simp [k])).symm
  let eRetR : Fin r ≃ {o // o ∈ retR} := (Fintype.equivFinOfCardEq (by simp [r])).symm
  let eRetC : Fin r ≃ {o // o ∈ retC} :=
    (Fintype.equivFinOfCardEq (by
      have h1 : retR.card = retC.card := by
        simp [retR, retC, Finset.card_sdiff, minor.hcard]
      simp [r, h1])).symm
  -- Build rowEquiv : Fin k ⊕ Fin r ≃ Fin m
  let rowEquiv : Fin k ⊕ Fin r ≃ Fin m :=
    Equiv.ofBijective
      (fun x => match x with
        | Sum.inl a => eOrb.symm (eHR a).1
        | Sum.inr a => eOrb.symm (eRetR a).1)
      (by
        constructor
        · intro x y hxy
          cases x with
          | inl a =>
            cases y with
            | inl b => exact congrArg Sum.inl (eHR.injective (Subtype.ext (eOrb.symm.injective hxy)))
            | inr b =>
              exfalso
              have heq : (eHR a).1 = (eRetR b).1 := eOrb.symm.injective hxy
              have h1 : (eHR a).1 ∈ minor.HR := (eHR a).2
              have h2 : (eRetR b).1 ∉ minor.HR := (Finset.mem_sdiff.mp (eRetR b).2).2
              rw [heq] at h1; exact h2 h1
          | inr a =>
            cases y with
            | inl b =>
              exfalso
              have heq : (eRetR a).1 = (eHR b).1 := eOrb.symm.injective hxy
              have h1 : (eHR b).1 ∈ minor.HR := (eHR b).2
              have h2 : (eRetR a).1 ∉ minor.HR := (Finset.mem_sdiff.mp (eRetR a).2).2
              rw [← heq] at h1; exact h2 h1
            | inr b => exact congrArg Sum.inr (eRetR.injective (Subtype.ext (eOrb.symm.injective hxy)))
        · intro j
          by_cases hj : eOrb j ∈ minor.HR
          · refine ⟨Sum.inl (eHR.symm ⟨eOrb j, hj⟩), by simp⟩
          · have hmem : eOrb j ∈ retR := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩
            refine ⟨Sum.inr (eRetR.symm ⟨eOrb j, hmem⟩), by simp⟩)
  -- Equivalence Fin m ≃ {col // col ∈ I.1} via orderEmbOfFin
  let eI : Fin m ≃ {col // col ∈ I.1} :=
    Equiv.ofBijective
      (fun j => ⟨I.1.orderEmbOfFin I.2 j, Finset.orderEmbOfFin_mem I.1 I.2 j⟩)
      (by
        constructor
        · intro a b hab
          exact (I.1.orderEmbOfFin I.2).injective (congrArg Subtype.val hab)
        · intro ⟨col, hcol⟩
          have hmem : col ∈ Set.range (I.1.orderEmbOfFin I.2) := by
            rw [Finset.range_orderEmbOfFin]; exact hcol
          rcases hmem with ⟨j, hj⟩
          exact ⟨j, Subtype.ext hj⟩)
  -- Build colEquiv : Fin k ⊕ Fin r ≃ Fin m
  let colMap : Fin k ⊕ Fin r → {col // col ∈ I.1} := fun x =>
    match x with
    | Sum.inl a =>
      ⟨finSumFinEquiv (Sum.inl (eOrb.symm (eHR a).1)),
        (Finset.mem_filter.mp (eHR a).2).2⟩
    | Sum.inr a =>
      ⟨finSumFinEquiv (Sum.inr (eOrb.symm (eRetC a).1)), by
        have hnotHC : (eRetC a).1 ∉ minor.HC := (Finset.mem_sdiff.mp (eRetC a).2).2
        by_contra hnotI
        exact hnotHC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotI⟩)⟩
  let colEquiv : Fin k ⊕ Fin r ≃ Fin m :=
    (Equiv.ofBijective colMap (by
      constructor
      · intro x y hxy
        cases x with
        | inl a =>
          cases y with
          | inl b =>
            have hv := finSumFinEquiv.injective (congrArg Subtype.val hxy)
            exact congrArg Sum.inl (eHR.injective (Subtype.ext (eOrb.symm.injective (Sum.inl.inj hv))))
          | inr b =>
            have hv := finSumFinEquiv.injective (congrArg Subtype.val hxy)
            cases hv
        | inr a =>
          cases y with
          | inl b =>
            have hv := finSumFinEquiv.injective (congrArg Subtype.val hxy)
            cases hv
          | inr b =>
            have hv := finSumFinEquiv.injective (congrArg Subtype.val hxy)
            exact congrArg Sum.inr (eRetC.injective (Subtype.ext (eOrb.symm.injective (Sum.inr.inj hv))))
      · intro ⟨col, hcol⟩
        cases hsym : finSumFinEquiv.symm col with
        | inl j =>
          have hcol_eq : finSumFinEquiv (Sum.inl j) = col :=
            ((Equiv.symm_apply_eq finSumFinEquiv).mp hsym).symm
          have hHR : eOrb j ∈ minor.HR := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [Equiv.symm_apply_apply, hcol_eq]; exact hcol
          refine ⟨Sum.inl (eHR.symm ⟨eOrb j, hHR⟩), Subtype.ext ?_⟩
          simp only [colMap, Equiv.apply_symm_apply, Equiv.symm_apply_apply, hcol_eq]
        | inr j =>
          have hcol_eq : finSumFinEquiv (Sum.inr j) = col :=
            ((Equiv.symm_apply_eq finSumFinEquiv).mp hsym).symm
          have hnotHC : eOrb j ∉ minor.HC := by
            intro hmem
            have hnotI := (Finset.mem_filter.mp hmem).2
            rw [Equiv.symm_apply_apply, hcol_eq] at hnotI
            exact hnotI hcol
          have hretC : eOrb j ∈ retC := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotHC⟩
          refine ⟨Sum.inr (eRetC.symm ⟨eOrb j, hretC⟩), Subtype.ext ?_⟩
          simp only [colMap, Equiv.apply_symm_apply, Equiv.symm_apply_apply, hcol_eq])).trans eI.symm
  -- Norm of det M_I equals norm of det (M_I.submatrix rowEquiv colEquiv)
  have hnorm_eq : ‖M_I.det‖ = ‖(M_I.submatrix rowEquiv colEquiv).det‖ := by
    have hrew : M_I.submatrix rowEquiv colEquiv =
        (M_I.submatrix id (rowEquiv.symm.trans colEquiv)).submatrix rowEquiv rowEquiv := by
      ext x y; simp [Matrix.submatrix_apply]
    rw [hrew, Matrix.det_submatrix_equiv_self rowEquiv]
    exact (norm_det_submatrix_perm_eq M_I (Equiv.refl _) (rowEquiv.symm.trans colEquiv)).symm
  -- Show M_I.submatrix rowEquiv colEquiv = fromBlocks 1 B12 0 T_ret
  let T_ret : Matrix (Fin r) (Fin r) ℂ :=
    A_mat.submatrix (fun i => (eRetR i).1) (fun j => (eRetC j).1)
  let B12 : Matrix (Fin k) (Fin r) ℂ :=
    A_mat.submatrix (fun i => (eHR i).1) (fun j => (eRetC j).1)
  have hcol_val : ∀ x : Fin k ⊕ Fin r, I.1.orderEmbOfFin I.2 (colEquiv x) = (colMap x).1 := by
    intro x
    have h1 := eI.apply_symm_apply (colMap x)
    exact congrArg Subtype.val h1
  have hrowL : ∀ a : Fin k, rowEquiv (Sum.inl a) = eOrb.symm (eHR a).1 := fun _ => rfl
  have hrowR : ∀ a : Fin r, rowEquiv (Sum.inr a) = eOrb.symm (eRetR a).1 := fun _ => rfl
  have hblocks : M_I.submatrix rowEquiv colEquiv = Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) ℂ) B12 0 T_ret := by
    ext x y
    simp only [Matrix.submatrix_apply, M_I, id_eq, hcol_val, dppMatrix, Matrix.of_apply]
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        simp only [hrowL, colMap, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
        by_cases hab : a = b
        · subst hab; simp
        · have hne : eOrb.symm (eHR a).1 ≠ eOrb.symm (eHR b).1 := fun heq =>
            hab (eHR.injective (Subtype.ext (eOrb.symm.injective heq)))
          rw [ite_eq_right hne, ite_eq_right hab]
      | inr b =>
        simp only [hrowL, colMap, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂, B12,
          Matrix.submatrix_apply, eOrb, Equiv.apply_symm_apply, A_mat]
    | inr a =>
      cases y with
      | inl b =>
        simp only [hrowR, colMap, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        have hne : eOrb.symm (eRetR a).1 ≠ eOrb.symm (eHR b).1 := by
          intro heq
          have h1 : (eRetR a).1 = (eHR b).1 := eOrb.symm.injective heq
          have h2 : (eRetR a).1 ∉ minor.HR := (Finset.mem_sdiff.mp (eRetR a).2).2
          exact h2 (h1 ▸ (eHR b).2)
        rw [ite_eq_right hne]
      | inr b =>
        simp only [hrowR, colMap, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₂, T_ret,
          Matrix.submatrix_apply, eOrb, Equiv.apply_symm_apply, A_mat]
  rw [hnorm_eq, hblocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  -- Compare ‖T_ret.det‖ with minorDetNorm H E minor 0
  unfold minorDetNorm
  dsimp only
  have hsub0 : subTiltMatrix (fun orb : Orbital A b => euclidDot (0 : Fin d → ℝ) (siteToReal orb.1.1))
      A_mat (fun i => (eRetR i).1) (fun j => (eRetC j).1) = T_ret := by
    ext i j
    simp [subTiltMatrix, T_ret, euclidDot]
  rw [hsub0]

private lemma minorDetNorm_pos_iff {d b : ℕ} (H : Symbol d b) (E : ℂ)
    {P : RadialProfile d} {r0 : ℕ} {w : ℕ → ℝ} {L : ℕ}
    (I : AllowedCoreMinor P r0 w L b) (u : Fin d → ℝ) :
    0 < minorDetNorm H E I u ↔ 0 < minorDetNorm H E I 0 := by
  unfold minorDetNorm
  dsimp only
  let retR : Finset (Orbital (coreCells P w L) b) := Finset.univ \ I.HR
  let retC : Finset (Orbital (coreCells P w L) b) := Finset.univ \ I.HC
  let eR : Fin retR.card ≃ {x // x ∈ retR} := (Fintype.equivFinOfCardEq (by simp)).symm
  let eC : Fin retR.card ≃ {x // x ∈ retC} :=
    (Fintype.equivFinOfCardEq (by
      have h1 : retR.card = retC.card := by
        simp [retR, retC, Finset.card_sdiff, I.hcard]
      simp [h1])).symm
  let A_mat := cleanMatrix H (coreCells P w L) - E • (1 : Matrix _ _ ℂ)
  change 0 < ‖(subTiltMatrix (fun orb => euclidDot u (siteToReal orb.1.1)) A_mat
      (fun i => (eR i).1) (fun j => (eC j).1)).det‖ ↔
    0 < ‖(subTiltMatrix (fun orb => euclidDot 0 (siteToReal orb.1.1)) A_mat
      (fun i => (eR i).1) (fun j => (eC j).1)).det‖
  have h0 : subTiltMatrix (fun orb : Orbital (coreCells P w L) b =>
      euclidDot (0 : Fin d → ℝ) (siteToReal orb.1.1)) A_mat
      (fun i => (eR i).1) (fun j => (eC j).1) =
      A_mat.submatrix (fun i => (eR i).1) (fun j => (eC j).1) := by
    ext i j; simp [subTiltMatrix, euclidDot]
  rw [tilted_minor_similarity_and_slope_identity.{0, 0, 0}.1, norm_mul, Complex.norm_exp_ofReal, h0]
  exact mul_pos_iff_of_pos_left (Real.exp_pos _)

private lemma card_admissibleMinors_le {d b : ℕ} (H : Symbol d b) (E : ℂ)
    (P : RadialProfile d) (r0 : ℕ) (w : ℕ → ℝ) (L : ℕ) :
    (AdmissibleMinors (dppMatrix H E (coreCells P w L))
      (dppComp P r0 w L b) (dppForb P r0 w L b)).card ≤
      2 ^ (2 * b * (holeStrip P r0 w L).card) := by
  let F := AdmissibleMinors (dppMatrix H E (coreCells P w L))
    (dppComp P r0 w L b) (dppForb P r0 w L b)
  let S_free := dppPatchCols P w L b (holeStrip P r0 w L)
  have hS_card : S_free.card = 2 * b * (holeStrip P r0 w L).card := by
    let A := coreCells P w L
    let eOrb := orbEquiv A b
    have hsub : holeStrip P r0 w L ⊆ A := fun x hx => (Finset.mem_filter.mp hx).1
    let f : (({x // x ∈ holeStrip P r0 w L} × Fin b) × Bool) →
        Fin (Fintype.card (Orbital A b) + Fintype.card (Orbital A b)) := fun p =>
      let orb : Orbital A b := (⟨p.1.1.1, hsub p.1.1.2⟩, p.1.2)
      if p.2 then finSumFinEquiv (Sum.inr (eOrb.symm orb))
      else finSumFinEquiv (Sum.inl (eOrb.symm orb))
    have hcard_eq : Fintype.card (({x // x ∈ holeStrip P r0 w L} × Fin b) × Bool) = S_free.card := by
      refine Finset.card_bij (fun p _ => f p) ?_ ?_ ?_
      · intro ⟨⟨⟨x, hx⟩, α⟩, sg⟩ _
        cases sg
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [f, Bool.false_eq_true, ↓reduceIte, Equiv.symm_apply_apply, eOrb, A, Equiv.apply_symm_apply]
          exact hx
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [f, ↓reduceIte, Equiv.symm_apply_apply, eOrb, A, Equiv.apply_symm_apply]
          exact hx
      · intro p1 _ p2 _ heq
        rcases p1 with ⟨⟨⟨x1, hx1⟩, α1⟩, s1⟩
        rcases p2 with ⟨⟨⟨x2, hx2⟩, α2⟩, s2⟩
        cases s1 <;> cases s2
        · simp only [f, Bool.false_eq_true, ↓reduceIte] at heq
          have h1 := eOrb.symm.injective (Sum.inl.inj (finSumFinEquiv.injective heq))
          have hx : x1 = x2 := congrArg (fun o : Orbital A b => o.1.1) h1
          have hα : α1 = α2 := congrArg Prod.snd h1
          subst hx; subst hα; rfl
        · simp only [f, Bool.false_eq_true, ↓reduceIte] at heq
          cases finSumFinEquiv.injective heq
        · simp only [f, Bool.false_eq_true, ↓reduceIte] at heq
          cases finSumFinEquiv.injective heq
        · simp only [f, ↓reduceIte] at heq
          have h1 := eOrb.symm.injective (Sum.inr.inj (finSumFinEquiv.injective heq))
          have hx : x1 = x2 := congrArg (fun o : Orbital A b => o.1.1) h1
          have hα : α1 = α2 := congrArg Prod.snd h1
          subst hx; subst hα; rfl
      · intro col hcol
        have hm := (Finset.mem_filter.mp hcol).2
        cases hsym : finSumFinEquiv.symm col with
        | inl j =>
          simp only [hsym] at hm
          have hcol_eq : finSumFinEquiv (Sum.inl j) = col := by
            have := congrArg finSumFinEquiv hsym; simpa using this.symm
          refine ⟨((⟨(eOrb j).1.1, hm⟩, (eOrb j).2), false), Finset.mem_univ _, ?_⟩
          simp only [f, Bool.false_eq_true, ↓reduceIte]
          have horb : (⟨(eOrb j).1.1, hsub hm⟩, (eOrb j).2) = eOrb j := by ext <;> rfl
          rw [horb, Equiv.symm_apply_apply, hcol_eq]
        | inr j =>
          simp only [hsym] at hm
          have hcol_eq : finSumFinEquiv (Sum.inr j) = col := by
            have := congrArg finSumFinEquiv hsym; simpa using this.symm
          refine ⟨((⟨(eOrb j).1.1, hm⟩, (eOrb j).2), true), Finset.mem_univ _, ?_⟩
          simp only [f, ↓reduceIte]
          have horb : (⟨(eOrb j).1.1, hsub hm⟩, (eOrb j).2) = eOrb j := by ext <;> rfl
          rw [horb, Equiv.symm_apply_apply, hcol_eq]
    rw [← hcard_eq, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe,
      Fintype.card_fin, Fintype.card_bool]
    ring
  rw [← hS_card, ← Finset.card_powerset]
  refine Finset.card_le_card_of_injOn (fun I => I.1 ∩ S_free) ?_ ?_
  · intro I _; exact Finset.mem_powerset.mpr Finset.inter_subset_right
  · intro I1 hI1 I2 hI2 heq
    have h1 := (Finset.mem_filter.mp hI1).2
    have h2 := (Finset.mem_filter.mp hI2).2
    apply Subtype.ext
    ext col
    by_cases hc : col ∈ S_free
    · have := Finset.ext_iff.mp heq col
      simpa [hc] using this
    · simp only [S_free, dppPatchCols, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      cases hsym : finSumFinEquiv.symm col with
      | inl j =>
        simp only [hsym] at hc
        have hf : col ∈ dppForb P r0 w L b := by simp [dppForb, hsym, hc]
        have hn1 : col ∉ I1.1 := Finset.disjoint_left.mp h1.2.1 hf
        have hn2 : col ∉ I2.1 := Finset.disjoint_left.mp h2.2.1 hf
        exact ⟨fun h => absurd h hn1, fun h => absurd h hn2⟩
      | inr j =>
        simp only [hsym] at hc
        have hcp : col ∈ dppComp P r0 w L b := by simp [dppComp, hsym, hc]
        exact ⟨fun _ => h2.1 hcp, fun _ => h1.1 hcp⟩

private lemma dppPatchCols_card {d : ℕ} (P : RadialProfile d) (r0 : ℕ) (w : ℕ → ℝ) (L b : ℕ)
    {Q : Finset (Fin d → ℤ)} (hQ : Q ⊆ holeStrip P r0 w L) :
    (dppPatchCols P w L b Q).card = 2 * b * Q.card := by
  set A := coreCells P w L
  set eOrb := orbEquiv A b
  have hsub : Q ⊆ A := hQ.trans fun x hx => (Finset.mem_filter.mp hx).1
  let f : (({x // x ∈ Q} × Fin b) × Bool) →
      Fin (Fintype.card (Orbital A b) + Fintype.card (Orbital A b)) := fun p =>
    let orb : Orbital A b := (⟨p.1.1.1, hsub p.1.1.2⟩, p.1.2)
    if p.2 then finSumFinEquiv (Sum.inr (eOrb.symm orb))
    else finSumFinEquiv (Sum.inl (eOrb.symm orb))
  have hcard_eq : Fintype.card (({x // x ∈ Q} × Fin b) × Bool) = (dppPatchCols P w L b Q).card := by
    refine Finset.card_bij (fun p _ => f p) ?_ ?_ ?_
    · intro ⟨⟨⟨x, hx⟩, α⟩, sg⟩ _
      cases sg
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [f, Bool.false_eq_true, ↓reduceIte, Equiv.symm_apply_apply, eOrb, A, Equiv.apply_symm_apply]
        exact hx
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [f, ↓reduceIte, Equiv.symm_apply_apply, eOrb, A, Equiv.apply_symm_apply]
        exact hx
    · intro p1 _ p2 _ heq
      rcases p1 with ⟨⟨⟨x1, hx1⟩, α1⟩, s1⟩
      rcases p2 with ⟨⟨⟨x2, hx2⟩, α2⟩, s2⟩
      cases s1 <;> cases s2
      · simp only [f, Bool.false_eq_true, ↓reduceIte] at heq
        have h1 := eOrb.symm.injective (Sum.inl.inj (finSumFinEquiv.injective heq))
        have hx : x1 = x2 := congrArg (fun o : Orbital A b => o.1.1) h1
        have hα : α1 = α2 := congrArg Prod.snd h1
        subst hx; subst hα; rfl
      · simp only [f, Bool.false_eq_true, ↓reduceIte] at heq
        cases finSumFinEquiv.injective heq
      · simp only [f, Bool.false_eq_true, ↓reduceIte] at heq
        cases finSumFinEquiv.injective heq
      · simp only [f, ↓reduceIte] at heq
        have h1 := eOrb.symm.injective (Sum.inr.inj (finSumFinEquiv.injective heq))
        have hx : x1 = x2 := congrArg (fun o : Orbital A b => o.1.1) h1
        have hα : α1 = α2 := congrArg Prod.snd h1
        subst hx; subst hα; rfl
    · intro col hcol
      have hm := (Finset.mem_filter.mp hcol).2
      cases hsym : finSumFinEquiv.symm col with
      | inl j =>
        simp only [hsym] at hm
        have hcol_eq : finSumFinEquiv (Sum.inl j) = col := by
          have := congrArg finSumFinEquiv hsym; simpa using this.symm
        refine ⟨((⟨(eOrb j).1.1, hm⟩, (eOrb j).2), false), Finset.mem_univ _, ?_⟩
        simp only [f, Bool.false_eq_true, ↓reduceIte]
        have horb : (⟨(eOrb j).1.1, hsub hm⟩, (eOrb j).2) = eOrb j := by ext <;> rfl
        rw [horb, Equiv.symm_apply_apply, hcol_eq]
      | inr j =>
        simp only [hsym] at hm
        have hcol_eq : finSumFinEquiv (Sum.inr j) = col := by
          have := congrArg finSumFinEquiv hsym; simpa using this.symm
        refine ⟨((⟨(eOrb j).1.1, hm⟩, (eOrb j).2), true), Finset.mem_univ _, ?_⟩
        simp only [f, ↓reduceIte]
        have horb : (⟨(eOrb j).1.1, hsub hm⟩, (eOrb j).2) = eOrb j := by ext <;> rfl
        rw [horb, Equiv.symm_apply_apply, hcol_eq]
  rw [← hcard_eq, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe,
    Fintype.card_fin, Fintype.card_bool]
  ring

private lemma dppPatchCols_inter_card_eq {d : ℕ} {P : RadialProfile d} {r0 : ℕ} {w : ℕ → ℝ} {L b : ℕ}
    (I : {S : Finset (Fin (Fintype.card (Orbital (coreCells P w L) b) +
        Fintype.card (Orbital (coreCells P w L) b))) //
      S.card = Fintype.card (Orbital (coreCells P w L) b)})
    (hcomp : dppComp P r0 w L b ⊆ I.1)
    (hforb : Disjoint (dppForb P r0 w L b) I.1)
    {Q : Finset (Fin d → ℤ)} (hQ : Q ⊆ holeStrip P r0 w L) :
    ((I.1 ∩ dppPatchCols P w L b Q).card : ℝ) =
      ((b * Q.card : ℕ) : ℝ) - ∑ x ∈ Q, minorCharge (admissibleToMinor I hcomp hforb) x := by
  let A := coreCells P w L
  let eOrb := orbEquiv A b
  let minor := admissibleToMinor I hcomp hforb
  have hsub : Q ⊆ A := hQ.trans fun x hx => (Finset.mem_filter.mp hx).1
  let JQ := dppPatchCols P w L b Q
  -- Split I.1 ∩ JQ into left and right columns
  let IL := (I.1 ∩ JQ).filter fun col => (finSumFinEquiv.symm col).isLeft = true
  let IR := (I.1 ∩ JQ).filter fun col => ¬ ((finSumFinEquiv.symm col).isLeft = true)
  have hpart : (I.1 ∩ JQ).card = IL.card + IR.card :=
    (card_filter_add_not (I.1 ∩ JQ) _).symm
  have hIL_sum : (IL.card : ℝ) = ∑ x ∈ Q, ∑ α : Fin b,
      (if h : x ∈ A then if (⟨x, h⟩, α) ∈ minor.HR then (1 : ℝ) else 0 else 0) := by
    have h1 : ∀ x ∈ Q, ∑ α : Fin b,
        (if h : x ∈ A then if (⟨x, h⟩, α) ∈ minor.HR then (1 : ℝ) else 0 else 0) =
        ((Finset.univ.filter fun α : Fin b => ∃ h : x ∈ A, (⟨x, h⟩, α) ∈ minor.HR).card : ℝ) := by
      intro x hx
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun α _ => by simp [hsub hx]
    rw [Finset.sum_congr rfl h1, ← Nat.cast_sum]
    congr 1
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun col _ => match finSumFinEquiv.symm col with
        | Sum.inl j => ⟨(eOrb j).1.1, (eOrb j).2⟩ | Sum.inr j => ⟨(eOrb j).1.1, (eOrb j).2⟩) ?_ ?_ ?_
    · intro col hcol
      rcases Finset.mem_filter.mp hcol with ⟨hIJ, hleft⟩
      rcases Finset.mem_inter.mp hIJ with ⟨hI, hJ⟩
      have hJ' := (Finset.mem_filter.mp hJ).2
      cases hsym : finSumFinEquiv.symm col with
      | inr _ => simp [hsym] at hleft
      | inl j =>
        have hcol_eq : finSumFinEquiv (Sum.inl j) = col :=
          ((Equiv.symm_apply_eq finSumFinEquiv).mp hsym).symm
        simp only [hsym] at hJ' ⊢
        refine Finset.mem_sigma.mpr ⟨hJ', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub hJ', ?_⟩⟩
        simp only [minor, admissibleToMinor, Finset.mem_filter, Finset.mem_univ, true_and]
        have heq : (⟨(eOrb j).1.1, hsub hJ'⟩, (eOrb j).2) = eOrb j := by
          ext <;> rfl
        rw [heq, Equiv.symm_apply_apply, hcol_eq]; exact hI
    · intro c1 h1 c2 h2 heq
      have hl1 := (Finset.mem_filter.mp h1).2
      have hl2 := (Finset.mem_filter.mp h2).2
      cases hs1 : finSumFinEquiv.symm c1 with
      | inr _ => simp [hs1] at hl1
      | inl j1 =>
        cases hs2 : finSumFinEquiv.symm c2 with
        | inr _ => simp [hs2] at hl2
        | inl j2 =>
          simp only [hs1, hs2] at heq
          have hx : (eOrb j1).1.1 = (eOrb j2).1.1 := congrArg Sigma.fst heq
          have hα : (eOrb j1).2 = (eOrb j2).2 := by
            have := Sigma.mk.inj_iff.mp heq
            exact eq_of_heq this.2
          have ho : eOrb j1 = eOrb j2 := Prod.ext (Subtype.ext hx) hα
          apply finSumFinEquiv.symm.injective
          rw [hs1, hs2, eOrb.injective ho]
    · intro ⟨x, α⟩ hp
      rcases Finset.mem_sigma.mp hp with ⟨hxQ, hα⟩
      rcases (Finset.mem_filter.mp hα).2 with ⟨_, hHR⟩
      have hI : finSumFinEquiv (Sum.inl (eOrb.symm (⟨x, hsub hxQ⟩, α))) ∈ I.1 :=
        (Finset.mem_filter.mp hHR).2
      refine ⟨finSumFinEquiv (Sum.inl (eOrb.symm (⟨x, hsub hxQ⟩, α))), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hI, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, ?_⟩
        · rw [Equiv.symm_apply_apply]; dsimp only; rw [Equiv.apply_symm_apply]; exact hxQ
        · rw [Equiv.symm_apply_apply]; rfl
      · rw [Equiv.symm_apply_apply]; dsimp only; rw [Equiv.apply_symm_apply]
  have hIR_sum : (IR.card : ℝ) = ((b * Q.card : ℕ) : ℝ) - ∑ x ∈ Q, ∑ α : Fin b,
      (if h : x ∈ A then if (⟨x, h⟩, α) ∈ minor.HC then (1 : ℝ) else 0 else 0) := by
    have hcompl : IR.card +
        (∑ x ∈ Q, (Finset.univ.filter fun α : Fin b => ∃ h : x ∈ A, (⟨x, h⟩, α) ∈ minor.HC).card) =
        b * Q.card := by
      have htot : ∑ x ∈ Q, ((Finset.univ.filter fun α : Fin b => ¬ ∃ h : x ∈ A, (⟨x, h⟩, α) ∈ minor.HC).card +
          (Finset.univ.filter fun α : Fin b => ∃ h : x ∈ A, (⟨x, h⟩, α) ∈ minor.HC).card) = b * Q.card := by
        have hterm : ∀ x ∈ Q,
            (Finset.univ.filter fun α : Fin b => ¬ ∃ h : x ∈ A, (⟨x, h⟩, α) ∈ minor.HC).card +
            (Finset.univ.filter fun α : Fin b => ∃ h : x ∈ A, (⟨x, h⟩, α) ∈ minor.HC).card = b := fun x _ => by
          rw [add_comm]
          simpa using card_filter_add_not
            (Finset.univ : Finset (Fin b)) (fun α => ∃ h : x ∈ A, (⟨x, h⟩, α) ∈ minor.HC)
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [Finset.sum_add_distrib] at htot
      suffices hIR_eq : IR.card = ∑ x ∈ Q,
          (Finset.univ.filter fun α : Fin b => ¬ ∃ h : x ∈ A, (⟨x, h⟩, α) ∈ minor.HC).card by
        omega
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun col _ => match finSumFinEquiv.symm col with
          | Sum.inl j => ⟨(eOrb j).1.1, (eOrb j).2⟩ | Sum.inr j => ⟨(eOrb j).1.1, (eOrb j).2⟩) ?_ ?_ ?_
      · intro col hcol
        rcases Finset.mem_filter.mp hcol with ⟨hIJ, hright⟩
        rcases Finset.mem_inter.mp hIJ with ⟨hI, hJ⟩
        have hJ' := (Finset.mem_filter.mp hJ).2
        cases hsym : finSumFinEquiv.symm col with
        | inl _ => simp [hsym] at hright
        | inr j =>
          have hcol_eq : finSumFinEquiv (Sum.inr j) = col :=
            ((Equiv.symm_apply_eq finSumFinEquiv).mp hsym).symm
          simp only [hsym] at hJ' ⊢
          refine Finset.mem_sigma.mpr ⟨hJ', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          rintro ⟨_, hHC⟩
          have hnotI := (Finset.mem_filter.mp hHC).2
          have heq : (⟨(eOrb j).1.1, hsub hJ'⟩, (eOrb j).2) = eOrb j := by ext <;> rfl
          rw [heq, Equiv.symm_apply_apply, hcol_eq] at hnotI
          exact hnotI hI
      · intro c1 h1 c2 h2 heq
        have hr1 := (Finset.mem_filter.mp h1).2
        have hr2 := (Finset.mem_filter.mp h2).2
        cases hs1 : finSumFinEquiv.symm c1 with
        | inl _ => simp [hs1] at hr1
        | inr j1 =>
          cases hs2 : finSumFinEquiv.symm c2 with
          | inl _ => simp [hs2] at hr2
          | inr j2 =>
            simp only [hs1, hs2] at heq
            have hx : (eOrb j1).1.1 = (eOrb j2).1.1 := congrArg Sigma.fst heq
            have hα : (eOrb j1).2 = (eOrb j2).2 := by
              have := Sigma.mk.inj_iff.mp heq
              exact eq_of_heq this.2
            have ho : eOrb j1 = eOrb j2 := Prod.ext (Subtype.ext hx) hα
            apply finSumFinEquiv.symm.injective
            rw [hs1, hs2, eOrb.injective ho]
      · intro ⟨x, α⟩ hp
        rcases Finset.mem_sigma.mp hp with ⟨hxQ, hα⟩
        have hnotHC := (Finset.mem_filter.mp hα).2
        have hI : finSumFinEquiv (Sum.inr (eOrb.symm (⟨x, hsub hxQ⟩, α))) ∈ I.1 := by
          by_contra hnot
          exact hnotHC ⟨hsub hxQ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩⟩
        refine ⟨finSumFinEquiv (Sum.inr (eOrb.symm (⟨x, hsub hxQ⟩, α))), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hI, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, ?_⟩
          · rw [Equiv.symm_apply_apply]; dsimp only; rw [Equiv.apply_symm_apply]; exact hxQ
          · rw [Equiv.symm_apply_apply]; simp
        · rw [Equiv.symm_apply_apply]; dsimp only; rw [Equiv.apply_symm_apply]
    have hHC_cast : ((∑ x ∈ Q, (Finset.univ.filter fun α : Fin b => ∃ h : x ∈ A, (⟨x, h⟩, α) ∈ minor.HC).card : ℕ) : ℝ) =
        ∑ x ∈ Q, ∑ α : Fin b, (if h : x ∈ A then if (⟨x, h⟩, α) ∈ minor.HC then (1 : ℝ) else 0 else 0) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun α _ => by simp [hsub hx]
    have hcast : (IR.card : ℝ) + ((∑ x ∈ Q, (Finset.univ.filter fun α : Fin b => ∃ h : x ∈ A, (⟨x, h⟩, α) ∈ minor.HC).card : ℕ) : ℝ) =
        ((b * Q.card : ℕ) : ℝ) := by exact_mod_cast hcompl
    linarith only [hcast, hHC_cast]
  have hcharge_split : ∑ x ∈ Q, minorCharge minor x =
      (∑ x ∈ Q, ∑ α : Fin b, (if h : x ∈ A then if (⟨x, h⟩, α) ∈ minor.HC then (1 : ℝ) else 0 else 0)) -
      (∑ x ∈ Q, ∑ α : Fin b, (if h : x ∈ A then if (⟨x, h⟩, α) ∈ minor.HR then (1 : ℝ) else 0 else 0)) := by
    simp only [minorCharge, Finset.sum_sub_distrib]; rfl
  have hpart_r : ((I.1 ∩ JQ).card : ℝ) = (IL.card : ℝ) + (IR.card : ℝ) := by exact_mod_cast hpart
  linarith

private lemma norm_det_le_prod_row_sum {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    ‖B.det‖ ≤ ∏ i : Fin n, ∑ j : Fin n, ‖B i j‖ := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  calc ‖∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n, Bᵀ (σ i) i‖
      ≤ ∑ σ : Equiv.Perm (Fin n), ‖Equiv.Perm.sign σ • ∏ i : Fin n, Bᵀ (σ i) i‖ :=
        norm_sum_le _ _
    _ = ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, ‖B i (σ i)‖ := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hunit : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        simp only [Units.smul_def, zsmul_eq_mul, norm_mul, hunit, one_mul, Matrix.transpose_apply,
          norm_prod]
    _ ≤ ∑ f : Fin n → Fin n, ∏ i : Fin n, ‖B i (f i)‖ := by
        let emb : Equiv.Perm (Fin n) ↪ (Fin n → Fin n) := ⟨fun σ => (σ : Fin n → Fin n), DFunLike.coe_injective⟩
        have hmap : ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, ‖B i (σ i)‖ =
            ∑ f ∈ Finset.univ.map emb, ∏ i : Fin n, ‖B i (f i)‖ :=
          (Finset.sum_map Finset.univ emb (fun f : Fin n → Fin n => ∏ i : Fin n, ‖B i (f i)‖)).symm
        rw [hmap]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun f _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _
    _ = ∏ i : Fin n, ∑ j : Fin n, ‖B i j‖ := by
        simpa [Fintype.piFinset_univ] using
          (Fintype.prod_sum (fun i j => ‖B i j‖)).symm

private def symbolRowBound {d b : ℕ} (H : Symbol d b) (E : ℂ) : ℝ :=
  1 + ‖E‖ + ∑ k ∈ H.support, ∑ α : Fin b, ∑ β : Fin b, ‖H k α β‖

private lemma one_le_symbolRowBound {d b : ℕ} (H : Symbol d b) (E : ℂ) :
    1 ≤ symbolRowBound H E := by
  unfold symbolRowBound
  have h1 : 0 ≤ ‖E‖ := norm_nonneg E
  have h2 : 0 ≤ ∑ k ∈ H.support, ∑ α : Fin b, ∑ β : Fin b, ‖H k α β‖ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  linarith

private lemma log_norm_det_dppMatrix_le {d b : ℕ} (H : Symbol d b) (E : ℂ)
    (A : Finset (Fin d → ℤ))
    (I : {S : Finset (Fin (Fintype.card (Orbital A b) + Fintype.card (Orbital A b))) //
      S.card = Fintype.card (Orbital A b)})
    (hdet : ((dppMatrix H E A).submatrix id (I.1.orderEmbOfFin I.2)).det ≠ 0) :
    Real.log ‖((dppMatrix H E A).submatrix id (I.1.orderEmbOfFin I.2)).det‖ ≤
      (Fintype.card (Orbital A b) : ℝ) * Real.log (symbolRowBound H E) := by
  let m := Fintype.card (Orbital A b)
  let eOrb := orbEquiv A b
  let M_I := (dppMatrix H E A).submatrix id (I.1.orderEmbOfFin I.2)
  have hpos : 0 < ‖M_I.det‖ := norm_pos_iff.mpr hdet
  have hC1 : 1 ≤ symbolRowBound H E := one_le_symbolRowBound H E
  have hrow : ∀ i : Fin m, ∑ j : Fin m, ‖M_I i j‖ ≤ symbolRowBound H E := by
    intro i
    calc ∑ j : Fin m, ‖M_I i j‖
        ≤ ∑ col : Fin (m + m), ‖dppMatrix H E A i col‖ := by
          have := Finset.sum_le_sum_of_subset_of_nonneg (s := I.1) (t := Finset.univ)
            (f := fun col => ‖dppMatrix H E A i col‖) (Finset.subset_univ _)
            (fun _ _ _ => norm_nonneg _)
          have hmap : ∑ j : Fin m, ‖M_I i j‖ = ∑ col ∈ I.1, ‖dppMatrix H E A i col‖ := by
            refine Finset.sum_bij (fun j _ => I.1.orderEmbOfFin I.2 j) ?_ ?_ ?_ ?_
            · intro j _; exact Finset.orderEmbOfFin_mem I.1 I.2 j
            · intro a _ b _ hab; exact (I.1.orderEmbOfFin I.2).injective hab
            · intro col hcol
              have hmem : col ∈ Set.range (I.1.orderEmbOfFin I.2) := by
                rw [Finset.range_orderEmbOfFin]; exact hcol
              rcases hmem with ⟨j, hj⟩
              exact ⟨j, Finset.mem_univ j, hj⟩
            · intro j _; rfl
          rw [hmap]; exact this
      _ = (∑ j : Fin m, ‖(if i = j then (1 : ℂ) else 0)‖) +
          (∑ j : Fin m, ‖(cleanMatrix H A - E • (1 : Matrix (Orbital A b) (Orbital A b) ℂ)) (eOrb i) (eOrb j)‖) := by
          rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
          congr 1
          · refine Finset.sum_congr rfl fun j _ => ?_
            simp only [dppMatrix, Matrix.of_apply, Equiv.symm_apply_apply]
          · refine Finset.sum_congr rfl fun j _ => ?_
            simp only [dppMatrix, Matrix.of_apply, Equiv.symm_apply_apply, eOrb]
      _ ≤ 1 + (‖E‖ + ∑ k ∈ H.support, ∑ α : Fin b, ∑ β : Fin b, ‖H k α β‖) := by
          have hleft : ∑ j : Fin m, ‖(if i = j then (1 : ℂ) else 0)‖ = 1 := by
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hji; simp [hji.symm]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          rw [hleft]
          gcongr
          rw [Equiv.sum_comp eOrb
            (fun v : Orbital A b => ‖(cleanMatrix H A - E • (1 : Matrix (Orbital A b) (Orbital A b) ℂ)) (eOrb i) v‖)]
          set u := eOrb i
          calc ∑ v : Orbital A b, ‖(cleanMatrix H A - E • (1 : Matrix (Orbital A b) (Orbital A b) ℂ)) u v‖
              ≤ ∑ v : Orbital A b, (‖H (u.1.1 - v.1.1) u.2 v.2‖ + if u = v then ‖E‖ else 0) := by
                refine Finset.sum_le_sum fun v _ => ?_
                simp only [Matrix.sub_apply, cleanMatrix, Matrix.of_apply, Matrix.smul_apply,
                  Matrix.one_apply, smul_eq_mul]
                by_cases huv : u = v
                · simp only [huv, ↓reduceIte, mul_one]
                  exact (norm_sub_le _ _).trans (by linarith only)
                · simp only [huv, ↓reduceIte, mul_zero, sub_zero, add_zero, le_rfl]
            _ = (∑ v : Orbital A b, ‖H (u.1.1 - v.1.1) u.2 v.2‖) + ‖E‖ := by
                rw [Finset.sum_add_distrib]
                congr 1
                rw [Finset.sum_eq_single u]
                · simp
                · intro v _ hvu; simp [hvu.symm]
                · intro hu; exact absurd (Finset.mem_univ u) hu
            _ ≤ (∑ k ∈ H.support, ∑ α : Fin b, ∑ β : Fin b, ‖H k α β‖) + ‖E‖ := by
                gcongr
                let S_hit := Finset.univ.filter fun v : Orbital A b => u.1.1 - v.1.1 ∈ H.support
                have hzero : ∑ v : Orbital A b, ‖H (u.1.1 - v.1.1) u.2 v.2‖ =
                    ∑ v ∈ S_hit, ‖H (u.1.1 - v.1.1) u.2 v.2‖ := by
                  symm
                  refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
                  have hnot : u.1.1 - v.1.1 ∉ H.support := by
                    simpa [S_hit] using hv
                  have hH0 : H (u.1.1 - v.1.1) = 0 := Finsupp.notMem_support_iff.mp hnot
                  simp [hH0]
                rw [hzero]
                let fHit : Orbital A b → (Fin d → ℤ) × Fin b := fun v => (u.1.1 - v.1.1, v.2)
                have hInj : Set.InjOn fHit (S_hit : Set (Orbital A b)) := by
                  intro v1 _ v2 _ heq
                  change (u.1.1 - v1.1.1, v1.2) = (u.1.1 - v2.1.1, v2.2) at heq
                  have hsub : u.1.1 - v1.1.1 = u.1.1 - v2.1.1 := (Prod.mk.inj heq).1
                  have hβ : v1.2 = v2.2 := (Prod.mk.inj heq).2
                  have hx : v1.1.1 = v2.1.1 := by
                    ext j
                    have := congrFun hsub j
                    simp only [Pi.sub_apply] at this
                    omega
                  exact Prod.ext (Subtype.ext hx) hβ
                have hImgSub : S_hit.image fHit ⊆ H.support ×ˢ (Finset.univ : Finset (Fin b)) := by
                  intro p hp
                  rcases Finset.mem_image.mp hp with ⟨v, hv, rfl⟩
                  exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hv).2, Finset.mem_univ _⟩
                calc ∑ v ∈ S_hit, ‖H (u.1.1 - v.1.1) u.2 v.2‖
                    = ∑ p ∈ S_hit.image fHit, ‖H p.1 u.2 p.2‖ :=
                      (Finset.sum_image (f := fun p : (Fin d → ℤ) × Fin b => ‖H p.1 u.2 p.2‖) hInj).symm
                  _ ≤ ∑ p ∈ H.support ×ˢ (Finset.univ : Finset (Fin b)), ‖H p.1 u.2 p.2‖ :=
                      Finset.sum_le_sum_of_subset_of_nonneg hImgSub fun _ _ _ => norm_nonneg _
                  _ = ∑ k ∈ H.support, ∑ β : Fin b, ‖H k u.2 β‖ := Finset.sum_product _ _ _
                  _ ≤ ∑ k ∈ H.support, ∑ α : Fin b, ∑ β : Fin b, ‖H k α β‖ :=
                      Finset.sum_le_sum fun k _ =>
                        Finset.single_le_sum (fun α _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
                          (Finset.mem_univ u.2)
            _ = ‖E‖ + ∑ k ∈ H.support, ∑ α : Fin b, ∑ β : Fin b, ‖H k α β‖ := add_comm _ _
      _ = symbolRowBound H E := by unfold symbolRowBound; ring
  have hdet_le : ‖M_I.det‖ ≤ (symbolRowBound H E) ^ m := by
    calc ‖M_I.det‖
        ≤ ∏ i : Fin m, ∑ j : Fin m, ‖M_I i j‖ := norm_det_le_prod_row_sum M_I
      _ ≤ ∏ _i : Fin m, symbolRowBound H E :=
          prod_le_prod_of_nonneg _ (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
            fun i _ => hrow i
      _ = (symbolRowBound H E) ^ m := by simp
  calc Real.log ‖M_I.det‖
      ≤ Real.log ((symbolRowBound H E) ^ m) := Real.log_le_log hpos hdet_le
    _ = (m : ℝ) * Real.log (symbolRowBound H E) := Real.log_pow _ _

/-! ### 4C. Unified Sections 4–5 Bridge at Scale `L` (`dpp_bridge_for_L`) -/

private lemma minorCharge_eq_zero_of_not_mem_holeStrip {d : ℕ} {P : RadialProfile d} {r0 : ℕ}
    {w : ℕ → ℝ} {L b : ℕ} (I : AllowedCoreMinor P r0 w L b) {x : Fin d → ℤ}
    (hx : x ∉ holeStrip P r0 w L) : minorCharge I x = 0 := by
  unfold minorCharge
  refine Finset.sum_eq_zero fun α _ => ?_
  by_cases hA : x ∈ coreCells P w L
  · have hnC : (⟨x, hA⟩, α) ∉ I.HC := fun hm => hx (I.hHC_strip _ hm)
    have hnR : (⟨x, hA⟩, α) ∉ I.HR := fun hm => hx (I.hHR_strip _ hm)
    simp [hA, hnC, hnR]
  · simp [hA]

private lemma abs_minorCharge_le {d : ℕ} {P : RadialProfile d} {r0 : ℕ}
    {w : ℕ → ℝ} {L b : ℕ} (I : AllowedCoreMinor P r0 w L b) (x : Fin d → ℤ) :
    |minorCharge I x| ≤ (b : ℝ) := by
  unfold minorCharge
  calc |∑ α : Fin b, _|
      ≤ ∑ α : Fin b, |((if h : x ∈ coreCells P w L then if (⟨x, h⟩, α) ∈ I.HC then (1 : ℝ) else 0 else 0) -
          (if h : x ∈ coreCells P w L then if (⟨x, h⟩, α) ∈ I.HR then (1 : ℝ) else 0 else 0))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _α : Fin b, (1 : ℝ) := by
        refine Finset.sum_le_sum fun α _ => ?_
        split_ifs <;> norm_num
    _ = (b : ℝ) := by simp

private lemma euclidNorm_minorDipole_le {d : ℕ} {P : RadialProfile d} {r0 : ℕ}
    {w : ℕ → ℝ} {L b : ℕ} (I : AllowedCoreMinor P r0 w L b) :
    euclidNorm (minorDipole I) ≤
      Real.sqrt (d : ℝ) * (((holeStrip P r0 w L).card : ℝ) * (P.M * (L : ℝ)) * (b : ℝ)) := by
  have hPM_nn : 0 ≤ P.M := le_of_lt (lt_of_lt_of_le P.hm P.hM)
  have hcoord : ∀ j : Fin d,
      |minorDipole I j| ≤ ((holeStrip P r0 w L).card : ℝ) * (P.M * (L : ℝ)) * (b : ℝ) := by
    intro j
    unfold minorDipole
    have hsub : holeStrip P r0 w L ⊆ coreCells P w L := fun x hx => (Finset.mem_filter.mp hx).1
    have hsum_eq : ∑ x ∈ coreCells P w L, ((x j : ℝ) - (L : ℝ) * P.c j) * minorCharge I x =
        ∑ x ∈ holeStrip P r0 w L, ((x j : ℝ) - (L : ℝ) * P.c j) * minorCharge I x := by
      symm
      refine Finset.sum_subset hsub fun x _ hx => ?_
      rw [minorCharge_eq_zero_of_not_mem_holeStrip I hx, mul_zero]
    rw [hsum_eq]
    calc |∑ x ∈ holeStrip P r0 w L, ((x j : ℝ) - (L : ℝ) * P.c j) * minorCharge I x|
        ≤ ∑ x ∈ holeStrip P r0 w L, |((x j : ℝ) - (L : ℝ) * P.c j) * minorCharge I x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ holeStrip P r0 w L, (P.M * (L : ℝ) * (b : ℝ)) := by
          refine Finset.sum_le_sum fun x hx => ?_
          rw [abs_mul]
          have hxΛ : x ∈ latticeCells P L := (Finset.mem_filter.mp (hsub hx)).1
          have hnorm := norm_sub_center_le_of_mem_latticeCells P L hxΛ
          have hxj : |(x j : ℝ) - (L : ℝ) * P.c j| ≤ P.M * (L : ℝ) := by
            have h1 : |(siteToReal x - (L : ℝ) • P.c) j| ≤ ‖siteToReal x - (L : ℝ) • P.c‖ := by
              simpa [Real.norm_eq_abs] using norm_le_pi_norm (siteToReal x - (L : ℝ) • P.c) j
            simpa [Pi.sub_apply, siteToReal, Pi.smul_apply, smul_eq_mul] using h1.trans hnorm
          exact mul_le_mul hxj (abs_minorCharge_le I x) (abs_nonneg _) (by positivity)
      _ = ((holeStrip P r0 w L).card : ℝ) * (P.M * (L : ℝ)) * (b : ℝ) := by simp [mul_assoc]
  have hnorm : ‖minorDipole I‖ ≤ ((holeStrip P r0 w L).card : ℝ) * (P.M * (L : ℝ)) * (b : ℝ) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => by
      simpa [Real.norm_eq_abs] using hcoord j
  exact (euclidNorm_le_sqrt_mul_norm _).trans (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _))

private lemma continuous_minorDetNorm {d b : ℕ} (H : Symbol d b) (E : ℂ)
    {P : RadialProfile d} {r0 : ℕ} {w : ℕ → ℝ} {L : ℕ}
    (I : AllowedCoreMinor P r0 w L b) :
    Continuous (fun u : Fin d → ℝ => minorDetNorm H E I u) := by
  unfold minorDetNorm
  dsimp only
  refine continuous_norm.comp ?_
  rw [show (fun u : Fin d → ℝ => (subTiltMatrix (fun orb => euclidDot u (siteToReal orb.1.1))
        (cleanMatrix H (coreCells P w L) - E • 1) _ _).det) =
      fun u => ∑ σ : Equiv.Perm _, Equiv.Perm.sign σ •
        ∏ i, subTiltMatrix (fun orb => euclidDot u (siteToReal orb.1.1))
          (cleanMatrix H (coreCells P w L) - E • 1) _ _ (σ i) i by
    ext u; exact Matrix.det_apply _]
  refine continuous_finsetSum _ fun σ _ => continuous_const.smul ?_
  refine continuous_finsetProd _ fun i _ => ?_
  simp only [subTiltMatrix, Matrix.of_apply]
  refine (Complex.continuous_exp.comp (Complex.continuous_ofReal.comp ?_)).mul continuous_const
  refine Continuous.sub ?_ ?_ <;>
    exact continuous_finsetSum _ fun j _ => (continuous_apply j).mul continuous_const

private def linearCut {d : ℕ} (e cShift : Fin d → ℝ) {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1)
    (he : euclidNorm e = 1) : PiecewiseAffineCut d where
  numPlanes := 0
  normals := fun i => Fin.elim0 i
  offsets := fun i => Fin.elim0 i
  g := fun x => h * euclidDot e (x - cShift)
  grad := fun _ => h • e
  hnormal_unit := fun i => Fin.elim0 i
  hlip := fun x y => by
    have hsub : h * euclidDot e (x - cShift) - h * euclidDot e (y - cShift) =
        h * euclidDot e (x - y) := by
      rw [← mul_sub, ← euclidDot_sub_right]; congr 2; abel
    rw [hsub, abs_mul, abs_of_pos hh0]
    have hcs := abs_euclidDot_le e (x - y)
    rw [he, one_mul] at hcs
    nlinarith [euclidNorm_nonneg (x - y)]
  hgrad_bound := fun _ => by
    rw [euclidNorm_smul, abs_of_pos hh0, he, mul_one]; exact hh1
  hpiecewise := fun x y _ => by
    refine ⟨?_, rfl⟩
    rw [← mul_sub, ← euclidDot_sub_right, euclidDot_smul_left]
    congr 2; abel

set_option maxHeartbeats 1600000 in
private theorem dpp_bridge_for_L {d b : ℕ} (hd : 2 ≤ d)
    (H : Symbol d b) (E : ℂ) (P : RadialProfile d) (w : ℕ → ℝ) (L : ℕ)
    {L_lip : ℝ} (hL_nn : 0 ≤ L_lip)
    (hR_conv : ConvexOn ℝ Set.univ (ronkinReal H E))
    (hR_lb : ∀ u : Fin d → ℝ, amoebaPotentialReal H E ≤ ronkinReal H E u)
    (hR_lip : ∀ u v : Fin d → ℝ, |ronkinReal H E v - ronkinReal H E u| ≤ L_lip * euclidNorm (v - u))
    {r V U h t F_L : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hV : 0 < V)
    (hVrU : V + r ≤ U) (hh0 : 0 < h) (hh1 : h ≤ 1) (ht : 0 < t)
    (hL31 : ∀ u : Fin d → ℝ, euclidNorm u ≤ U →
      (∃ I : AllowedCoreMinor P (symbolRange H) w L b,
        0 < minorDetNorm H E I u ∧
        ((coreCells P w L).card : ℝ) * ronkinReal H E u - F_L ≤
          Real.log (minorDetNorm H E I u)) ∧
      (∀ I : AllowedCoreMinor P (symbolRange H) w L b,
        0 < minorDetNorm H E I u →
        ((coreCells P w L).card : ℝ) * ronkinReal H E u - F_L ≤
          Real.log (minorDetNorm H E I u) →
        Real.log (minorDetNorm H E I u) =
          Real.log (minorDetNorm H E I 0) + euclidDot u (minorDipole I) ∧
        ∀ G : PiecewiseAffineCut d, G.numPlanes ≤ conePlaneBound d →
          ∑ x ∈ coreCells P w L, G.g (siteToReal x) * minorCharge I x ≤
            (∑ x ∈ coreCells P w L,
              (ronkinReal H E (u + G.grad (siteToReal x)) - ronkinReal H E u)) + 2 * F_L))
    {K : ℕ} (patchesQ : Fin K → Finset (Fin d → ℤ)) (patchCones : Fin K → BoxCone d)
    (hQ_sub : ∀ q : Fin K, patchesQ q ⊆ holeStrip P (symbolRange H) w L)
    (hQ_imp_nn : ∀ q : Fin K, ∀ x ∈ patchesQ q,
      0 ≤ coneDepth hd (patchCones q) (siteToReal x - (L : ℝ) • P.c))
    (hpos_imp_Q : ∀ q : Fin K, ∀ x ∈ holeStrip P (symbolRange H) w L,
      0 < coneDepth hd (patchCones q) (siteToReal x - (L : ℝ) • P.c) → x ∈ patchesQ q)
    {N_slope_max N_disc_max : ℝ}
    (hN_slope : ∀ q : Fin K,
      (((coreCells P w L).filter fun x =>
          0 ≤ coneDepth hd (patchCones q) (siteToReal x - (L : ℝ) • P.c) ∧
          coneDepth hd (patchCones q) (siteToReal x - (L : ℝ) • P.c) < t).card : ℝ) ≤ N_slope_max)
    (hN_disc : ∀ q : Fin K,
      (((holeStrip P (symbolRange H) w L).filter fun x =>
          0 ≤ coneDepth hd (patchCones q) (siteToReal x - (L : ℝ) • P.c) ∧
          coneDepth hd (patchCones q) (siteToReal x - (L : ℝ) • P.c) < t).card : ℝ) ≤ N_disc_max)
    {M_patch : ℕ} (hMp : 1 ≤ M_patch)
    (hQ_card : ∀ q : Fin K, 2 * b * (patchesQ q).card ≤ M_patch)
    {t_dpp : ℝ} (ht_dpp : 0 < t_dpp)
    (hpbad : 2 * (K : ℝ) * Real.exp (-2 * t_dpp ^ 2 / (M_patch : ℝ)) < 1) :
    let φ := amoebaPotentialReal H E
    let C_grad := (15 / 2 : ℝ) * (d : ℝ) ^ 2 * L_lip
    let C0 := ronkinReal H E 0 + L_lip - φ
    let C_dip := Real.sqrt (d : ℝ) * (((holeStrip P (symbolRange H) w L).card : ℝ) * (P.M * (L : ℝ)) * (b : ℝ))
    let L0 := ((coreCells P w L).card : ℝ) * φ - F_L - r * C_dip -
      V * (((coreCells P w L).card : ℝ) * C_grad * (h / r) + 2 * F_L / h) -
      (b : ℝ) * Real.log 2 * ((holeStrip P (symbolRange H) w L).card : ℝ)
    let Umax := (Fintype.card (Orbital (coreCells P w L) b) : ℝ) * Real.log (symbolRowBound H E)
    let p_bad := 2 * (K : ℝ) * Real.exp (-2 * t_dpp ^ 2 / (M_patch : ℝ))
    ∃ I : AllowedCoreMinor P (symbolRange H) w L b,
      0 < minorDetNorm H E I 0 ∧
      (L0 - p_bad * Umax) / (1 - p_bad) ≤ Real.log (minorDetNorm H E I 0) ∧
      ∀ q : Fin K,
        |∑ x ∈ patchesQ q, minorCharge I x| ≤
          (b : ℝ) * N_disc_max + (N_slope_max / t) * (C0 / V + C_grad * (h / r)) +
            2 * F_L / (h * t) + t_dpp := by
  have hd1 : 1 ≤ d := by omega
  set R := ronkinReal H E
  set φ := amoebaPotentialReal H E
  have hR_cont : Continuous R := continuous_of_euclidLip hR_lip
  -- Step 1: Ball minimizer v of S_r
  obtain ⟨v, hv_norm, hv_dot, hv_grad⟩ :=
    exists_smoothFunc_ball_minimizer hd1 hR_cont hR_conv hL_nn hR_lb hR_lip hr0 hr1 hV
  set C_grad := (15 / 2 : ℝ) * (d : ℝ) ^ 2 * L_lip
  set C0 := R 0 + L_lip - φ
  set C_dip := Real.sqrt (d : ℝ) * (((holeStrip P (symbolRange H) w L).card : ℝ) * (P.M * (L : ℝ)) * (b : ℝ))
  have hC_grad_nn : 0 ≤ C_grad := by positivity
  have hC0_nn : 0 ≤ C0 := by linarith [hR_lb 0]
  -- Step 2: Set up F := AdmissibleMinors and measurable disjointification
  set A := coreCells P w L
  set M := dppMatrix H E A
  set comp := dppComp P (symbolRange H) w L b
  set forb := dppForb P (symbolRange H) w L b
  set F := AdmissibleMinors M comp forb
  have hF_ne : F.Nonempty := by
    have hvU : euclidNorm v ≤ U := by linarith
    obtain ⟨I0, hI0_pos, _⟩ := (hL31 v hvU).1
    have hI0_pos0 : 0 < minorDetNorm H E I0 0 := (minorDetNorm_pos_iff H E I0 v).mp hI0_pos
    refine ⟨minorToAdmissible I0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (minorToAdmissible_comp_forb I0).1, (minorToAdmissible_comp_forb I0).2, ?_⟩⟩
    have hnorm := norm_det_dppMatrix_eq_minorDetNorm H E (minorToAdmissible I0)
      (minorToAdmissible_comp_forb I0).1 (minorToAdmissible_comp_forb I0).2
    rw [admissibleToMinor_minorToAdmissible] at hnorm
    intro hdet0; rw [hdet0, norm_zero] at hnorm; linarith
  -- Map I ∈ F to AllowedCoreMinor
  let toMin : {I // I ∈ F} → AllowedCoreMinor P (symbolRange H) w L b := fun ⟨I, hI⟩ =>
    admissibleToMinor I (Finset.mem_filter.mp hI).2.1 (Finset.mem_filter.mp hI).2.2.1
  have hdet_eq : ∀ x : {I // I ∈ F},
      ‖(M.submatrix id (x.1.1.orderEmbOfFin x.1.2)).det‖ = minorDetNorm H E (toMin x) 0 :=
    fun ⟨I, hI⟩ => norm_det_dppMatrix_eq_minorDetNorm H E I
      (Finset.mem_filter.mp hI).2.1 (Finset.mem_filter.mp hI).2.2.1
  let eF : Fin F.card ≃ {I // I ∈ F} := (Fintype.equivFinOfCardEq (by simp)).symm
  let Good : Fin F.card → Set (Fin d → ℝ) := fun k =>
    {ξ : Fin d → ℝ |
      0 < minorDetNorm H E (toMin (eF k)) (v + r • ξ) ∧
      (A.card : ℝ) * R (v + r • ξ) - F_L ≤
        Real.log (minorDetNorm H E (toMin (eF k)) (v + r • ξ))}
  have hGood_meas : ∀ k : Fin F.card, MeasurableSet (Good k) := fun k => by
    have hf : Continuous (fun ξ : Fin d → ℝ => minorDetNorm H E (toMin (eF k)) (v + r • ξ)) :=
      (continuous_minorDetNorm H E (toMin (eF k))).comp (by fun_prop)
    have hg : Continuous (fun ξ : Fin d → ℝ => (A.card : ℝ) * R (v + r • ξ) - F_L) :=
      (continuous_const.mul (hR_cont.comp (by fun_prop))).sub continuous_const
    exact (measurableSet_lt measurable_const hf.measurable).inter
      (measurableSet_le hg.measurable (Real.measurable_log.comp hf.measurable))
  let Cell : Fin F.card → Set (Fin d → ℝ) := fun k =>
    Good k \ ⋃ j ∈ Finset.univ.filter (fun j : Fin F.card => j < k), Good j
  have hCell_meas : ∀ k : Fin F.card, MeasurableSet (Cell k) := fun k =>
    (hGood_meas k).diff (Finset.measurableSet_biUnion _ fun j _ => hGood_meas j)
  have hCell_disj : Pairwise (Function.onFun Disjoint Cell) := by
    intro k1 k2 hne
    rw [Function.onFun, Set.disjoint_left]
    intro ξ h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h2.2 (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩) h1.1)
    · exact h1.2 (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩) h2.1)
  have hBall_sub : {ξ : Fin d → ℝ | euclidNorm ξ ≤ 1} ⊆ ⋃ k : Fin F.card, Cell k := by
    intro ξ hξ
    have hξ' : euclidNorm ξ ≤ 1 := hξ
    have huU : euclidNorm (v + r • ξ) ≤ U := by
      calc euclidNorm (v + r • ξ)
          ≤ euclidNorm v + euclidNorm (r • ξ) := euclidNorm_add_le _ _
        _ = euclidNorm v + r * euclidNorm ξ := by rw [euclidNorm_smul, abs_of_pos hr0]
        _ ≤ V + r * 1 := by nlinarith only [hv_norm, hξ', hr0]
        _ ≤ U := by linarith only [hVrU]
    obtain ⟨I0, hI0_pos, hI0_log⟩ := (hL31 (v + r • ξ) huU).1
    have hI0_pos0 : 0 < minorDetNorm H E I0 0 := (minorDetNorm_pos_iff H E I0 _).mp hI0_pos
    have hI0_mem : minorToAdmissible I0 ∈ F := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (minorToAdmissible_comp_forb I0).1,
        (minorToAdmissible_comp_forb I0).2, ?_⟩
      have hnorm := norm_det_dppMatrix_eq_minorDetNorm H E (minorToAdmissible I0)
        (minorToAdmissible_comp_forb I0).1 (minorToAdmissible_comp_forb I0).2
      rw [admissibleToMinor_minorToAdmissible] at hnorm
      intro hdet0; rw [hdet0, norm_zero] at hnorm; linarith only [hI0_pos0, hnorm]
    let k0 : Fin F.card := eF.symm ⟨minorToAdmissible I0, hI0_mem⟩
    have hGood_k0 : ξ ∈ Good k0 := by
      have hto : toMin (eF k0) = I0 := by
        simp [k0, toMin, admissibleToMinor_minorToAdmissible]
      exact ⟨by rwa [hto], by rwa [hto]⟩
    let Sξ := Finset.univ.filter fun k : Fin F.card => ξ ∈ Good k
    have hSξ_ne : Sξ.Nonempty := ⟨k0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGood_k0⟩⟩
    set kmin := Sξ.min' hSξ_ne
    refine Set.mem_iUnion.mpr ⟨kmin, (Finset.mem_filter.mp (Finset.min'_mem Sξ hSξ_ne)).2, ?_⟩
    simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
    intro j hj hjG
    have hj_mem : j ∈ Sξ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjG⟩
    have hle : kmin ≤ j := Finset.min'_le Sξ j hj_mem
    exact not_lt_of_ge hle (Finset.mem_filter.mp hj).2
  -- Define π0 on F
  let π0 : {I : Finset _ // I.card = Fintype.card (Orbital A b)} → ℝ := fun I =>
    if hI : I ∈ F then ∫ ξ in Cell (eF.symm ⟨I, hI⟩), mollKernel d ξ else 0
  have hint_kern : Integrable (mollKernel d) volume :=
    (continuous_mollKernel d).integrable_of_hasCompactSupport (hasCompactSupport_mollKernel hd1)
  have hπ0_nn : ∀ I ∈ F, 0 ≤ π0 I := fun I hI => by
    simp only [π0, dite_eq_left hI]
    exact setIntegral_nonneg (hCell_meas _) fun ξ _ => mollKernel_nonneg d ξ
  -- Key integration identity: summing integrals over Cell k equals integral over all of ℝ^d
  have hsum_cell_eq : ∀ f : (Fin d → ℝ) → ℝ, Integrable (fun ξ => f ξ * mollKernel d ξ) volume →
      ∑ k : Fin F.card, ∫ ξ in Cell k, f ξ * mollKernel d ξ =
        ∫ ξ : Fin d → ℝ, f ξ * mollKernel d ξ := by
    intro f hf
    rw [← MeasureTheory.integral_biUnion_finset (t := Finset.univ) (s := Cell)
      (fun k _ => hCell_meas k)
      (fun k1 _ k2 _ hne => hCell_disj hne)
      (fun k _ => hf.integrableOn)]
    rw [← integral_indicator (Finset.measurableSet_biUnion _ fun k _ => hCell_meas k)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    by_cases hξ : euclidNorm ξ ≤ 1
    · have hmem : ξ ∈ ⋃ k ∈ (Finset.univ : Finset (Fin F.card)), Cell k := by
        simpa using hBall_sub hξ
      rw [Set.indicator_of_mem hmem]
    · dsimp only
      rw [mollKernel_eq_zero_of_one_lt_euclidNorm hd1 (not_le.mp hξ), mul_zero]
      by_cases hm : ξ ∈ ⋃ k ∈ (Finset.univ : Finset (Fin F.card)), Cell k
      · rw [Set.indicator_of_mem hm, mollKernel_eq_zero_of_one_lt_euclidNorm hd1 (not_le.mp hξ), mul_zero]
      · rw [Set.indicator_of_notMem hm]
  have hπ0_sum : ∑ I ∈ F, π0 I = 1 := by
    have hbij : ∑ I ∈ F, π0 I = ∑ k : Fin F.card, ∫ ξ in Cell k, (1 : ℝ) * mollKernel d ξ := by
      rw [← Finset.sum_coe_sort F π0, ← Equiv.sum_comp eF]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hcoe : (⟨(eF k).1, (eF k).2⟩ : {I // I ∈ F}) = eF k := Subtype.eta _ _
      simp only [π0, dite_eq_left (eF k).2, hcoe, Equiv.symm_apply_apply, one_mul]
    rw [hbij, hsum_cell_eq (fun _ => 1) (by simpa using hint_kern)]
    simpa using integral_mollKernel hd1
  -- Integrated slope inequality for any G : PiecewiseAffineCut d with G.numPlanes ≤ conePlaneBound d
  have hSlope_pi0 : ∀ G : PiecewiseAffineCut d, G.numPlanes ≤ conePlaneBound d →
      ∑ k : Fin F.card, ∫ ξ in Cell k,
        (∑ x ∈ A, G.g (siteToReal x) * minorCharge (toMin (eF k)) x) * mollKernel d ξ ≤
      (∑ x ∈ A, (smoothFunc R r (v + G.grad (siteToReal x)) - smoothFunc R r v)) + 2 * F_L := by
    intro G hG
    let rhs : (Fin d → ℝ) → ℝ := fun ξ =>
      (∑ x ∈ A, (R (v + r • ξ + G.grad (siteToReal x)) - R (v + r • ξ))) + 2 * F_L
    have hrhs_int : Integrable (fun ξ => rhs ξ * mollKernel d ξ) volume := by
      have hc : Continuous (fun ξ : Fin d → ℝ => rhs ξ * mollKernel d ξ) := by
        refine (Continuous.add ?_ continuous_const).mul (continuous_mollKernel d)
        exact continuous_finsetSum _ fun x _ =>
          (hR_cont.comp (by fun_prop)).sub (hR_cont.comp (by fun_prop))
      exact hc.integrable_of_hasCompactSupport (hasCompactSupport_mollKernel hd1).mul_left
    calc ∑ k : Fin F.card, ∫ ξ in Cell k,
            (∑ x ∈ A, G.g (siteToReal x) * minorCharge (toMin (eF k)) x) * mollKernel d ξ
        ≤ ∑ k : Fin F.card, ∫ ξ in Cell k, rhs ξ * mollKernel d ξ := by
          refine Finset.sum_le_sum fun k _ => ?_
          refine setIntegral_mono_on (hint_kern.const_mul _).integrableOn hrhs_int.integrableOn
            (hCell_meas k) fun ξ hξ => ?_
          by_cases hξ1 : euclidNorm ξ ≤ 1
          · have huU : euclidNorm (v + r • ξ) ≤ U := by
              calc euclidNorm (v + r • ξ)
                  ≤ euclidNorm v + euclidNorm (r • ξ) := euclidNorm_add_le _ _
                _ = euclidNorm v + r * euclidNorm ξ := by rw [euclidNorm_smul, abs_of_pos hr0]
                _ ≤ V + r * 1 := by nlinarith only [hv_norm, hξ1, hr0]
                _ ≤ U := by linarith only [hVrU]
            have hgood := hξ.1
            have hsl := ((hL31 (v + r • ξ) huU).2 (toMin (eF k)) hgood.1 hgood.2).2 G hG
            exact mul_le_mul_of_nonneg_right hsl (mollKernel_nonneg d ξ)
          · rw [mollKernel_eq_zero_of_one_lt_euclidNorm hd1 (not_le.mp hξ1), mul_zero, mul_zero]
      _ = ∫ ξ : Fin d → ℝ, rhs ξ * mollKernel d ξ := hsum_cell_eq rhs hrhs_int
      _ = (∑ x ∈ A, (smoothFunc R r (v + G.grad (siteToReal x)) - smoothFunc R r v)) + 2 * F_L := by
          have hrew : (fun ξ : Fin d → ℝ => rhs ξ * mollKernel d ξ) = fun ξ =>
              (∑ x ∈ A, (R (v + G.grad (siteToReal x) + r • ξ) * mollKernel d ξ -
                R (v + r • ξ) * mollKernel d ξ)) + (2 * F_L) * mollKernel d ξ := by
            ext ξ
            simp only [rhs, add_mul, Finset.sum_mul, sub_mul]
            congr 1
            refine Finset.sum_congr rfl fun x _ => ?_
            have hcomm : v + r • ξ + G.grad (siteToReal x) = v + G.grad (siteToReal x) + r • ξ := by abel
            rw [hcomm]
          have hint_each : ∀ x ∈ A, Integrable (fun ξ : Fin d → ℝ =>
              R (v + G.grad (siteToReal x) + r • ξ) * mollKernel d ξ -
                R (v + r • ξ) * mollKernel d ξ) volume := fun x _ =>
            (integrable_R_mul_mollKernel hd1 hR_cont r (v + G.grad (siteToReal x))).sub
              (integrable_R_mul_mollKernel hd1 hR_cont r v)
          have hint_sum : Integrable (fun ξ : Fin d → ℝ =>
              ∑ x ∈ A, (R (v + G.grad (siteToReal x) + r • ξ) * mollKernel d ξ -
                R (v + r • ξ) * mollKernel d ξ)) volume :=
            MeasureTheory.integrable_finsetSum A hint_each
          have hsum_int : ∫ ξ : Fin d → ℝ,
              ∑ x ∈ A, (R (v + G.grad (siteToReal x) + r • ξ) * mollKernel d ξ -
                R (v + r • ξ) * mollKernel d ξ) =
              ∑ x ∈ A, ∫ ξ : Fin d → ℝ,
                (R (v + G.grad (siteToReal x) + r • ξ) * mollKernel d ξ -
                  R (v + r • ξ) * mollKernel d ξ) :=
            MeasureTheory.integral_finsetSum A hint_each
          rw [hrew, integral_add hint_sum (hint_kern.const_mul _), hsum_int,
            integral_const_mul, integral_mollKernel hd1, mul_one]
          congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          exact integral_sub (integrable_R_mul_mollKernel hd1 hR_cont r _)
            (integrable_R_mul_mollKernel hd1 hR_cont r _)
  -- Step 3: Expected log-determinant bound under π0
  have hFL_nn : 0 ≤ 2 * F_L := by
    let h0cut : PiecewiseAffineCut d :=
      { numPlanes := 0, normals := fun i => Fin.elim0 i, offsets := fun i => Fin.elim0 i,
        g := fun _ => 0, grad := fun _ => 0,
        hnormal_unit := fun i => Fin.elim0 i, hlip := fun _ _ => by simp [euclidNorm_nonneg],
        hgrad_bound := fun _ => by simp [euclidNorm_zero],
        hpiecewise := fun _ _ _ => by simp [euclidDot] }
    have h0sl := hSlope_pi0 h0cut (Nat.zero_le _)
    simp [h0cut] at h0sl
    linarith only [h0sl]
  have hrem_nn : 0 ≤ (A.card : ℝ) * C_grad * (h / r) + 2 * F_L / h := by positivity
  have hdip_v : ∑ k : Fin F.card, ∫ ξ in Cell k,
      euclidDot v (minorDipole (toMin (eF k))) * mollKernel d ξ ≤
      V * ((A.card : ℝ) * C_grad * (h / r) + 2 * F_L / h) := by
    by_cases hv0 : v = 0
    · subst hv0
      have h0 : ∀ k : Fin F.card, euclidDot (0 : Fin d → ℝ) (minorDipole (toMin (eF k))) = 0 := by
        intro k; simp [euclidDot]
      simp only [h0, zero_mul, integral_zero, Finset.sum_const_zero]
      exact mul_nonneg (le_of_lt hV) hrem_nn
    · have hv_pos : 0 < euclidNorm v :=
        lt_of_le_of_ne (euclidNorm_nonneg v) (Ne.symm (mt (euclidNorm_eq_zero_iff v).mp hv0))
      set e : Fin d → ℝ := (euclidNorm v)⁻¹ • v
      have he_unit : euclidNorm e = 1 := by
        rw [euclidNorm_smul, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ (ne_of_gt hv_pos)]
      let Glin := linearCut e ((L : ℝ) • P.c) hh0 hh1 he_unit
      have hGlin_p : Glin.numPlanes ≤ conePlaneBound d := Nat.zero_le _
      have hsl := hSlope_pi0 Glin hGlin_p
      have hGlin_lhs : ∀ k : Fin F.card,
          ∑ x ∈ A, Glin.g (siteToReal x) * minorCharge (toMin (eF k)) x =
            h * euclidDot e (minorDipole (toMin (eF k))) := by
        intro k
        simp only [Glin, linearCut, euclidDot, minorDipole, Pi.sub_apply, siteToReal,
          Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => by ring
      have hGlin_rhs : ∑ x ∈ A, (smoothFunc R r (v + Glin.grad (siteToReal x)) - smoothFunc R r v) ≤
          (A.card : ℝ) * (h * euclidDot (smoothGrad R r v) e + C_grad * (h ^ 2 / r)) := by
        calc ∑ x ∈ A, (smoothFunc R r (v + Glin.grad (siteToReal x)) - smoothFunc R r v)
            ≤ ∑ _x ∈ A, (h * euclidDot (smoothGrad R r v) e + C_grad * (h ^ 2 / r)) := by
              refine Finset.sum_le_sum fun x _ => ?_
              change smoothFunc R r (v + h • e) - smoothFunc R r v ≤ _
              have htay := smoothFunc_taylor_le hd1 hR_cont hL_nn hR_lip hr0 v (h • e)
              rw [euclidDot_smul_right, euclidNorm_smul, abs_of_pos hh0, he_unit, mul_one] at htay
              have heq : (15 / 2 : ℝ) * (d : ℝ) ^ 2 * L_lip / r * h ^ 2 = C_grad * (h ^ 2 / r) := by
                unfold C_grad; ring
              linarith only [htay, heq]
          _ = (A.card : ℝ) * (h * euclidDot (smoothGrad R r v) e + C_grad * (h ^ 2 / r)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have h_e_dip : h * (∑ k : Fin F.card, ∫ ξ in Cell k,
          euclidDot e (minorDipole (toMin (eF k))) * mollKernel d ξ) ≤
          (A.card : ℝ) * (h * euclidDot (smoothGrad R r v) e + C_grad * (h ^ 2 / r)) + 2 * F_L := by
        have hlhs_eq : ∑ k : Fin F.card, ∫ ξ in Cell k,
            (∑ x ∈ A, Glin.g (siteToReal x) * minorCharge (toMin (eF k)) x) * mollKernel d ξ =
            h * ∑ k : Fin F.card, ∫ ξ in Cell k,
              euclidDot e (minorDipole (toMin (eF k))) * mollKernel d ξ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp_rw [hGlin_lhs k, mul_assoc]
          exact integral_const_mul h _
        linarith only [hsl, hGlin_rhs, hlhs_eq]
      have h_e_div : ∑ k : Fin F.card, ∫ ξ in Cell k,
          euclidDot e (minorDipole (toMin (eF k))) * mollKernel d ξ ≤
          (A.card : ℝ) * euclidDot (smoothGrad R r v) e +
            ((A.card : ℝ) * C_grad * (h / r) + 2 * F_L / h) := by
        have hdiv : (∑ k : Fin F.card, ∫ ξ in Cell k,
            euclidDot e (minorDipole (toMin (eF k))) * mollKernel d ξ) ≤
            ((A.card : ℝ) * (h * euclidDot (smoothGrad R r v) e + C_grad * (h ^ 2 / r)) + 2 * F_L) / h :=
          (le_div_iff₀ hh0).mpr (by rw [mul_comm]; exact h_e_dip)
        have hsimp : ((A.card : ℝ) * (h * euclidDot (smoothGrad R r v) e + C_grad * (h ^ 2 / r)) + 2 * F_L) / h =
            (A.card : ℝ) * euclidDot (smoothGrad R r v) e +
              ((A.card : ℝ) * C_grad * (h / r) + 2 * F_L / h) := by
          field_simp [ne_of_gt hh0]; ring
        linarith only [hdiv, hsimp]
      have hnv_e : euclidNorm v • e = v := by
        simp only [e, smul_smul, mul_inv_cancel₀ (ne_of_gt hv_pos), one_smul]
      have hve : ∀ k : Fin F.card, euclidDot v (minorDipole (toMin (eF k))) =
          euclidNorm v * euclidDot e (minorDipole (toMin (eF k))) := by
        intro k
        rw [← euclidDot_smul_left, hnv_e]
      have h_v_sum : ∑ k : Fin F.card, ∫ ξ in Cell k,
          euclidDot v (minorDipole (toMin (eF k))) * mollKernel d ξ =
          euclidNorm v * ∑ k : Fin F.card, ∫ ξ in Cell k,
            euclidDot e (minorDipole (toMin (eF k))) * mollKernel d ξ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp_rw [hve k, mul_assoc]
        exact integral_const_mul (euclidNorm v) _
      have hvg_le0 : euclidNorm v * euclidDot (smoothGrad R r v) e ≤ 0 := by
        have h1 : euclidNorm v * euclidDot (smoothGrad R r v) e = euclidDot v (smoothGrad R r v) := by
          rw [euclidDot_comm, ← euclidDot_smul_left, hnv_e]
        linarith only [h1, hv_dot]
      rw [h_v_sum]
      calc euclidNorm v * ∑ k : Fin F.card, ∫ ξ in Cell k,
              euclidDot e (minorDipole (toMin (eF k))) * mollKernel d ξ
          ≤ euclidNorm v * ((A.card : ℝ) * euclidDot (smoothGrad R r v) e +
              ((A.card : ℝ) * C_grad * (h / r) + 2 * F_L / h)) :=
            mul_le_mul_of_nonneg_left h_e_div (le_of_lt hv_pos)
        _ = (A.card : ℝ) * (euclidNorm v * euclidDot (smoothGrad R r v) e) +
              euclidNorm v * ((A.card : ℝ) * C_grad * (h / r) + 2 * F_L / h) := by ring
        _ ≤ 0 + V * ((A.card : ℝ) * C_grad * (h / r) + 2 * F_L / h) := by
            have h1 : (A.card : ℝ) * (euclidNorm v * euclidDot (smoothGrad R r v) e) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hvg_le0
            have h2 := mul_le_mul_of_nonneg_right hv_norm hrem_nn
            linarith only [h1, h2]
        _ = V * ((A.card : ℝ) * C_grad * (h / r) + 2 * F_L / h) := zero_add _
  -- Now prove expected log |D_0| under π0
  have hExp_logD0 : (A.card : ℝ) * φ - F_L - r * C_dip -
      V * ((A.card : ℝ) * C_grad * (h / r) + 2 * F_L / h) ≤
      ∑ I ∈ F, π0 I * Real.log ‖(M.submatrix id (I.1.orderEmbOfFin I.2)).det‖ := by
    have hsum_lhs : ∑ I ∈ F, π0 I * Real.log ‖(M.submatrix id (I.1.orderEmbOfFin I.2)).det‖ =
        ∑ k : Fin F.card, ∫ ξ in Cell k,
          Real.log (minorDetNorm H E (toMin (eF k)) 0) * mollKernel d ξ := by
      rw [← Finset.sum_coe_sort F, ← Equiv.sum_comp eF]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hcoe : (⟨(eF k).1, (eF k).2⟩ : {I // I ∈ F}) = eF k := Subtype.eta _ _
      simp only [π0, dite_eq_left (eF k).2, hcoe, Equiv.symm_apply_apply, hdet_eq]
      rw [mul_comm, ← integral_const_mul]
    rw [hsum_lhs]
    have hpt : ∀ k : Fin F.card,
        ∫ ξ in Cell k,
          ((A.card : ℝ) * R (v + r • ξ) - F_L - r * C_dip -
            euclidDot v (minorDipole (toMin (eF k)))) * mollKernel d ξ ≤
        ∫ ξ in Cell k, Real.log (minorDetNorm H E (toMin (eF k)) 0) * mollKernel d ξ := by
      intro k
      have hintL : Integrable (fun ξ =>
          ((A.card : ℝ) * R (v + r • ξ) - F_L - r * C_dip -
            euclidDot v (minorDipole (toMin (eF k)))) * mollKernel d ξ) volume := by
        have hc : Continuous (fun ξ : Fin d → ℝ =>
            ((A.card : ℝ) * R (v + r • ξ) - F_L - r * C_dip -
              euclidDot v (minorDipole (toMin (eF k)))) * mollKernel d ξ) :=
          ((((continuous_const.mul (hR_cont.comp (by fun_prop))).sub continuous_const).sub
            continuous_const).sub continuous_const).mul (continuous_mollKernel d)
        exact hc.integrable_of_hasCompactSupport (hasCompactSupport_mollKernel hd1).mul_left
      refine setIntegral_mono_on hintL.integrableOn (hint_kern.const_mul _).integrableOn
        (hCell_meas k) fun ξ hξ => ?_
      by_cases hξ1 : euclidNorm ξ ≤ 1
      · have huU : euclidNorm (v + r • ξ) ≤ U := by
          calc euclidNorm (v + r • ξ)
              ≤ euclidNorm v + euclidNorm (r • ξ) := euclidNorm_add_le _ _
            _ = euclidNorm v + r * euclidNorm ξ := by rw [euclidNorm_smul, abs_of_pos hr0]
            _ ≤ V + r * 1 := by nlinarith only [hv_norm, hξ1, hr0]
            _ ≤ U := by linarith only [hVrU]
        have hgood := hξ.1
        have hEq := ((hL31 (v + r • ξ) huU).2 (toMin (eF k)) hgood.1 hgood.2).1
        rw [euclidDot_add_left, euclidDot_smul_left] at hEq
        have hdip_ξ : euclidDot ξ (minorDipole (toMin (eF k))) ≤ C_dip := by
          calc euclidDot ξ (minorDipole (toMin (eF k)))
              ≤ |euclidDot ξ (minorDipole (toMin (eF k)))| := le_abs_self _
            _ ≤ euclidNorm ξ * euclidNorm (minorDipole (toMin (eF k))) := abs_euclidDot_le _ _
            _ ≤ 1 * C_dip := mul_le_mul hξ1 (euclidNorm_minorDipole_le _)
                (euclidNorm_nonneg _) zero_le_one
            _ = C_dip := one_mul _
        have hineq : (A.card : ℝ) * R (v + r • ξ) - F_L - r * C_dip -
            euclidDot v (minorDipole (toMin (eF k))) ≤
            Real.log (minorDetNorm H E (toMin (eF k)) 0) := by
          nlinarith only [hgood.2, hEq, hdip_ξ, hr0]
        exact mul_le_mul_of_nonneg_right hineq (mollKernel_nonneg d ξ)
      · rw [mollKernel_eq_zero_of_one_lt_euclidNorm hd1 (not_le.mp hξ1), mul_zero, mul_zero]
    have hsplit : ∀ k : Fin F.card,
        ∫ ξ in Cell k,
          ((A.card : ℝ) * R (v + r • ξ) - F_L - r * C_dip -
            euclidDot v (minorDipole (toMin (eF k)))) * mollKernel d ξ =
        (∫ ξ in Cell k, ((A.card : ℝ) * R (v + r • ξ) - F_L - r * C_dip) * mollKernel d ξ) -
        (∫ ξ in Cell k, euclidDot v (minorDipole (toMin (eF k))) * mollKernel d ξ) := by
      intro k
      have hint1 : Integrable (fun ξ => ((A.card : ℝ) * R (v + r • ξ) - F_L - r * C_dip) * mollKernel d ξ) volume := by
        have hc : Continuous (fun ξ : Fin d → ℝ =>
            ((A.card : ℝ) * R (v + r • ξ) - F_L - r * C_dip) * mollKernel d ξ) :=
          (((continuous_const.mul (hR_cont.comp (by fun_prop))).sub continuous_const).sub
            continuous_const).mul (continuous_mollKernel d)
        exact hc.integrable_of_hasCompactSupport (hasCompactSupport_mollKernel hd1).mul_left
      rw [← integral_sub hint1.integrableOn (hint_kern.const_mul _).integrableOn]
      congr 1; ext ξ; ring
    have hmain_int : ∑ k : Fin F.card,
        ∫ ξ in Cell k, ((A.card : ℝ) * R (v + r • ξ) - F_L - r * C_dip) * mollKernel d ξ =
        (A.card : ℝ) * smoothFunc R r v - F_L - r * C_dip := by
      have hint1 : Integrable (fun ξ => ((A.card : ℝ) * R (v + r • ξ) - F_L - r * C_dip) * mollKernel d ξ) volume := by
        have hc : Continuous (fun ξ : Fin d → ℝ =>
            ((A.card : ℝ) * R (v + r • ξ) - F_L - r * C_dip) * mollKernel d ξ) :=
          (((continuous_const.mul (hR_cont.comp (by fun_prop))).sub continuous_const).sub
            continuous_const).mul (continuous_mollKernel d)
        exact hc.integrable_of_hasCompactSupport (hasCompactSupport_mollKernel hd1).mul_left
      rw [hsum_cell_eq _ hint1]
      have hrew : (fun ξ : Fin d → ℝ => ((A.card : ℝ) * R (v + r • ξ) - F_L - r * C_dip) * mollKernel d ξ) =
          fun ξ => ((A.card : ℝ) * (R (v + r • ξ) * mollKernel d ξ)) -
            (F_L + r * C_dip) * mollKernel d ξ := by
        ext ξ; ring
      rw [hrew, integral_sub ((integrable_R_mul_mollKernel hd1 hR_cont r v).const_mul _)
        (hint_kern.const_mul _), integral_const_mul, integral_const_mul, integral_mollKernel hd1, mul_one]
      unfold smoothFunc; ring
    have hSge : φ ≤ smoothFunc R r v := smoothFunc_ge hd1 hR_cont hR_lb r v
    have hsum1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hpt k
    simp_rw [hsplit, Finset.sum_sub_distrib, hmain_int] at hsum1
    have hAS : (A.card : ℝ) * φ ≤ (A.card : ℝ) * smoothFunc R r v :=
      mul_le_mul_of_nonneg_left hSge (Nat.cast_nonneg _)
    linarith only [hdip_v, hsum1, hAS]
  -- Step 4: Mean patch charge bound under π0 for every q : Fin K
  have hMean_patch : ∀ q : Fin K,
      |∑ k : Fin F.card, ∫ ξ in Cell k,
          (∑ x ∈ patchesQ q, minorCharge (toMin (eF k)) x) * mollKernel d ξ| ≤
        (b : ℝ) * N_disc_max + (N_slope_max / t) * (C0 / V + C_grad * (h / r)) +
          2 * F_L / (h * t) := by
    intro q
    set bc := patchCones q
    have hsign_bound : ∀ sign : ℝ, sign = 1 ∨ sign = -1 →
        sign * (∑ k : Fin F.card, ∫ ξ in Cell k,
            (∑ x ∈ A, coneRampG hd bc h t ((L : ℝ) • P.c) 1 (siteToReal x) *
              minorCharge (toMin (eF k)) x) * mollKernel d ξ) ≤
          N_slope_max * h * (C0 / V + C_grad * (h / r)) + 2 * F_L := by
      intro sign hsign
      let G := coneRampCut hd bc h t hh0 hh1 ht ((L : ℝ) • P.c) sign hsign
      have hGp : G.numPlanes ≤ conePlaneBound d := card_planeIdx_le bc.j0
      have hsl := hSlope_pi0 G hGp
      have hG_lhs : ∀ k : Fin F.card,
          ∑ x ∈ A, G.g (siteToReal x) * minorCharge (toMin (eF k)) x =
            sign * ∑ x ∈ A, coneRampG hd bc h t ((L : ℝ) • P.c) 1 (siteToReal x) *
              minorCharge (toMin (eF k)) x := by
        intro k
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [G, coneRampCut, coneRampG, one_mul]; ring
      have hG_rhs : ∑ x ∈ A, (smoothFunc R r (v + G.grad (siteToReal x)) - smoothFunc R r v) ≤
          N_slope_max * h * (C0 / V + C_grad * (h / r)) := by
        set S_sl := A.filter fun x =>
          0 ≤ coneDepth hd bc (siteToReal x - (L : ℝ) • P.c) ∧
          coneDepth hd bc (siteToReal x - (L : ℝ) • P.c) < t
        have hzero_out : ∑ x ∈ A, (smoothFunc R r (v + G.grad (siteToReal x)) - smoothFunc R r v) =
            ∑ x ∈ S_sl, (smoothFunc R r (v + G.grad (siteToReal x)) - smoothFunc R r v) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun x hxA hxnot => ?_
          have hcond : ¬ (0 ≤ coneDepth hd bc (siteToReal x - (L : ℝ) • P.c) ∧
              coneDepth hd bc (siteToReal x - (L : ℝ) • P.c) < t) := by
            intro hc; exact hxnot (Finset.mem_filter.mpr ⟨hxA, hc⟩)
          have hgr0 : G.grad (siteToReal x) = 0 := by
            simp only [G, coneRampCut, coneRampGrad, ite_eq_right hcond]
          rw [hgr0, add_zero, sub_self]
        rw [hzero_out]
        calc ∑ x ∈ S_sl, (smoothFunc R r (v + G.grad (siteToReal x)) - smoothFunc R r v)
            ≤ ∑ _x ∈ S_sl, (h * (C0 / V + C_grad * (h / r))) := by
              refine Finset.sum_le_sum fun x _ => ?_
              have hgn : euclidNorm (G.grad (siteToReal x)) ≤ h := by
                simp only [G, coneRampCut, coneRampGrad]
                split_ifs
                · have hsign_abs : |sign| = 1 := by rcases hsign with rfl | rfl <;> norm_num
                  rw [euclidNorm_smul, abs_mul, hsign_abs, one_mul, abs_of_pos hh0,
                    euclidNorm_wallNormal bc, mul_one]
                · rw [euclidNorm_zero]; exact le_of_lt hh0
              have htay := smoothFunc_taylor_le hd1 hR_cont hL_nn hR_lip hr0 v (G.grad (siteToReal x))
              have hcs := (le_abs_self _).trans (abs_euclidDot_le (smoothGrad R r v) (G.grad (siteToReal x)))
              have hterm1 : euclidNorm (smoothGrad R r v) * euclidNorm (G.grad (siteToReal x)) ≤ (C0 / V) * h :=
                mul_le_mul hv_grad hgn (euclidNorm_nonneg _) (div_nonneg hC0_nn (le_of_lt hV))
              have hterm2 : (euclidNorm (G.grad (siteToReal x))) ^ 2 ≤ h ^ 2 :=
                pow_le_pow_left₀ (euclidNorm_nonneg _) hgn 2
              have hK_eq : (15 / 2 : ℝ) * (d : ℝ) ^ 2 * L_lip / r = C_grad / r := rfl
              have hterm2' : (C_grad / r) * (euclidNorm (G.grad (siteToReal x))) ^ 2 ≤ (C_grad / r) * h ^ 2 :=
                mul_le_mul_of_nonneg_left hterm2 (div_nonneg hC_grad_nn (le_of_lt hr0))
              have hring : (C0 / V) * h + (C_grad / r) * h ^ 2 = h * (C0 / V + C_grad * (h / r)) := by ring
              linarith only [htay, hcs, hterm1, hterm2', hK_eq, hring]
          _ = (S_sl.card : ℝ) * (h * (C0 / V + C_grad * (h / r))) := by simp
          _ ≤ N_slope_max * (h * (C0 / V + C_grad * (h / r))) :=
              mul_le_mul_of_nonneg_right (hN_slope q) (by positivity)
          _ = N_slope_max * h * (C0 / V + C_grad * (h / r)) := by ring
      have hlhs_pull : ∑ k : Fin F.card, ∫ ξ in Cell k,
          (∑ x ∈ A, G.g (siteToReal x) * minorCharge (toMin (eF k)) x) * mollKernel d ξ =
          sign * ∑ k : Fin F.card, ∫ ξ in Cell k,
            (∑ x ∈ A, coneRampG hd bc h t ((L : ℝ) • P.c) 1 (siteToReal x) *
              minorCharge (toMin (eF k)) x) * mollKernel d ξ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp_rw [hG_lhs k, mul_assoc]
        exact integral_const_mul sign _
      linarith only [hsl, hG_rhs, hlhs_pull]
    have hRamp_abs : |∑ k : Fin F.card, ∫ ξ in Cell k,
        (∑ x ∈ A, coneRampG hd bc h t ((L : ℝ) • P.c) 1 (siteToReal x) *
          minorCharge (toMin (eF k)) x) * mollKernel d ξ| ≤
        N_slope_max * h * (C0 / V + C_grad * (h / r)) + 2 * F_L := by
      rw [abs_le]
      exact ⟨by linarith only [hsign_bound (-1) (Or.inr rfl)], by linarith only [hsign_bound 1 (Or.inl rfl)]⟩
    have hht_pos : 0 < h * t := mul_pos hh0 ht
    have hRamp_div : |∑ k : Fin F.card, ∫ ξ in Cell k,
        (∑ x ∈ A, (coneRampG hd bc h t ((L : ℝ) • P.c) 1 (siteToReal x) / (h * t)) *
          minorCharge (toMin (eF k)) x) * mollKernel d ξ| ≤
        (N_slope_max / t) * (C0 / V + C_grad * (h / r)) + 2 * F_L / (h * t) := by
      have heq_div : ∑ k : Fin F.card, ∫ ξ in Cell k,
          (∑ x ∈ A, (coneRampG hd bc h t ((L : ℝ) • P.c) 1 (siteToReal x) / (h * t)) *
            minorCharge (toMin (eF k)) x) * mollKernel d ξ =
          (∑ k : Fin F.card, ∫ ξ in Cell k,
            (∑ x ∈ A, coneRampG hd bc h t ((L : ℝ) • P.c) 1 (siteToReal x) *
              minorCharge (toMin (eF k)) x) * mollKernel d ξ) / (h * t) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← integral_div]
        congr 1; ext ξ
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [heq_div, abs_div, abs_of_pos hht_pos]
      have h1 := div_le_div_of_nonneg_right hRamp_abs (le_of_lt hht_pos)
      have h2 : (N_slope_max * h * (C0 / V + C_grad * (h / r)) + 2 * F_L) / (h * t) =
          (N_slope_max / t) * (C0 / V + C_grad * (h / r)) + 2 * F_L / (h * t) := by
        field_simp [ne_of_gt hh0, ne_of_gt ht]
      linarith only [h1, h2]
    -- Pointwise discrepancy between normalized coneRampG and patch indicator on holeStrip
    have hdisc_pt : ∀ k : Fin F.card,
        |(∑ x ∈ patchesQ q, minorCharge (toMin (eF k)) x) -
          (∑ x ∈ A, (coneRampG hd bc h t ((L : ℝ) • P.c) 1 (siteToReal x) / (h * t)) *
            minorCharge (toMin (eF k)) x)| ≤ (b : ℝ) * N_disc_max := by
      intro k
      set I := toMin (eF k)
      have hsub_strip : holeStrip P (symbolRange H) w L ⊆ A := fun x hx => (Finset.mem_filter.mp hx).1
      have hsum_A : ∑ x ∈ A, (coneRampG hd bc h t ((L : ℝ) • P.c) 1 (siteToReal x) / (h * t)) *
          minorCharge I x =
          ∑ x ∈ holeStrip P (symbolRange H) w L,
            (coneRampG hd bc h t ((L : ℝ) • P.c) 1 (siteToReal x) / (h * t)) * minorCharge I x := by
        symm
        refine Finset.sum_subset hsub_strip fun x _ hx => ?_
        rw [minorCharge_eq_zero_of_not_mem_holeStrip I hx, mul_zero]
      have hsum_Q : ∑ x ∈ patchesQ q, minorCharge I x =
          ∑ x ∈ holeStrip P (symbolRange H) w L,
            (if x ∈ patchesQ q then (1 : ℝ) else 0) * minorCharge I x := by
        have hite : ∀ x : Fin d → ℤ, (if x ∈ patchesQ q then (1 : ℝ) else 0) * minorCharge I x =
            if x ∈ patchesQ q then minorCharge I x else 0 := fun x => by split_ifs <;> ring
        simp_rw [hite, ← Finset.sum_filter]
        congr 1; ext x; simp only [Finset.mem_filter]
        exact ⟨fun hx => ⟨hQ_sub q hx, hx⟩, fun h => h.2⟩
      rw [hsum_A, hsum_Q, ← Finset.sum_sub_distrib]
      set S_disc := (holeStrip P (symbolRange H) w L).filter fun x =>
        0 ≤ coneDepth hd bc (siteToReal x - (L : ℝ) • P.c) ∧
        coneDepth hd bc (siteToReal x - (L : ℝ) • P.c) < t
      have hzero_non_disc : ∑ x ∈ holeStrip P (symbolRange H) w L,
          ((if x ∈ patchesQ q then (1 : ℝ) else 0) * minorCharge I x -
            (coneRampG hd bc h t ((L : ℝ) • P.c) 1 (siteToReal x) / (h * t)) * minorCharge I x) =
          ∑ x ∈ S_disc,
            ((if x ∈ patchesQ q then (1 : ℝ) else 0) -
              coneRampG hd bc h t ((L : ℝ) • P.c) 1 (siteToReal x) / (h * t)) * minorCharge I x := by
        have h1 : ∀ x, (if x ∈ patchesQ q then (1 : ℝ) else 0) * minorCharge I x -
            (coneRampG hd bc h t ((L : ℝ) • P.c) 1 (siteToReal x) / (h * t)) * minorCharge I x =
            ((if x ∈ patchesQ q then (1 : ℝ) else 0) -
              coneRampG hd bc h t ((L : ℝ) • P.c) 1 (siteToReal x) / (h * t)) * minorCharge I x :=
          fun x => by ring
        simp_rw [h1]
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun x hxH hxnot => ?_
        have hcond : ¬ (0 ≤ coneDepth hd bc (siteToReal x - (L : ℝ) • P.c) ∧
            coneDepth hd bc (siteToReal x - (L : ℝ) • P.c) < t) := fun hc =>
          hxnot (Finset.mem_filter.mpr ⟨hxH, hc⟩)
        rcases lt_or_ge (coneDepth hd bc (siteToReal x - (L : ℝ) • P.c)) 0 with hneg | hnn
        · have hnotQ : x ∉ patchesQ q := fun hxQ => not_le.mpr hneg (hQ_imp_nn q x hxQ)
          have hg0 : coneRampG hd bc h t ((L : ℝ) • P.c) 1 (siteToReal x) = 0 := by
            unfold coneRampG
            have : min t (coneDepth hd bc (siteToReal x - (L : ℝ) • P.c)) ≤ 0 :=
              (min_le_right _ _).trans (le_of_lt hneg)
            rw [max_eq_left this, mul_zero, mul_zero]
          simp [hnotQ, hg0]
        · have hge_t : t ≤ coneDepth hd bc (siteToReal x - (L : ℝ) • P.c) := by
            by_contra hlt; exact hcond ⟨hnn, not_le.mp hlt⟩
          have hxQ : x ∈ patchesQ q := hpos_imp_Q q x hxH (lt_of_lt_of_le ht hge_t)
          have hgt : coneRampG hd bc h t ((L : ℝ) • P.c) 1 (siteToReal x) = h * t := by
            unfold coneRampG; rw [min_eq_left hge_t, max_eq_right (le_of_lt ht), one_mul]
          rw [ite_eq_left hxQ, hgt, div_self (ne_of_gt hht_pos), sub_self, zero_mul]
      rw [hzero_non_disc]
      calc |∑ x ∈ S_disc, _|
          ≤ ∑ x ∈ S_disc, |((if x ∈ patchesQ q then (1 : ℝ) else 0) -
              coneRampG hd bc h t ((L : ℝ) • P.c) 1 (siteToReal x) / (h * t)) * minorCharge I x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x ∈ S_disc, (b : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [abs_mul]
            have hf01 : 0 ≤ coneRampG hd bc h t ((L : ℝ) • P.c) 1 (siteToReal x) / (h * t) ∧
                coneRampG hd bc h t ((L : ℝ) • P.c) 1 (siteToReal x) / (h * t) ≤ 1 := by
              unfold coneRampG
              rw [one_mul]
              refine ⟨div_nonneg (mul_nonneg (le_of_lt hh0) (le_max_left _ _)) (le_of_lt hht_pos), ?_⟩
              rw [div_le_one hht_pos]
              exact mul_le_mul_of_nonneg_left (max_le (le_of_lt ht) (min_le_left _ _)) (le_of_lt hh0)
            have hdiff1 : |(if x ∈ patchesQ q then (1 : ℝ) else 0) -
                coneRampG hd bc h t ((L : ℝ) • P.c) 1 (siteToReal x) / (h * t)| ≤ 1 := by
              split_ifs <;> rw [abs_le] <;> constructor <;> linarith only [hf01.1, hf01.2]
            calc |((if x ∈ patchesQ q then (1 : ℝ) else 0) - _)| * |minorCharge I x|
                ≤ 1 * (b : ℝ) := mul_le_mul hdiff1 (abs_minorCharge_le I x) (abs_nonneg _) zero_le_one
              _ = (b : ℝ) := one_mul _
        _ = (S_disc.card : ℝ) * (b : ℝ) := by simp
        _ ≤ N_disc_max * (b : ℝ) := mul_le_mul_of_nonneg_right (hN_disc q) (Nat.cast_nonneg b)
        _ = (b : ℝ) * N_disc_max := mul_comm _ _
    -- Combine hRamp_div and hdisc_pt
    have hdiff_int : |(∑ k : Fin F.card, ∫ ξ in Cell k,
          (∑ x ∈ patchesQ q, minorCharge (toMin (eF k)) x) * mollKernel d ξ) -
        (∑ k : Fin F.card, ∫ ξ in Cell k,
          (∑ x ∈ A, (coneRampG hd bc h t ((L : ℝ) • P.c) 1 (siteToReal x) / (h * t)) *
            minorCharge (toMin (eF k)) x) * mollKernel d ξ)| ≤ (b : ℝ) * N_disc_max := by
      rw [← Finset.sum_sub_distrib]
      calc |∑ k : Fin F.card, _|
          ≤ ∑ k : Fin F.card, |∫ ξ in Cell k,
              ((∑ x ∈ patchesQ q, minorCharge (toMin (eF k)) x) -
                (∑ x ∈ A, (coneRampG hd bc h t ((L : ℝ) • P.c) 1 (siteToReal x) / (h * t)) *
                  minorCharge (toMin (eF k)) x)) * mollKernel d ξ| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
            refine Finset.sum_congr rfl fun k _ => ?_
            have hsub_eq : (fun ξ : Fin d → ℝ =>
                (∑ x ∈ patchesQ q, minorCharge (toMin (eF k)) x) * mollKernel d ξ -
                (∑ x ∈ A, (coneRampG hd bc h t ((L : ℝ) • P.c) 1 (siteToReal x) / (h * t)) *
                  minorCharge (toMin (eF k)) x) * mollKernel d ξ) =
              fun ξ : Fin d → ℝ =>
                ((∑ x ∈ patchesQ q, minorCharge (toMin (eF k)) x) -
                  (∑ x ∈ A, (coneRampG hd bc h t ((L : ℝ) • P.c) 1 (siteToReal x) / (h * t)) *
                    minorCharge (toMin (eF k)) x)) * mollKernel d ξ := by
              ext ξ; ring
            rw [← integral_sub (hint_kern.const_mul _).integrableOn (hint_kern.const_mul _).integrableOn, hsub_eq]
        _ ≤ ∑ k : Fin F.card, ∫ ξ in Cell k, ((b : ℝ) * N_disc_max) * mollKernel d ξ := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [integral_const_mul, integral_const_mul, abs_mul,
              abs_of_nonneg (setIntegral_nonneg (hCell_meas k) fun ξ _ => mollKernel_nonneg d ξ)]
            exact mul_le_mul_of_nonneg_right (hdisc_pt k)
              (setIntegral_nonneg (hCell_meas k) fun ξ _ => mollKernel_nonneg d ξ)
        _ = (b : ℝ) * N_disc_max := by
            rw [hsum_cell_eq _ (hint_kern.const_mul _), integral_const_mul,
              integral_mollKernel hd1, mul_one]
    have htri := abs_add_le
      ((∑ k : Fin F.card, ∫ ξ in Cell k,
          (∑ x ∈ patchesQ q, minorCharge (toMin (eF k)) x) * mollKernel d ξ) -
        (∑ k : Fin F.card, ∫ ξ in Cell k,
          (∑ x ∈ A, (coneRampG hd bc h t ((L : ℝ) • P.c) 1 (siteToReal x) / (h * t)) *
            minorCharge (toMin (eF k)) x) * mollKernel d ξ))
      (∑ k : Fin F.card, ∫ ξ in Cell k,
        (∑ x ∈ A, (coneRampG hd bc h t ((L : ℝ) • P.c) 1 (siteToReal x) / (h * t)) *
          minorCharge (toMin (eF k)) x) * mollKernel d ξ)
    simp only [sub_add_cancel] at htri
    linarith only [htri, hdiff_int, hRamp_div]
  -- Step 5: Apply WP6 projection DPP and simultaneous minor extraction
  obtain ⟨π, hπ_nn, hπ_sum, hπ_marg, hπ_log, hπ_pgf⟩ :=
    WP6_ProjectionDPP.projection_dpp_bernoulli_pgf M comp forb π0 hF_ne hπ0_nn hπ0_sum
  have hcard_log : (1 / 2 : ℝ) * Real.log (F.card : ℝ) ≤
      (b : ℝ) * Real.log 2 * ((holeStrip P (symbolRange H) w L).card : ℝ) := by
    have hFpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hF_ne)
    have hle : (F.card : ℝ) ≤ (2 : ℝ) ^ (2 * b * (holeStrip P (symbolRange H) w L).card) := by
      exact_mod_cast card_admissibleMinors_le H E P (symbolRange H) w L
    have hlog := Real.log_le_log hFpos hle
    rw [Real.log_pow] at hlog
    push_cast at hlog
    linarith only [hlog]
  set L0 := (A.card : ℝ) * φ - F_L - r * C_dip -
    V * ((A.card : ℝ) * C_grad * (h / r) + 2 * F_L / h) -
    (b : ℝ) * Real.log 2 * ((holeStrip P (symbolRange H) w L).card : ℝ)
  set Umax := (Fintype.card (Orbital A b) : ℝ) * Real.log (symbolRowBound H E)
  have hL0_π : L0 ≤ ∑ I ∈ F, π I * Real.log ‖(M.submatrix id (I.1.orderEmbOfFin I.2)).det‖ := by
    linarith only [hExp_logD0, hπ_log, hcard_log]
  have hU_π : ∀ I ∈ F, Real.log ‖(M.submatrix id (I.1.orderEmbOfFin I.2)).det‖ ≤ Umax := fun I hI =>
    log_norm_det_dppMatrix_le H E A I (Finset.mem_filter.mp hI).2.2.2
  let patchCols : Fin K → Finset _ := fun q => dppPatchCols P w L b (patchesQ q)
  have hpatch_card : ∀ q : Fin K, (patchCols q).card ≤ M_patch := fun q => by
    rw [dppPatchCols_card P (symbolRange H) w L b (hQ_sub q)]; exact hQ_card q
  obtain ⟨I_star, hI_mem, hI_conc, hI_log⟩ :=
    WP6_ProjectionDPP.simultaneous_minor_from_dpp M comp forb π hπ_nn hπ_sum
      patchCols M_patch hMp hpatch_card (fun q => hπ_pgf (patchCols q))
      L0 Umax t_dpp ht_dpp hU_π hL0_π hpbad
  -- Translate I_star back to AllowedCoreMinor
  let minor_star := toMin ⟨I_star, hI_mem⟩
  have hdet_star : ‖(M.submatrix id (I_star.1.orderEmbOfFin I_star.2)).det‖ =
      minorDetNorm H E minor_star 0 := hdet_eq ⟨I_star, hI_mem⟩
  refine ⟨minor_star, ?_, ?_, ?_⟩
  · rw [← hdet_star]; exact norm_pos_iff.mpr (Finset.mem_filter.mp hI_mem).2.2.2
  · rwa [← hdet_star]
  · intro q
    have hmean_eq : ∑ I' ∈ F, π I' * ((I'.1 ∩ patchCols q).card : ℝ) =
        ∑ I' ∈ F, π0 I' * ((I'.1 ∩ patchCols q).card : ℝ) := by
      have hcard_sum : ∀ I' : {S : Finset _ // S.card = Fintype.card (Orbital A b)},
          ((I'.1 ∩ patchCols q).card : ℝ) = ∑ j ∈ patchCols q, (if j ∈ I'.1 then (1 : ℝ) else 0) := by
        intro I'
        have hinter : I'.1 ∩ patchCols q = (patchCols q).filter (fun j => j ∈ I'.1) := by
          ext j; simp [Finset.mem_filter, Finset.mem_inter, and_comm]
        rw [hinter, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      simp_rw [hcard_sum, Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_comm (s := F)]
      exact Finset.sum_congr rfl fun j _ => hπ_marg j
    have hmean_pi0 : ∑ I' ∈ F, π0 I' * ((I'.1 ∩ patchCols q).card : ℝ) =
        ((b * (patchesQ q).card : ℕ) : ℝ) -
        ∑ k : Fin F.card, ∫ ξ in Cell k,
          (∑ x ∈ patchesQ q, minorCharge (toMin (eF k)) x) * mollKernel d ξ := by
      have hrew : ∑ I' ∈ F, π0 I' * ((I'.1 ∩ patchCols q).card : ℝ) =
          ∑ I' ∈ F, π0 I' * (((b * (patchesQ q).card : ℕ) : ℝ) -
            if hI' : I' ∈ F then ∑ x ∈ patchesQ q, minorCharge (toMin ⟨I', hI'⟩) x else 0) := by
        refine Finset.sum_congr rfl fun I' hI' => ?_
        rw [dite_eq_left hI', dppPatchCols_inter_card_eq I' (Finset.mem_filter.mp hI').2.1
          (Finset.mem_filter.mp hI').2.2.1 (hQ_sub q)]
      rw [hrew]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ0_sum, one_mul]
      have h2 : (∑ I' ∈ F, π0 I' *
          if hI' : I' ∈ F then ∑ x ∈ patchesQ q, minorCharge (toMin ⟨I', hI'⟩) x else 0) =
          ∑ k : Fin F.card, ∫ ξ in Cell k,
            (∑ x ∈ patchesQ q, minorCharge (toMin (eF k)) x) * mollKernel d ξ := by
        rw [← Finset.sum_coe_sort F, ← Equiv.sum_comp eF]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hcoe : (⟨(eF k).1, (eF k).2⟩ : {I // I ∈ F}) = eF k := Subtype.eta _ _
        simp only [π0, dite_eq_left (eF k).2, hcoe, Equiv.symm_apply_apply]
        rw [mul_comm, ← integral_const_mul]
      rw [h2]
    have hstar_card := dppPatchCols_inter_card_eq I_star
      (Finset.mem_filter.mp hI_mem).2.1 (Finset.mem_filter.mp hI_mem).2.2.1 (hQ_sub q)
    have hconc_q := hI_conc q
    rw [hmean_eq, hmean_pi0, hstar_card] at hconc_q
    have hsub_eq : (((b * (patchesQ q).card : ℕ) : ℝ) - ∑ x ∈ patchesQ q, minorCharge minor_star x) -
        (((b * (patchesQ q).card : ℕ) : ℝ) - ∑ k : Fin F.card, ∫ ξ in Cell k,
          (∑ x ∈ patchesQ q, minorCharge (toMin (eF k)) x) * mollKernel d ξ) =
        -((∑ x ∈ patchesQ q, minorCharge minor_star x) -
          ∑ k : Fin F.card, ∫ ξ in Cell k,
            (∑ x ∈ patchesQ q, minorCharge (toMin (eF k)) x) * mollKernel d ξ) := by ring
    rw [hsub_eq, abs_neg] at hconc_q
    have htri := abs_add_le
      ((∑ x ∈ patchesQ q, minorCharge minor_star x) -
        ∑ k : Fin F.card, ∫ ξ in Cell k,
          (∑ x ∈ patchesQ q, minorCharge (toMin (eF k)) x) * mollKernel d ξ)
      (∑ k : Fin F.card, ∫ ξ in Cell k,
        (∑ x ∈ patchesQ q, minorCharge (toMin (eF k)) x) * mollKernel d ξ)
    simp only [sub_add_cancel] at htri
    linarith only [htri, hconc_q, hMean_patch q]

/-! ## Section 5: Asymptotic Estimates and Proofs of the Main Bridge Theorems -/

private lemma tendsto_nat_rpow_neg {α : ℝ} (hα : 0 < α) :
    Tendsto (fun L : ℕ => (L : ℝ) ^ (-α)) atTop (nhds 0) :=
  (tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop

private lemma tendsto_rpow_neg_mul_log_sq {α : ℝ} (hα : 0 < α) :
    Tendsto (fun L : ℕ => (L : ℝ) ^ (-α) * (Real.log (2 * (L : ℝ))) ^ 2) atTop (nhds 0) := by
  have hε : 0 < α / 4 := by linarith
  have hC_tend : Tendsto (fun L : ℕ =>
      ((2 : ℝ) ^ (α / 2) / (α / 4) ^ 2) * (L : ℝ) ^ (-(α / 2))) atTop (nhds 0) := by
    simpa using (tendsto_nat_rpow_neg (by linarith : 0 < α / 2)).const_mul
      ((2 : ℝ) ^ (α / 2) / (α / 4) ^ 2)
  refine squeeze_zero' ?_ ?_ hC_tend
  · filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt hLpos) _) (sq_nonneg _)
  · filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
    have h2L1 : (1 : ℝ) ≤ 2 * (L : ℝ) := by linarith
    have hlog_nn : 0 ≤ Real.log (2 * (L : ℝ)) := Real.log_nonneg h2L1
    have hlog_le : Real.log (2 * (L : ℝ)) ≤ (2 * (L : ℝ)) ^ (α / 4) / (α / 4) := by
      have h1 : (α / 4) * Real.log (2 * (L : ℝ)) = Real.log ((2 * (L : ℝ)) ^ (α / 4)) := by
        rw [Real.log_rpow (by linarith)]
      have h2 : Real.log ((2 * (L : ℝ)) ^ (α / 4)) ≤ (2 * (L : ℝ)) ^ (α / 4) - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith) _)
      rw [le_div_iff₀ hε]
      linarith
    have hsq : (Real.log (2 * (L : ℝ))) ^ 2 ≤
        ((2 : ℝ) ^ (α / 2) / (α / 4) ^ 2) * (L : ℝ) ^ (α / 2) := by
      have h1 : (Real.log (2 * (L : ℝ))) ^ 2 ≤ ((2 * (L : ℝ)) ^ (α / 4) / (α / 4)) ^ 2 :=
        pow_le_pow_left₀ hlog_nn hlog_le 2
      have h2 : ((2 * (L : ℝ)) ^ (α / 4)) ^ 2 = (2 : ℝ) ^ (α / 2) * (L : ℝ) ^ (α / 2) := by
        rw [Real.mul_rpow (by norm_num) (le_of_lt hLpos), mul_pow,
          ← Real.rpow_natCast ((2 : ℝ) ^ (α / 4)) 2, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((L : ℝ) ^ (α / 4)) 2, ← Real.rpow_mul (le_of_lt hLpos)]
        congr 1 <;> congr 1 <;> norm_num <;> ring
      rw [div_pow, h2] at h1
      calc (Real.log (2 * (L : ℝ))) ^ 2
          ≤ (2 : ℝ) ^ (α / 2) * (L : ℝ) ^ (α / 2) / (α / 4) ^ 2 := h1
        _ = ((2 : ℝ) ^ (α / 2) / (α / 4) ^ 2) * (L : ℝ) ^ (α / 2) := by ring
    calc (L : ℝ) ^ (-α) * (Real.log (2 * (L : ℝ))) ^ 2
        ≤ (L : ℝ) ^ (-α) * (((2 : ℝ) ^ (α / 2) / (α / 4) ^ 2) * (L : ℝ) ^ (α / 2)) :=
          mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg (le_of_lt hLpos) _)
      _ = ((2 : ℝ) ^ (α / 2) / (α / 4) ^ 2) * ((L : ℝ) ^ (-α) * (L : ℝ) ^ (α / 2)) := by ring
      _ = ((2 : ℝ) ^ (α / 2) / (α / 4) ^ 2) * (L : ℝ) ^ (-(α / 2)) := by
          rw [← Real.rpow_add hLpos]
          congr 2; ring

private lemma tendsto_rpow_mul_exp_neg_rpow {p q c : ℝ} (hq : 0 < q) (hc : 0 < c) :
    Tendsto (fun L : ℕ => (L : ℝ) ^ p * Real.exp (-c * (L : ℝ) ^ q)) atTop (nhds 0) := by
  let n : ℕ := Nat.ceil (max 0 p / q) + 1
  have hnq_gt : p < (n : ℝ) * q := by
    have h1 : max 0 p / q ≤ (Nat.ceil (max 0 p / q) : ℝ) := Nat.le_ceil _
    have h2 : max 0 p ≤ (Nat.ceil (max 0 p / q) : ℝ) * q := (div_le_iff₀ hq).mp h1
    have h3 : p ≤ max 0 p := le_max_right 0 p
    have hn : (n : ℝ) = (Nat.ceil (max 0 p / q) : ℝ) + 1 := by simp [n]
    nlinarith
  have hdiff_pos : 0 < (n : ℝ) * q - p := by linarith
  have hC_tend : Tendsto (fun L : ℕ =>
      ((n.factorial : ℝ) / c ^ n) * (L : ℝ) ^ (-((n : ℝ) * q - p))) atTop (nhds 0) := by
    simpa using (tendsto_nat_rpow_neg hdiff_pos).const_mul ((n.factorial : ℝ) / c ^ n)
  refine squeeze_zero' ?_ ?_ hC_tend
  · filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt hLpos) _) (le_of_lt (Real.exp_pos _))
  · filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    set x : ℝ := c * (L : ℝ) ^ q
    have hx_pos : 0 < x := mul_pos hc (Real.rpow_pos_of_pos hLpos q)
    have hexp_ge : x ^ n / (n.factorial : ℝ) ≤ Real.exp x :=
      Real.pow_div_factorial_le_exp x (le_of_lt hx_pos) n
    have hexp_neg : Real.exp (-x) ≤ (n.factorial : ℝ) / x ^ n := by
      rw [Real.exp_neg]
      have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      have hxn_pos : 0 < x ^ n := pow_pos hx_pos n
      have hinv := inv_anti₀ (div_pos hxn_pos hfac_pos) hexp_ge
      rwa [inv_div] at hinv
    have hxn_eq : x ^ n = c ^ n * (L : ℝ) ^ ((n : ℝ) * q) := by
      simp only [x, mul_pow]
      congr 1
      rw [← Real.rpow_natCast ((L : ℝ) ^ q) n, ← Real.rpow_mul (le_of_lt hLpos), mul_comm]
    calc (L : ℝ) ^ p * Real.exp (-c * (L : ℝ) ^ q)
        = (L : ℝ) ^ p * Real.exp (-x) := by simp [x]
      _ ≤ (L : ℝ) ^ p * ((n.factorial : ℝ) / x ^ n) :=
          mul_le_mul_of_nonneg_left hexp_neg (Real.rpow_nonneg (le_of_lt hLpos) _)
      _ = ((n.factorial : ℝ) / c ^ n) * ((L : ℝ) ^ p * ((L : ℝ) ^ ((n : ℝ) * q))⁻¹) := by
          rw [hxn_eq]; ring
      _ = ((n.factorial : ℝ) / c ^ n) * (L : ℝ) ^ (-((n : ℝ) * q - p)) := by
          rw [← Real.rpow_neg (le_of_lt hLpos), ← Real.rpow_add hLpos]
          congr 2; ring

private lemma ratio_lower_bound {L0 Aφ E_L p_bad p_ub Umax C_u N_L absφ : ℝ}
    (hp_nn : 0 ≤ p_bad) (hp_le : p_bad ≤ p_ub) (hpub : p_ub < 1 / 2)
    (hE_nn : 0 ≤ E_L) (hL0 : Aφ - E_L ≤ L0)
    (hU : Umax ≤ C_u * N_L) (_hAφ : Aφ ≤ absφ * N_L) (hAφ_neg : -Aφ ≤ absφ * N_L)
    (hN_nn : 0 ≤ N_L) (hCu_nn : 0 ≤ C_u) (habsφ_nn : 0 ≤ absφ) :
    Aφ - 2 * (E_L + p_ub * (absφ + C_u) * N_L) ≤ (L0 - p_bad * Umax) / (1 - p_bad) := by
  have hden_pos : 0 < 1 - p_bad := by linarith
  have hden_ge : (1 / 2 : ℝ) ≤ 1 - p_bad := by linarith
  rw [le_div_iff₀ hden_pos]
  have h1 : Aφ - p_bad * Aφ - 2 * (E_L + p_ub * (absφ + C_u) * N_L) * (1 - p_bad) ≤
      Aφ - p_bad * Aφ - (E_L + p_ub * (absφ + C_u) * N_L) := by
    have hterm_nn : 0 ≤ E_L + p_ub * (absφ + C_u) * N_L := by
      have : 0 ≤ p_ub := hp_nn.trans hp_le
      positivity
    nlinarith
  have h2 : p_bad * (Umax - Aφ) ≤ p_ub * (absφ + C_u) * N_L := by
    have hUA : Umax - Aφ ≤ (absφ + C_u) * N_L := by linarith
    have hRHS_nn : 0 ≤ (absφ + C_u) * N_L := by positivity
    calc p_bad * (Umax - Aφ)
        ≤ p_bad * ((absφ + C_u) * N_L) := mul_le_mul_of_nonneg_left hUA hp_nn
      _ ≤ p_ub * ((absφ + C_u) * N_L) := mul_le_mul_of_nonneg_right hp_le hRHS_nn
      _ = p_ub * (absφ + C_u) * N_L := by ring
  nlinarith

set_option maxHeartbeats 800000 in
/-- **Combined Sections 4–5 Theorem (Lemmas 4.1 + 5.1)**:
For any `d ≥ 2`, `b ≥ 1`, `H : Symbol d b`, `E : ℂ` with `0 ∈ conv(supp P_E)`, `P : RadialProfile d`,
and `w` (default `L^{1 - 1/(2(d+10))}` or planar `d = 2` `L^{7/8}`), there exist a constant
`C_patch > 0` and a vanishing error `err : ℕ → ℝ` (`Tendsto err atTop (nhds 0)`) such that for
all sufficiently large `L`, there exists ONE allowed core minor `I : AllowedCoreMinor P (symbolRange H) w L b`
satisfying simultaneously:
1. `0 < minorDetNorm H E I 0`,
2. `((coreCells P w L).card : ℝ) * amoebaPotentialReal H E - err L * ((latticeCells P L).card : ℝ) ≤ Real.log (minorDetNorm H E I 0)`,
3. The exact patch-imbalance bound required by `lemma_6_1_bounded_range_matching` (with `C_patch`). -/
theorem exists_balanced_large_core_minor {d b : ℕ} (hd : 2 ≤ d) (hb : 1 ≤ b)
    (H : Symbol d b) (E : ℂ)
    (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (hS : S.Nonempty) (hc_ne : ∀ k ∈ S, c k ≠ 0)
    (hexp : ∀ u θ : Fin d → ℝ,
      charPolySymbol H E u θ =
        ∑ k ∈ S, c k * Complex.exp (∑ j : Fin d, ((k j : ℤ) : ℂ) * ((u j : ℂ) + Complex.I * (θ j : ℂ))))
    (hzero : (0 : Fin d → ℝ) ∈ convexHull ℝ ((S.image siteToReal : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)))
    (P : RadialProfile d) :
    ∃ (C_patch : ℝ) (err : ℕ → ℝ),
      0 < C_patch ∧ Tendsto err atTop (nhds 0) ∧
      ∀ᶠ L : ℕ in atTop,
        let w := defaultCollarWidth d
        let J := macroDivisions d L
        have hJ : 0 < J := by simp [J, macroDivisions]
        let a : ℝ := 1 / ((d : ℝ) + 10)
        let ell : ℝ := 2 * (L : ℝ) / (J : ℝ)
        ∃ I : AllowedCoreMinor P (symbolRange H) w L b,
          0 < minorDetNorm H E I 0 ∧
          ((coreCells P w L).card : ℝ) * amoebaPotentialReal H E -
              err L * ((latticeCells P L).card : ℝ) ≤
            Real.log (minorDetNorm H E I 0) ∧
          ∀ W : (Fin d × Bool) × (Fin d → Fin J),
            |macroBoxCharge (by omega) J hJ W I| ≤ C_patch * ell ^ (d - 1) * (L : ℝ) ^ (-a) := by
  -- Extract Lemma 2.1, Lemma 2.2 (volume/strip counts), and Lemma 3.1
  have hr0 : 1 ≤ symbolRange H := by unfold symbolRange; omega
  have h21 := WP1_Ronkin.lemma_2_1_ronkin_properties H E S c hS hc_ne hexp hzero
  set L_lip : ℝ := (S.image siteToReal).sup' (hS.image siteToReal) euclidNorm
  have hL_nn : 0 ≤ L_lip := by
    obtain ⟨k, hk⟩ := hS
    exact (euclidNorm_nonneg (siteToReal k)).trans
      (Finset.le_sup' euclidNorm (Finset.mem_image_of_mem siteToReal hk))
  have hR_bdd : BddBelow (Set.range (ronkinReal H E)) := h21.2.2.1
  have hR_conv : ConvexOn ℝ Set.univ (ronkinReal H E) := h21.2.2.2.1
  have hR_lip : ∀ u v : Fin d → ℝ, |ronkinReal H E v - ronkinReal H E u| ≤ L_lip * euclidNorm (v - u) :=
    h21.2.2.2.2
  have hR_lb : ∀ u : Fin d → ℝ, amoebaPotentialReal H E ≤ ronkinReal H E u := fun u =>
    csInf_le hR_bdd ⟨u, rfl⟩
  have hvol := WP3_LocalVolume.latticeCells_volume_and_collar_bounds hd (symbolRange H) hr0 P
    (defaultCollarWidth d) (Or.inl rfl)
  rcases hvol.1 with ⟨c1, c2, hc1_pos, hc2_pos, hvol_ev⟩
  rcases hvol.2.2.2 with ⟨C_strip, hCstrip_pos, hstrip_ev⟩
  obtain ⟨C_cut, hCcut_pos, hL31_ev⟩ :=
    WP4_TorusCutting.lemma_3_1_large_tilted_minor hd hb H E S c hS hc_ne hexp hzero P
      (defaultCollarWidth d) (Or.inl rfl) (conePlaneBound d)
  -- Constants independent of L
  set a : ℝ := 1 / ((d : ℝ) + 10)
  have hexp_a := smooth_ronkin_ball_minimizer_and_current_exponents.2.1 d hd
  have ha_pos : 0 < a := hexp_a.1
  have h1m8a : 0 < 1 - 8 * a := hexp_a.2.1
  have h1md8a : 1 - ((d : ℝ) + 8) * a = 2 * a := hexp_a.2.2.1
  have ha_le : a ≤ 1 / 12 := by
    change 1 / ((d : ℝ) + 10) ≤ 1 / 12
    have : (12 : ℝ) ≤ (d : ℝ) + 10 := by exact_mod_cast (by omega : 12 ≤ d + 10)
    exact one_div_le_one_div_of_le (by norm_num) this
  set φ := amoebaPotentialReal H E
  set C_grad := (15 / 2 : ℝ) * (d : ℝ) ^ 2 * L_lip
  set C0 := ronkinReal H E 0 + L_lip - φ
  have hC_grad_nn : 0 ≤ C_grad := by positivity
  have hC0_nn : 0 ≤ C0 := by linarith [hR_lb 0]
  have hPM_pos : 0 < P.M := lt_of_lt_of_le P.hm P.hM
  set CF : ℝ := 3 * P.M + 2 * P.D
  set δ0 : ℝ := (3 / P.m + 2 * P.D / P.m ^ 2) * (symbolRange H : ℝ)
  have hCF_nn : 0 ≤ CF := by have := P.hD; positivity
  have hδ0_nn : 0 ≤ δ0 := by have := P.hm; have := P.hD; positivity
  set C_s1 : ℝ := (2 * (d : ℝ)) * (P.M + 1) * 3 * (P.M + 1) ^ (d - 2)
  set C_d1 : ℝ := (2 * CF + 1) ^ d * (2 * (d : ℝ)) * (δ0 + 2) *
    (Real.sqrt 2 / P.m + 2 * δ0 + 2) * (2 * δ0 + 3) ^ (d - 2)
  set C_m1 : ℝ := 2 * (b : ℝ) * (2 * CF + 1) ^ d * (δ0 + 2) * (2 * δ0 + 3) ^ (d - 1)
  have hCs1_nn : 0 ≤ C_s1 := by positivity
  have hCd1_nn : 0 ≤ C_d1 := by have := P.hm; positivity
  have hCm1_pos : 0 < C_m1 := by
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  set C_patch : ℝ := (b : ℝ) * C_d1 + C_s1 * (C0 + C_grad) + 2
  have hCp_pos : 0 < C_patch := by positivity
  -- Exponent for DPP concentration: c_exp * L^(3/4)
  set c_exp : ℝ := 2 / (C_m1 + 1)
  have hcexp_pos : 0 < c_exp := by positivity
  set C_K : ℝ := 2 * (2 * (d : ℝ) * (2 : ℝ) ^ d)
  set p_bad_ub : ℕ → ℝ := fun L => C_K * (L : ℝ) ^ ((d : ℝ) * a) * Real.exp (-c_exp * (L : ℝ) ^ ((3 : ℝ) / 4))
  have hpbad_tend : Tendsto p_bad_ub atTop (nhds 0) := by
    have h1 := (tendsto_rpow_mul_exp_neg_rpow (p := (d : ℝ) * a) (q := (3 : ℝ) / 4) (c := c_exp)
      (by norm_num) hcexp_pos).const_mul C_K
    simpa [p_bad_ub, mul_assoc] using h1
  set C_u : ℝ := (b : ℝ) * Real.log (symbolRowBound H E)
  have hCu_nn : 0 ≤ C_u := mul_nonneg (Nat.cast_nonneg b) (Real.log_nonneg (one_le_symbolRowBound H E))
  -- Define vanishing error function err : ℕ → ℝ
  set err : ℕ → ℝ := fun L =>
    2 * (
      (5 * C_cut / c1) * (L : ℝ) ^ (-(1 - 2 * a)) * (Real.log (2 * (L : ℝ))) ^ 2 +
      (Real.sqrt (d : ℝ) * C_strip * P.M * (b : ℝ) / c1) * (L : ℝ) ^ (-a) +
      C_grad * (L : ℝ) ^ (-a) +
      (10 * C_cut / c1) * (L : ℝ) ^ (-(1 - 8 * a)) * (Real.log (2 * (L : ℝ))) ^ 2 +
      ((b : ℝ) * Real.log 2 * C_strip / c1) * (L : ℝ) ^ (-(1 : ℝ)) +
      p_bad_ub L * (|φ| + C_u))
  have herr_tend : Tendsto err atTop (nhds 0) := by
    have h1 : Tendsto (fun L : ℕ => (5 * C_cut / c1) * ((L : ℝ) ^ (-(1 - 2 * a)) * (Real.log (2 * (L : ℝ))) ^ 2)) atTop (nhds 0) := by
      simpa using (tendsto_rpow_neg_mul_log_sq (by linarith : 0 < 1 - 2 * a)).const_mul (5 * C_cut / c1)
    have h2 : Tendsto (fun L : ℕ => (Real.sqrt (d : ℝ) * C_strip * P.M * (b : ℝ) / c1) * (L : ℝ) ^ (-a)) atTop (nhds 0) := by
      simpa using (tendsto_nat_rpow_neg ha_pos).const_mul (Real.sqrt (d : ℝ) * C_strip * P.M * (b : ℝ) / c1)
    have h3 : Tendsto (fun L : ℕ => C_grad * (L : ℝ) ^ (-a)) atTop (nhds 0) := by
      simpa using (tendsto_nat_rpow_neg ha_pos).const_mul C_grad
    have h4 : Tendsto (fun L : ℕ => (10 * C_cut / c1) * ((L : ℝ) ^ (-(1 - 8 * a)) * (Real.log (2 * (L : ℝ))) ^ 2)) atTop (nhds 0) := by
      simpa using (tendsto_rpow_neg_mul_log_sq h1m8a).const_mul (10 * C_cut / c1)
    have h5 : Tendsto (fun L : ℕ => ((b : ℝ) * Real.log 2 * C_strip / c1) * (L : ℝ) ^ (-(1 : ℝ))) atTop (nhds 0) := by
      simpa using (tendsto_nat_rpow_neg one_pos).const_mul ((b : ℝ) * Real.log 2 * C_strip / c1)
    have h6 : Tendsto (fun L : ℕ => p_bad_ub L * (|φ| + C_u)) atTop (nhds 0) := by
      simpa using hpbad_tend.mul_const (|φ| + C_u)
    have hsum := (((((h1.add h2).add h3).add h4).add h5).add h6).const_mul 2
    simpa [err, mul_assoc] using hsum
  refine ⟨C_patch, err, hCp_pos, herr_tend, ?_⟩
  -- Auxiliary eventually conditions for large L
  have hev_pbad : ∀ᶠ L : ℕ in atTop, p_bad_ub L < 1 / 2 :=
    hpbad_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hev_Fht : ∀ᶠ L : ℕ in atTop,
      (10 * C_cut) * (L : ℝ) ^ (-(2 * a)) * (Real.log (2 * (L : ℝ))) ^ 2 ≤ 1 := by
    have h : Tendsto (fun L : ℕ => (10 * C_cut) * (L : ℝ) ^ (-(2 * a)) * (Real.log (2 * (L : ℝ))) ^ 2)
        atTop (nhds 0) := by
      simpa [mul_assoc] using (tendsto_rpow_neg_mul_log_sq (by linarith only [ha_pos] : 0 < 2 * a)).const_mul (10 * C_cut)
    exact h.eventually (ge_mem_nhds zero_lt_one)
  have hev_ann : ∀ᶠ L : ℕ in atTop,
      0 < (L : ℝ) - defaultCollarWidth d L - δ0 := by
    have hw_div : Tendsto (fun L : ℕ => (L : ℝ) ^ (-(a / 2)) + δ0 * (L : ℝ) ^ (-(1 : ℝ))) atTop (nhds 0) := by
      simpa using (tendsto_nat_rpow_neg (by linarith only [ha_pos] : 0 < a / 2)).add
        ((tendsto_nat_rpow_neg one_pos).const_mul δ0)
    filter_upwards [hw_div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
        Filter.eventually_ge_atTop 2] with L hlt hL2
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hw_eq : defaultCollarWidth d L = (L : ℝ) * (L : ℝ) ^ (-(a / 2)) := by
      unfold defaultCollarWidth
      rw [← Real.rpow_one_add' (le_of_lt hLpos) (by linarith only [ha_le])]
      congr 1; unfold a
      have hd10 : (d : ℝ) + 10 ≠ 0 := by positivity
      field_simp [hd10]; ring
    have hδ_eq : δ0 = (L : ℝ) * (δ0 * (L : ℝ) ^ (-(1 : ℝ))) := by
      rw [Real.rpow_neg_one]; field_simp [ne_of_gt hLpos]
    rw [hw_eq, hδ_eq]; nlinarith only [hLpos, hlt]
  have hev_ell : ∀ᶠ L : ℕ in atTop, 1 ≤ (L : ℝ) ^ (1 - 2 * a) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    exact Real.one_le_rpow hL1 (by linarith only [ha_le])
  have hev_log : ∀ᶠ L : ℕ in atTop, 1 ≤ Real.log (2 * (L : ℝ)) := by
    have hlog_tend : Tendsto (fun L : ℕ => Real.log (2 * (L : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    exact hlog_tend.eventually_ge_atTop 1
  filter_upwards [hvol_ev, hstrip_ev, hL31_ev, hev_pbad, hev_Fht, hev_ann, hev_ell, hev_log,
    Filter.eventually_ge_atTop 2] with L hvolL hstripL hL31L hpbadL hFhtL hannL ht1L hlogL hL2
  set w := defaultCollarWidth d
  set J := macroDivisions d L
  have hJ : 0 < J := by simp [J, macroDivisions]
  set ell : ℝ := 2 * (L : ℝ) / (J : ℝ)
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  have hJpos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  -- Basic bounds on J and ell
  have hLa_ge1 : 1 ≤ (L : ℝ) ^ a := Real.one_le_rpow hL1 (le_of_lt ha_pos)
  have hJ_lo : (L : ℝ) ^ a ≤ (J : ℝ) := by
    have : Nat.ceil ((L : ℝ) ^ a) ≤ J := le_max_right 1 _
    exact (Nat.le_ceil ((L : ℝ) ^ a)).trans (by exact_mod_cast this)
  have hJ_hi : (J : ℝ) ≤ 2 * (L : ℝ) ^ a := by
    have hceil_ge1 : 1 ≤ Nat.ceil ((L : ℝ) ^ a) := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have := (Nat.ceil_eq_zero.mp h0)
      linarith)
    have hJ_eq : J = Nat.ceil ((L : ℝ) ^ a) := max_eq_right hceil_ge1
    rw [hJ_eq]
    have hlt := Nat.ceil_lt_add_one (le_trans zero_le_one hLa_ge1)
    linarith
  have hell_lo : (L : ℝ) ^ (1 - a) ≤ ell := by
    unfold ell
    rw [le_div_iff₀ hJpos]
    calc (L : ℝ) ^ (1 - a) * (J : ℝ)
        ≤ (L : ℝ) ^ (1 - a) * (2 * (L : ℝ) ^ a) :=
          mul_le_mul_of_nonneg_left hJ_hi (Real.rpow_nonneg (le_of_lt hLpos) _)
      _ = 2 * ((L : ℝ) ^ (1 - a) * (L : ℝ) ^ a) := by ring
      _ = 2 * (L : ℝ) := by rw [← Real.rpow_add hLpos]; simp
  have hell_hi : ell ≤ 2 * (L : ℝ) ^ (1 - a) := by
    unfold ell
    rw [div_le_iff₀ hJpos]
    calc 2 * (L : ℝ) = 2 * ((L : ℝ) ^ (1 - a) * (L : ℝ) ^ a) := by rw [← Real.rpow_add hLpos]; simp
      _ = (2 * (L : ℝ) ^ (1 - a)) * (L : ℝ) ^ a := by ring
      _ ≤ (2 * (L : ℝ) ^ (1 - a)) * (J : ℝ) :=
          mul_le_mul_of_nonneg_left hJ_lo (by positivity)
  have hell_ge1 : 1 ≤ ell := (Real.one_le_rpow hL1 (by linarith)).trans hell_lo
  -- Parameters r, V, U, h, t, F_L
  set r : ℝ := (L : ℝ) ^ (-a)
  set V : ℝ := (L : ℝ) ^ (2 * a)
  set U : ℝ := 2 * V + 2
  set h : ℝ := (L : ℝ) ^ (-4 * a)
  set t : ℝ := (L : ℝ) ^ (1 - 2 * a)
  set F_L : ℝ := C_cut * (L : ℝ) ^ (d - 1) * (U + Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ))
  have hr0_pos : 0 < r := Real.rpow_pos_of_pos hLpos _
  have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hV1 : 1 ≤ V := Real.one_le_rpow hL1 (by linarith)
  have hV_pos : 0 < V := by linarith
  have hU1 : 1 ≤ U := by linarith
  have hVrU : V + r ≤ U := by linarith
  have hh0_pos : 0 < h := Real.rpow_pos_of_pos hLpos _
  have hh1 : h ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hLpos _
  have hw_nn : 0 ≤ w L := Real.rpow_nonneg (le_of_lt hLpos) _
  have hFL_le : F_L ≤ (5 * C_cut) * (L : ℝ) ^ (d - 1) * V * (Real.log (2 * (L : ℝ))) ^ 2 := by
    have hUlog : U + Real.log (2 * (L : ℝ)) ≤ 5 * V * Real.log (2 * (L : ℝ)) := by
      have h1 : V ≤ V * Real.log (2 * (L : ℝ)) := by nlinarith only [hV1, hlogL]
      have h2 : 1 ≤ V * Real.log (2 * (L : ℝ)) := by nlinarith only [hV1, hlogL]
      have h3 : Real.log (2 * (L : ℝ)) ≤ V * Real.log (2 * (L : ℝ)) := by nlinarith only [hV1, hlogL]
      linarith only [h1, h2, h3]
    have hCcutL : 0 ≤ C_cut * (L : ℝ) ^ (d - 1) := by positivity
    calc F_L = (C_cut * (L : ℝ) ^ (d - 1)) * (U + Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ)) := rfl
      _ ≤ (C_cut * (L : ℝ) ^ (d - 1)) * (5 * V * Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ)) := by
          gcongr
      _ = (5 * C_cut) * (L : ℝ) ^ (d - 1) * V * (Real.log (2 * (L : ℝ))) ^ 2 := by ring
  -- Valid macro boxes (those with W.2 W.1.1 = ⟨0, hJ⟩)
  let ValidBox := {W : (Fin d × Bool) × (Fin d → Fin J) // W.2 W.1.1 = ⟨0, hJ⟩}
  let K := Fintype.card ValidBox
  let eVB : Fin K ≃ ValidBox := (Fintype.equivFin ValidBox).symm
  let patchesQ : Fin K → Finset (Fin d → ℤ) := fun q =>
    (holeStrip P (symbolRange H) w L).filter fun x => macroBoxOfSite (by omega) P L J hJ x = (eVB q).1
  let patchCones : Fin K → BoxCone d := fun q => macroBoxCone J hJ (eVB q).1
  have hQ_sub : ∀ q : Fin K, patchesQ q ⊆ holeStrip P (symbolRange H) w L := fun q =>
    Finset.filter_subset _ _
  have hQ_imp_nn : ∀ q : Fin K, ∀ x ∈ patchesQ q,
      0 ≤ coneDepth hd (patchCones q) (siteToReal x - (L : ℝ) • P.c) := by
    intro q x hx
    rcases Finset.mem_filter.mp hx with ⟨hxH, hxW⟩
    have hann := holeStrip_radial_annulus P (symbolRange H) w L hw_nn hxH
    have hy_ne : siteToReal x - (L : ℝ) • P.c ≠ 0 := by
      intro hy0; rw [hy0] at hann; simp [radialMapInv] at hann; linarith [hannL, hann.1]
    exact macroBox_mem_imp_coneDepth_nonneg hd P L J hJ (eVB q).1 hy_ne hxW
  have hpos_imp_Q : ∀ q : Fin K, ∀ x ∈ holeStrip P (symbolRange H) w L,
      0 < coneDepth hd (patchCones q) (siteToReal x - (L : ℝ) • P.c) → x ∈ patchesQ q := by
    intro q x hxH hpos
    exact Finset.mem_filter.mpr ⟨hxH,
      coneDepth_pos_imp_macroBox_mem hd P L J hJ (eVB q).1 (eVB q).2 hpos⟩
  -- Uniform slope, discrepancy, and patch-size bounds
  set N_slope_max : ℝ := C_s1 * (L : ℝ) * t * ell ^ (d - 2)
  set N_disc_max : ℝ := C_d1 * t * ell ^ (d - 2)
  set M_patch : ℕ := Nat.ceil (C_m1 * ell ^ (d - 1))
  have hMp_ge1 : 1 ≤ M_patch := by
    have hpos : 0 < C_m1 * ell ^ (d - 1) := by positivity
    exact Nat.one_le_iff_ne_zero.mpr fun h0 => by linarith [Nat.ceil_eq_zero.mp h0]
  have hN_slope : ∀ q : Fin K,
      (((coreCells P w L).filter fun x =>
          0 ≤ coneDepth hd (patchCones q) (siteToReal x - (L : ℝ) • P.c) ∧
          coneDepth hd (patchCones q) (siteToReal x - (L : ℝ) • P.c) < t).card : ℝ) ≤ N_slope_max := by
    intro q
    have hcard := card_coreCells_slope_le hd P w L (patchCones q) (t := t) (Δ := 2 / (J : ℝ))
      ht_pos (by positivity) (fun i _ => le_of_eq (macroBoxCone_width J hJ (eVB q).1 i))
    refine hcard.trans ?_
    have h1 : P.M * (L : ℝ) + 1 ≤ (P.M + 1) * (L : ℝ) := by nlinarith only [hL1]
    have h2 : Real.sqrt 2 * t + 1 ≤ 3 * t := by
      have hsq2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      nlinarith only [hsq2, ht1L]
    have h3 : (2 / (J : ℝ)) * (P.M * (L : ℝ)) + 1 ≤ (P.M + 1) * ell := by
      have heq : (2 / (J : ℝ)) * (P.M * (L : ℝ)) = P.M * ell := by unfold ell; ring
      rw [heq]; nlinarith only [hell_ge1]
    have hpow : ((2 / (J : ℝ)) * (P.M * (L : ℝ)) + 1) ^ (d - 2) ≤ ((P.M + 1) * ell) ^ (d - 2) :=
      pow_le_pow_left₀ (by positivity) h3 (d - 2)
    calc (2 * (d : ℝ)) * (P.M * (L : ℝ) + 1) * (Real.sqrt 2 * t + 1) *
            ((2 / (J : ℝ)) * (P.M * (L : ℝ)) + 1) ^ (d - 2)
        ≤ (2 * (d : ℝ)) * ((P.M + 1) * (L : ℝ)) * (3 * t) * ((P.M + 1) * ell) ^ (d - 2) := by
          gcongr
      _ = N_slope_max := by simp only [N_slope_max, C_s1, mul_pow]; ring
  have hN_disc : ∀ q : Fin K,
      (((holeStrip P (symbolRange H) w L).filter fun x =>
          0 ≤ coneDepth hd (patchCones q) (siteToReal x - (L : ℝ) • P.c) ∧
          coneDepth hd (patchCones q) (siteToReal x - (L : ℝ) • P.c) < t).card : ℝ) ≤ N_disc_max := by
    intro q
    have hcard := card_holeStrip_slope_le hd P (symbolRange H) w L hw_nn hannL (patchCones q)
      (t := t) (Δ := 2 / (J : ℝ)) ht_pos (by positivity)
      (fun i _ => le_of_eq (macroBoxCone_width J hJ (eVB q).1 i))
    refine hcard.trans ?_
    have h1 : Real.sqrt 2 * (t / P.m) + 2 * δ0 + 2 ≤ (Real.sqrt 2 / P.m + 2 * δ0 + 2) * t := by
      have : Real.sqrt 2 * (t / P.m) = (Real.sqrt 2 / P.m) * t := by ring
      rw [this]; nlinarith only [ht1L, hδ0_nn]
    have h2 : (2 / (J : ℝ)) * (L : ℝ) + 2 * δ0 + 2 ≤ (2 * δ0 + 3) * ell := by
      have : (2 / (J : ℝ)) * (L : ℝ) = ell := by unfold ell; ring
      rw [this]; nlinarith only [hell_ge1, hδ0_nn]
    have hpow : ((2 / (J : ℝ)) * (L : ℝ) + 2 * δ0 + 2) ^ (d - 2) ≤ ((2 * δ0 + 3) * ell) ^ (d - 2) :=
      pow_le_pow_left₀ (by positivity) h2 (d - 2)
    have htm_nn : 0 ≤ Real.sqrt 2 * (t / P.m) + 2 * δ0 + 2 := by have := P.hm; positivity
    have hfac_nn : 0 ≤ (2 * CF + 1) ^ d * (2 * (d : ℝ)) * (δ0 + 2) * ((Real.sqrt 2 / P.m + 2 * δ0 + 2) * t) := by
      have := P.hm; positivity
    calc (2 * CF + 1) ^ d * (2 * (d : ℝ)) * (δ0 + 2) *
            (Real.sqrt 2 * (t / P.m) + 2 * δ0 + 2) * ((2 / (J : ℝ)) * (L : ℝ) + 2 * δ0 + 2) ^ (d - 2)
        ≤ (2 * CF + 1) ^ d * (2 * (d : ℝ)) * (δ0 + 2) *
            ((Real.sqrt 2 / P.m + 2 * δ0 + 2) * t) * ((2 * δ0 + 3) * ell) ^ (d - 2) := by
          refine mul_le_mul ?_ hpow (by positivity) hfac_nn
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = N_disc_max := by simp only [N_disc_max, C_d1, mul_pow]; ring
  have hQ_card : ∀ q : Fin K, 2 * b * (patchesQ q).card ≤ M_patch := by
    intro q
    have hsub : patchesQ q ⊆ (holeStrip P (symbolRange H) w L).filter fun x =>
        0 ≤ coneDepth hd (patchCones q) (siteToReal x - (L : ℝ) • P.c) := fun x hx =>
      Finset.mem_filter.mpr ⟨hQ_sub q hx, hQ_imp_nn q x hx⟩
    have hle1 : ((patchesQ q).card : ℝ) ≤
        (((holeStrip P (symbolRange H) w L).filter fun x =>
          0 ≤ coneDepth hd (patchCones q) (siteToReal x - (L : ℝ) • P.c)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hcard := card_holeStrip_cone_le hd P (symbolRange H) w L hw_nn hannL (patchCones q)
      (Δ := 2 / (J : ℝ)) (by positivity) (fun i _ => le_of_eq (macroBoxCone_width J hJ (eVB q).1 i))
    have h2 : (2 / (J : ℝ)) * (L : ℝ) + 2 * δ0 + 2 ≤ (2 * δ0 + 3) * ell := by
      have : (2 / (J : ℝ)) * (L : ℝ) = ell := by unfold ell; ring
      rw [this]; nlinarith only [hell_ge1, hδ0_nn]
    have hpow : ((2 / (J : ℝ)) * (L : ℝ) + 2 * δ0 + 2) ^ (d - 1) ≤ ((2 * δ0 + 3) * ell) ^ (d - 1) :=
      pow_le_pow_left₀ (by positivity) h2 (d - 1)
    have hbound : ((2 * b * (patchesQ q).card : ℕ) : ℝ) ≤ C_m1 * ell ^ (d - 1) := by
      push_cast
      calc 2 * (b : ℝ) * ((patchesQ q).card : ℝ)
          ≤ 2 * (b : ℝ) * ((2 * CF + 1) ^ d * (δ0 + 2) *
              ((2 / (J : ℝ)) * (L : ℝ) + 2 * δ0 + 2) ^ (d - 1)) :=
            mul_le_mul_of_nonneg_left (hle1.trans hcard) (by positivity)
        _ ≤ 2 * (b : ℝ) * ((2 * CF + 1) ^ d * (δ0 + 2) * ((2 * δ0 + 3) * ell) ^ (d - 1)) := by
            gcongr
        _ = C_m1 * ell ^ (d - 1) := by simp only [C_m1, mul_pow]; ring
    exact_mod_cast (hbound.trans (Nat.le_ceil _))
  -- Bound p_bad ≤ p_bad_ub L < 1/2
  set t_dpp : ℝ := ell ^ (d - 1) * (L : ℝ) ^ (-a)
  have ht_dpp_pos : 0 < t_dpp := by positivity
  have hK_le : (K : ℝ) ≤ (2 * (d : ℝ) * (2 : ℝ) ^ d) * (L : ℝ) ^ ((d : ℝ) * a) := by
    have h1 : K ≤ Fintype.card ((Fin d × Bool) × (Fin d → Fin J)) := Fintype.card_subtype_le _
    have h2 : (K : ℝ) ≤ 2 * (d : ℝ) * (J : ℝ) ^ d := by
      have hcard : Fintype.card ((Fin d × Bool) × (Fin d → Fin J)) = (d * 2) * J ^ d := by
        simp [Fintype.card_prod, Fintype.card_pi]
      have : (K : ℝ) ≤ (((d * 2) * J ^ d : ℕ) : ℝ) := by exact_mod_cast h1.trans (le_of_eq hcard)
      push_cast at this; linarith
    have hJd : (J : ℝ) ^ d ≤ (2 * (L : ℝ) ^ a) ^ d := pow_le_pow_left₀ (le_of_lt hJpos) hJ_hi d
    have hpow : ((L : ℝ) ^ a) ^ d = (L : ℝ) ^ ((d : ℝ) * a) := by
      rw [← Real.rpow_natCast ((L : ℝ) ^ a) d, ← Real.rpow_mul (le_of_lt hLpos), mul_comm]
    calc (K : ℝ) ≤ 2 * (d : ℝ) * (J : ℝ) ^ d := h2
      _ ≤ 2 * (d : ℝ) * (2 * (L : ℝ) ^ a) ^ d := by gcongr
      _ = (2 * (d : ℝ) * (2 : ℝ) ^ d) * (L : ℝ) ^ ((d : ℝ) * a) := by rw [mul_pow, hpow]; ring
  have hMp_le : (M_patch : ℝ) ≤ (C_m1 + 1) * ell ^ (d - 1) := by
    have h1 : (M_patch : ℝ) < C_m1 * ell ^ (d - 1) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 1 ≤ ell ^ (d - 1) := one_le_pow₀ hell_ge1
    linarith
  have hexp_ge : c_exp * (L : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 * t_dpp ^ 2 / (M_patch : ℝ) := by
    have hMp_pos : (0 : ℝ) < (M_patch : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : 2 * t_dpp ^ 2 / ((C_m1 + 1) * ell ^ (d - 1)) ≤ 2 * t_dpp ^ 2 / (M_patch : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hMp_pos hMp_le
    have h2 : 2 * t_dpp ^ 2 / ((C_m1 + 1) * ell ^ (d - 1)) =
        c_exp * (ell ^ (d - 1) * (L : ℝ) ^ (-2 * a)) := by
      have hell_pos : 0 < ell ^ (d - 1) := by positivity
      have hsq : ((L : ℝ) ^ (-a)) ^ 2 = (L : ℝ) ^ (-2 * a) := by
        rw [← Real.rpow_natCast ((L : ℝ) ^ (-a)) 2, ← Real.rpow_mul (le_of_lt hLpos)]
        congr 1; norm_num; ring
      simp only [t_dpp, c_exp, mul_pow, hsq]
      field_simp [ne_of_gt hell_pos, ne_of_gt (by positivity : (0 : ℝ) < C_m1 + 1)]
    have h3 : (L : ℝ) ^ ((3 : ℝ) / 4) ≤ ell ^ (d - 1) * (L : ℝ) ^ (-2 * a) := by
      have hpow_lo : ((L : ℝ) ^ (1 - a)) ^ (d - 1) ≤ ell ^ (d - 1) :=
        pow_le_pow_left₀ (Real.rpow_nonneg (le_of_lt hLpos) _) hell_lo (d - 1)
      have hpow_eq : ((L : ℝ) ^ (1 - a)) ^ (d - 1) * (L : ℝ) ^ (-2 * a) =
          (L : ℝ) ^ (((d - 1 : ℕ) : ℝ) * (1 - a) - 2 * a) := by
        rw [← Real.rpow_natCast ((L : ℝ) ^ (1 - a)) (d - 1),
          ← Real.rpow_mul (le_of_lt hLpos), ← Real.rpow_add hLpos]
        congr 1; ring
      have hexp_34 : (3 : ℝ) / 4 ≤ ((d - 1 : ℕ) : ℝ) * (1 - a) - 2 * a := by
        have hd1 : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d - 1)
        have h1ma : (11 / 12 : ℝ) ≤ 1 - a := by linarith only [ha_le]
        nlinarith only [hd1, h1ma, ha_le]
      calc (L : ℝ) ^ ((3 : ℝ) / 4)
          ≤ (L : ℝ) ^ (((d - 1 : ℕ) : ℝ) * (1 - a) - 2 * a) :=
            Real.rpow_le_rpow_of_exponent_le hL1 hexp_34
        _ = ((L : ℝ) ^ (1 - a)) ^ (d - 1) * (L : ℝ) ^ (-2 * a) := hpow_eq.symm
        _ ≤ ell ^ (d - 1) * (L : ℝ) ^ (-2 * a) :=
            mul_le_mul_of_nonneg_right hpow_lo (Real.rpow_nonneg (le_of_lt hLpos) _)
    calc c_exp * (L : ℝ) ^ ((3 : ℝ) / 4)
        ≤ c_exp * (ell ^ (d - 1) * (L : ℝ) ^ (-2 * a)) := mul_le_mul_of_nonneg_left h3 (le_of_lt hcexp_pos)
      _ = 2 * t_dpp ^ 2 / ((C_m1 + 1) * ell ^ (d - 1)) := h2.symm
      _ ≤ 2 * t_dpp ^ 2 / (M_patch : ℝ) := h1
  set p_bad : ℝ := 2 * (K : ℝ) * Real.exp (-2 * t_dpp ^ 2 / (M_patch : ℝ))
  have hpbad_le : p_bad ≤ p_bad_ub L := by
    have hexp_le : Real.exp (-2 * t_dpp ^ 2 / (M_patch : ℝ)) ≤
        Real.exp (-c_exp * (L : ℝ) ^ ((3 : ℝ) / 4)) := by
      apply Real.exp_le_exp.mpr
      have : -2 * t_dpp ^ 2 / (M_patch : ℝ) = -(2 * t_dpp ^ 2 / (M_patch : ℝ)) := by ring
      linarith
    calc p_bad = 2 * (K : ℝ) * Real.exp (-2 * t_dpp ^ 2 / (M_patch : ℝ)) := rfl
      _ ≤ 2 * ((2 * (d : ℝ) * (2 : ℝ) ^ d) * (L : ℝ) ^ ((d : ℝ) * a)) *
            Real.exp (-c_exp * (L : ℝ) ^ ((3 : ℝ) / 4)) := by
          gcongr
      _ = p_bad_ub L := by simp only [p_bad_ub, C_K]; ring
  have hpbad_lt1 : p_bad < 1 := by linarith [hpbad_le, hpbadL]
  -- Invoke unified dpp_bridge_for_L
  obtain ⟨I_star, hI_pos, hI_log, hI_patches⟩ :=
    dpp_bridge_for_L hd H E P w L hL_nn hR_conv hR_lb hR_lip hr0_pos hr1 hV_pos hVrU hh0_pos hh1 ht_pos
      (hL31L U hU1) patchesQ patchCones hQ_sub hQ_imp_nn hpos_imp_Q
      hN_slope hN_disc hMp_ge1 hQ_card ht_dpp_pos hpbad_lt1
  refine ⟨I_star, hI_pos, ?_, ?_⟩
  · -- Log-determinant lower bound with err L
    set N_L : ℝ := ((latticeCells P L).card : ℝ)
    have hNL_lo : c1 * (L : ℝ) ^ d ≤ N_L := hvolL.1
    have hNL_pos : 0 < N_L := lt_of_lt_of_le (by positivity) hNL_lo
    have hAL_le_NL : ((coreCells P w L).card : ℝ) ≤ N_L :=
      Nat.cast_le.mpr (Finset.card_filter_le (latticeCells P L) _)
    set C_dip := Real.sqrt (d : ℝ) * (((holeStrip P (symbolRange H) w L).card : ℝ) * (P.M * (L : ℝ)) * (b : ℝ))
    set E_L : ℝ := F_L + r * C_dip +
      V * (((coreCells P w L).card : ℝ) * C_grad * (h / r) + 2 * F_L / h) +
      (b : ℝ) * Real.log 2 * ((holeStrip P (symbolRange H) w L).card : ℝ)
    have hFL_nn : 0 ≤ F_L := by positivity
    have hEL_nn : 0 ≤ E_L := by
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      positivity
    -- Bound each piece of E_L by err_i * N_L
    have hLd_eq : (L : ℝ) ^ d = (L : ℝ) ^ (d - 1) * (L : ℝ) := by
      have : d = (d - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
    have hLdm1_div : (L : ℝ) ^ (d - 1) / N_L ≤ c1⁻¹ * (L : ℝ) ^ (-(1 : ℝ)) := by
      rw [div_le_iff₀ hNL_pos]
      calc (L : ℝ) ^ (d - 1) = c1⁻¹ * (L : ℝ) ^ (-(1 : ℝ)) * (c1 * (L : ℝ) ^ d) := by
            rw [Real.rpow_neg_one, hLd_eq]; field_simp [ne_of_gt hc1_pos, ne_of_gt hLpos]
        _ ≤ c1⁻¹ * (L : ℝ) ^ (-(1 : ℝ)) * N_L :=
            mul_le_mul_of_nonneg_left hNL_lo (by positivity)
    have hterm1 : F_L ≤ ((5 * C_cut / c1) * (L : ℝ) ^ (-(1 - 2 * a)) * (Real.log (2 * (L : ℝ))) ^ 2) * N_L := by
      have h1 : (L : ℝ) ^ (d - 1) * V ≤ (c1⁻¹ * (L : ℝ) ^ (-(1 - 2 * a))) * N_L := by
        calc (L : ℝ) ^ (d - 1) * V = (L : ℝ) ^ (d - 1) / N_L * V * N_L := by field_simp [ne_of_gt hNL_pos]
          _ ≤ (c1⁻¹ * (L : ℝ) ^ (-(1 : ℝ))) * V * N_L := by gcongr
          _ = (c1⁻¹ * (L : ℝ) ^ (-(1 - 2 * a))) * N_L := by
              have : (L : ℝ) ^ (-(1 : ℝ)) * V = (L : ℝ) ^ (-(1 - 2 * a)) := by
                simp only [V, ← Real.rpow_add hLpos]; congr 1; ring
              calc c1⁻¹ * (L : ℝ) ^ (-(1 : ℝ)) * V * N_L
                  = c1⁻¹ * ((L : ℝ) ^ (-(1 : ℝ)) * V) * N_L := by ring
                _ = (c1⁻¹ * (L : ℝ) ^ (-(1 - 2 * a))) * N_L := by rw [this]
      calc F_L ≤ (5 * C_cut) * ((L : ℝ) ^ (d - 1) * V) * (Real.log (2 * (L : ℝ))) ^ 2 := by
            linarith [hFL_le]
        _ ≤ (5 * C_cut) * ((c1⁻¹ * (L : ℝ) ^ (-(1 - 2 * a))) * N_L) * (Real.log (2 * (L : ℝ))) ^ 2 := by
            gcongr
        _ = ((5 * C_cut / c1) * (L : ℝ) ^ (-(1 - 2 * a)) * (Real.log (2 * (L : ℝ))) ^ 2) * N_L := by ring
    have hterm2 : r * C_dip ≤ ((Real.sqrt (d : ℝ) * C_strip * P.M * (b : ℝ) / c1) * (L : ℝ) ^ (-a)) * N_L := by
      dsimp only [C_dip]
      calc r * (Real.sqrt (d : ℝ) * (((holeStrip P (symbolRange H) w L).card : ℝ) * (P.M * (L : ℝ)) * (b : ℝ)))
          ≤ r * (Real.sqrt (d : ℝ) * ((C_strip * (L : ℝ) ^ (d - 1)) * (P.M * (L : ℝ)) * (b : ℝ))) := by
            gcongr
        _ = (Real.sqrt (d : ℝ) * C_strip * P.M * (b : ℝ) / c1) * r * (c1 * (L : ℝ) ^ d) := by
            rw [hLd_eq]; field_simp [ne_of_gt hc1_pos]
        _ ≤ (Real.sqrt (d : ℝ) * C_strip * P.M * (b : ℝ) / c1) * r * N_L := by gcongr
        _ = ((Real.sqrt (d : ℝ) * C_strip * P.M * (b : ℝ) / c1) * (L : ℝ) ^ (-a)) * N_L := by ring
    have hterm3 : V * (((coreCells P w L).card : ℝ) * C_grad * (h / r)) ≤ (C_grad * (L : ℝ) ^ (-a)) * N_L := by
      have hVhr : V * (h / r) = (L : ℝ) ^ (-a) := by
        simp only [V, h, r, div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hLpos), ← Real.rpow_add hLpos]
        congr 1; ring
      calc V * (((coreCells P w L).card : ℝ) * C_grad * (h / r))
          = (C_grad * (V * (h / r))) * ((coreCells P w L).card : ℝ) := by ring
        _ = (C_grad * (L : ℝ) ^ (-a)) * ((coreCells P w L).card : ℝ) := by rw [hVhr]
        _ ≤ (C_grad * (L : ℝ) ^ (-a)) * N_L :=
            mul_le_mul_of_nonneg_left hAL_le_NL (by positivity)
    have hterm4 : V * (2 * F_L / h) ≤
        ((10 * C_cut / c1) * (L : ℝ) ^ (-(1 - 8 * a)) * (Real.log (2 * (L : ℝ))) ^ 2) * N_L := by
      have hVh_eq : V / h * (L : ℝ) ^ (-(1 - 2 * a)) = (L : ℝ) ^ (-(1 - 8 * a)) := by
        simp only [V, h, div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hLpos), ← Real.rpow_add hLpos]
        congr 1; ring
      calc V * (2 * F_L / h) = 2 * (V / h) * F_L := by ring
        _ ≤ 2 * (V / h) * (((5 * C_cut / c1) * (L : ℝ) ^ (-(1 - 2 * a)) * (Real.log (2 * (L : ℝ))) ^ 2) * N_L) :=
            mul_le_mul_of_nonneg_left hterm1 (by positivity)
        _ = ((10 * C_cut / c1) * (V / h * (L : ℝ) ^ (-(1 - 2 * a))) * (Real.log (2 * (L : ℝ))) ^ 2) * N_L := by ring
        _ = ((10 * C_cut / c1) * (L : ℝ) ^ (-(1 - 8 * a)) * (Real.log (2 * (L : ℝ))) ^ 2) * N_L := by rw [hVh_eq]
    have hterm5 : (b : ℝ) * Real.log 2 * ((holeStrip P (symbolRange H) w L).card : ℝ) ≤
        (((b : ℝ) * Real.log 2 * C_strip / c1) * (L : ℝ) ^ (-(1 : ℝ))) * N_L := by
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      calc (b : ℝ) * Real.log 2 * ((holeStrip P (symbolRange H) w L).card : ℝ)
          ≤ (b : ℝ) * Real.log 2 * (C_strip * (L : ℝ) ^ (d - 1)) := by gcongr
        _ = ((b : ℝ) * Real.log 2 * C_strip) * ((L : ℝ) ^ (d - 1) / N_L) * N_L := by
            field_simp [ne_of_gt hNL_pos]
        _ ≤ ((b : ℝ) * Real.log 2 * C_strip) * (c1⁻¹ * (L : ℝ) ^ (-(1 : ℝ))) * N_L := by gcongr
        _ = (((b : ℝ) * Real.log 2 * C_strip / c1) * (L : ℝ) ^ (-(1 : ℝ))) * N_L := by ring
    have hEL_le : E_L ≤ (err L / 2 - p_bad_ub L * (|φ| + C_u)) * N_L := by
      have h1 : E_L = F_L + r * C_dip + V * (((coreCells P w L).card : ℝ) * C_grad * (h / r)) +
          V * (2 * F_L / h) + (b : ℝ) * Real.log 2 * ((holeStrip P (symbolRange H) w L).card : ℝ) := by
        simp only [E_L]; ring
      rw [h1]
      have h2 : (err L / 2 - p_bad_ub L * (|φ| + C_u)) * N_L =
          ((5 * C_cut / c1) * (L : ℝ) ^ (-(1 - 2 * a)) * (Real.log (2 * (L : ℝ))) ^ 2) * N_L +
          ((Real.sqrt (d : ℝ) * C_strip * P.M * (b : ℝ) / c1) * (L : ℝ) ^ (-a)) * N_L +
          (C_grad * (L : ℝ) ^ (-a)) * N_L +
          ((10 * C_cut / c1) * (L : ℝ) ^ (-(1 - 8 * a)) * (Real.log (2 * (L : ℝ))) ^ 2) * N_L +
          (((b : ℝ) * Real.log 2 * C_strip / c1) * (L : ℝ) ^ (-(1 : ℝ))) * N_L := by
        simp only [err]; ring
      linarith [hterm1, hterm2, hterm3, hterm4, hterm5]
    have hUmax_le : (Fintype.card (Orbital (coreCells P w L) b) : ℝ) * Real.log (symbolRowBound H E) ≤ C_u * N_L := by
      have hcard_eq : (Fintype.card (Orbital (coreCells P w L) b) : ℝ) = ((coreCells P w L).card : ℝ) * (b : ℝ) := by
        rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Nat.cast_mul]
      rw [hcard_eq]
      calc ((coreCells P w L).card : ℝ) * (b : ℝ) * Real.log (symbolRowBound H E)
          = C_u * ((coreCells P w L).card : ℝ) := by simp only [C_u]; ring
        _ ≤ C_u * N_L := mul_le_mul_of_nonneg_left hAL_le_NL hCu_nn
    have hAφ_le : ((coreCells P w L).card : ℝ) * φ ≤ |φ| * N_L :=
      (mul_le_mul_of_nonneg_left (le_abs_self φ) (Nat.cast_nonneg _)).trans
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hAL_le_NL (abs_nonneg φ))
    have hAφ_neg : -(((coreCells P w L).card : ℝ) * φ) ≤ |φ| * N_L := by
      have h1 : -φ ≤ |φ| := neg_le_abs φ
      calc -(((coreCells P w L).card : ℝ) * φ) = ((coreCells P w L).card : ℝ) * (-φ) := by ring
        _ ≤ ((coreCells P w L).card : ℝ) * |φ| := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        _ ≤ N_L * |φ| := mul_le_mul_of_nonneg_right hAL_le_NL (abs_nonneg φ)
        _ = |φ| * N_L := mul_comm _ _
    have hrat := ratio_lower_bound (by positivity : 0 ≤ p_bad) hpbad_le hpbadL hEL_nn
      (by simp only [E_L]; linarith : ((coreCells P w L).card : ℝ) * φ - E_L ≤
        ((coreCells P w L).card : ℝ) * φ - F_L - r * C_dip -
          V * (((coreCells P w L).card : ℝ) * C_grad * (h / r) + 2 * F_L / h) -
          (b : ℝ) * Real.log 2 * ((holeStrip P (symbolRange H) w L).card : ℝ))
      hUmax_le hAφ_le hAφ_neg (le_of_lt hNL_pos) hCu_nn (abs_nonneg φ)
    have herr_final : 2 * (E_L + p_bad_ub L * (|φ| + C_u) * N_L) ≤ err L * N_L := by linarith [hEL_le]
    linarith [hI_log, hrat, herr_final]
  · -- Patch charge bound for every W
    intro W
    by_cases hW0 : W.2 W.1.1 = ⟨0, hJ⟩
    · let q : Fin K := eVB.symm ⟨W, hW0⟩
      have hq_eq : macroBoxCharge (by omega) J hJ W I_star = ∑ x ∈ patchesQ q, minorCharge I_star x := by
        unfold macroBoxCharge patchesQ
        simp [q]
      rw [hq_eq]
      refine (hI_patches q).trans ?_
      -- Bound each of the 4 terms by const * ell^(d-1) * L^(-a)
      have ht_le : t ≤ ell * (L : ℝ) ^ (-a) := by
        have h1 : t = (L : ℝ) ^ (1 - a) * (L : ℝ) ^ (-a) := by
          simp only [t, ← Real.rpow_add hLpos]; congr 1; ring
        rw [h1]
        exact mul_le_mul_of_nonneg_right hell_lo (Real.rpow_nonneg (le_of_lt hLpos) _)
      have hell_pow : ell * ell ^ (d - 2) = ell ^ (d - 1) := by
        have : d - 1 = (d - 2) + 1 := by omega
        rw [this, pow_succ, mul_comm]
      have hT1 : (b : ℝ) * N_disc_max ≤ ((b : ℝ) * C_d1) * (ell ^ (d - 1) * (L : ℝ) ^ (-a)) := by
        calc (b : ℝ) * N_disc_max = ((b : ℝ) * C_d1) * (t * ell ^ (d - 2)) := by simp [N_disc_max]; ring
          _ ≤ ((b : ℝ) * C_d1) * ((ell * (L : ℝ) ^ (-a)) * ell ^ (d - 2)) := by gcongr
          _ = ((b : ℝ) * C_d1) * (ell ^ (d - 1) * (L : ℝ) ^ (-a)) := by rw [← hell_pow]; ring
      have hT2 : (N_slope_max / t) * (C0 / V + C_grad * (h / r)) ≤
          (C_s1 * (C0 + C_grad)) * (ell ^ (d - 1) * (L : ℝ) ^ (-a)) := by
        have hNst : N_slope_max / t = C_s1 * (L : ℝ) * ell ^ (d - 2) := by
          simp only [N_slope_max]; field_simp [ne_of_gt ht_pos]
        have hhr_le : h / r ≤ V⁻¹ := by
          have h1 : h / r = (L : ℝ) ^ (-3 * a) := by
            simp only [h, r, div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hLpos), ← Real.rpow_add hLpos]
            congr 1; ring
          have h2 : V⁻¹ = (L : ℝ) ^ (-2 * a) := by
            simp only [V, ← Real.rpow_neg (le_of_lt hLpos)]; congr 1; ring
          rw [h1, h2]
          exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        have hLV : (L : ℝ) * V⁻¹ = t := by
          calc (L : ℝ) * V⁻¹ = (L : ℝ) ^ (1 : ℝ) * (L : ℝ) ^ (-(2 * a)) := by
                rw [Real.rpow_one]; simp only [V, ← Real.rpow_neg (le_of_lt hLpos)]
            _ = (L : ℝ) ^ (1 - 2 * a) := by rw [← Real.rpow_add hLpos, sub_eq_add_neg]
        rw [hNst]
        calc C_s1 * (L : ℝ) * ell ^ (d - 2) * (C0 / V + C_grad * (h / r))
            ≤ C_s1 * (L : ℝ) * ell ^ (d - 2) * (C0 * V⁻¹ + C_grad * V⁻¹) := by
              rw [div_eq_mul_inv]; gcongr
          _ = C_s1 * (C0 + C_grad) * ((L : ℝ) * V⁻¹ * ell ^ (d - 2)) := by ring
          _ = C_s1 * (C0 + C_grad) * (t * ell ^ (d - 2)) := by rw [hLV]
          _ ≤ C_s1 * (C0 + C_grad) * ((ell * (L : ℝ) ^ (-a)) * ell ^ (d - 2)) := by gcongr
          _ = (C_s1 * (C0 + C_grad)) * (ell ^ (d - 1) * (L : ℝ) ^ (-a)) := by rw [← hell_pow]; ring
      have hT3 : 2 * F_L / (h * t) ≤ ell ^ (d - 1) * (L : ℝ) ^ (-a) := by
        have h1 : 2 * F_L / (h * t) ≤
            (10 * C_cut) * (L : ℝ) ^ (-(2 * a)) * (Real.log (2 * (L : ℝ))) ^ 2 *
              ((L : ℝ) ^ ((d - 1 : ℕ) * (1 - a)) * (L : ℝ) ^ (-a)) := by
          have hexp_eq : (L : ℝ) ^ (d - 1) * V / (h * t) =
              (L : ℝ) ^ (-(2 * a)) * ((L : ℝ) ^ ((d - 1 : ℕ) * (1 - a)) * (L : ℝ) ^ (-a)) := by
            rw [← Real.rpow_natCast (L : ℝ) (d - 1)]
            simp only [V, h, t, div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hLpos),
              ← Real.rpow_add hLpos]
            congr 1
            have hd1_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
            rw [hd1_cast]
            linarith [h1md8a]
          calc 2 * F_L / (h * t)
              ≤ 2 * ((5 * C_cut) * (L : ℝ) ^ (d - 1) * V * (Real.log (2 * (L : ℝ))) ^ 2) / (h * t) := by
                gcongr
            _ = (10 * C_cut) * ((L : ℝ) ^ (d - 1) * V / (h * t)) * (Real.log (2 * (L : ℝ))) ^ 2 := by ring
            _ = (10 * C_cut) * (L : ℝ) ^ (-(2 * a)) * (Real.log (2 * (L : ℝ))) ^ 2 *
                  ((L : ℝ) ^ ((d - 1 : ℕ) * (1 - a)) * (L : ℝ) ^ (-a)) := by rw [hexp_eq]; ring
        have h2 : (L : ℝ) ^ ((d - 1 : ℕ) * (1 - a)) ≤ ell ^ (d - 1) := by
          rw [mul_comm, Real.rpow_mul (le_of_lt hLpos), Real.rpow_natCast]
          exact pow_le_pow_left₀ (Real.rpow_nonneg (le_of_lt hLpos) _) hell_lo (d - 1)
        calc 2 * F_L / (h * t)
            ≤ (10 * C_cut) * (L : ℝ) ^ (-(2 * a)) * (Real.log (2 * (L : ℝ))) ^ 2 *
                ((L : ℝ) ^ ((d - 1 : ℕ) * (1 - a)) * (L : ℝ) ^ (-a)) := h1
          _ ≤ 1 * ((L : ℝ) ^ ((d - 1 : ℕ) * (1 - a)) * (L : ℝ) ^ (-a)) :=
              mul_le_mul_of_nonneg_right hFhtL (by positivity)
          _ = (L : ℝ) ^ ((d - 1 : ℕ) * (1 - a)) * (L : ℝ) ^ (-a) := one_mul _
          _ ≤ ell ^ (d - 1) * (L : ℝ) ^ (-a) :=
              mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (le_of_lt hLpos) _)
      have hsum_all : (b : ℝ) * N_disc_max +
          (N_slope_max / t) * (C0 / V + C_grad * (h / r)) + 2 * F_L / (h * t) + t_dpp ≤
          C_patch * ell ^ (d - 1) * (L : ℝ) ^ (-a) := by
        simp only [C_patch, t_dpp]; linarith
      exact hsum_all
    · -- Invalid W: W.2 W.1.1 ≠ ⟨0, hJ⟩ ⇒ filter is empty ⇒ charge is 0
      have hemp : (holeStrip P (symbolRange H) w L).filter
          (fun x => macroBoxOfSite (by omega) P L J hJ x = W) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ heq
        apply hW0
        have h1 := congrFun (congrArg Prod.snd heq) W.1.1
        have h2 : (macroBoxOfSite (by omega) P L J hJ x).1 = W.1 := congrArg Prod.fst heq
        simp only [macroBoxOfSite] at h1 h2
        rw [h2] at h1
        simpa using h1.symm
      rw [macroBoxCharge, hemp, Finset.sum_empty, abs_zero]
      positivity

set_option maxHeartbeats 800000 in
/-- **Planar (`d = 2`, `w = L^{7/8}`) Sections 4–5 Bridge** (Remark 6.2). -/
theorem exists_balanced_large_core_minor_planar {b : ℕ} (hb : 1 ≤ b)
    (H : Symbol 2 b) (E : ℂ)
    (S : Finset (Fin 2 → ℤ)) (c : (Fin 2 → ℤ) → ℂ)
    (hS : S.Nonempty) (hc_ne : ∀ k ∈ S, c k ≠ 0)
    (hexp : ∀ u θ : Fin 2 → ℝ,
      charPolySymbol H E u θ =
        ∑ k ∈ S, c k * Complex.exp (∑ j : Fin 2, ((k j : ℤ) : ℂ) * ((u j : ℂ) + Complex.I * (θ j : ℂ))))
    (hzero : (0 : Fin 2 → ℝ) ∈ convexHull ℝ ((S.image siteToReal : Finset (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)))
    (P : RadialProfile 2) :
    ∃ (C_patch : ℝ) (err : ℕ → ℝ),
      0 < C_patch ∧ Tendsto err atTop (nhds 0) ∧
      ∀ᶠ L : ℕ in atTop,
        let w := planarCollarWidth
        let Pfine := fineDivisions2D b (symbolRange H) P.m P.M P.D L
        have hPf : 0 < Pfine := by simp [Pfine, fineDivisions2D]
        ∃ I : AllowedCoreMinor P (symbolRange H) w L b,
          0 < minorDetNorm H E I 0 ∧
          ((coreCells P w L).card : ℝ) * amoebaPotentialReal H E -
              err L * ((latticeCells P L).card : ℝ) ≤
            Real.log (minorDetNorm H E I 0) ∧
          ∀ (face : Fin 2 × Bool) (aIdx bIdx : Fin Pfine),
            aIdx ≤ bIdx →
            |faceIntervalCharge2D Pfine hPf face aIdx bIdx I| ≤ C_patch * (L : ℝ) ^ ((6 : ℝ) / 7) := by
  have hd : 2 ≤ (2 : ℕ) := le_rfl
  have hr0 : 1 ≤ symbolRange H := by unfold symbolRange; omega
  have h21 := WP1_Ronkin.lemma_2_1_ronkin_properties H E S c hS hc_ne hexp hzero
  set L_lip : ℝ := (S.image siteToReal).sup' (hS.image siteToReal) euclidNorm
  have hL_nn : 0 ≤ L_lip := by
    obtain ⟨k, hk⟩ := hS
    exact (euclidNorm_nonneg (siteToReal k)).trans
      (Finset.le_sup' euclidNorm (Finset.mem_image_of_mem siteToReal hk))
  have hR_bdd : BddBelow (Set.range (ronkinReal H E)) := h21.2.2.1
  have hR_conv : ConvexOn ℝ Set.univ (ronkinReal H E) := h21.2.2.2.1
  have hR_lip : ∀ u v : Fin 2 → ℝ, |ronkinReal H E v - ronkinReal H E u| ≤ L_lip * euclidNorm (v - u) :=
    h21.2.2.2.2
  have hR_lb : ∀ u : Fin 2 → ℝ, amoebaPotentialReal H E ≤ ronkinReal H E u := fun u =>
    csInf_le hR_bdd ⟨u, rfl⟩
  have hvol := WP3_LocalVolume.latticeCells_volume_and_collar_bounds hd (symbolRange H) hr0 P
    planarCollarWidth (Or.inr ⟨rfl, rfl⟩)
  rcases hvol.1 with ⟨c1, c2, hc1_pos, hc2_pos, hvol_ev⟩
  rcases hvol.2.2.2 with ⟨C_strip, hCstrip_pos, hstrip_ev⟩
  obtain ⟨C_cut, hCcut_pos, hL31_ev⟩ :=
    WP4_TorusCutting.lemma_3_1_large_tilted_minor hd hb H E S c hS hc_ne hexp hzero P
      planarCollarWidth (Or.inr ⟨rfl, rfl⟩) (conePlaneBound 2)
  set φ := amoebaPotentialReal H E
  set C_grad := (15 / 2 : ℝ) * (2 : ℝ) ^ 2 * L_lip
  set C0 := ronkinReal H E 0 + L_lip - φ
  have hC_grad_nn : 0 ≤ C_grad := by positivity
  have hC0_nn : 0 ≤ C0 := by linarith [hR_lb 0]
  have hPM_pos : 0 < P.M := lt_of_lt_of_le P.hm P.hM
  set CF : ℝ := 3 * P.M + 2 * P.D
  set δ0 : ℝ := (3 / P.m + 2 * P.D / P.m ^ 2) * (symbolRange H : ℝ)
  have hCF_nn : 0 ≤ CF := by have := P.hD; positivity
  have hδ0_nn : 0 ≤ δ0 := by have := P.hm; have := P.hD; positivity
  set C_s2 : ℝ := 4 * (P.M + 1) * 3
  set C_d2 : ℝ := (2 * CF + 1) ^ 2 * 4 * (δ0 + 2) * (Real.sqrt 2 / P.m + 2 * δ0 + 2)
  set C_m2 : ℝ := 2 * (b : ℝ) * C_strip
  have hCs2_nn : 0 ≤ C_s2 := by positivity
  have hCd2_nn : 0 ≤ C_d2 := by have := P.hm; positivity
  have hCm2_pos : 0 < C_m2 := by
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  set C_patch : ℝ := (b : ℝ) * C_d2 + C_s2 * (C0 + C_grad) + 2
  have hCp_pos : 0 < C_patch := by positivity
  set c_exp : ℝ := 2 / (C_m2 + 1)
  have hcexp_pos : 0 < c_exp := by positivity
  set p_bad_ub : ℕ → ℝ := fun L => 32 * (L : ℝ) ^ (2 : ℝ) * Real.exp (-c_exp * (L : ℝ) ^ ((5 : ℝ) / 7))
  have hpbad_tend : Tendsto p_bad_ub atTop (nhds 0) := by
    have h1 := (tendsto_rpow_mul_exp_neg_rpow (p := 2) (q := (5 : ℝ) / 7) (c := c_exp)
      (by norm_num) hcexp_pos).const_mul 32
    simpa [p_bad_ub, mul_assoc] using h1
  set C_u : ℝ := (b : ℝ) * Real.log (symbolRowBound H E)
  have hCu_nn : 0 ≤ C_u := mul_nonneg (Nat.cast_nonneg b) (Real.log_nonneg (one_le_symbolRowBound H E))
  set err : ℕ → ℝ := fun L =>
    2 * (
      (5 * C_cut / c1) * (L : ℝ) ^ (-((6 : ℝ) / 7)) * (Real.log (2 * (L : ℝ))) ^ 2 +
      (Real.sqrt 2 * C_strip * P.M * (b : ℝ) / c1) * (L : ℝ) ^ (-((1 : ℝ) / 7)) +
      C_grad * (L : ℝ) ^ (-((1 : ℝ) / 7)) +
      (10 * C_cut / c1) * (L : ℝ) ^ (-((2 : ℝ) / 7)) * (Real.log (2 * (L : ℝ))) ^ 2 +
      ((b : ℝ) * Real.log 2 * C_strip / c1) * (L : ℝ) ^ (-(1 : ℝ)) +
      p_bad_ub L * (|φ| + C_u))
  have herr_tend : Tendsto err atTop (nhds 0) := by
    have h1 : Tendsto (fun L : ℕ => (5 * C_cut / c1) * ((L : ℝ) ^ (-((6 : ℝ) / 7)) * (Real.log (2 * (L : ℝ))) ^ 2)) atTop (nhds 0) := by
      simpa using (tendsto_rpow_neg_mul_log_sq (by norm_num : (0 : ℝ) < 6 / 7)).const_mul (5 * C_cut / c1)
    have h2 : Tendsto (fun L : ℕ => (Real.sqrt 2 * C_strip * P.M * (b : ℝ) / c1) * (L : ℝ) ^ (-((1 : ℝ) / 7))) atTop (nhds 0) := by
      simpa using (tendsto_nat_rpow_neg (by norm_num : (0 : ℝ) < 1 / 7)).const_mul (Real.sqrt 2 * C_strip * P.M * (b : ℝ) / c1)
    have h3 : Tendsto (fun L : ℕ => C_grad * (L : ℝ) ^ (-((1 : ℝ) / 7))) atTop (nhds 0) := by
      simpa using (tendsto_nat_rpow_neg (by norm_num : (0 : ℝ) < 1 / 7)).const_mul C_grad
    have h4 : Tendsto (fun L : ℕ => (10 * C_cut / c1) * ((L : ℝ) ^ (-((2 : ℝ) / 7)) * (Real.log (2 * (L : ℝ))) ^ 2)) atTop (nhds 0) := by
      simpa using (tendsto_rpow_neg_mul_log_sq (by norm_num : (0 : ℝ) < 2 / 7)).const_mul (10 * C_cut / c1)
    have h5 : Tendsto (fun L : ℕ => ((b : ℝ) * Real.log 2 * C_strip / c1) * (L : ℝ) ^ (-(1 : ℝ))) atTop (nhds 0) := by
      simpa using (tendsto_nat_rpow_neg one_pos).const_mul ((b : ℝ) * Real.log 2 * C_strip / c1)
    have h6 : Tendsto (fun L : ℕ => p_bad_ub L * (|φ| + C_u)) atTop (nhds 0) := by
      simpa using hpbad_tend.mul_const (|φ| + C_u)
    have hsum := (((((h1.add h2).add h3).add h4).add h5).add h6).const_mul 2
    simpa [err, mul_assoc] using hsum
  refine ⟨C_patch, err, hCp_pos, herr_tend, ?_⟩
  have hev_pbad : ∀ᶠ L : ℕ in atTop, p_bad_ub L < 1 / 2 :=
    hpbad_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hev_Fht : ∀ᶠ L : ℕ in atTop,
      (10 * C_cut) * (L : ℝ) ^ (-((1 : ℝ) / 7)) * (Real.log (2 * (L : ℝ))) ^ 2 ≤ 1 := by
    have h : Tendsto (fun L : ℕ => (10 * C_cut) * (L : ℝ) ^ (-((1 : ℝ) / 7)) * (Real.log (2 * (L : ℝ))) ^ 2)
        atTop (nhds 0) := by
      simpa [mul_assoc] using (tendsto_rpow_neg_mul_log_sq (by norm_num : (0 : ℝ) < 1 / 7)).const_mul (10 * C_cut)
    exact h.eventually (ge_mem_nhds zero_lt_one)
  have hev_ann : ∀ᶠ L : ℕ in atTop,
      0 < (L : ℝ) - planarCollarWidth L - δ0 := by
    have hw_div : Tendsto (fun L : ℕ => (L : ℝ) ^ (-((1 : ℝ) / 8)) + δ0 * (L : ℝ) ^ (-(1 : ℝ))) atTop (nhds 0) := by
      simpa using (tendsto_nat_rpow_neg (by norm_num : (0 : ℝ) < 1 / 8)).add
        ((tendsto_nat_rpow_neg one_pos).const_mul δ0)
    filter_upwards [hw_div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
        Filter.eventually_ge_atTop 2] with L hlt hL2
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hw_eq : planarCollarWidth L = (L : ℝ) * (L : ℝ) ^ (-((1 : ℝ) / 8)) := by
      unfold planarCollarWidth
      rw [← Real.rpow_one_add' (le_of_lt hLpos) (by norm_num)]
      congr 1; norm_num
    have hδ_eq : δ0 = (L : ℝ) * (δ0 * (L : ℝ) ^ (-(1 : ℝ))) := by
      rw [Real.rpow_neg_one]; field_simp [ne_of_gt hLpos]
    rw [hw_eq, hδ_eq]; nlinarith only [hLpos, hlt]
  have hev_log : ∀ᶠ L : ℕ in atTop, 1 ≤ Real.log (2 * (L : ℝ)) := by
    have hlog_tend : Tendsto (fun L : ℕ => Real.log (2 * (L : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    exact hlog_tend.eventually_ge_atTop 1
  filter_upwards [hvol_ev, hstrip_ev, hL31_ev, hev_pbad, hev_Fht, hev_ann, hev_log,
    Filter.eventually_ge_atTop 2] with L hvolL hstripL hL31L hpbadL hFhtL hannL hlogL hL2
  set w := planarCollarWidth
  set Pfine := fineDivisions2D b (symbolRange H) P.m P.M P.D L
  have hPf : 0 < Pfine := by simp [Pfine, fineDivisions2D]
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  have hPf_le : (Pfine : ℝ) ≤ 2 * (L : ℝ) := by
    have h1 : Pfine ≤ 2 * L := by
      unfold Pfine fineDivisions2D
      dsimp only
      refine max_le (by omega) ?_
      refine Nat.floor_le_of_le ?_
      have hk1 : (1 : ℝ) ≤ ((max 1 (Nat.ceil (100 * (3 : ℝ) *
          (collarPortConst 2 b (biLipConst P.m P.M P.D) (symbolRange H : ℝ) + 1) /
          collarCellConst 2 (biLipConst P.m P.M P.D))) : ℕ) : ℝ) := by
        exact_mod_cast le_max_left 1 _
      have hdiv : 2 * (L : ℝ) / ((max 1 (Nat.ceil (100 * (3 : ℝ) *
          (collarPortConst 2 b (biLipConst P.m P.M P.D) (symbolRange H : ℝ) + 1) /
          collarCellConst 2 (biLipConst P.m P.M P.D))) : ℕ) : ℝ) ≤ 2 * (L : ℝ) :=
        div_le_self (by positivity) hk1
      exact_mod_cast hdiv
    exact_mod_cast h1
  -- Parameters r, V, U, h, t, F_L
  set r : ℝ := (L : ℝ) ^ (-((1 : ℝ) / 7))
  set V : ℝ := (L : ℝ) ^ ((1 : ℝ) / 7)
  set U : ℝ := 2 * V + 2
  set h : ℝ := (L : ℝ) ^ (-((3 : ℝ) / 7))
  set t : ℝ := (L : ℝ) ^ ((6 : ℝ) / 7)
  set F_L : ℝ := C_cut * (L : ℝ) ^ (2 - 1) * (U + Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ))
  have hr0_pos : 0 < r := Real.rpow_pos_of_pos hLpos _
  have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  have hV1 : 1 ≤ V := Real.one_le_rpow hL1 (by norm_num)
  have hV_pos : 0 < V := by linarith
  have hU1 : 1 ≤ U := by linarith
  have hVrU : V + r ≤ U := by linarith
  have hh0_pos : 0 < h := Real.rpow_pos_of_pos hLpos _
  have hh1 : h ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hLpos _
  have ht1 : 1 ≤ t := Real.one_le_rpow hL1 (by norm_num)
  have hw_nn : 0 ≤ w L := Real.rpow_nonneg (le_of_lt hLpos) _
  have hFL_le : F_L ≤ (5 * C_cut) * (L : ℝ) * V * (Real.log (2 * (L : ℝ))) ^ 2 := by
    have hUlog : U + Real.log (2 * (L : ℝ)) ≤ 5 * V * Real.log (2 * (L : ℝ)) := by
      have h1 : V ≤ V * Real.log (2 * (L : ℝ)) := by nlinarith only [hV1, hlogL]
      have h2 : 1 ≤ V * Real.log (2 * (L : ℝ)) := by nlinarith only [hV1, hlogL]
      have h3 : Real.log (2 * (L : ℝ)) ≤ V * Real.log (2 * (L : ℝ)) := by nlinarith only [hV1, hlogL]
      linarith only [h1, h2, h3]
    have hCcutL : 0 ≤ C_cut * (L : ℝ) := by positivity
    calc F_L = (C_cut * (L : ℝ)) * (U + Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ)) := by
          simp [F_L]
      _ ≤ (C_cut * (L : ℝ)) * (5 * V * Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ)) := by gcongr
      _ = (5 * C_cut) * (L : ℝ) * V * (Real.log (2 * (L : ℝ))) ^ 2 := by ring
  -- Valid 2D face intervals
  let ValidInt := {p : (Fin 2 × Bool) × Fin Pfine × Fin Pfine // p.2.1 ≤ p.2.2}
  let K := Fintype.card ValidInt
  let eVI : Fin K ≃ ValidInt := (Fintype.equivFin ValidInt).symm
  let patchesQ : Fin K → Finset (Fin 2 → ℤ) := fun q =>
    let face := (eVI q).1.1
    let aIdx := (eVI q).1.2.1
    let bIdx := (eVI q).1.2.2
    (holeStrip P (symbolRange H) w L).filter fun x =>
      let box := macroBoxOfSite (by omega) P L Pfine hPf x
      let other : Fin 2 := if face.1 = 0 then 1 else 0
      box.1 = face ∧ aIdx ≤ box.2 other ∧ box.2 other ≤ bIdx
  let patchCones : Fin K → BoxCone 2 := fun q =>
    faceIntervalCone2D Pfine hPf (eVI q).1.1 (eVI q).1.2.1 (eVI q).1.2.2 (eVI q).2
  have hQ_sub : ∀ q : Fin K, patchesQ q ⊆ holeStrip P (symbolRange H) w L := fun q =>
    Finset.filter_subset _ _
  have hQ_imp_nn : ∀ q : Fin K, ∀ x ∈ patchesQ q,
      0 ≤ coneDepth hd (patchCones q) (siteToReal x - (L : ℝ) • P.c) := by
    intro q x hx
    rcases Finset.mem_filter.mp hx with ⟨hxH, hxInt⟩
    have hann := holeStrip_radial_annulus P (symbolRange H) w L hw_nn hxH
    have hy_ne : siteToReal x - (L : ℝ) • P.c ≠ 0 := by
      intro hy0; rw [hy0] at hann; simp [radialMapInv] at hann; linarith [hannL, hann.1]
    exact faceInterval2D_mem_imp_coneDepth_nonneg P L Pfine hPf
      (eVI q).1.1 (eVI q).1.2.1 (eVI q).1.2.2 (eVI q).2 hy_ne hxInt
  have hpos_imp_Q : ∀ q : Fin K, ∀ x ∈ holeStrip P (symbolRange H) w L,
      0 < coneDepth hd (patchCones q) (siteToReal x - (L : ℝ) • P.c) → x ∈ patchesQ q := by
    intro q x hxH hpos
    exact Finset.mem_filter.mpr ⟨hxH,
      coneDepth_pos_imp_faceInterval2D_mem P L Pfine hPf
        (eVI q).1.1 (eVI q).1.2.1 (eVI q).1.2.2 (eVI q).2 hpos⟩
  have hwidth2 : ∀ q : Fin K, ∀ i : Fin 2, i ≠ (patchCones q).j0 →
      (patchCones q).hi i - (patchCones q).lo i ≤ 2 := fun q i hi => by
    have := (patchCones q).hlo_ge i hi
    have := (patchCones q).hhi_le i hi
    linarith
  set N_slope_max : ℝ := C_s2 * (L : ℝ) * t
  set N_disc_max : ℝ := C_d2 * t
  set M_patch : ℕ := Nat.ceil (C_m2 * (L : ℝ))
  have hMp_ge1 : 1 ≤ M_patch := by
    have hpos : 0 < C_m2 * (L : ℝ) := by positivity
    exact Nat.one_le_iff_ne_zero.mpr fun h0 => by linarith [Nat.ceil_eq_zero.mp h0]
  have hN_slope : ∀ q : Fin K,
      (((coreCells P w L).filter fun x =>
          0 ≤ coneDepth hd (patchCones q) (siteToReal x - (L : ℝ) • P.c) ∧
          coneDepth hd (patchCones q) (siteToReal x - (L : ℝ) • P.c) < t).card : ℝ) ≤ N_slope_max := by
    intro q
    have hcard := card_coreCells_slope_le hd P w L (patchCones q) (t := t) (Δ := 2)
      ht_pos (by norm_num) (hwidth2 q)
    simp only [Nat.sub_self, pow_zero, mul_one] at hcard
    refine hcard.trans ?_
    have h1 : P.M * (L : ℝ) + 1 ≤ (P.M + 1) * (L : ℝ) := by nlinarith only [hL1]
    have h2 : Real.sqrt 2 * t + 1 ≤ 3 * t := by
      have hsq2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      nlinarith only [hsq2, ht1]
    calc (2 * (2 : ℝ)) * (P.M * (L : ℝ) + 1) * (Real.sqrt 2 * t + 1)
        ≤ (2 * (2 : ℝ)) * ((P.M + 1) * (L : ℝ)) * (3 * t) := by gcongr
      _ = N_slope_max := by simp only [N_slope_max, C_s2]; ring
  have hN_disc : ∀ q : Fin K,
      (((holeStrip P (symbolRange H) w L).filter fun x =>
          0 ≤ coneDepth hd (patchCones q) (siteToReal x - (L : ℝ) • P.c) ∧
          coneDepth hd (patchCones q) (siteToReal x - (L : ℝ) • P.c) < t).card : ℝ) ≤ N_disc_max := by
    intro q
    have hcard := card_holeStrip_slope_le hd P (symbolRange H) w L hw_nn hannL (patchCones q)
      (t := t) (Δ := 2) ht_pos (by norm_num) (hwidth2 q)
    simp only [Nat.sub_self, pow_zero, mul_one] at hcard
    refine hcard.trans ?_
    have h1 : Real.sqrt 2 * (t / P.m) + 2 * δ0 + 2 ≤ (Real.sqrt 2 / P.m + 2 * δ0 + 2) * t := by
      have : Real.sqrt 2 * (t / P.m) = (Real.sqrt 2 / P.m) * t := by ring
      rw [this]; nlinarith only [ht1, hδ0_nn]
    calc (2 * CF + 1) ^ 2 * (2 * (2 : ℝ)) * (δ0 + 2) * (Real.sqrt 2 * (t / P.m) + 2 * δ0 + 2)
        ≤ (2 * CF + 1) ^ 2 * (2 * (2 : ℝ)) * (δ0 + 2) * ((Real.sqrt 2 / P.m + 2 * δ0 + 2) * t) := by
          gcongr
      _ = N_disc_max := by simp only [N_disc_max, C_d2]; ring
  have hQ_card : ∀ q : Fin K, 2 * b * (patchesQ q).card ≤ M_patch := by
    intro q
    have hle1 : ((patchesQ q).card : ℝ) ≤ ((holeStrip P (symbolRange H) w L).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (hQ_sub q)
    have hstrip1 : ((holeStrip P (symbolRange H) w L).card : ℝ) ≤ C_strip * (L : ℝ) := by
      simpa using hstripL
    have hbound : ((2 * b * (patchesQ q).card : ℕ) : ℝ) ≤ C_m2 * (L : ℝ) := by
      push_cast
      calc 2 * (b : ℝ) * ((patchesQ q).card : ℝ)
          ≤ 2 * (b : ℝ) * (C_strip * (L : ℝ)) :=
            mul_le_mul_of_nonneg_left (hle1.trans hstrip1) (by positivity)
        _ = C_m2 * (L : ℝ) := by simp only [C_m2]; ring
    exact_mod_cast (hbound.trans (Nat.le_ceil _))
  -- Bound p_bad ≤ p_bad_ub L < 1/2
  set t_dpp : ℝ := (L : ℝ) ^ ((6 : ℝ) / 7)
  have ht_dpp_pos : 0 < t_dpp := Real.rpow_pos_of_pos hLpos _
  have hK_le : (K : ℝ) ≤ 16 * (L : ℝ) ^ (2 : ℝ) := by
    have h1 : K ≤ Fintype.card ((Fin 2 × Bool) × Fin Pfine × Fin Pfine) := Fintype.card_subtype_le _
    have hcard : Fintype.card ((Fin 2 × Bool) × Fin Pfine × Fin Pfine) = 4 * (Pfine * Pfine) := by
      simp [Fintype.card_prod]
    have h2 : (K : ℝ) ≤ 4 * (Pfine : ℝ) ^ 2 := by
      have : (K : ℝ) ≤ ((4 * (Pfine * Pfine) : ℕ) : ℝ) := by exact_mod_cast h1.trans (le_of_eq hcard)
      push_cast at this; linarith
    have h3 : (Pfine : ℝ) ^ 2 ≤ (2 * (L : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hPf_le 2
    have hL2_eq : (L : ℝ) ^ (2 : ℝ) = (L : ℝ) ^ (2 : ℕ) := Real.rpow_natCast (L : ℝ) 2
    rw [hL2_eq]; nlinarith only [h2, h3]
  have hMp_le : (M_patch : ℝ) ≤ (C_m2 + 1) * (L : ℝ) := by
    have h1 : (M_patch : ℝ) < C_m2 * (L : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hexp_ge : c_exp * (L : ℝ) ^ ((5 : ℝ) / 7) ≤ 2 * t_dpp ^ 2 / (M_patch : ℝ) := by
    have hMp_pos : (0 : ℝ) < (M_patch : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : 2 * t_dpp ^ 2 / ((C_m2 + 1) * (L : ℝ)) ≤ 2 * t_dpp ^ 2 / (M_patch : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hMp_pos hMp_le
    have h2 : 2 * t_dpp ^ 2 / ((C_m2 + 1) * (L : ℝ)) = c_exp * (L : ℝ) ^ ((5 : ℝ) / 7) := by
      have hsq : t_dpp ^ 2 = (L : ℝ) ^ ((12 : ℝ) / 7) := by
        simp only [t_dpp, ← Real.rpow_natCast ((L : ℝ) ^ ((6 : ℝ) / 7)) 2,
          ← Real.rpow_mul (le_of_lt hLpos)]
        congr 1; norm_num
      have hdiv : (L : ℝ) ^ ((12 : ℝ) / 7) / (L : ℝ) = (L : ℝ) ^ ((5 : ℝ) / 7) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one (L : ℝ), ← Real.rpow_add hLpos]
        congr 1; norm_num
      rw [hsq, ← hdiv]; simp only [c_exp]
      have hden_pos : (0 : ℝ) < C_m2 + 1 := by positivity
      field_simp [ne_of_gt hLpos, ne_of_gt hden_pos]
    linarith
  set p_bad : ℝ := 2 * (K : ℝ) * Real.exp (-2 * t_dpp ^ 2 / (M_patch : ℝ))
  have hpbad_le : p_bad ≤ p_bad_ub L := by
    have hexp_le : Real.exp (-2 * t_dpp ^ 2 / (M_patch : ℝ)) ≤
        Real.exp (-c_exp * (L : ℝ) ^ ((5 : ℝ) / 7)) := by
      apply Real.exp_le_exp.mpr
      have : -2 * t_dpp ^ 2 / (M_patch : ℝ) = -(2 * t_dpp ^ 2 / (M_patch : ℝ)) := by ring
      linarith
    calc p_bad = 2 * (K : ℝ) * Real.exp (-2 * t_dpp ^ 2 / (M_patch : ℝ)) := rfl
      _ ≤ 2 * (16 * (L : ℝ) ^ (2 : ℝ)) * Real.exp (-c_exp * (L : ℝ) ^ ((5 : ℝ) / 7)) := by gcongr
      _ = p_bad_ub L := by simp only [p_bad_ub]; ring
  have hpbad_lt1 : p_bad < 1 := by linarith [hpbad_le, hpbadL]
  -- Invoke unified dpp_bridge_for_L
  obtain ⟨I_star, hI_pos, hI_log, hI_patches⟩ :=
    dpp_bridge_for_L hd H E P w L hL_nn hR_conv hR_lb hR_lip hr0_pos hr1 hV_pos hVrU hh0_pos hh1 ht_pos
      (hL31L U hU1) patchesQ patchCones hQ_sub hQ_imp_nn hpos_imp_Q
      hN_slope hN_disc hMp_ge1 hQ_card ht_dpp_pos hpbad_lt1
  refine ⟨I_star, hI_pos, ?_, ?_⟩
  · -- Log-determinant lower bound with err L
    set N_L : ℝ := ((latticeCells P L).card : ℝ)
    have hNL_lo : c1 * (L : ℝ) ^ 2 ≤ N_L := hvolL.1
    have hNL_pos : 0 < N_L := lt_of_lt_of_le (by positivity) hNL_lo
    have hAL_le_NL : ((coreCells P w L).card : ℝ) ≤ N_L :=
      Nat.cast_le.mpr (Finset.card_filter_le (latticeCells P L) _)
    set C_dip := Real.sqrt 2 * (((holeStrip P (symbolRange H) w L).card : ℝ) * (P.M * (L : ℝ)) * (b : ℝ))
    set E_L : ℝ := F_L + r * C_dip +
      V * (((coreCells P w L).card : ℝ) * C_grad * (h / r) + 2 * F_L / h) +
      (b : ℝ) * Real.log 2 * ((holeStrip P (symbolRange H) w L).card : ℝ)
    have hFL_nn : 0 ≤ F_L := by positivity
    have hEL_nn : 0 ≤ E_L := by
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      positivity
    have hL_div : (L : ℝ) / N_L ≤ c1⁻¹ * (L : ℝ) ^ (-(1 : ℝ)) := by
      rw [div_le_iff₀ hNL_pos]
      calc (L : ℝ) = c1⁻¹ * (L : ℝ) ^ (-(1 : ℝ)) * (c1 * (L : ℝ) ^ 2) := by
            rw [Real.rpow_neg_one]; field_simp [ne_of_gt hc1_pos, ne_of_gt hLpos]
        _ ≤ c1⁻¹ * (L : ℝ) ^ (-(1 : ℝ)) * N_L := mul_le_mul_of_nonneg_left hNL_lo (by positivity)
    have hterm1 : F_L ≤ ((5 * C_cut / c1) * (L : ℝ) ^ (-((6 : ℝ) / 7)) * (Real.log (2 * (L : ℝ))) ^ 2) * N_L := by
      have h1 : (L : ℝ) * V ≤ (c1⁻¹ * (L : ℝ) ^ (-((6 : ℝ) / 7))) * N_L := by
        calc (L : ℝ) * V = (L : ℝ) / N_L * V * N_L := by field_simp [ne_of_gt hNL_pos]
          _ ≤ (c1⁻¹ * (L : ℝ) ^ (-(1 : ℝ))) * V * N_L := by gcongr
          _ = (c1⁻¹ * (L : ℝ) ^ (-((6 : ℝ) / 7))) * N_L := by
              have : (L : ℝ) ^ (-(1 : ℝ)) * V = (L : ℝ) ^ (-((6 : ℝ) / 7)) := by
                simp only [V, ← Real.rpow_add hLpos]; congr 1; norm_num
              calc c1⁻¹ * (L : ℝ) ^ (-(1 : ℝ)) * V * N_L
                  = c1⁻¹ * ((L : ℝ) ^ (-(1 : ℝ)) * V) * N_L := by ring
                _ = (c1⁻¹ * (L : ℝ) ^ (-((6 : ℝ) / 7))) * N_L := by rw [this]
      calc F_L ≤ (5 * C_cut) * ((L : ℝ) * V) * (Real.log (2 * (L : ℝ))) ^ 2 := by linarith [hFL_le]
        _ ≤ (5 * C_cut) * ((c1⁻¹ * (L : ℝ) ^ (-((6 : ℝ) / 7))) * N_L) * (Real.log (2 * (L : ℝ))) ^ 2 := by
            gcongr
        _ = ((5 * C_cut / c1) * (L : ℝ) ^ (-((6 : ℝ) / 7)) * (Real.log (2 * (L : ℝ))) ^ 2) * N_L := by ring
    have hterm2 : r * C_dip ≤ ((Real.sqrt 2 * C_strip * P.M * (b : ℝ) / c1) * (L : ℝ) ^ (-((1 : ℝ) / 7))) * N_L := by
      have hstrip1 : ((holeStrip P (symbolRange H) w L).card : ℝ) ≤ C_strip * (L : ℝ) := by simpa using hstripL
      dsimp only [C_dip]
      calc r * (Real.sqrt 2 * (((holeStrip P (symbolRange H) w L).card : ℝ) * (P.M * (L : ℝ)) * (b : ℝ)))
          ≤ r * (Real.sqrt 2 * ((C_strip * (L : ℝ)) * (P.M * (L : ℝ)) * (b : ℝ))) := by gcongr
        _ = (Real.sqrt 2 * C_strip * P.M * (b : ℝ) / c1) * r * (c1 * (L : ℝ) ^ 2) := by
            field_simp [ne_of_gt hc1_pos]
        _ ≤ (Real.sqrt 2 * C_strip * P.M * (b : ℝ) / c1) * r * N_L := by gcongr
        _ = ((Real.sqrt 2 * C_strip * P.M * (b : ℝ) / c1) * (L : ℝ) ^ (-((1 : ℝ) / 7))) * N_L := by ring
    have hterm3 : V * (((coreCells P w L).card : ℝ) * C_grad * (h / r)) ≤
        (C_grad * (L : ℝ) ^ (-((1 : ℝ) / 7))) * N_L := by
      have hVhr : V * (h / r) = (L : ℝ) ^ (-((1 : ℝ) / 7)) := by
        simp only [V, h, r, div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hLpos), ← Real.rpow_add hLpos]
        congr 1; norm_num
      calc V * (((coreCells P w L).card : ℝ) * C_grad * (h / r))
          = (C_grad * (V * (h / r))) * ((coreCells P w L).card : ℝ) := by ring
        _ = (C_grad * (L : ℝ) ^ (-((1 : ℝ) / 7))) * ((coreCells P w L).card : ℝ) := by rw [hVhr]
        _ ≤ (C_grad * (L : ℝ) ^ (-((1 : ℝ) / 7))) * N_L := mul_le_mul_of_nonneg_left hAL_le_NL (by positivity)
    have hterm4 : V * (2 * F_L / h) ≤
        ((10 * C_cut / c1) * (L : ℝ) ^ (-((2 : ℝ) / 7)) * (Real.log (2 * (L : ℝ))) ^ 2) * N_L := by
      have hVh_eq : V / h * (L : ℝ) ^ (-((6 : ℝ) / 7)) = (L : ℝ) ^ (-((2 : ℝ) / 7)) := by
        simp only [V, h, div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hLpos), ← Real.rpow_add hLpos]
        congr 1; norm_num
      calc V * (2 * F_L / h) = 2 * (V / h) * F_L := by ring
        _ ≤ 2 * (V / h) * (((5 * C_cut / c1) * (L : ℝ) ^ (-((6 : ℝ) / 7)) * (Real.log (2 * (L : ℝ))) ^ 2) * N_L) :=
            mul_le_mul_of_nonneg_left hterm1 (by positivity)
        _ = ((10 * C_cut / c1) * (V / h * (L : ℝ) ^ (-((6 : ℝ) / 7))) * (Real.log (2 * (L : ℝ))) ^ 2) * N_L := by ring
        _ = ((10 * C_cut / c1) * (L : ℝ) ^ (-((2 : ℝ) / 7)) * (Real.log (2 * (L : ℝ))) ^ 2) * N_L := by rw [hVh_eq]
    have hterm5 : (b : ℝ) * Real.log 2 * ((holeStrip P (symbolRange H) w L).card : ℝ) ≤
        (((b : ℝ) * Real.log 2 * C_strip / c1) * (L : ℝ) ^ (-(1 : ℝ))) * N_L := by
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hstrip1 : ((holeStrip P (symbolRange H) w L).card : ℝ) ≤ C_strip * (L : ℝ) := by simpa using hstripL
      calc (b : ℝ) * Real.log 2 * ((holeStrip P (symbolRange H) w L).card : ℝ)
          ≤ (b : ℝ) * Real.log 2 * (C_strip * (L : ℝ)) := by gcongr
        _ = ((b : ℝ) * Real.log 2 * C_strip) * ((L : ℝ) / N_L) * N_L := by field_simp [ne_of_gt hNL_pos]
        _ ≤ ((b : ℝ) * Real.log 2 * C_strip) * (c1⁻¹ * (L : ℝ) ^ (-(1 : ℝ))) * N_L := by gcongr
        _ = (((b : ℝ) * Real.log 2 * C_strip / c1) * (L : ℝ) ^ (-(1 : ℝ))) * N_L := by ring
    have hEL_le : E_L ≤ (err L / 2 - p_bad_ub L * (|φ| + C_u)) * N_L := by
      have h1 : E_L = F_L + r * C_dip + V * (((coreCells P w L).card : ℝ) * C_grad * (h / r)) +
          V * (2 * F_L / h) + (b : ℝ) * Real.log 2 * ((holeStrip P (symbolRange H) w L).card : ℝ) := by
        simp only [E_L]; ring
      rw [h1]
      have h2 : (err L / 2 - p_bad_ub L * (|φ| + C_u)) * N_L =
          ((5 * C_cut / c1) * (L : ℝ) ^ (-((6 : ℝ) / 7)) * (Real.log (2 * (L : ℝ))) ^ 2) * N_L +
          ((Real.sqrt 2 * C_strip * P.M * (b : ℝ) / c1) * (L : ℝ) ^ (-((1 : ℝ) / 7))) * N_L +
          (C_grad * (L : ℝ) ^ (-((1 : ℝ) / 7))) * N_L +
          ((10 * C_cut / c1) * (L : ℝ) ^ (-((2 : ℝ) / 7)) * (Real.log (2 * (L : ℝ))) ^ 2) * N_L +
          (((b : ℝ) * Real.log 2 * C_strip / c1) * (L : ℝ) ^ (-(1 : ℝ))) * N_L := by
        simp only [err]; ring
      linarith [hterm1, hterm2, hterm3, hterm4, hterm5]
    have hUmax_le : (Fintype.card (Orbital (coreCells P w L) b) : ℝ) * Real.log (symbolRowBound H E) ≤ C_u * N_L := by
      have hcard_eq : (Fintype.card (Orbital (coreCells P w L) b) : ℝ) = ((coreCells P w L).card : ℝ) * (b : ℝ) := by
        rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Nat.cast_mul]
      rw [hcard_eq]
      calc ((coreCells P w L).card : ℝ) * (b : ℝ) * Real.log (symbolRowBound H E)
          = C_u * ((coreCells P w L).card : ℝ) := by simp only [C_u]; ring
        _ ≤ C_u * N_L := mul_le_mul_of_nonneg_left hAL_le_NL hCu_nn
    have hAφ_le : ((coreCells P w L).card : ℝ) * φ ≤ |φ| * N_L :=
      (mul_le_mul_of_nonneg_left (le_abs_self φ) (Nat.cast_nonneg _)).trans
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hAL_le_NL (abs_nonneg φ))
    have hAφ_neg : -(((coreCells P w L).card : ℝ) * φ) ≤ |φ| * N_L := by
      have h1 : -φ ≤ |φ| := neg_le_abs φ
      calc -(((coreCells P w L).card : ℝ) * φ) = ((coreCells P w L).card : ℝ) * (-φ) := by ring
        _ ≤ ((coreCells P w L).card : ℝ) * |φ| := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        _ ≤ N_L * |φ| := mul_le_mul_of_nonneg_right hAL_le_NL (abs_nonneg φ)
        _ = |φ| * N_L := mul_comm _ _
    have hrat := ratio_lower_bound (by positivity : 0 ≤ p_bad) hpbad_le hpbadL hEL_nn
      (by simp only [E_L]; linarith : ((coreCells P w L).card : ℝ) * φ - E_L ≤
        ((coreCells P w L).card : ℝ) * φ - F_L - r * C_dip -
          V * (((coreCells P w L).card : ℝ) * C_grad * (h / r) + 2 * F_L / h) -
          (b : ℝ) * Real.log 2 * ((holeStrip P (symbolRange H) w L).card : ℝ))
      hUmax_le hAφ_le hAφ_neg (le_of_lt hNL_pos) hCu_nn (abs_nonneg φ)
    have herr_final : 2 * (E_L + p_bad_ub L * (|φ| + C_u) * N_L) ≤ err L * N_L := by linarith only [hEL_le]
    have hI_log' : ((((coreCells P w L).card : ℝ) * φ - F_L - r * C_dip -
          V * (((coreCells P w L).card : ℝ) * C_grad * (h / r) + 2 * F_L / h) -
          (b : ℝ) * Real.log 2 * ((holeStrip P (symbolRange H) w L).card : ℝ)) -
        p_bad * ((Fintype.card (Orbital (coreCells P w L) b) : ℝ) * Real.log (symbolRowBound H E))) /
        (1 - p_bad) ≤ Real.log (minorDetNorm H E I_star 0) := by
      simpa only [Nat.cast_ofNat] using hI_log
    linarith only [hI_log', hrat, herr_final]
  · -- Face interval charge bound for every (face, aIdx, bIdx) with aIdx ≤ bIdx
    intro face aIdx bIdx hab
    let q : Fin K := eVI.symm ⟨(face, aIdx, bIdx), hab⟩
    have hq_eq : faceIntervalCharge2D Pfine hPf face aIdx bIdx I_star =
        ∑ x ∈ patchesQ q, minorCharge I_star x := by
      unfold faceIntervalCharge2D patchesQ
      simp [q]
    rw [hq_eq]
    have hIq : |∑ x ∈ patchesQ q, minorCharge I_star x| ≤
        (b : ℝ) * N_disc_max + (N_slope_max / t) * (C0 / V + C_grad * (h / r)) +
          2 * F_L / (h * t) + t_dpp := by
      simpa only [Nat.cast_ofNat] using hI_patches q
    refine hIq.trans ?_
    have hT1 : (b : ℝ) * N_disc_max = ((b : ℝ) * C_d2) * (L : ℝ) ^ ((6 : ℝ) / 7) := by
      simp only [N_disc_max, t]; ring
    have hT2 : (N_slope_max / t) * (C0 / V + C_grad * (h / r)) ≤
        (C_s2 * (C0 + C_grad)) * (L : ℝ) ^ ((6 : ℝ) / 7) := by
      have hNst : N_slope_max / t = C_s2 * (L : ℝ) := by
        simp only [N_slope_max]; field_simp [ne_of_gt ht_pos]
      have hhr_le : h / r ≤ V⁻¹ := by
        have h1 : h / r = (L : ℝ) ^ (-((2 : ℝ) / 7)) := by
          simp only [h, r, div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hLpos), ← Real.rpow_add hLpos]
          congr 1; norm_num
        have h2 : V⁻¹ = (L : ℝ) ^ (-((1 : ℝ) / 7)) := by
          simp only [V, ← Real.rpow_neg (le_of_lt hLpos)]
        rw [h1, h2]
        exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      have hLV : (L : ℝ) * V⁻¹ = (L : ℝ) ^ ((6 : ℝ) / 7) := by
        calc (L : ℝ) * V⁻¹ = (L : ℝ) ^ (1 : ℝ) * (L : ℝ) ^ (-((1 : ℝ) / 7)) := by
              rw [Real.rpow_one]; simp only [V, ← Real.rpow_neg (le_of_lt hLpos)]
          _ = (L : ℝ) ^ ((6 : ℝ) / 7) := by rw [← Real.rpow_add hLpos]; congr 1; norm_num
      rw [hNst]
      calc C_s2 * (L : ℝ) * (C0 / V + C_grad * (h / r))
          ≤ C_s2 * (L : ℝ) * (C0 * V⁻¹ + C_grad * V⁻¹) := by rw [div_eq_mul_inv]; gcongr
        _ = C_s2 * (C0 + C_grad) * ((L : ℝ) * V⁻¹) := by ring
        _ = (C_s2 * (C0 + C_grad)) * (L : ℝ) ^ ((6 : ℝ) / 7) := by rw [hLV]
    have hT3 : 2 * F_L / (h * t) ≤ (L : ℝ) ^ ((6 : ℝ) / 7) := by
      have hexp_eq : (L : ℝ) * V / (h * t) = (L : ℝ) ^ (-((1 : ℝ) / 7)) * (L : ℝ) ^ ((6 : ℝ) / 7) := by
        calc (L : ℝ) * V / (h * t)
            = (L : ℝ) ^ (1 : ℝ) * (L : ℝ) ^ ((1 : ℝ) / 7) *
                ((L : ℝ) ^ (-(-((3 : ℝ) / 7))) * (L : ℝ) ^ (-((6 : ℝ) / 7))) := by
              rw [Real.rpow_one]
              simp only [V, h, t, div_eq_mul_inv, mul_inv, ← Real.rpow_neg (le_of_lt hLpos)]
          _ = (L : ℝ) ^ ((5 : ℝ) / 7) := by
              rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
              congr 1; norm_num
          _ = (L : ℝ) ^ (-((1 : ℝ) / 7)) * (L : ℝ) ^ ((6 : ℝ) / 7) := by
              rw [← Real.rpow_add hLpos]; congr 1; norm_num
      calc 2 * F_L / (h * t)
          ≤ 2 * ((5 * C_cut) * (L : ℝ) * V * (Real.log (2 * (L : ℝ))) ^ 2) / (h * t) := by gcongr
        _ = (10 * C_cut) * ((L : ℝ) * V / (h * t)) * (Real.log (2 * (L : ℝ))) ^ 2 := by ring
        _ = ((10 * C_cut) * (L : ℝ) ^ (-((1 : ℝ) / 7)) * (Real.log (2 * (L : ℝ))) ^ 2) *
              (L : ℝ) ^ ((6 : ℝ) / 7) := by rw [hexp_eq]; ring
        _ ≤ 1 * (L : ℝ) ^ ((6 : ℝ) / 7) :=
            mul_le_mul_of_nonneg_right hFhtL (Real.rpow_nonneg (le_of_lt hLpos) _)
        _ = (L : ℝ) ^ ((6 : ℝ) / 7) := one_mul _
    simp only [C_patch, t_dpp]
    linarith only [hT1, hT2, hT3]

end AmoebaRonkin.Pipeline.WP5_MeanCharge
end
