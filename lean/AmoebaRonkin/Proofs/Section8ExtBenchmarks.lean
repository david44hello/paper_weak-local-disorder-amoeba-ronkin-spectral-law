/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import AmoebaRonkin.Defs.Core
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Sections 8–10 Proofs: Structural Controls, Fixed-Energy Dichotomy, 1D Markov & Creases -/

@[expose] public section
noncomputable section

namespace AmoebaRonkin.Proofs.Section8ExtBenchmarks

open Matrix Finset Polynomial Filter

theorem decoupled_twoband_ronkin_and_shift_contrast_proof :
    (∀ (E : ℂ), E ≠ 0 →
      (∀ u1 : ℝ, 2 * max (0 : ℝ) (Real.log ‖E‖) ≤ decoupledTwoBandRonkin E u1) ∧
      decoupledTwoBandRonkin E 0 = 2 * max (0 : ℝ) (Real.log ‖E‖)) ∧
    (∀ (E : ℂ), 0 < ‖E‖ → ‖E‖ < 1 →
      decoupledTwoBandRonkin E 0 = 0 ∧ 2 * Real.log ‖E‖ < decoupledTwoBandRonkin E 0) ∧
    (∀ (E : ℂ), E ≠ 0 →
      (∀ u1 : ℝ, Real.log ‖E‖ ≤ max u1 (Real.log ‖E‖)) ∧
      max (Real.log ‖E‖) (Real.log ‖E‖) = Real.log ‖E‖) := by
  refine ⟨?_, ?_, ?_⟩
  · intro E _
    refine ⟨?_, ?_⟩
    · intro u1
      unfold decoupledTwoBandRonkin
      rcases le_total (0 : ℝ) (Real.log ‖E‖) with hlog | hlog
      · rw [max_eq_right hlog]
        have h1 : Real.log ‖E‖ ≤ max u1 (Real.log ‖E‖) := le_max_right _ _
        have h2 : Real.log ‖E‖ ≤ max (-u1) (Real.log ‖E‖) := le_max_right _ _
        linarith
      · rw [max_eq_left hlog]
        have h1 : u1 ≤ max u1 (Real.log ‖E‖) := le_max_left _ _
        have h2 : -u1 ≤ max (-u1) (Real.log ‖E‖) := le_max_left _ _
        linarith
    · unfold decoupledTwoBandRonkin
      simp [two_mul]
  · intro E hpos hlt1
    have hlog : Real.log ‖E‖ < 0 := Real.log_neg hpos hlt1
    have hval : decoupledTwoBandRonkin E 0 = 0 := by
      unfold decoupledTwoBandRonkin
      simp [max_eq_left (le_of_lt hlog)]
    exact ⟨hval, by linarith⟩
  · intro E _
    exact ⟨fun u1 => le_max_right u1 (Real.log ‖E‖), max_self _⟩

private lemma euclidDot_smul_right {d : ℕ} (k v : Fin d → ℝ) (t : ℝ) :
    euclidDot k (t • v) = t * euclidDot k v := by
  unfold euclidDot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma euclidDot_add_left {d : ℕ} (x y u : Fin d → ℝ) :
    euclidDot (x + y) u = euclidDot x u + euclidDot y u := by
  unfold euclidDot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]
  ring

private lemma euclidDot_smul_left {d : ℕ} (a : ℝ) (x u : Fin d → ℝ) :
    euclidDot (a • x) u = a * euclidDot x u := by
  unfold euclidDot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma euclidDot_zero_left {d : ℕ} (u : Fin d → ℝ) :
    euclidDot (0 : Fin d → ℝ) u = 0 := by
  simp [euclidDot]

theorem convex_hull_zero_separation_dichotomy_proof
    {d : ℕ} (S : Finset (Fin d → ℝ)) (hS : S.Nonempty) :
    ((0 : Fin d → ℝ) ∈ convexHull ℝ (S : Set (Fin d → ℝ)) →
      ∀ u : Fin d → ℝ, ∃ k ∈ S, 0 ≤ euclidDot k u) ∧
    ((0 : Fin d → ℝ) ∉ convexHull ℝ (S : Set (Fin d → ℝ)) →
      ∃ v : Fin d → ℝ, (∀ k ∈ S, euclidDot k v < 0) ∧
        ∀ C : ℝ, Tendsto (fun t : ℝ => C + S.sup' hS (fun k => euclidDot k (t • v)))
          atTop atBot) := by
  refine ⟨?_, ?_⟩
  · -- Forward direction: 0 ∈ conv S implies ∀ u, ∃ k ∈ S, 0 ≤ ⟨k, u⟩
    intro h0 u
    by_contra hall
    push Not at hall
    have hconv : Convex ℝ {x : Fin d → ℝ | euclidDot x u < 0} := by
      intro x hx y hy a b ha hb hab
      change euclidDot (a • x + b • y) u < 0
      rw [euclidDot_add_left, euclidDot_smul_left, euclidDot_smul_left]
      have hx' : euclidDot x u < 0 := hx
      have hy' : euclidDot y u < 0 := hy
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1
        linarith
      · have hax : a * euclidDot x u < 0 := mul_neg_of_pos_of_neg ha_pos hx'
        have hby : b * euclidDot y u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb (le_of_lt hy')
        linarith
    have hsub : (S : Set (Fin d → ℝ)) ⊆ {x : Fin d → ℝ | euclidDot x u < 0} := fun k hk =>
      hall k (Finset.mem_coe.mp hk)
    have hmem : (0 : Fin d → ℝ) ∈ {x : Fin d → ℝ | euclidDot x u < 0} :=
      convexHull_min hsub hconv h0
    change euclidDot (0 : Fin d → ℝ) u < 0 at hmem
    rw [euclidDot_zero_left] at hmem
    linarith
  · -- Reverse direction: 0 ∉ conv S yields a strict separating ray
    intro h0not
    have hcompact : IsCompact (convexHull ℝ (S : Set (Fin d → ℝ))) :=
      S.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
    have hclosed : IsClosed (convexHull ℝ (S : Set (Fin d → ℝ))) := hcompact.isClosed
    have hconv : Convex ℝ (convexHull ℝ (S : Set (Fin d → ℝ))) := convex_convexHull ℝ _
    obtain ⟨f, c, hf0, hfc⟩ := geometric_hahn_banach_point_closed hconv hclosed h0not
    have hc_pos : 0 < c := by
      simpa [map_zero] using hf0
    let v : Fin d → ℝ := fun i => -(f (Pi.single i (1 : ℝ)))
    have hdot_eq : ∀ x : Fin d → ℝ, euclidDot x v = -f x := by
      intro x
      have hx_decomp : x = ∑ i : Fin d, x i • Pi.single i (1 : ℝ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hx_decomp]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, euclidDot, v, mul_neg, Finset.sum_neg_distrib]
    have hv_neg : ∀ k ∈ S, euclidDot k v < 0 := by
      intro k hk
      rw [hdot_eq k]
      have hfk : c < f k := hfc k (subset_convexHull ℝ (S : Set (Fin d → ℝ)) (Finset.mem_coe.mpr hk))
      linarith
    refine ⟨v, hv_neg, ?_⟩
    intro C
    let M : ℝ := S.sup' hS (fun k => euclidDot k v)
    have hM_neg : M < 0 := (Finset.sup'_lt_iff hS).mpr hv_neg
    rw [Filter.tendsto_atBot]
    intro B
    rw [Filter.eventually_atTop]
    refine ⟨max 0 ((B - C) / M), fun t ht => ?_⟩
    have ht0 : 0 ≤ t := le_trans (le_max_left _ _) ht
    have htB : (B - C) / M ≤ t := le_trans (le_max_right _ _) ht
    have hsup_le : S.sup' hS (fun k => euclidDot k (t • v)) ≤ t * M := by
      refine Finset.sup'_le hS _ fun k hk => ?_
      rw [euclidDot_smul_right]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k => euclidDot k v) hk) ht0
    have htM_le : t * M ≤ B - C := by
      have hmul := mul_le_mul_of_nonpos_right htB (le_of_lt hM_neg)
      have hdiv : (B - C) / M * M = B - C := div_mul_cancel₀ (B - C) (ne_of_lt hM_neg)
      linarith
    linarith

theorem one_dim_balanced_minor_markov_bound_proof :
    (∀ {Ω : Type*} [Fintype Ω] (w Z : Ω → ℝ) (G : Finset Ω) (B : ℝ),
      (∀ ω, 0 ≤ w ω) → (∀ ω, 0 ≤ Z ω) →
      (∑ ω : Ω, w ω * Z ω ≤ B) →
      0 < ∑ ω ∈ G, w ω →
      ∃ ω ∈ G, Z ω ≤ B / (∑ ω' ∈ G, w ω')) ∧
    (∀ (φ pMin : ℝ) (R : ℝ → ℝ) (pG y : ℕ → ℝ) (errTilt : ℝ → ℕ → ℝ),
      0 < pMin →
      (∀ ε > 0, ∃ t : ℝ, R t ≤ φ + ε) →
      (∀ L, pMin ≤ pG L ∧ pG L ≤ 1) →
      (∀ t, Tendsto (errTilt t) atTop (nhds 0)) →
      (∀ t L, R t - (R t - φ) / pG L - errTilt t L ≤ y L) →
      ∀ ε > 0, ∀ᶠ L in atTop, φ - ε ≤ y L) := by
  refine ⟨?_, ?_⟩
  · -- Part 1: Finite-sample balanced-event Markov inequality
    intro Ω _ w Z G B hw hZ hsum hWpos
    set W : ℝ := ∑ ω' ∈ G, w ω'
    by_contra hall
    push Not at hall
    have hex_pos : ∃ ω0 ∈ G, 0 < w ω0 := by
      by_contra hno
      push Not at hno
      have hle : ∑ ω ∈ G, w ω ≤ 0 := Finset.sum_nonpos (fun ω hω => hno ω hω)
      linarith
    rcases hex_pos with ⟨ω0, hω0G, hω0_pos⟩
    have hlt : ∑ ω ∈ G, w ω * (B / W) < ∑ ω ∈ G, w ω * Z ω := by
      apply Finset.sum_lt_sum
      · intro ω hω
        exact mul_le_mul_of_nonneg_left (le_of_lt (hall ω hω)) (hw ω)
      · exact ⟨ω0, hω0G, mul_lt_mul_of_pos_left (hall ω0 hω0G) hω0_pos⟩
    have hB_eq : ∑ ω ∈ G, w ω * (B / W) = B := by
      rw [← Finset.sum_mul]
      exact mul_div_cancel₀ B (ne_of_gt hWpos)
    have hG_le : ∑ ω ∈ G, w ω * Z ω ≤ B :=
      le_trans (Finset.sum_le_univ_sum_of_nonneg (fun ω => mul_nonneg (hw ω) (hZ ω))) hsum
    linarith
  · -- Part 2: Arbitrary-tilt passage R(t) -> phi without bounded minimizing tilts
    intro φ pMin R pG y errTilt hpMin hRinf hpG herr hy ε hε
    have hδ_pos : 0 < ε * pMin / 2 := by positivity
    rcases hRinf (ε * pMin / 2) hδ_pos with ⟨t, ht⟩
    have hev : ∀ᶠ L in atTop, errTilt t L < ε / 2 :=
      (tendsto_order.mp (herr t)).2 (ε / 2) (by linarith)
    filter_upwards [hev] with L hL
    have hp_lo : pMin ≤ pG L := (hpG L).1
    have hp_hi : pG L ≤ 1 := (hpG L).2
    have hp_pos : 0 < pG L := lt_of_lt_of_le hpMin hp_lo
    have hp_ne : pG L ≠ 0 := ne_of_gt hp_pos
    have hcoef_nonneg : 0 ≤ 1 / pG L - 1 := by
      have h1 : (1 : ℝ) ≤ 1 / pG L := (one_le_div hp_pos).mpr hp_hi
      linarith
    have hcoef_le : 1 / pG L - 1 ≤ 1 / pMin := by
      have h1 : 1 / pG L ≤ 1 / pMin := one_div_le_one_div_of_le hpMin hp_lo
      linarith
    have halg : R t - (R t - φ) / pG L = φ - (R t - φ) * (1 / pG L - 1) := by
      field_simp [hp_ne]
      ring
    have hprod_le : (R t - φ) * (1 / pG L - 1) ≤ ε / 2 := by
      calc (R t - φ) * (1 / pG L - 1)
          ≤ (ε * pMin / 2) * (1 / pG L - 1) :=
            mul_le_mul_of_nonneg_right (by linarith) hcoef_nonneg
        _ ≤ (ε * pMin / 2) * (1 / pMin) :=
            mul_le_mul_of_nonneg_left hcoef_le (le_of_lt hδ_pos)
        _ = ε / 2 := by
            field_simp [ne_of_gt hpMin]
    have hmain := hy t L
    linarith

private lemma forwardDiffZero_const_mul {R : Type*} [CommRing R] (m : ℕ) (c : R) (f : ℕ → R) :
    forwardDiffZero m (fun j => c * f j) = c * forwardDiffZero m f := by
  unfold forwardDiffZero
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma forwardDiffZero_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (m : ℕ) (f : ι → ℕ → R) :
    forwardDiffZero m (fun j => ∑ i ∈ s, f i j) = ∑ i ∈ s, forwardDiffZero m (f i) := by
  unfold forwardDiffZero
  calc ∑ j ∈ Finset.range (m + 1),
          ((-1 : R) ^ (m - j)) * ((Nat.choose m j : ℕ) : R) * (∑ i ∈ s, f i j)
      = ∑ j ∈ Finset.range (m + 1),
          ∑ i ∈ s, ((-1 : R) ^ (m - j)) * ((Nat.choose m j : ℕ) : R) * f i j := by
        refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
    _ = ∑ i ∈ s, ∑ j ∈ Finset.range (m + 1),
          ((-1 : R) ^ (m - j)) * ((Nat.choose m j : ℕ) : R) * f i j := Finset.sum_comm

private lemma forwardDiffZero_succ {R : Type*} [CommRing R] (m : ℕ) (f : ℕ → R) :
    forwardDiffZero (m + 1) f = forwardDiffZero m (fun j => f (j + 1) - f j) := by
  unfold forwardDiffZero
  have hsplit :
      ∑ j ∈ Finset.range (m + 1),
        ((-1 : R) ^ (m - j)) * ((Nat.choose m j : ℕ) : R) * (f (j + 1) - f j) =
      (∑ j ∈ Finset.range (m + 1),
        ((-1 : R) ^ (m - j)) * ((Nat.choose m j : ℕ) : R) * f (j + 1)) -
      (∑ j ∈ Finset.range (m + 1),
        ((-1 : R) ^ (m - j)) * ((Nat.choose m j : ℕ) : R) * f j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit]
  -- Rewrite the LHS sum over range (m + 2) by splitting j = 0 and j = m + 1
  have hlhs_top :
      ∑ j ∈ Finset.range (m + 2),
        ((-1 : R) ^ (m + 1 - j)) * ((Nat.choose (m + 1) j : ℕ) : R) * f j =
      (∑ j ∈ Finset.range (m + 1),
        ((-1 : R) ^ (m + 1 - j)) * ((Nat.choose (m + 1) j : ℕ) : R) * f j) +
      f (m + 1) := by
    rw [Finset.sum_range_succ]
    simp
  have hrhs1_top :
      ∑ j ∈ Finset.range (m + 1),
        ((-1 : R) ^ (m - j)) * ((Nat.choose m j : ℕ) : R) * f (j + 1) =
      (∑ j ∈ Finset.range m,
        ((-1 : R) ^ (m - j)) * ((Nat.choose m j : ℕ) : R) * f (j + 1)) +
      f (m + 1) := by
    rw [Finset.sum_range_succ]
    simp
  have hlhs_bot :
      ∑ j ∈ Finset.range (m + 1),
        ((-1 : R) ^ (m + 1 - j)) * ((Nat.choose (m + 1) j : ℕ) : R) * f j =
      ((-1 : R) ^ (m + 1)) * f 0 +
      ∑ j ∈ Finset.range m,
        ((-1 : R) ^ (m - j)) * ((Nat.choose (m + 1) (j + 1) : ℕ) : R) * f (j + 1) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      Nat.add_sub_add_right]
    ring
  have hrhs2_bot :
      ∑ j ∈ Finset.range (m + 1),
        ((-1 : R) ^ (m - j)) * ((Nat.choose m j : ℕ) : R) * f j =
      ((-1 : R) ^ m) * f 0 +
      ∑ j ∈ Finset.range m,
        ((-1 : R) ^ (m - (j + 1))) * ((Nat.choose m (j + 1) : ℕ) : R) * f (j + 1) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    ring
  rw [hlhs_top, hlhs_bot, hrhs1_top, hrhs2_bot]
  have hmid :
      ∑ j ∈ Finset.range m,
        ((-1 : R) ^ (m - j)) * ((Nat.choose (m + 1) (j + 1) : ℕ) : R) * f (j + 1) =
      (∑ j ∈ Finset.range m,
        ((-1 : R) ^ (m - j)) * ((Nat.choose m j : ℕ) : R) * f (j + 1)) -
      (∑ j ∈ Finset.range m,
        ((-1 : R) ^ (m - (j + 1))) * ((Nat.choose m (j + 1) : ℕ) : R) * f (j + 1)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j < m := Finset.mem_range.mp hj
    have hpow : (-1 : R) ^ (m - j) = -((-1 : R) ^ (m - (j + 1))) := by
      have hsub : m - j = (m - (j + 1)) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    rw [Nat.choose_succ_succ, Nat.cast_add]
    calc ((-1 : R) ^ (m - j)) * (((Nat.choose m j : ℕ) : R) + ((Nat.choose m (j + 1) : ℕ) : R)) *
            f (j + 1)
        = ((-1 : R) ^ (m - j)) * ((Nat.choose m j : ℕ) : R) * f (j + 1) +
          ((-1 : R) ^ (m - j)) * ((Nat.choose m (j + 1) : ℕ) : R) * f (j + 1) := by ring
      _ = ((-1 : R) ^ (m - j)) * ((Nat.choose m j : ℕ) : R) * f (j + 1) -
          ((-1 : R) ^ (m - (j + 1))) * ((Nat.choose m (j + 1) : ℕ) : R) * f (j + 1) := by
          rw [hpow]; ring
  rw [hmid, pow_succ]
  ring

private lemma forwardDiffZero_pow {R : Type*} [CommRing R] :
    ∀ (m k : ℕ), k ≤ m →
      forwardDiffZero m (fun j => ((j : R) ^ k)) =
        if k = m then ((Nat.factorial m : ℕ) : R) else 0 := by
  intro m
  induction m with
  | zero =>
      intro k hk
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0
      simp [forwardDiffZero]
  | succ m ih =>
      intro k hk
      rw [forwardDiffZero_succ]
      cases k with
      | zero =>
          simp only [pow_zero, sub_self, Nat.zero_ne_add_one, ↓reduceIte]
          simp [forwardDiffZero]
      | succ r =>
          have hbinom : ∀ j : ℕ,
              (((j + 1 : ℕ) : R) ^ (r + 1) - (j : R) ^ (r + 1)) =
                ∑ i ∈ Finset.range (r + 1),
                  ((Nat.choose (r + 1) i : ℕ) : R) * (j : R) ^ i := by
            intro j
            rw [Nat.cast_add, Nat.cast_one, add_pow, Finset.sum_range_succ]
            simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
            refine Finset.sum_congr rfl fun i _ => by ring
          simp_rw [hbinom]
          rw [forwardDiffZero_sum]
          have hterm : ∀ i ∈ Finset.range (r + 1),
              forwardDiffZero m (fun j => ((Nat.choose (r + 1) i : ℕ) : R) * (j : R) ^ i) =
                if i = m then
                  ((Nat.choose (r + 1) m : ℕ) : R) * ((Nat.factorial m : ℕ) : R)
                else 0 := by
            intro i hi
            have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have him : i ≤ m := le_trans hir (Nat.le_of_succ_le_succ hk)
            rw [forwardDiffZero_const_mul, ih i him]
            split_ifs with h
            · subst h; ring
            · ring
          rw [Finset.sum_congr rfl hterm]
          by_cases hrm : r = m
          · subst hrm
            simp only [↓reduceIte, Finset.sum_ite_eq', Finset.mem_range, lt_add_iff_pos_right,
              Nat.zero_lt_one, Nat.choose_succ_self_right, Nat.factorial_succ, Nat.cast_mul]
          · have hrm_lt : r < m := lt_of_le_of_ne (Nat.le_of_succ_le_succ hk) hrm
            have hne : r + 1 ≠ m + 1 := by omega
            simp only [hne, ↓reduceIte]
            apply Finset.sum_eq_zero
            intro i hi
            have him : i ≠ m := by
              have := Finset.mem_range.mp hi
              omega
            simp [him]

theorem multiband_crease_symmetry_and_forward_diff_proof :
    (∀ {d m : ℕ}, 1 ≤ m → ∀ (R : (Fin d → ℝ) → ℝ)
      (g : Fin m → (Fin d → ℝ) → (Fin d → ℝ)) (u : Fin d → ℝ),
      ConvexOn ℝ Set.univ R →
      (∀ j : Fin m, R (g j u) = R u) →
      (∑ j : Fin m, g j u = 0) →
      R 0 ≤ R u) ∧
    (∀ {d : ℕ} (hd : 1 ≤ d) (RC : (Fin d → ℝ) → ℝ) (δ0 : ℝ),
      0 < δ0 → (∀ u, RC 0 ≤ RC u) → (∀ u, ‖u‖ ≤ δ0 → RC u = RC 0) →
      let RH : (Fin d → ℝ) → ℝ := fun u => |u ⟨0, hd⟩| + RC u
      let e0 : Fin d → ℝ := Pi.single ⟨0, hd⟩ 1
      (∀ u, RH 0 ≤ RH u) ∧
      (∀ t : ℝ, 0 < t → t ≤ δ0 → (RH (t • e0) - RH 0) / t = 1) ∧
      (∀ t : ℝ, -δ0 ≤ t → t < 0 → (RH (t • e0) - RH 0) / t = -1)) ∧
    (∀ {R : Type*} [CommRing R] (z1 z1Inv c2 c3 : R),
      (coupledH2 z1 z1Inv c2).det = -(1 - z1) * (1 - z1Inv) * c2 ∧
      (coupledH3 z1 z1Inv c3).det = (1 - z1) * (1 - z1Inv) * c3) ∧
    (∀ {R : Type*} [CommRing R] (m : ℕ) (p : Polynomial R),
      p.natDegree ≤ m →
      forwardDiffZero m (fun j => p.eval (j : R)) = ((Nat.factorial m : ℕ) : R) * p.coeff m) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Group-symmetry minimization of convex Ronkin functions
    intro d m hm R g u hconv hinv hsum
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    have hw_sum : ∑ _j : Fin m, (m : ℝ)⁻¹ = 1 := by
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hm_ne]
    have hpt_sum : ∑ j : Fin m, (m : ℝ)⁻¹ • g j u = 0 := by
      rw [← Finset.smul_sum, hsum, smul_zero]
    have hjensen := hconv.map_sum_le
      (t := Finset.univ) (w := fun _ : Fin m => (m : ℝ)⁻¹) (p := fun j => g j u)
      (fun _ _ => inv_nonneg.mpr (le_of_lt hm_pos)) hw_sum (fun _ _ => Set.mem_univ _)
    rw [hpt_sum] at hjensen
    have hrhs : ∑ j : Fin m, (m : ℝ)⁻¹ • R (g j u) = R u := by
      calc ∑ j : Fin m, (m : ℝ)⁻¹ • R (g j u)
          = ∑ _j : Fin m, (m : ℝ)⁻¹ * R u := by
            refine Finset.sum_congr rfl fun j _ => by simp [smul_eq_mul, hinv j]
        _ = (∑ _j : Fin m, (m : ℝ)⁻¹) * R u := (Finset.sum_mul _ _ _).symm
        _ = R u := by rw [hw_sum, one_mul]
    linarith
  · -- Part 2: Non-differentiable crease minimum |u_0| + RC(u) at 0
    intro d hd RC δ0 hδ0 hRCmin hRCloc
    dsimp only
    let e0 : Fin d → ℝ := Pi.single (⟨0, hd⟩ : Fin d) (1 : ℝ)
    have he0_norm : ‖e0‖ = 1 := by
      simp [e0, Pi.norm_single]
    refine ⟨?_, ?_, ?_⟩
    · intro u
      have h1 : 0 ≤ |u ⟨0, hd⟩| := abs_nonneg _
      have h2 : RC 0 ≤ RC u := hRCmin u
      simp only [Pi.zero_apply, abs_zero, zero_add]
      linarith
    · intro t ht0 htδ
      have hnorm : ‖t • e0‖ ≤ δ0 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0, he0_norm, mul_one]
        exact htδ
      have hRCeq : RC (t • e0) = RC 0 := hRCloc (t • e0) hnorm
      have hcoord : (t • e0) ⟨0, hd⟩ = t := by
        simp [e0]
      change (|(t • e0) ⟨0, hd⟩| + RC (t • e0) - (|(0 : Fin d → ℝ) ⟨0, hd⟩| + RC 0)) / t = 1
      rw [hcoord, hRCeq, abs_of_pos ht0]
      simp only [Pi.zero_apply, abs_zero, zero_add]
      field_simp [ne_of_gt ht0]
      ring
    · intro t htδ ht0
      have hnorm : ‖t • e0‖ ≤ δ0 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_neg ht0, he0_norm, mul_one]
        linarith
      have hRCeq : RC (t • e0) = RC 0 := hRCloc (t • e0) hnorm
      have hcoord : (t • e0) ⟨0, hd⟩ = t := by
        simp [e0]
      change (|(t • e0) ⟨0, hd⟩| + RC (t • e0) - (|(0 : Fin d → ℝ) ⟨0, hd⟩| + RC 0)) / t = -1
      rw [hcoord, hRCeq, abs_of_neg ht0]
      simp only [Pi.zero_apply, abs_zero, zero_add]
      field_simp [ne_of_lt ht0]
      ring
  · -- Part 3: Exact determinants of coupledH2 and coupledH3
    intro R _ z1 z1Inv c2 c3
    refine ⟨?_, ?_⟩
    · simp [coupledH2, Matrix.det_fin_two]
      ring
    · simp [coupledH3, Matrix.det_fin_three]
  · -- Part 4: m-th forward difference of a degree ≤ m polynomial
    intro R _ m p hdeg
    have heval : ∀ j : ℕ,
        p.eval (j : R) = ∑ k ∈ Finset.range (m + 1), p.coeff k * (j : R) ^ k := by
      intro j
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hdeg)]
      rw [Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    simp_rw [heval]
    rw [forwardDiffZero_sum]
    have hterm : ∀ k ∈ Finset.range (m + 1),
        forwardDiffZero m (fun j => p.coeff k * (j : R) ^ k) =
          if k = m then ((Nat.factorial m : ℕ) : R) * p.coeff m else 0 := by
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [forwardDiffZero_const_mul, forwardDiffZero_pow m k hkm]
      split_ifs with h
      · subst h; ring
      · ring
    rw [Finset.sum_congr rfl hterm]
    simp

end AmoebaRonkin.Proofs.Section8ExtBenchmarks
end
