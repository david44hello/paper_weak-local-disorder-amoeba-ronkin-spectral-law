/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import AmoebaRonkin.Defs.Model
public import AmoebaRonkin.Paper.Statements
public import AmoebaRonkin.Foundations.FischerDet
public import AmoebaRonkin.Foundations.WeylSingularValues
public import AmoebaRonkin.Pipeline.WP1_Ronkin

/-! # WP3: Lemma 2.2 (Lattice Volume Bounds & Local Tilted Volume Estimate)

Proves:
1. Tube lattice point counts and volume bounds `N ≍ L^d`, `|B_L| = O(w L^{d-1})`, `|holeStrip| = O(L^{d-1})`.
2. **Lemma 2.2** (`lemma_2_2_local_volume`): dyadic cube decomposition + block-Gram Fischer
   inequality + periodic torus DFT + Weyl rank-`k` clipped singular-value comparison yields
   `log |D_{u,g}| ≤ ∑_{x ∈ A} R_E(u + ∇g(x)) + C L^{d-1} (U + log(2L)) log(2L)`.
3. **Twisted torus & exterior volume** (`lemma_2_2_twisted_torus_and_exterior`): enclosing `A`
   inside a periodic cube `Box = (Fin d → Fin m')` of side `m' ≍ L`, yields a frequency twist
   with `log |det T_per(u, α)| ≥ (m')^d R_E(u)` and the matching Lemma 2.2 upper bound for
   every exterior minor on `Box \ A`. -/

@[expose] public section
noncomputable section

namespace AmoebaRonkin.Pipeline.WP3_LocalVolume

open Matrix Finset Filter MeasureTheory BigOperators
open scoped Topology

/-- Continuous piecewise-affine Lipschitz function `g : (Fin d → ℝ) → ℝ` cut by at most
`numPlanes` hyperplanes `{x | ⟨normals i, x⟩ = offsets i}` with Lipschitz constant `≤ 1`
(Section 2, Lemma 2.2). -/
structure PiecewiseAffineCut (d : ℕ) where
  numPlanes : ℕ
  normals : Fin numPlanes → (Fin d → ℝ)
  offsets : Fin numPlanes → ℝ
  g : (Fin d → ℝ) → ℝ
  grad : (Fin d → ℝ) → (Fin d → ℝ)
  hnormal_unit : ∀ i : Fin numPlanes, euclidNorm (normals i) = 1
  hlip : ∀ x y : Fin d → ℝ, |g x - g y| ≤ euclidNorm (x - y)
  hgrad_bound : ∀ x : Fin d → ℝ, euclidNorm (grad x) ≤ 1
  hpiecewise : ∀ x y : Fin d → ℝ,
    (∀ i : Fin numPlanes,
      (euclidDot (normals i) x - offsets i ≥ 0 ↔ euclidDot (normals i) y - offsets i ≥ 0)) →
    g x - g y = euclidDot (grad x) (x - y) ∧ grad x = grad y

/-- Boundary hole strip of the core `A_L`: cells `x ∈ A_L` within max-norm distance `r_0`
of `ℤ^d \ A_L` (Section 3). -/
def holeStrip {d : ℕ} (P : RadialProfile d) (r0 : ℕ) (w : ℕ → ℝ) (L : ℕ) : Finset (Fin d → ℤ) :=
  let A := coreCells P w L
  let R : ℤ := (r0 : ℕ)
  let nbhd := Fintype.piFinset (fun _ : Fin d => Finset.Icc (-R) R)
  A.filter (fun x => ∃ δ ∈ nbhd, x + δ ∉ A)

/-! ### Geometric Helper Lemmas for Radial Profiles & Shell Counts -/

private def profileLipConst {d : ℕ} (P : RadialProfile d) : ℝ :=
  max 1 (max (3 * P.M + 2 * P.D) (3 / P.m + 2 * P.D / P.m ^ 2))

private lemma profileLipConst_props {d : ℕ} (P : RadialProfile d) :
    1 ≤ profileLipConst P ∧
    (∀ x : Fin d → ℝ, radialMapInv P.ρ (radialMap P.ρ x) = x) ∧
    (∀ y : Fin d → ℝ, radialMap P.ρ (radialMapInv P.ρ y) = y) ∧
    (∀ x y : Fin d → ℝ, ‖radialMap P.ρ x - radialMap P.ρ y‖ ≤ profileLipConst P * ‖x - y‖) ∧
    (∀ x y : Fin d → ℝ, ‖radialMapInv P.ρ x - radialMapInv P.ρ y‖ ≤ profileLipConst P * ‖x - y‖) := by
  obtain ⟨h1, h2, _, h4, h5⟩ :=
    AmoebaRonkin.radial_bijection_bilipschitz P.ρ P.m P.M P.D P.hm P.hD P.hlo P.hhi P.hlip
  refine ⟨le_max_left _ _, h1, h2, ?_, ?_⟩
  · intro x y
    exact le_trans (h4 x y) (mul_le_mul_of_nonneg_right
      (le_trans (le_max_left _ _) (le_max_right _ _)) (norm_nonneg _))
  · intro x y
    exact le_trans (h5 x y) (mul_le_mul_of_nonneg_right
      (le_trans (le_max_right _ _) (le_max_right _ _)) (norm_nonneg _))

private lemma norm_radialMapInv_bounds {d : ℕ} (P : RadialProfile d) (y : Fin d → ℝ) :
    ‖y‖ / P.M ≤ ‖radialMapInv P.ρ y‖ ∧ ‖radialMapInv P.ρ y‖ ≤ ‖y‖ / P.m := by
  have hM_pos : 0 < P.M := lt_of_lt_of_le P.hm P.hM
  by_cases hy : y = 0
  · subst hy; simp [radialMapInv]
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    set σ : Fin d → ℝ := ‖y‖⁻¹ • y
    have hσ : ‖σ‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hy_pos)),
        inv_mul_cancel₀ (ne_of_gt hy_pos)]
    have hlo := P.hlo σ hσ
    have hhi := P.hhi σ hσ
    have hρ_pos : 0 < P.ρ σ := lt_of_lt_of_le P.hm hlo
    have hval : ‖radialMapInv P.ρ y‖ = ‖y‖ / P.ρ σ := by
      simp only [radialMapInv, hy, ↓reduceIte]
      change ‖(P.ρ σ)⁻¹ • y‖ = ‖y‖ / P.ρ σ
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hρ_pos)), div_eq_inv_mul]
    rw [hval]
    exact ⟨div_le_div_of_nonneg_left (le_of_lt hy_pos) hρ_pos hhi,
      div_le_div_of_nonneg_left (le_of_lt hy_pos) P.hm hlo⟩

private lemma mem_latticeCells_iff {d : ℕ} (P : RadialProfile d) (L : ℕ) (x : Fin d → ℤ) :
    x ∈ latticeCells P L ↔
      ‖radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)‖ < (L : ℝ) := by
  simp only [latticeCells, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  have hM_pos : 0 < P.M := lt_of_lt_of_le P.hm P.hM
  have h1 : ‖siteToReal x - (L : ℝ) • P.c‖ < P.M * (L : ℝ) := by
    have hb := (norm_radialMapInv_bounds P (siteToReal x - (L : ℝ) • P.c)).1
    have hlt : ‖siteToReal x - (L : ℝ) • P.c‖ / P.M < (L : ℝ) := lt_of_le_of_lt hb h
    linarith [(div_lt_iff₀ hM_pos).mp hlt]
  have h2 : ‖siteToReal x‖ ≤ ‖siteToReal x - (L : ℝ) • P.c‖ + ‖(L : ℝ) • P.c‖ := by
    calc ‖siteToReal x‖
        = ‖(siteToReal x - (L : ℝ) • P.c) + (L : ℝ) • P.c‖ := by rw [sub_add_cancel]
      _ ≤ ‖siteToReal x - (L : ℝ) • P.c‖ + ‖(L : ℝ) • P.c‖ := norm_add_le _ _
  have h3 : ‖(L : ℝ) • P.c‖ = (L : ℝ) * ‖P.c‖ := by
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg L)]
  have h4 : |(x i : ℝ)| ≤ ‖siteToReal x‖ := by
    simpa [siteToReal, Real.norm_eq_abs] using norm_le_pi_norm (siteToReal x) i
  set R : ℤ := Int.ceil ((P.M + ‖P.c‖) * (L : ℝ)) + 2
  have hceil : (P.M + ‖P.c‖) * (L : ℝ) ≤ (Int.ceil ((P.M + ‖P.c‖) * (L : ℝ)) : ℝ) :=
    Int.le_ceil _
  have hR_lt : |(x i : ℝ)| < (R : ℝ) := by
    have : (R : ℝ) = (Int.ceil ((P.M + ‖P.c‖) * (L : ℝ)) : ℝ) + 2 := by push_cast [R]; ring
    linarith
  rw [abs_lt] at hR_lt
  constructor
  · exact_mod_cast le_of_lt hR_lt.1
  · exact_mod_cast le_of_lt hR_lt.2

private lemma mem_coreCells_iff {d : ℕ} (P : RadialProfile d) {w : ℕ → ℝ} {L : ℕ}
    (hw : 0 ≤ w L) (x : Fin d → ℤ) :
    x ∈ coreCells P w L ↔
      ‖radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)‖ < (L : ℝ) - w L := by
  simp only [coreCells, Finset.mem_filter, mem_latticeCells_iff]
  exact ⟨fun h => h.2, fun h => ⟨by linarith, h⟩⟩

private lemma collarWidth_bounds {d : ℕ} (hd : 2 ≤ d) {w : ℕ → ℝ}
    (hw : w = defaultCollarWidth d ∨ (d = 2 ∧ w = planarCollarWidth)) {L : ℕ} (hL : 1 ≤ L) :
    1 ≤ w L ∧ w L ≤ (L : ℝ) := by
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  rcases hw with rfl | ⟨_, rfl⟩
  · simp only [defaultCollarWidth]
    have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hden : (0 : ℝ) < 2 * ((d : ℝ) + 10) := by linarith
    have hexp0 : (0 : ℝ) ≤ 1 - 1 / (2 * ((d : ℝ) + 10)) := by
      have : 1 / (2 * ((d : ℝ) + 10)) ≤ 1 := div_le_one_of_le₀ (by linarith) (le_of_lt hden)
      linarith
    have hexp1 : 1 - 1 / (2 * ((d : ℝ) + 10)) ≤ (1 : ℝ) := by
      have : (0 : ℝ) ≤ 1 / (2 * ((d : ℝ) + 10)) := by positivity
      linarith
    constructor
    · calc (1 : ℝ) = (L : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
        _ ≤ (L : ℝ) ^ (1 - 1 / (2 * ((d : ℝ) + 10))) :=
          Real.rpow_le_rpow_of_exponent_le hL1 hexp0
    · calc (L : ℝ) ^ (1 - 1 / (2 * ((d : ℝ) + 10)))
          ≤ (L : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 hexp1
        _ = (L : ℝ) := Real.rpow_one _
  · simp only [planarCollarWidth]
    constructor
    · calc (1 : ℝ) = (L : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
        _ ≤ (L : ℝ) ^ ((7 : ℝ) / 8) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    · calc (L : ℝ) ^ ((7 : ℝ) / 8)
          ≤ (L : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
        _ = (L : ℝ) := Real.rpow_one _

private lemma exists_coord_eq_pi_norm {d : ℕ} (hd : 1 ≤ d) (u : Fin d → ℝ) :
    ∃ i : Fin d, ‖u‖ = |u i| := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin d => ‖u i‖)
    Finset.univ_nonempty
  refine ⟨i₀, le_antisymm ?_ ?_⟩
  · rw [pi_norm_le_iff_of_nonneg (abs_nonneg (u i₀))]
    intro j
    simpa [Real.norm_eq_abs] using hi₀ j (Finset.mem_univ j)
  · simpa [Real.norm_eq_abs] using norm_le_pi_norm u i₀

private lemma card_radialShell_le {d : ℕ} (hd : 1 ≤ d) (P : RadialProfile d)
    (v : Fin d → ℝ) {R_out h : ℝ} (hR : 0 ≤ R_out) (hh : 1 ≤ h)
    (S : Finset (Fin d → ℤ))
    (hS : ∀ x ∈ S, R_out - h ≤ ‖radialMapInv P.ρ (siteToReal x - v)‖ ∧
      ‖radialMapInv P.ρ (siteToReal x - v)‖ ≤ R_out) :
    (S.card : ℝ) ≤
      2 * (d : ℝ) * (2 * profileLipConst P + 2) ^ d * (2 * R_out + h) ^ (d - 1) * h := by
  obtain ⟨hCF1, _, hFFinv, hFLip, _⟩ := profileLipConst_props P
  set CF := profileLipConst P
  have hh_pos : 0 < h := lt_of_lt_of_le zero_lt_one hh
  set R₁ : ℝ := max 0 (R_out - h)
  set R₂ : ℝ := R_out
  have hR₁_le : R₁ ≤ R₂ := max_le hR (by linarith)
  have hdiff_le : R₂ - R₁ ≤ h := by
    have : R_out - h ≤ R₁ := le_max_right _ _
    linarith
  set K : ℕ := Nat.floor (2 * R₂ / h) + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  set N_side : ℕ := Nat.floor (2 * CF * h) + 2
  let intBox : (Fin d → ℝ) → Finset (Fin d → ℤ) := fun center =>
    Fintype.piFinset (fun j : Fin d =>
      let a : ℤ := Int.floor (center j - CF * h)
      Finset.Ico a (a + (N_side : ℤ)))
  have hintBox_card : ∀ center : Fin d → ℝ, (intBox center).card = N_side ^ d := by
    intro center
    simp [intBox, Fintype.card_piFinset, Int.card_Ico]
  have hmem_intBox : ∀ (center : Fin d → ℝ) (x : Fin d → ℤ),
      ‖siteToReal x - center‖ ≤ CF * h → x ∈ intBox center := by
    intro center x hdist
    simp only [intBox, Fintype.mem_piFinset, Finset.mem_Ico]
    intro j
    have hj : |(x j : ℝ) - center j| ≤ CF * h := by
      have h1 : ‖(siteToReal x - center) j‖ ≤ ‖siteToReal x - center‖ := norm_le_pi_norm _ j
      simpa [siteToReal, Real.norm_eq_abs] using le_trans h1 hdist
    rw [abs_le] at hj
    set a : ℤ := Int.floor (center j - CF * h)
    have ha_le : (a : ℝ) ≤ center j - CF * h := Int.floor_le _
    have hlt_a : center j - CF * h - 1 < (a : ℝ) := by
      have := Int.lt_floor_add_one (center j - CF * h)
      linarith
    constructor
    · exact_mod_cast (by linarith : (a : ℝ) ≤ (x j : ℝ))
    · have hN : 2 * CF * h + 1 < (N_side : ℝ) := by
        simp only [N_side, Nat.cast_add, Nat.cast_ofNat]
        linarith [Nat.lt_floor_add_one (2 * CF * h)]
      have hlt_real : (x j : ℝ) < ((a + (N_side : ℤ) : ℤ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast hlt_real
  let uCell : (i₀ : Fin d) → Bool → ({j : Fin d // j ≠ i₀} → Fin K) → (Fin d → ℝ) :=
    fun i₀ sgn m j =>
      if hji : j = i₀ then
        if sgn then R₁ + h / 2 else -(R₁ + h / 2)
      else
        -R₂ + ((m ⟨j, hji⟩ : ℕ) : ℝ) * h + h / 2
  let cover : Finset (Fin d → ℤ) :=
    Finset.univ.biUnion fun i₀ : Fin d =>
      Finset.univ.biUnion fun sgn : Bool =>
        Finset.univ.biUnion fun m : ({j : Fin d // j ≠ i₀} → Fin K) =>
          intBox (v + radialMap P.ρ (uCell i₀ sgn m))
  have hsub : S ⊆ cover := by
    intro x hx
    obtain ⟨hx_lo, hx_hi⟩ := hS x hx
    set u : Fin d → ℝ := radialMapInv P.ρ (siteToReal x - v)
    have hu_lo : R₁ ≤ ‖u‖ := max_le (norm_nonneg u) hx_lo
    have hu_hi : ‖u‖ ≤ R₂ := hx_hi
    obtain ⟨i₀, hi₀⟩ := exists_coord_eq_pi_norm hd u
    let sgn : Bool := decide (0 ≤ u i₀)
    have hidx_lt : ∀ j : {j : Fin d // j ≠ i₀}, Nat.floor ((u j.1 + R₂) / h) < K := by
      intro j
      have hj_abs : |u j.1| ≤ R₂ := by
        have : ‖u j.1‖ ≤ ‖u‖ := norm_le_pi_norm u j.1
        simpa [Real.norm_eq_abs] using le_trans this hu_hi
      rw [abs_le] at hj_abs
      have hdiv_le : (u j.1 + R₂) / h ≤ 2 * R₂ / h :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hh_pos)
      exact Nat.lt_succ_of_le (Nat.floor_mono hdiv_le)
    let m : {j : Fin d // j ≠ i₀} → Fin K := fun j =>
      ⟨Nat.floor ((u j.1 + R₂) / h), hidx_lt j⟩
    have hu_dist : ‖u - uCell i₀ sgn m‖ ≤ h / 2 := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro j
      rw [Pi.sub_apply, Real.norm_eq_abs]
      by_cases hji : j = i₀
      · subst hji
        simp only [uCell, ↓reduceDIte]
        have hui₀ : R₁ ≤ |u j| ∧ |u j| ≤ R₂ := ⟨hi₀ ▸ hu_lo, hi₀ ▸ hu_hi⟩
        by_cases hnonneg : 0 ≤ u j
        · simp only [sgn, decide_eq_true hnonneg, ↓reduceIte, abs_le]
          rw [abs_of_nonneg hnonneg] at hui₀
          constructor <;> linarith
        · simp only [sgn, decide_eq_false hnonneg, Bool.false_eq_true, ↓reduceIte, abs_le]
          have hneg : u j < 0 := lt_of_not_ge hnonneg
          rw [abs_of_neg hneg] at hui₀
          constructor <;> linarith
      · simp only [uCell, hji, ↓reduceDIte, m]
        have hj_abs : |u j| ≤ R₂ := by
          have : ‖u j‖ ≤ ‖u‖ := norm_le_pi_norm u j
          simpa [Real.norm_eq_abs] using le_trans this hu_hi
        rw [abs_le] at hj_abs
        have hnn : 0 ≤ (u j + R₂) / h := div_nonneg (by linarith) (le_of_lt hh_pos)
        have hfl_le : ((Nat.floor ((u j + R₂) / h) : ℕ) : ℝ) * h ≤ u j + R₂ :=
          (le_div_iff₀ hh_pos).mp (Nat.floor_le hnn)
        have hfl_lt : u j + R₂ < (((Nat.floor ((u j + R₂) / h) : ℕ) : ℝ) + 1) * h :=
          (div_lt_iff₀ hh_pos).mp (Nat.lt_floor_add_one _)
        rw [abs_le]
        constructor <;> linarith
    have hx_dist : ‖siteToReal x - (v + radialMap P.ρ (uCell i₀ sgn m))‖ ≤ CF * h := by
      have hFu : radialMap P.ρ u = siteToReal x - v := hFFinv (siteToReal x - v)
      have heq : siteToReal x - (v + radialMap P.ρ (uCell i₀ sgn m)) =
          radialMap P.ρ u - radialMap P.ρ (uCell i₀ sgn m) := by
        rw [hFu]; abel
      rw [heq]
      calc ‖radialMap P.ρ u - radialMap P.ρ (uCell i₀ sgn m)‖
          ≤ CF * ‖u - uCell i₀ sgn m‖ := hFLip _ _
        _ ≤ CF * (h / 2) := mul_le_mul_of_nonneg_left hu_dist (by linarith)
        _ ≤ CF * h := by nlinarith
    simp only [cover, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨i₀, sgn, m, hmem_intBox _ x hx_dist⟩
  have hcard_nat : S.card ≤ 2 * d * K ^ (d - 1) * N_side ^ d := by
    calc S.card
        ≤ cover.card := Finset.card_le_card hsub
      _ ≤ ∑ i₀ : Fin d, ∑ sgn : Bool, ∑ m : ({j : Fin d // j ≠ i₀} → Fin K),
            (intBox (v + radialMap P.ρ (uCell i₀ sgn m))).card := by
          refine le_trans (Finset.card_biUnion_le) (Finset.sum_le_sum fun i₀ _ => ?_)
          refine le_trans (Finset.card_biUnion_le) (Finset.sum_le_sum fun sgn _ => ?_)
          exact Finset.card_biUnion_le
      _ = ∑ i₀ : Fin d, 2 * (K ^ (d - 1) * N_side ^ d) := by
          refine Finset.sum_congr rfl fun i₀ _ => ?_
          have hcard_sub : Fintype.card {j : Fin d // j ≠ i₀} = d - 1 := by
            rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
          simp [hintBox_card, Fintype.card_pi, hcard_sub]
      _ = 2 * d * K ^ (d - 1) * N_side ^ d := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
  have hK_real : (K : ℝ) ≤ (2 * R_out + h) / h := by
    have h1 : (K : ℝ) ≤ 2 * R_out / h + 1 := by
      simp only [K, R₂, Nat.cast_add, Nat.cast_one]
      linarith [Nat.floor_le (div_nonneg (by linarith : 0 ≤ 2 * R_out) (le_of_lt hh_pos))]
    have h2 : 2 * R_out / h + 1 = (2 * R_out + h) / h := by
      field_simp [ne_of_gt hh_pos]
    linarith
  have hN_real : (N_side : ℝ) ≤ (2 * CF + 2) * h := by
    have h1 : (N_side : ℝ) ≤ 2 * CF * h + 2 := by
      simp only [N_side, Nat.cast_add, Nat.cast_ofNat]
      linarith [Nat.floor_le (by positivity : 0 ≤ 2 * CF * h)]
    nlinarith
  have hcast : (S.card : ℝ) ≤ 2 * (d : ℝ) * ((K : ℝ) ^ (d - 1)) * ((N_side : ℝ) ^ d) := by
    exact_mod_cast hcard_nat
  have hpowK : (K : ℝ) ^ (d - 1) ≤ ((2 * R_out + h) / h) ^ (d - 1) :=
    pow_le_pow_left₀ (Nat.cast_nonneg K) hK_real (d - 1)
  have hpowN : (N_side : ℝ) ^ d ≤ ((2 * CF + 2) * h) ^ d :=
    pow_le_pow_left₀ (Nat.cast_nonneg N_side) hN_real d
  calc (S.card : ℝ)
      ≤ 2 * (d : ℝ) * ((K : ℝ) ^ (d - 1)) * ((N_side : ℝ) ^ d) := hcast
    _ ≤ 2 * (d : ℝ) * (((2 * R_out + h) / h) ^ (d - 1)) * (((2 * CF + 2) * h) ^ d) := by
        gcongr
    _ = 2 * (d : ℝ) * (2 * CF + 2) ^ d * (((2 * R_out + h) / h) ^ (d - 1) * h ^ d) := by
        rw [mul_pow]; ring
    _ = 2 * (d : ℝ) * (2 * CF + 2) ^ d * (2 * R_out + h) ^ (d - 1) * h := by
        have hsplit : h ^ d = h ^ (d - 1) * h := by
          conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_add, pow_one]
        rw [div_pow, hsplit]
        have hhpow : h ^ (d - 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hh_pos)
        field_simp [hhpow]

/-- Volume and boundary tube counts for Lipschitz-radial lattice samples (Section 1.1 & Lemma 2.2). -/
theorem latticeCells_volume_and_collar_bounds {d : ℕ} (hd : 2 ≤ d) (r0 : ℕ) (hr0 : 1 ≤ r0)
    (P : RadialProfile d) (w : ℕ → ℝ)
    (hw : w = defaultCollarWidth d ∨ (d = 2 ∧ w = planarCollarWidth)) :
    (∃ c1 c2 : ℝ, 0 < c1 ∧ 0 < c2 ∧ ∀ᶠ L : ℕ in atTop,
      c1 * (L : ℝ) ^ d ≤ ((latticeCells P L).card : ℝ) ∧
      ((latticeCells P L).card : ℝ) ≤ c2 * (L : ℝ) ^ d) ∧
    (∃ C_B : ℝ, 0 < C_B ∧ ∀ᶠ L : ℕ in atTop,
      ((collarCells P r0 w L).card : ℝ) ≤ C_B * w L * (L : ℝ) ^ (d - 1)) ∧
    (∃ C_S : ℝ, 0 < C_S ∧ ∀ᶠ L : ℕ in atTop,
      (((latticeCells P L) \ (coreCells P w L)).card : ℝ) ≤ C_S * w L * (L : ℝ) ^ (d - 1)) ∧
    (∃ C_strip : ℝ, 0 < C_strip ∧ ∀ᶠ L : ℕ in atTop,
      ((holeStrip P r0 w L).card : ℝ) ≤ C_strip * (L : ℝ) ^ (d - 1)) := by
  obtain ⟨hCF1, _, _, _, hFinvLip⟩ := profileLipConst_props P
  set CF := profileLipConst P
  have hd1 : 1 ≤ d := by omega
  have hr0_real : (1 : ℝ) ≤ (r0 : ℝ) := by exact_mod_cast hr0
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Volume bounds c1 * L^d ≤ |Λ_L| ≤ c2 * L^d
    have hm_pos : 0 < P.m := P.hm
    have hM_pos : 0 < P.M := lt_of_lt_of_le P.hm P.hM
    refine ⟨(P.m / 2) ^ d, (2 * (P.M + ‖P.c‖) + 8) ^ d, by positivity, by positivity, ?_⟩
    rw [Filter.eventually_atTop]
    refine ⟨Nat.ceil (2 / P.m) + 2, fun L hL => ⟨?_, ?_⟩⟩
    · -- Lower bound via inner cube of half-width r = P.m * L ≥ 2
      have hL_ge1 : 1 ≤ L := by omega
      have hL_real : (2 / P.m : ℝ) ≤ (L : ℝ) := by
        calc (2 / P.m : ℝ) ≤ (Nat.ceil (2 / P.m) : ℝ) := Nat.le_ceil _
          _ ≤ (L : ℝ) := by exact_mod_cast (by omega : Nat.ceil (2 / P.m) ≤ L)
      have hr_ge2 : 2 ≤ P.m * (L : ℝ) := by
        have := (div_le_iff₀ hm_pos).mp hL_real
        linarith
      set r : ℝ := P.m * (L : ℝ)
      set k : ℕ := Nat.floor r
      have hk_real : r / 2 ≤ (k : ℝ) := by
        have hlt := Nat.lt_floor_add_one r
        linarith
      let lo : Fin d → ℤ := fun i => Int.floor ((L : ℝ) * P.c i - r / 2) + 1
      let innerBox : Finset (Fin d → ℤ) :=
        Fintype.piFinset (fun i : Fin d => Finset.Ico (lo i) (lo i + (k : ℤ)))
      have hinner_sub : innerBox ⊆ latticeCells P L := by
        intro x hx
        rw [mem_latticeCells_iff]
        simp only [innerBox, Fintype.mem_piFinset, Finset.mem_Ico] at hx
        have hnorm_lt : ‖siteToReal x - (L : ℝ) • P.c‖ < P.m * (L : ℝ) := by
          rw [pi_norm_lt_iff (by linarith : 0 < P.m * (L : ℝ))]
          intro i
          obtain ⟨hxi_lo, hxi_hi⟩ := hx i
          have hlo_gt : (L : ℝ) * P.c i - r / 2 < (lo i : ℝ) := by
            simp only [lo, Int.cast_add, Int.cast_one]
            exact Int.lt_floor_add_one _
          have hlo_le : (lo i : ℝ) ≤ (L : ℝ) * P.c i - r / 2 + 1 := by
            simp only [lo, Int.cast_add, Int.cast_one]
            linarith [Int.floor_le ((L : ℝ) * P.c i - r / 2)]
          have hk_le : (k : ℝ) ≤ r := Nat.floor_le (by linarith)
          have hxi_lo_r : (lo i : ℝ) ≤ (x i : ℝ) := by exact_mod_cast hxi_lo
          have hxi_hi_r : (x i : ℝ) ≤ (lo i : ℝ) + (k : ℝ) - 1 := by
            have : x i ≤ lo i + (k : ℤ) - 1 := by omega
            exact_mod_cast this
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, siteToReal, Real.norm_eq_abs, abs_lt]
          constructor <;> linarith
        calc ‖radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)‖
            ≤ ‖siteToReal x - (L : ℝ) • P.c‖ / P.m := (norm_radialMapInv_bounds P _).2
          _ < (P.m * (L : ℝ)) / P.m := div_lt_div_of_pos_right hnorm_lt hm_pos
          _ = (L : ℝ) := mul_div_cancel_left₀ _ (ne_of_gt hm_pos)
      have hinner_card : innerBox.card = k ^ d := by
        simp [innerBox, Fintype.card_piFinset, Int.card_Ico]
      have hcard_le : (k : ℝ) ^ d ≤ ((latticeCells P L).card : ℝ) := by
        rw [← Nat.cast_pow, ← hinner_card]
        exact_mod_cast Finset.card_le_card hinner_sub
      have hbase : (P.m / 2) * (L : ℝ) ≤ (k : ℝ) := by
        have : (P.m / 2) * (L : ℝ) = r / 2 := by simp [r]; ring
        linarith
      calc (P.m / 2) ^ d * (L : ℝ) ^ d
          = ((P.m / 2) * (L : ℝ)) ^ d := (mul_pow _ _ _).symm
        _ ≤ (k : ℝ) ^ d := pow_le_pow_left₀ (by positivity) hbase d
        _ ≤ ((latticeCells P L).card : ℝ) := hcard_le
    · -- Upper bound from ambient Finset.Icc (-R) R box
      have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
      set R : ℤ := Int.ceil ((P.M + ‖P.c‖) * (L : ℝ)) + 2
      have hR_nonneg : 0 ≤ R := by
        have : (0 : ℝ) ≤ (P.M + ‖P.c‖) * (L : ℝ) := by positivity
        have h0 : (0 : ℤ) ≤ Int.ceil ((P.M + ‖P.c‖) * (L : ℝ)) := Int.ceil_nonneg this
        omega
      have hsub : latticeCells P L ⊆
          Fintype.piFinset (fun _ : Fin d => Finset.Icc (-R) R) := Finset.filter_subset _ _
      have hcard_amb : ((Fintype.piFinset (fun _ : Fin d => Finset.Icc (-R) R)).card : ℝ) ≤
          ((2 * (P.M + ‖P.c‖) + 8) * (L : ℝ)) ^ d := by
        rw [Fintype.card_piFinset]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
        apply pow_le_pow_left₀ (Nat.cast_nonneg _)
        have hIcc : ((Finset.Icc (-R) R).card : ℤ) = 2 * R + 1 := by
          rw [Int.card_Icc]
          have : R + 1 - (-R) = 2 * R + 1 := by ring
          rw [this, Int.toNat_of_nonneg (by omega)]
        have hIcc_r : ((Finset.Icc (-R) R).card : ℝ) = 2 * (R : ℝ) + 1 := by
          exact_mod_cast hIcc
        have hR_le : (R : ℝ) ≤ (P.M + ‖P.c‖) * (L : ℝ) + 3 := by
          have := Int.ceil_lt_add_one ((P.M + ‖P.c‖) * (L : ℝ))
          have hR_eq : (R : ℝ) = (Int.ceil ((P.M + ‖P.c‖) * (L : ℝ)) : ℝ) + 2 := by
            push_cast [R]; ring
          linarith
        rw [hIcc_r]
        nlinarith
      calc ((latticeCells P L).card : ℝ)
          ≤ ((Fintype.piFinset (fun _ : Fin d => Finset.Icc (-R) R)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ ≤ ((2 * (P.M + ‖P.c‖) + 8) * (L : ℝ)) ^ d := hcard_amb
        _ = (2 * (P.M + ‖P.c‖) + 8) ^ d * (L : ℝ) ^ d := mul_pow _ _ _
  · -- 2. Collar bound |B_L| ≤ C_B * w L * L^{d-1}
    set C_B : ℝ :=
      2 * (d : ℝ) * (2 * CF + 2) ^ d * (3 + 2 * CF * (r0 : ℝ)) ^ (d - 1) * (1 + 2 * CF * (r0 : ℝ))
    refine ⟨C_B, by positivity, ?_⟩
    rw [Filter.eventually_atTop]
    refine ⟨1, fun L hL => ?_⟩
    obtain ⟨hw1, hwL⟩ := collarWidth_bounds hd hw hL
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    set h : ℝ := w L + 2 * CF * (r0 : ℝ)
    have hh1 : 1 ≤ h := by
      have : 0 ≤ 2 * CF * (r0 : ℝ) := by positivity
      linarith
    have hshell : ∀ x ∈ collarCells P r0 w L,
        (L : ℝ) - h ≤ ‖radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)‖ ∧
        ‖radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)‖ ≤ (L : ℝ) := by
      intro x hx
      simp only [collarCells, Finset.mem_filter] at hx
      obtain ⟨hxΛ, hcase⟩ := hx
      have hhi : ‖radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)‖ ≤ (L : ℝ) :=
        le_of_lt ((mem_latticeCells_iff P L x).mp hxΛ)
      refine ⟨?_, hhi⟩
      rcases hcase with hxnotA | ⟨δ, hδ, hxδnotA⟩
      · rw [mem_coreCells_iff P (by linarith)] at hxnotA
        have hxnotA' := not_lt.mp hxnotA
        have : 0 ≤ 2 * CF * (r0 : ℝ) := by positivity
        linarith
      · rw [mem_coreCells_iff P (by linarith)] at hxδnotA
        have hxδnotA' := not_lt.mp hxδnotA
        have hδ_norm : ‖siteToReal δ‖ ≤ 2 * (r0 : ℝ) := by
          rw [pi_norm_le_iff_of_nonneg (by positivity)]
          intro j
          simp only [Fintype.mem_piFinset, Finset.mem_Icc] at hδ
          obtain ⟨h1, h2⟩ := hδ j
          change |(δ j : ℝ)| ≤ 2 * (r0 : ℝ)
          rw [abs_le]
          have h1' : (( -((2 * r0 : ℕ) : ℤ) : ℤ) : ℝ) ≤ (δ j : ℝ) := Int.cast_le.mpr h1
          have h2' : (δ j : ℝ) ≤ (((2 * r0 : ℕ) : ℤ) : ℝ) := Int.cast_le.mpr h2
          push_cast at h1' h2'
          exact ⟨h1', h2'⟩
        have hlip : ‖radialMapInv P.ρ (siteToReal (x + δ) - (L : ℝ) • P.c)‖ -
            ‖radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)‖ ≤ 2 * CF * (r0 : ℝ) := by
          have hsub_eq : (siteToReal (x + δ) - (L : ℝ) • P.c) - (siteToReal x - (L : ℝ) • P.c) =
              siteToReal δ := by
            ext j; simp [siteToReal]
          calc ‖radialMapInv P.ρ (siteToReal (x + δ) - (L : ℝ) • P.c)‖ -
                ‖radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)‖
              ≤ ‖radialMapInv P.ρ (siteToReal (x + δ) - (L : ℝ) • P.c) -
                  radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)‖ := norm_sub_norm_le _ _
            _ ≤ CF * ‖(siteToReal (x + δ) - (L : ℝ) • P.c) - (siteToReal x - (L : ℝ) • P.c)‖ :=
                hFinvLip _ _
            _ = CF * ‖siteToReal δ‖ := by rw [hsub_eq]
            _ ≤ CF * (2 * (r0 : ℝ)) := mul_le_mul_of_nonneg_left hδ_norm (by linarith)
            _ = 2 * CF * (r0 : ℝ) := by ring
        linarith
    have hcard := card_radialShell_le hd1 P ((L : ℝ) • P.c) (Nat.cast_nonneg L) hh1
      (collarCells P r0 w L) hshell
    have h2R : 2 * (L : ℝ) + h ≤ (3 + 2 * CF * (r0 : ℝ)) * (L : ℝ) := by
      have : 2 * CF * (r0 : ℝ) ≤ 2 * CF * (r0 : ℝ) * (L : ℝ) :=
        le_mul_of_one_le_right (by positivity) hL1
      linarith
    have hh_le : h ≤ (1 + 2 * CF * (r0 : ℝ)) * w L := by
      have : 2 * CF * (r0 : ℝ) ≤ 2 * CF * (r0 : ℝ) * w L :=
        le_mul_of_one_le_right (by positivity) hw1
      linarith
    calc ((collarCells P r0 w L).card : ℝ)
        ≤ 2 * (d : ℝ) * (2 * CF + 2) ^ d * (2 * (L : ℝ) + h) ^ (d - 1) * h := hcard
      _ ≤ 2 * (d : ℝ) * (2 * CF + 2) ^ d *
            ((3 + 2 * CF * (r0 : ℝ)) * (L : ℝ)) ^ (d - 1) * ((1 + 2 * CF * (r0 : ℝ)) * w L) := by
          gcongr
      _ = C_B * w L * (L : ℝ) ^ (d - 1) := by
          rw [mul_pow]; simp only [C_B]; ring
  · -- 3. Outer shell |Λ_L \ A_L| ≤ C_S * w L * L^{d-1}
    set C_S : ℝ := 2 * (d : ℝ) * (2 * CF + 2) ^ d * (3 : ℝ) ^ (d - 1)
    refine ⟨C_S, by positivity, ?_⟩
    rw [Filter.eventually_atTop]
    refine ⟨1, fun L hL => ?_⟩
    obtain ⟨hw1, hwL⟩ := collarWidth_bounds hd hw hL
    have hshell : ∀ x ∈ (latticeCells P L) \ (coreCells P w L),
        (L : ℝ) - w L ≤ ‖radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)‖ ∧
        ‖radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)‖ ≤ (L : ℝ) := by
      intro x hx
      rw [Finset.mem_sdiff, mem_latticeCells_iff, mem_coreCells_iff P (by linarith)] at hx
      exact ⟨not_lt.mp hx.2, le_of_lt hx.1⟩
    have hcard := card_radialShell_le hd1 P ((L : ℝ) • P.c) (Nat.cast_nonneg L) hw1 _ hshell
    have h2R : 2 * (L : ℝ) + w L ≤ 3 * (L : ℝ) := by linarith
    calc (((latticeCells P L) \ (coreCells P w L)).card : ℝ)
        ≤ 2 * (d : ℝ) * (2 * CF + 2) ^ d * (2 * (L : ℝ) + w L) ^ (d - 1) * w L := hcard
      _ ≤ 2 * (d : ℝ) * (2 * CF + 2) ^ d * (3 * (L : ℝ)) ^ (d - 1) * w L := by gcongr
      _ = C_S * w L * (L : ℝ) ^ (d - 1) := by
          rw [mul_pow]; simp only [C_S]; ring
  · -- 4. Hole strip |holeStrip| ≤ C_strip * L^{d-1}
    set C_strip : ℝ :=
      2 * (d : ℝ) * (2 * CF + 2) ^ d * (2 + CF * (r0 : ℝ)) ^ (d - 1) * (CF * (r0 : ℝ))
    refine ⟨C_strip, by positivity, ?_⟩
    rw [Filter.eventually_atTop]
    refine ⟨1, fun L hL => ?_⟩
    obtain ⟨hw1, hwL⟩ := collarWidth_bounds hd hw hL
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    set R_out : ℝ := (L : ℝ) - w L
    set h : ℝ := CF * (r0 : ℝ)
    have hR_nn : 0 ≤ R_out := by linarith
    have hh1 : 1 ≤ h := one_le_mul_of_one_le_of_one_le hCF1 hr0_real
    have hshell : ∀ x ∈ holeStrip P r0 w L,
        R_out - h ≤ ‖radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)‖ ∧
        ‖radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)‖ ≤ R_out := by
      intro x hx
      simp only [holeStrip, Finset.mem_filter] at hx
      obtain ⟨hxA, δ, hδ, hxδnotA⟩ := hx
      have hhi : ‖radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)‖ ≤ R_out :=
        le_of_lt ((mem_coreCells_iff P (by linarith) x).mp hxA)
      rw [mem_coreCells_iff P (by linarith)] at hxδnotA
      have hxδnotA' := not_lt.mp hxδnotA
      have hδ_norm : ‖siteToReal δ‖ ≤ (r0 : ℝ) := by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro j
        simp only [Fintype.mem_piFinset, Finset.mem_Icc] at hδ
        obtain ⟨h1, h2⟩ := hδ j
        change |(δ j : ℝ)| ≤ (r0 : ℝ)
        rw [abs_le]
        have h1' : ((-((r0 : ℕ) : ℤ) : ℤ) : ℝ) ≤ (δ j : ℝ) := Int.cast_le.mpr h1
        have h2' : (δ j : ℝ) ≤ (((r0 : ℕ) : ℤ) : ℝ) := Int.cast_le.mpr h2
        push_cast at h1' h2'
        exact ⟨h1', h2'⟩
      have hlip : ‖radialMapInv P.ρ (siteToReal (x + δ) - (L : ℝ) • P.c)‖ -
          ‖radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)‖ ≤ h := by
        have hsub_eq : (siteToReal (x + δ) - (L : ℝ) • P.c) - (siteToReal x - (L : ℝ) • P.c) =
            siteToReal δ := by
          ext j; simp [siteToReal]
        calc ‖radialMapInv P.ρ (siteToReal (x + δ) - (L : ℝ) • P.c)‖ -
              ‖radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)‖
            ≤ ‖radialMapInv P.ρ (siteToReal (x + δ) - (L : ℝ) • P.c) -
                radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)‖ := norm_sub_norm_le _ _
          _ ≤ CF * ‖(siteToReal (x + δ) - (L : ℝ) • P.c) - (siteToReal x - (L : ℝ) • P.c)‖ :=
              hFinvLip _ _
          _ = CF * ‖siteToReal δ‖ := by rw [hsub_eq]
          _ ≤ CF * (r0 : ℝ) := mul_le_mul_of_nonneg_left hδ_norm (by linarith)
      exact ⟨by linarith, hhi⟩
    have hcard := card_radialShell_le hd1 P ((L : ℝ) • P.c) hR_nn hh1 (holeStrip P r0 w L) hshell
    have h2R : 2 * R_out + h ≤ (2 + CF * (r0 : ℝ)) * (L : ℝ) := by
      have : CF * (r0 : ℝ) ≤ CF * (r0 : ℝ) * (L : ℝ) :=
        le_mul_of_one_le_right (by positivity) hL1
      linarith
    calc ((holeStrip P r0 w L).card : ℝ)
        ≤ 2 * (d : ℝ) * (2 * CF + 2) ^ d * (2 * R_out + h) ^ (d - 1) * h := hcard
      _ ≤ 2 * (d : ℝ) * (2 * CF + 2) ^ d * ((2 + CF * (r0 : ℝ)) * (L : ℝ)) ^ (d - 1) * h := by
          gcongr
      _ = C_strip * (L : ℝ) ^ (d - 1) := by
          rw [mul_pow]; simp only [C_strip, h]; ring

/-- Internal alias for the periodic twisted block-Toeplitz cube matrix (used in both Lemma 2.2
and the twisted torus theorem before `twistedPeriodicMatrix` is publicly declared). -/
private def periodicCubeMatrix {d b : ℕ} (H : Symbol d b) (E : ℂ) (m' : ℕ)
    (u α : Fin d → ℝ) :
    Matrix ((Fin d → Fin m') × Fin b) ((Fin d → Fin m') × Fin b) ℂ :=
  Matrix.of fun p q =>
    (∑ k ∈ H.support,
      if ∀ j : Fin d, (((p.1 j : ℤ) - (q.1 j : ℤ) - k j) : ℤ) % (m' : ℤ) = 0 then
        let wrap : Fin d → ℤ := fun i => ((p.1 i : ℤ) - (q.1 i : ℤ) - k i) / (m' : ℤ)
        Complex.exp (∑ j : Fin d,
          (((k j : ℤ) : ℂ) * (u j : ℂ) + Complex.I * ((wrap j : ℤ) : ℂ) * (α j : ℂ))) * H k p.2 q.2
      else 0) - (if p = q then E else 0)

/-! ### Singular-Value Bounds, Periodic Torus DFT, Twist Averaging & Clipped-Log Ronkin Excess -/

/-- Schur row/column `ℓ¹` bound on singular values of a complex matrix. -/
private lemma singularValues_le_of_row_col_sum {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (M : Matrix m n ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ i : m, ∑ j : n, ‖M i j‖ ≤ B)
    (hcol : ∀ j : n, ∑ i : m, ‖M i j‖ ≤ B) :
    ∀ k : ℕ, (Matrix.toEuclideanLin M).singularValues k ≤ B := by
  intro k
  set T := Matrix.toEuclideanLin M
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ n) = Fintype.card n := finrank_euclideanSpace
  by_cases hk : Fintype.card n ≤ k
  · rw [T.singularValues_of_finrank_le (hfin ▸ hk)]
    exact hB
  · have hk_lt : k < Fintype.card n := lt_of_not_ge hk
    have hne : Nonempty n := Fintype.card_pos_iff.mp (by omega)
    have heig := T.hasEigenvalue_adjoint_comp_self_sq_singularValues (hfin ▸ hk_lt)
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot heig
    rw [Module.End.mem_eigenspace_iff] at hv_mem
    obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image Finset.univ (fun j : n => ‖v.ofLp j‖)
      Finset.univ_nonempty
    have hv_j₀_pos : 0 < ‖v.ofLp j₀‖ := by
      by_contra hnot
      have hzero_max : ‖v.ofLp j₀‖ ≤ 0 := not_lt.mp hnot
      apply hv_ne
      ext j
      have hj : ‖v.ofLp j‖ ≤ 0 := le_trans (hj₀_max j (Finset.mem_univ j)) hzero_max
      exact norm_le_zero_iff.mp hj
    have hadj_apply : ((LinearMap.adjoint T) (T v)).ofLp j₀ =
        ((Mᴴ *ᵥ (M *ᵥ v.ofLp)) j₀) := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      rfl
    have heig_j₀ : (Mᴴ *ᵥ (M *ᵥ v.ofLp)) j₀ = ((T.singularValues k ^ 2 : ℝ) : ℂ) * v.ofLp j₀ := by
      have h1 := congrArg (fun w : EuclideanSpace ℂ n => w.ofLp j₀) hv_mem
      simp only [LinearMap.comp_apply, PiLp.smul_apply, smul_eq_mul] at h1
      rw [← hadj_apply, h1]
      push_cast; rfl
    have hnorm_lhs : (T.singularValues k ^ 2) * ‖v.ofLp j₀‖ =
        ‖(Mᴴ *ᵥ (M *ᵥ v.ofLp)) j₀‖ := by
      rw [heig_j₀, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg (T.singularValues k))]
    have hnorm_rhs : ‖(Mᴴ *ᵥ (M *ᵥ v.ofLp)) j₀‖ ≤ B ^ 2 * ‖v.ofLp j₀‖ := by
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
      calc ‖∑ i : m, star (M i j₀) * ∑ j : n, M i j * v.ofLp j‖
          ≤ ∑ i : m, ‖star (M i j₀) * ∑ j : n, M i j * v.ofLp j‖ := norm_sum_le _ _
        _ ≤ ∑ i : m, ‖M i j₀‖ * (B * ‖v.ofLp j₀‖) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [norm_mul, norm_star]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            calc ‖∑ j : n, M i j * v.ofLp j‖
                ≤ ∑ j : n, ‖M i j * v.ofLp j‖ := norm_sum_le _ _
              _ ≤ ∑ j : n, ‖M i j‖ * ‖v.ofLp j₀‖ := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  rw [norm_mul]
                  exact mul_le_mul_of_nonneg_left (hj₀_max j (Finset.mem_univ j)) (norm_nonneg _)
              _ = (∑ j : n, ‖M i j‖) * ‖v.ofLp j₀‖ := (Finset.sum_mul _ _ _).symm
              _ ≤ B * ‖v.ofLp j₀‖ :=
                  mul_le_mul_of_nonneg_right (hrow i) (le_of_lt hv_j₀_pos)
        _ = (∑ i : m, ‖M i j₀‖) * (B * ‖v.ofLp j₀‖) := (Finset.sum_mul _ _ _).symm
        _ ≤ B * (B * ‖v.ofLp j₀‖) :=
            mul_le_mul_of_nonneg_right (hcol j₀) (mul_nonneg hB (le_of_lt hv_j₀_pos))
        _ = B ^ 2 * ‖v.ofLp j₀‖ := by ring
    have hsq_le : T.singularValues k ^ 2 ≤ B ^ 2 :=
      le_of_mul_le_mul_right (hnorm_lhs ▸ hnorm_rhs) hv_j₀_pos
    nlinarith [T.singularValues_nonneg k]

private lemma eigenvalues_congr_symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {f₁ f₂ : E →ₗ[ℂ] E} (h : f₁ = f₂)
    (hs₁ : f₁.IsSymmetric) (hs₂ : f₂.IsSymmetric) {n : ℕ} (hn : Module.finrank ℂ E = n) :
    hs₁.eigenvalues hn = hs₂.eigenvalues hn := by
  subst h; rfl

/-- Sum of `clipLog Q` over the singular values of a square matrix `W` expressed via the
roots of `(Wᴴ * W).charpoly` (hence invariant under unitary similarity and additive on blocks). -/
private lemma sum_clipLog_singularValues_eq_charpoly_roots {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℂ) (Q : ℝ) :
    (∑ j ∈ Finset.range (Fintype.card ι),
      AmoebaRonkin.Foundations.WeylSingularValues.clipLog Q
        ((Matrix.toEuclideanLin W).singularValues j)) =
    ((Wᴴ * W).charpoly.roots.map
      (fun z : ℂ =>
        AmoebaRonkin.Foundations.WeylSingularValues.clipLog Q (Real.sqrt z.re))).sum := by
  have hHerm : (Wᴴ * W).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hEqLin : LinearMap.adjoint (Matrix.toEuclideanLin W) ∘ₗ Matrix.toEuclideanLin W =
      Matrix.toEuclideanLin (Wᴴ * W) := by
    ext v j
    rw [LinearMap.comp_apply, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have heig_eq : (Matrix.toEuclideanLin W).isSymmetric_adjoint_comp_self.eigenvalues
      finrank_euclideanSpace = hHerm.eigenvalues₀ :=
    eigenvalues_congr_symm hEqLin _ _ finrank_euclideanSpace
  rw [hHerm.roots_charpoly_eq_eigenvalues₀, Multiset.map_map, ← Fin.sum_univ_eq_sum_range]
  change (∑ i : Fin (Fintype.card ι), _) =
    (Multiset.map _ Finset.univ.val).sum
  rw [← Finset.sum_map_val]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(Matrix.toEuclideanLin W).singularValues_fin finrank_euclideanSpace i, heig_eq]
  simp

/-- Pointwise upper bound on the `b` clipped log singular values of a `b × b` matrix `W`:
`∑_{l < b} clipLog Q (σ_l(W)) ≤ log (max (M_op^{b-1} e^{-Q}) ‖W.det‖)`. -/
private lemma sum_clipLog_le_log_max_det {b : ℕ} (hb : 1 ≤ b) (W : Matrix (Fin b) (Fin b) ℂ)
    {Q M_op : ℝ} (hQ : 0 ≤ Q) (hM : 1 ≤ M_op)
    (hW : ∀ l : ℕ, (Matrix.toEuclideanLin W).singularValues l ≤ M_op) :
    (∑ l ∈ Finset.range b,
      AmoebaRonkin.Foundations.WeylSingularValues.clipLog Q
        ((Matrix.toEuclideanLin W).singularValues l)) ≤
    Real.log (max (M_op ^ (b - 1) * Real.exp (-Q)) ‖W.det‖) := by
  set σ : ℕ → ℝ := fun l => (Matrix.toEuclideanLin W).singularValues l
  set s₀ : ℝ := M_op ^ (b - 1) * Real.exp (-Q)
  have hM_pos : 0 < M_op := lt_of_lt_of_le zero_lt_one hM
  have hs₀_pos : 0 < s₀ := by positivity
  have hlog_s₀ : Real.log s₀ = ((b - 1 : ℕ) : ℝ) * Real.log M_op - Q := by
    simp only [s₀]
    rw [Real.log_mul (pow_ne_zero _ (ne_of_gt hM_pos)) (Real.exp_ne_zero _),
      Real.log_pow, Real.log_exp]
    ring
  let S_small : Finset ℕ := (Finset.range b).filter (fun l => σ l ≤ Real.exp (-Q))
  by_cases hEmpty : S_small = ∅
  · have hlarge : ∀ l ∈ Finset.range b, Real.exp (-Q) < σ l := by
      intro l hl
      by_contra hle
      have hmem : l ∈ S_small := Finset.mem_filter.mpr ⟨hl, not_lt.mp hle⟩
      rw [hEmpty] at hmem
      exact Finset.notMem_empty l hmem
    have hclip_eq : ∀ l ∈ Finset.range b,
        AmoebaRonkin.Foundations.WeylSingularValues.clipLog Q (σ l) = Real.log (σ l) := by
      intro l hl
      have hlt := hlarge l hl
      have hpos : 0 < σ l := lt_trans (Real.exp_pos _) hlt
      have hlog_gt : -Q < Real.log (σ l) := by
        rw [← Real.log_exp (-Q)]
        exact Real.log_lt_log (Real.exp_pos _) hlt
      simp only [AmoebaRonkin.Foundations.WeylSingularValues.clipLog, not_le.mpr hpos, ↓reduceIte]
      exact max_eq_right (le_of_lt hlog_gt)
    have hprod_pos : 0 < ∏ l ∈ Finset.range b, σ l :=
      Finset.prod_pos fun l hl => lt_trans (Real.exp_pos _) (hlarge l hl)
    have hdet_eq : ‖W.det‖ = ∏ l ∈ Finset.range b, σ l := by
      simpa [σ] using AmoebaRonkin.Foundations.WeylSingularValues.norm_det_eq_prod_singularValues W
    rw [Finset.sum_congr rfl hclip_eq, ← Real.log_prod (fun l hl =>
      ne_of_gt (lt_trans (Real.exp_pos _) (hlarge l hl))), ← hdet_eq]
    exact Real.log_le_log (hdet_eq ▸ hprod_pos) (le_max_right _ _)
  · obtain ⟨l₀, hl₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
    have hr_pos : 1 ≤ S_small.card := Finset.one_le_card.mpr ⟨l₀, hl₀⟩
    have hr_le : S_small.card ≤ b := by
      calc S_small.card ≤ (Finset.range b).card := Finset.card_filter_le _ _
        _ = b := Finset.card_range b
    have hsmall_val : ∀ l ∈ S_small,
        AmoebaRonkin.Foundations.WeylSingularValues.clipLog Q (σ l) = -Q := by
      intro l hl
      have hle : σ l ≤ Real.exp (-Q) := (Finset.mem_filter.mp hl).2
      simp only [AmoebaRonkin.Foundations.WeylSingularValues.clipLog]
      split_ifs with h0
      · rfl
      · have hpos : 0 < σ l := lt_of_not_ge h0
        have hlog_le : Real.log (σ l) ≤ -Q := by
          calc Real.log (σ l) ≤ Real.log (Real.exp (-Q)) := Real.log_le_log hpos hle
            _ = -Q := Real.log_exp _
        exact max_eq_left hlog_le
    have hcompl_val : ∀ l ∈ (Finset.range b) \ S_small,
        AmoebaRonkin.Foundations.WeylSingularValues.clipLog Q (σ l) ≤ Real.log M_op := by
      intro l hl
      rw [Finset.mem_sdiff, Finset.mem_filter] at hl
      have hgt : Real.exp (-Q) < σ l := lt_of_not_ge fun h => hl.2 ⟨hl.1, h⟩
      have hpos : 0 < σ l := lt_trans (Real.exp_pos _) hgt
      have hlogM_nn : 0 ≤ Real.log M_op := Real.log_nonneg hM
      simp only [AmoebaRonkin.Foundations.WeylSingularValues.clipLog, not_le.mpr hpos, ↓reduceIte]
      exact max_le (by linarith) (Real.log_le_log hpos (hW l))
    have hsplit : (∑ l ∈ Finset.range b,
        AmoebaRonkin.Foundations.WeylSingularValues.clipLog Q (σ l)) =
      (∑ l ∈ S_small, AmoebaRonkin.Foundations.WeylSingularValues.clipLog Q (σ l)) +
      (∑ l ∈ (Finset.range b) \ S_small,
        AmoebaRonkin.Foundations.WeylSingularValues.clipLog Q (σ l)) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    have hcard_sdiff : ((Finset.range b) \ S_small).card = b - S_small.card := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_range]
    rw [hsplit]
    have hsum1 : (∑ l ∈ S_small,
        AmoebaRonkin.Foundations.WeylSingularValues.clipLog Q (σ l)) =
        (S_small.card : ℝ) * (-Q) := by
      rw [Finset.sum_congr rfl hsmall_val, Finset.sum_const, nsmul_eq_mul]
    have hsum2 : (∑ l ∈ (Finset.range b) \ S_small,
        AmoebaRonkin.Foundations.WeylSingularValues.clipLog Q (σ l)) ≤
        ((b - S_small.card : ℕ) : ℝ) * Real.log M_op := by
      calc (∑ l ∈ (Finset.range b) \ S_small,
              AmoebaRonkin.Foundations.WeylSingularValues.clipLog Q (σ l))
          ≤ ∑ _l ∈ (Finset.range b) \ S_small, Real.log M_op :=
            Finset.sum_le_sum hcompl_val
        _ = ((b - S_small.card : ℕ) : ℝ) * Real.log M_op := by
            rw [Finset.sum_const, hcard_sdiff, nsmul_eq_mul]
    have hlogM_nn : 0 ≤ Real.log M_op := Real.log_nonneg hM
    have halg : (S_small.card : ℝ) * (-Q) + ((b - S_small.card : ℕ) : ℝ) * Real.log M_op ≤
        ((b - 1 : ℕ) : ℝ) * Real.log M_op - Q := by
      rw [Nat.cast_sub hr_le, Nat.cast_sub hb, Nat.cast_one]
      have hr1 : (1 : ℝ) ≤ (S_small.card : ℝ) := by exact_mod_cast hr_pos
      nlinarith
    calc (∑ l ∈ S_small, AmoebaRonkin.Foundations.WeylSingularValues.clipLog Q (σ l)) +
          (∑ l ∈ (Finset.range b) \ S_small,
            AmoebaRonkin.Foundations.WeylSingularValues.clipLog Q (σ l))
        ≤ (S_small.card : ℝ) * (-Q) + ((b - S_small.card : ℕ) : ℝ) * Real.log M_op := by
          linarith
      _ ≤ ((b - 1 : ℕ) : ℝ) * Real.log M_op - Q := halg
      _ = Real.log s₀ := hlog_s₀.symm
      _ ≤ Real.log (max s₀ ‖W.det‖) := Real.log_le_log hs₀_pos (le_max_left _ _)

/-- Frequency mode `(β_j + 2 π ξ_j) / m'` on `(Fin d → Fin m')` corresponding to twist `α = -β`. -/
private def torusMode {d : ℕ} (m' : ℕ) (β : Fin d → ℝ) (ξ : Fin d → Fin m') : Fin d → ℝ :=
  fun j => (β j + 2 * Real.pi * ((ξ j : ℕ) : ℝ)) / (m' : ℝ)

/-- Unitary `d`-dimensional discrete Fourier transform matrix on `Fin b × (Fin d → Fin m')`. -/
private def periodicDFTMatrix {d b : ℕ} (m' : ℕ) (β : Fin d → ℝ) :
    Matrix (Fin b × (Fin d → Fin m')) (Fin b × (Fin d → Fin m')) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 then
      (((Real.sqrt (m' : ℝ)) ^ d : ℝ) : ℂ)⁻¹ *
        Complex.exp (((-(∑ j : Fin d, ((p.2 j : ℕ) : ℝ) * torusMode m' β q.2 j) : ℝ) : ℂ) *
          Complex.I)
    else 0

private lemma geom_sum_root_of_unity {m' : ℕ} (hm' : 0 < m') (a c : Fin m') :
    (∑ t : Fin m',
      (Complex.exp (((2 * Real.pi * (((a : ℕ) : ℝ) - ((c : ℕ) : ℝ)) / (m' : ℝ) : ℝ) : ℂ) *
        Complex.I)) ^ (t : ℕ)) =
    if a = c then (m' : ℂ) else 0 := by
  set ζ : ℂ := Complex.exp
    (((2 * Real.pi * (((a : ℕ) : ℝ) - ((c : ℕ) : ℝ)) / (m' : ℝ) : ℝ) : ℂ) * Complex.I)
  by_cases hac : a = c
  · subst hac
    simp [ζ]
  · simp only [hac, ↓reduceIte]
    have hm'_ne : (m' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow : ζ ^ m' = 1 := by
      simp only [ζ, ← Complex.exp_nat_mul]
      have hexp_eq : (m' : ℂ) *
          (((2 * Real.pi * (((a : ℕ) : ℝ) - ((c : ℕ) : ℝ)) / (m' : ℝ) : ℝ) : ℂ) * Complex.I) =
          ((((a : ℤ) - (c : ℤ) : ℤ)) : ℂ) * (2 * Real.pi * Complex.I) := by
        have h1 : (m' : ℝ) * (2 * Real.pi * (((a : ℕ) : ℝ) - ((c : ℕ) : ℝ)) / (m' : ℝ)) =
            (((a : ℕ) : ℝ) - ((c : ℕ) : ℝ)) * (2 * Real.pi) := by
          field_simp [hm'_ne]
        have h2 : (m' : ℂ) *
            ((2 * Real.pi * (((a : ℕ) : ℝ) - ((c : ℕ) : ℝ)) / (m' : ℝ) : ℝ) : ℂ) =
            ((((m' : ℝ) * (2 * Real.pi * (((a : ℕ) : ℝ) - ((c : ℕ) : ℝ)) / (m' : ℝ))) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [← mul_assoc, h2, h1]
        push_cast; ring
      rw [hexp_eq]
      exact Complex.exp_int_mul_two_pi_mul_I ((a : ℤ) - (c : ℤ))
    have hζ_ne : ζ - 1 ≠ 0 := by
      intro hsub
      have hζ1 : ζ = 1 := sub_eq_zero.mp hsub
      rw [Complex.exp_eq_one_iff] at hζ1
      obtain ⟨n, hn⟩ := hζ1
      have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (by norm_num [Real.pi_ne_zero]) Complex.I_ne_zero
      have hn' : (((2 * Real.pi * (((a : ℕ) : ℝ) - ((c : ℕ) : ℝ)) / (m' : ℝ) : ℝ) : ℂ) *
          Complex.I) = ((n : ℝ) : ℂ) * (2 * Real.pi * Complex.I) := by
        simpa using hn
      have hreal_eq : (((a : ℕ) : ℝ) - ((c : ℕ) : ℝ)) / (m' : ℝ) = (n : ℝ) := by
        have hmul : (((((a : ℕ) : ℝ) - ((c : ℕ) : ℝ)) / (m' : ℝ) : ℝ) : ℂ) *
            (2 * Real.pi * Complex.I) =
            ((n : ℝ) : ℂ) * (2 * Real.pi * Complex.I) := by
          calc (((((a : ℕ) : ℝ) - ((c : ℕ) : ℝ)) / (m' : ℝ) : ℝ) : ℂ) *
                (2 * Real.pi * Complex.I)
              = (((2 * Real.pi * (((a : ℕ) : ℝ) - ((c : ℕ) : ℝ)) / (m' : ℝ) : ℝ) : ℂ) *
                  Complex.I) := by push_cast; ring
            _ = ((n : ℝ) : ℂ) * (2 * Real.pi * Complex.I) := hn'
        exact Complex.ofReal_injective (mul_right_cancel₀ hpi_ne hmul)
      have hint_eq : (a : ℤ) - (c : ℤ) = n * (m' : ℤ) := by
        have hr : ((a : ℕ) : ℝ) - ((c : ℕ) : ℝ) = (n : ℝ) * (m' : ℝ) :=
          (div_eq_iff hm'_ne).mp hreal_eq
        exact_mod_cast hr
      have ha_lt : (a : ℤ) < (m' : ℤ) := by exact_mod_cast a.2
      have hc_lt : (c : ℤ) < (m' : ℤ) := by exact_mod_cast c.2
      have ha_nn : (0 : ℤ) ≤ (a : ℤ) := Int.natCast_nonneg _
      have hc_nn : (0 : ℤ) ≤ (c : ℤ) := Int.natCast_nonneg _
      have hn0 : n = 0 := by nlinarith
      rw [hn0, zero_mul] at hint_eq
      have hac_int : (a : ℤ) = (c : ℤ) := sub_eq_zero.mp hint_eq
      exact hac (Fin.ext (Int.ofNat.inj hac_int))
    rw [Fin.sum_univ_eq_sum_range]
    have hmul0 : (∑ i ∈ Finset.range m', ζ ^ i) * (ζ - 1) = 0 := by
      rw [geom_sum_mul, hpow, sub_self]
    exact (mul_eq_zero.mp hmul0).resolve_right hζ_ne

private lemma periodicDFTMatrix_conjTranspose_mul_self {d b : ℕ} {m' : ℕ} (hm' : 0 < m')
    (β : Fin d → ℝ) :
    (periodicDFTMatrix (b := b) m' β)ᴴ * periodicDFTMatrix (b := b) m' β = 1 := by
  set U := periodicDFTMatrix (b := b) m' β
  have hm'_pos_r : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'
  have hnorm_sq : ((((Real.sqrt (m' : ℝ)) ^ d : ℝ) : ℂ)⁻¹) *
      ((((Real.sqrt (m' : ℝ)) ^ d : ℝ) : ℂ)⁻¹) = (((m' : ℂ) ^ d)⁻¹) := by
    rw [← mul_inv]
    congr 1
    have hsq : ((Real.sqrt (m' : ℝ)) ^ d) * ((Real.sqrt (m' : ℝ)) ^ d) = (m' : ℝ) ^ d := by
      rw [← mul_pow, Real.mul_self_sqrt (le_of_lt hm'_pos_r)]
    have hsq_c := congrArg (fun r : ℝ => (r : ℂ)) hsq
    simpa using hsq_c
  ext q₁ q₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, U,
    periodicDFTMatrix, Matrix.of_apply]
  by_cases hband : q₁.1 = q₂.1
  · have hsum_band :
        (∑ p : Fin b × (Fin d → Fin m'),
          star (if p.1 = q₁.1 then
            (((Real.sqrt (m' : ℝ)) ^ d : ℝ) : ℂ)⁻¹ *
              Complex.exp (((-(∑ j : Fin d, ((p.2 j : ℕ) : ℝ) * torusMode m' β q₁.2 j) : ℝ) : ℂ) *
                Complex.I) else 0) *
          (if p.1 = q₂.1 then
            (((Real.sqrt (m' : ℝ)) ^ d : ℝ) : ℂ)⁻¹ *
              Complex.exp (((-(∑ j : Fin d, ((p.2 j : ℕ) : ℝ) * torusMode m' β q₂.2 j) : ℝ) : ℂ) *
                Complex.I) else 0)) =
        (((m' : ℂ) ^ d)⁻¹) *
          ∑ x : Fin d → Fin m',
            ∏ j : Fin d,
              (Complex.exp (((2 * Real.pi * (((q₁.2 j : ℕ) : ℝ) - ((q₂.2 j : ℕ) : ℝ)) /
                (m' : ℝ) : ℝ) : ℂ) * Complex.I)) ^ (x j : ℕ) := by
      rw [Fintype.sum_prod_type]
      simp only [← hband]
      rw [Finset.sum_eq_single q₁.1]
      · simp only [↓reduceIte]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [star_mul', RCLike.star_def, ← Complex.exp_conj]
        have hconj1 : (starRingEnd ℂ) ((((Real.sqrt (m' : ℝ)) ^ d : ℝ) : ℂ)⁻¹) =
            ((((Real.sqrt (m' : ℝ)) ^ d : ℝ) : ℂ)⁻¹) := by
          rw [map_inv₀, Complex.conj_ofReal]
        have hconj2 : (starRingEnd ℂ)
            (((-(∑ j : Fin d, ((x j : ℕ) : ℝ) * torusMode m' β q₁.2 j) : ℝ) : ℂ) * Complex.I) =
            (((∑ j : Fin d, ((x j : ℕ) : ℝ) * torusMode m' β q₁.2 j) : ℝ) : ℂ) * Complex.I := by
          simp
        rw [hconj1, hconj2]
        have hmul_c : ((((Real.sqrt (m' : ℝ)) ^ d : ℝ) : ℂ)⁻¹ *
            Complex.exp ((((∑ j : Fin d, ((x j : ℕ) : ℝ) * torusMode m' β q₁.2 j) : ℝ) : ℂ) *
              Complex.I)) *
            ((((Real.sqrt (m' : ℝ)) ^ d : ℝ) : ℂ)⁻¹ *
            Complex.exp (((-(∑ j : Fin d, ((x j : ℕ) : ℝ) * torusMode m' β q₂.2 j) : ℝ) : ℂ) *
              Complex.I)) =
            (((m' : ℂ) ^ d)⁻¹) *
            Complex.exp ((((∑ j : Fin d, ((x j : ℕ) : ℝ) *
              (torusMode m' β q₁.2 j - torusMode m' β q₂.2 j)) : ℝ) : ℂ) * Complex.I) := by
          calc _ = ((((Real.sqrt (m' : ℝ)) ^ d : ℝ) : ℂ)⁻¹ *
                (((Real.sqrt (m' : ℝ)) ^ d : ℝ) : ℂ)⁻¹) *
              (Complex.exp ((((∑ j : Fin d, ((x j : ℕ) : ℝ) * torusMode m' β q₁.2 j) : ℝ) : ℂ) *
                Complex.I) *
              Complex.exp (((-(∑ j : Fin d, ((x j : ℕ) : ℝ) * torusMode m' β q₂.2 j) : ℝ) : ℂ) *
                Complex.I)) := by ring
            _ = _ := by
                rw [hnorm_sq, ← Complex.exp_add]
                congr 2
                push_cast
                simp only [mul_sub, Finset.sum_sub_distrib]
                ring
        rw [hmul_c]
        congr 1
        have hprod_exp :
            (∏ j : Fin d,
              (Complex.exp (((2 * Real.pi * (((q₁.2 j : ℕ) : ℝ) - ((q₂.2 j : ℕ) : ℝ)) /
                (m' : ℝ) : ℝ) : ℂ) * Complex.I)) ^ (x j : ℕ)) =
            Complex.exp (∑ j : Fin d,
              ((((x j : ℕ) : ℝ) * (2 * Real.pi * (((q₁.2 j : ℕ) : ℝ) - ((q₂.2 j : ℕ) : ℝ)) /
                (m' : ℝ)) : ℝ) : ℂ) * Complex.I) := by
          simp_rw [← Complex.exp_nat_mul]
          rw [← Complex.exp_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          push_cast; ring
        rw [hprod_exp]
        congr 1
        have hdiff : ∀ j : Fin d, torusMode m' β q₁.2 j - torusMode m' β q₂.2 j =
            2 * Real.pi * (((q₁.2 j : ℕ) : ℝ) - ((q₂.2 j : ℕ) : ℝ)) / (m' : ℝ) := by
          intro j
          simp only [torusMode]
          field_simp [ne_of_gt hm'_pos_r]
          ring
        simp_rw [hdiff]
        push_cast
        rw [Finset.sum_mul]
      · intro γ _ hγ
        simp [hγ]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hprod_sum :
        (∑ x : Fin d → Fin m',
          ∏ j : Fin d,
            (Complex.exp (((2 * Real.pi * (((q₁.2 j : ℕ) : ℝ) - ((q₂.2 j : ℕ) : ℝ)) /
              (m' : ℝ) : ℝ) : ℂ) * Complex.I)) ^ (x j : ℕ)) =
        ∏ j : Fin d,
          ∑ t : Fin m',
            (Complex.exp (((2 * Real.pi * (((q₁.2 j : ℕ) : ℝ) - ((q₂.2 j : ℕ) : ℝ)) /
              (m' : ℝ) : ℝ) : ℂ) * Complex.I)) ^ (t : ℕ) :=
      (Fintype.prod_sum fun (j : Fin d) (t : Fin m') =>
        (Complex.exp (((2 * Real.pi * (((q₁.2 j : ℕ) : ℝ) - ((q₂.2 j : ℕ) : ℝ)) /
          (m' : ℝ) : ℝ) : ℂ) * Complex.I)) ^ (t : ℕ)).symm
    rw [hsum_band, hprod_sum]
    simp_rw [geom_sum_root_of_unity hm']
    by_cases hξ : q₁.2 = q₂.2
    · have hq : q₁ = q₂ := Prod.ext hband hξ
      simp only [hq, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact inv_mul_cancel₀ (pow_ne_zero d (Nat.cast_ne_zero.mpr (by omega)))
    · have hq : q₁ ≠ q₂ := fun h => hξ (congrArg Prod.snd h)
      simp only [hq, ↓reduceIte]
      have hex : ∃ j : Fin d, q₁.2 j ≠ q₂.2 j := by
        by_contra hall
        push Not at hall
        exact hξ (funext hall)
      obtain ⟨j₀, hj₀⟩ := hex
      have hprod0 : (∏ j : Fin d, if q₁.2 j = q₂.2 j then (m' : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
      rw [hprod0, mul_zero]
  · simp only [show q₁ ≠ q₂ from fun h => hband (congrArg Prod.fst h), ↓reduceIte]
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hp1 : p.1 = q₁.1
    · have hp2 : p.1 ≠ q₂.1 := fun h => hband (hp1.symm.trans h)
      simp [hp2]
    · simp [hp1]

/-- Intertwining / unitary block-diagonalization of `periodicCubeMatrix H E m' u (-β)` by
`periodicDFTMatrix m' β`. -/
private lemma periodicCubeMatrix_dft_blockDiagonal {d b : ℕ} (H : Symbol d b) (E : ℂ)
    {m' : ℕ} (hm' : 0 < m') (u β : Fin d → ℝ) :
    (periodicDFTMatrix (b := b) m' β)ᴴ *
      ((periodicCubeMatrix H E m' u (-β)).submatrix
        (Equiv.prodComm (Fin d → Fin m') (Fin b)).symm
        (Equiv.prodComm (Fin d → Fin m') (Fin b)).symm) *
      periodicDFTMatrix (b := b) m' β =
      Matrix.blockDiagonal (fun ξ : Fin d → Fin m' =>
        evalSymbolExp H u (torusMode m' β ξ) - E • (1 : Matrix (Fin b) (Fin b) ℂ)) := by
  set eSwap := Equiv.prodComm (Fin d → Fin m') (Fin b)
  set T' := (periodicCubeMatrix H E m' u (-β)).submatrix eSwap.symm eSwap.symm
  set U := periodicDFTMatrix (b := b) m' β
  have hm'_pos_r : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'
  have hm'_pos_z : (0 : ℤ) < (m' : ℤ) := by exact_mod_cast hm'
  suffices hInter : T' * U =
      U * Matrix.blockDiagonal (fun ξ : Fin d → Fin m' =>
        evalSymbolExp H u (torusMode m' β ξ) - E • (1 : Matrix (Fin b) (Fin b) ℂ)) by
    rw [Matrix.mul_assoc, hInter, ← Matrix.mul_assoc,
      periodicDFTMatrix_conjTranspose_mul_self hm' β, Matrix.one_mul]
  ext p q
  rcases p with ⟨γ₁, x⟩
  rcases q with ⟨γ₂, ξ⟩
  set c_norm : ℂ := (((Real.sqrt (m' : ℝ)) ^ d : ℝ) : ℂ)⁻¹
  set φ : (Fin d → Fin m') → ℂ := fun y =>
    Complex.exp (((-(∑ j : Fin d, ((y j : ℕ) : ℝ) * torusMode m' β ξ j) : ℝ) : ℂ) * Complex.I)
  -- Compute RHS: (U * blockDiagonal Z) (γ₁, x) (γ₂, ξ)
  have hrhs : (U * Matrix.blockDiagonal (fun ξ' : Fin d → Fin m' =>
      evalSymbolExp H u (torusMode m' β ξ') - E • (1 : Matrix (Fin b) (Fin b) ℂ)))
      (γ₁, x) (γ₂, ξ) =
      c_norm * φ x *
        ((evalSymbolExp H u (torusMode m' β ξ) - E • (1 : Matrix (Fin b) (Fin b) ℂ)) γ₁ γ₂) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single γ₁]
    · rw [Finset.sum_eq_single ξ]
      · simp [U, periodicDFTMatrix, Matrix.blockDiagonal_apply, c_norm, φ]
      · intro ξ' _ hξ'
        simp [Matrix.blockDiagonal_apply, hξ']
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · intro δ _ hδ
      refine Finset.sum_eq_zero fun ξ' _ => ?_
      have hne : γ₁ ≠ δ := fun h => hδ h.symm
      simp [U, periodicDFTMatrix, hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  -- Compute LHS: (T' * U) (γ₁, x) (γ₂, ξ)
  have hlhs : (T' * U) (γ₁, x) (γ₂, ξ) =
      c_norm * φ x *
        ((evalSymbolExp H u (torusMode m' β ξ) - E • (1 : Matrix (Fin b) (Fin b) ℂ)) γ₁ γ₂) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single γ₂]
    · have hcollapse :
          (∑ y : Fin d → Fin m', T' (γ₁, x) (γ₂, y) * U (γ₂, y) (γ₂, ξ)) =
          (∑ k ∈ H.support, ∑ y : Fin d → Fin m',
            (if ∀ j : Fin d, (((x j : ℤ) - (y j : ℤ) - k j) : ℤ) % (m' : ℤ) = 0 then
              let wrap : Fin d → ℤ := fun i => ((x i : ℤ) - (y i : ℤ) - k i) / (m' : ℤ)
              Complex.exp (∑ j : Fin d,
                (((k j : ℤ) : ℂ) * (u j : ℂ) + Complex.I * ((wrap j : ℤ) : ℂ) * (-(β j : ℂ)))) *
                H k γ₁ γ₂ * (c_norm * φ y)
            else 0)) -
          (if γ₁ = γ₂ then E * (c_norm * φ x) else 0) := by
        have h1 : (∑ y : Fin d → Fin m', T' (γ₁, x) (γ₂, y) * U (γ₂, y) (γ₂, ξ)) =
            (∑ y : Fin d → Fin m',
              (∑ k ∈ H.support,
                if ∀ j : Fin d, (((x j : ℤ) - (y j : ℤ) - k j) : ℤ) % (m' : ℤ) = 0 then
                  let wrap : Fin d → ℤ := fun i => ((x i : ℤ) - (y i : ℤ) - k i) / (m' : ℤ)
                  Complex.exp (∑ j : Fin d,
                    (((k j : ℤ) : ℂ) * (u j : ℂ) +
                      Complex.I * ((wrap j : ℤ) : ℂ) * (-(β j : ℂ)))) *
                    H k γ₁ γ₂ * (c_norm * φ y)
                else 0)) -
            (∑ y : Fin d → Fin m',
              (if (x, γ₁) = (y, γ₂) then E else 0) * (c_norm * φ y)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          have hU : U (γ₂, y) (γ₂, ξ) = c_norm * φ y := by
            simp [U, periodicDFTMatrix, c_norm, φ]
          rw [hU]
          dsimp only [T', eSwap]
          simp only [Matrix.submatrix_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
            Prod.swap_prod_mk, periodicCubeMatrix, Matrix.of_apply, Pi.neg_apply,
            Complex.ofReal_neg, sub_mul, Finset.sum_mul, ite_mul, zero_mul]
        rw [h1, Finset.sum_comm]
        congr 1
        by_cases hγ : γ₁ = γ₂
        · subst hγ
          rw [Finset.sum_eq_single x]
          · simp
          · intro y _ hy
            have hne : (x, γ₁) ≠ (y, γ₁) := fun h => hy (congrArg Prod.fst h).symm
            simp [hne]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · simp only [hγ, ↓reduceIte]
          refine Finset.sum_eq_zero fun y _ => ?_
          have hne : (x, γ₁) ≠ (y, γ₂) := fun h => hγ (congrArg Prod.snd h)
          simp [hne]
      rw [hcollapse]
      have hterm : ∀ k ∈ H.support,
          (∑ y : Fin d → Fin m',
            if ∀ j : Fin d, (((x j : ℤ) - (y j : ℤ) - k j) : ℤ) % (m' : ℤ) = 0 then
              let wrap : Fin d → ℤ := fun i => ((x i : ℤ) - (y i : ℤ) - k i) / (m' : ℤ)
              Complex.exp (∑ j : Fin d,
                (((k j : ℤ) : ℂ) * (u j : ℂ) + Complex.I * ((wrap j : ℤ) : ℂ) * (-(β j : ℂ)))) *
                H k γ₁ γ₂ * (c_norm * φ y)
            else 0) =
          c_norm * φ x *
            (Complex.exp (∑ j : Fin d,
              ((k j : ℤ) : ℂ) * ((u j : ℂ) + Complex.I * (torusMode m' β ξ j : ℂ))) *
              H k γ₁ γ₂) := by
        intro k _
        let y_k : Fin d → Fin m' := fun j =>
          ⟨(((x j : ℤ) - k j) % (m' : ℤ)).toNat, by
            have hnn : 0 ≤ ((x j : ℤ) - k j) % (m' : ℤ) :=
              Int.emod_nonneg _ (ne_of_gt hm'_pos_z)
            have hlt : ((x j : ℤ) - k j) % (m' : ℤ) < (m' : ℤ) :=
              Int.emod_lt_of_pos _ hm'_pos_z
            omega⟩
        have hy_k_val : ∀ j : Fin d, ((y_k j : ℕ) : ℤ) = ((x j : ℤ) - k j) % (m' : ℤ) := by
          intro j
          exact Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hm'_pos_z))
        have hcond_iff : ∀ y : Fin d → Fin m',
            (∀ j : Fin d, (((x j : ℤ) - (y j : ℤ) - k j) : ℤ) % (m' : ℤ) = 0) ↔ y = y_k := by
          intro y
          constructor
          · intro hmod
            ext j
            have hj := hmod j
            have hsub : (((x j : ℤ) - k j) - (y j : ℤ)) % (m' : ℤ) = 0 := by
              have : (x j : ℤ) - (y j : ℤ) - k j = ((x j : ℤ) - k j) - (y j : ℤ) := by ring
              rwa [← this]
            have heq_mod : ((x j : ℤ) - k j) % (m' : ℤ) = (y j : ℤ) % (m' : ℤ) :=
              Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hsub
            have hy_mod : (y j : ℤ) % (m' : ℤ) = (y j : ℤ) :=
              Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (y j).2)
            have hinj : ((y j : ℕ) : ℤ) = ((y_k j : ℕ) : ℤ) := by
              rw [hy_k_val j, heq_mod, hy_mod]
            exact Int.ofNat.inj hinj
          · rintro rfl j
            have hsub : (x j : ℤ) - (y_k j : ℤ) - k j =
                ((x j : ℤ) - k j) - ((x j : ℤ) - k j) % (m' : ℤ) := by
              rw [hy_k_val j]; ring
            rw [hsub]
            exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (Int.emod_emod _ _).symm
        rw [Finset.sum_eq_single y_k]
        · rw [ite_eq_left_iff.mpr fun hnot => absurd ((hcond_iff y_k).mpr rfl) hnot]
          set wrap : Fin d → ℤ := fun i => ((x i : ℤ) - (y_k i : ℤ) - k i) / (m' : ℤ)
          have hdiv_eq : ∀ j : Fin d,
              ((y_k j : ℕ) : ℝ) = ((x j : ℕ) : ℝ) - ((k j : ℤ) : ℝ) - (m' : ℝ) * (wrap j : ℝ) := by
            intro j
            have hmod0 : ((x j : ℤ) - (y_k j : ℤ) - k j) % (m' : ℤ) = 0 :=
              (hcond_iff y_k).mpr rfl j
            have hdvd : (m' : ℤ) ∣ ((x j : ℤ) - (y_k j : ℤ) - k j) :=
              Int.dvd_of_emod_eq_zero hmod0
            have hmul_div := Int.mul_ediv_cancel' hdvd
            have hz : ((y_k j : ℕ) : ℤ) = ((x j : ℕ) : ℤ) - k j - (m' : ℤ) * wrap j := by
              dsimp [wrap]; linarith
            exact_mod_cast hz
          have hexp_combine :
              Complex.exp (∑ j : Fin d,
                (((k j : ℤ) : ℂ) * (u j : ℂ) + Complex.I * ((wrap j : ℤ) : ℂ) * (-(β j : ℂ)))) *
              φ y_k =
              φ x * Complex.exp (∑ j : Fin d,
                ((k j : ℤ) : ℂ) * ((u j : ℂ) + Complex.I * (torusMode m' β ξ j : ℂ))) := by
            simp only [φ]
            rw [← Complex.exp_add, ← Complex.exp_add]
            have hdiff_exp :
                (∑ j : Fin d,
                  (((k j : ℤ) : ℂ) * (u j : ℂ) +
                    Complex.I * ((wrap j : ℤ) : ℂ) * (-(β j : ℂ)))) +
                (((-(∑ j : Fin d, ((y_k j : ℕ) : ℝ) * torusMode m' β ξ j) : ℝ) : ℂ) * Complex.I) =
                (((-(∑ j : Fin d, ((x j : ℕ) : ℝ) * torusMode m' β ξ j) : ℝ) : ℂ) * Complex.I) +
                (∑ j : Fin d,
                  ((k j : ℤ) : ℂ) * ((u j : ℂ) + Complex.I * (torusMode m' β ξ j : ℂ))) +
                (((∑ j : Fin d, wrap j * (ξ j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
              have hmode_mul : ∀ j : Fin d,
                  (m' : ℝ) * torusMode m' β ξ j = β j + 2 * Real.pi * ((ξ j : ℕ) : ℝ) := by
                intro j
                simp only [torusMode]
                field_simp [ne_of_gt hm'_pos_r]
              have h1 : (((-(∑ j : Fin d, ((y_k j : ℕ) : ℝ) * torusMode m' β ξ j) : ℝ) : ℂ) *
                  Complex.I) =
                  ∑ j : Fin d, (-((((y_k j : ℕ) : ℝ) : ℂ) * (torusMode m' β ξ j : ℂ))) *
                    Complex.I := by
                push_cast
                rw [← Finset.sum_neg_distrib, Finset.sum_mul]
              have h2 : (((-(∑ j : Fin d, ((x j : ℕ) : ℝ) * torusMode m' β ξ j) : ℝ) : ℂ) *
                  Complex.I) =
                  ∑ j : Fin d, (-((((x j : ℕ) : ℝ) : ℂ) * (torusMode m' β ξ j : ℂ))) *
                    Complex.I := by
                push_cast
                rw [← Finset.sum_neg_distrib, Finset.sum_mul]
              have h3 : (((∑ j : Fin d, wrap j * (ξ j : ℤ) : ℤ) : ℂ) *
                  (2 * Real.pi * Complex.I)) =
                  ∑ j : Fin d, ((wrap j : ℂ) * ((ξ j : ℕ) : ℂ)) *
                    (2 * Real.pi * Complex.I) := by
                push_cast
                rw [Finset.sum_mul]
              rw [h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
                ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hdiv_c : (((y_k j : ℕ) : ℝ) : ℂ) =
                  (((x j : ℕ) : ℝ) : ℂ) - (((k j : ℤ) : ℝ) : ℂ) -
                    ((m' : ℝ) : ℂ) * ((wrap j : ℝ) : ℂ) := by
                have := congrArg (fun r : ℝ => (r : ℂ)) (hdiv_eq j)
                simpa using this
              have hmode_c : ((m' : ℝ) : ℂ) * (torusMode m' β ξ j : ℂ) =
                  (β j : ℂ) + 2 * (Real.pi : ℂ) * (((ξ j : ℕ) : ℝ) : ℂ) := by
                have := congrArg (fun r : ℝ => (r : ℂ)) (hmode_mul j)
                simpa using this
              rw [hdiv_c]
              push_cast at hmode_c ⊢
              calc ((k j : ℂ) * (u j : ℂ) + Complex.I * (wrap j : ℂ) * -(β j : ℂ)) +
                    -(((x j : ℂ) - (k j : ℂ) - (m' : ℂ) * (wrap j : ℂ)) *
                      (torusMode m' β ξ j : ℂ)) * Complex.I
                  = ((k j : ℂ) * (u j : ℂ) + Complex.I * (wrap j : ℂ) * -(β j : ℂ)) +
                    (-((x j : ℂ) * (torusMode m' β ξ j : ℂ)) +
                      (k j : ℂ) * (torusMode m' β ξ j : ℂ) +
                      (wrap j : ℂ) * ((m' : ℂ) * (torusMode m' β ξ j : ℂ))) * Complex.I := by
                    ring
                _ = -((x j : ℂ) * (torusMode m' β ξ j : ℂ)) * Complex.I +
                    (k j : ℂ) * ((u j : ℂ) + Complex.I * (torusMode m' β ξ j : ℂ)) +
                    (wrap j : ℂ) * (ξ j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
                    rw [hmode_c]; ring
            rw [hdiff_exp, Complex.exp_add,
              Complex.exp_int_mul_two_pi_mul_I (∑ j : Fin d, wrap j * (ξ j : ℤ)), mul_one]
          calc Complex.exp (∑ j : Fin d,
                  (((k j : ℤ) : ℂ) * (u j : ℂ) + Complex.I * ((wrap j : ℤ) : ℂ) * (-(β j : ℂ)))) *
                  H k γ₁ γ₂ * (c_norm * φ y_k)
              = c_norm *
                  (Complex.exp (∑ j : Fin d,
                    (((k j : ℤ) : ℂ) * (u j : ℂ) +
                      Complex.I * ((wrap j : ℤ) : ℂ) * (-(β j : ℂ)))) * φ y_k) *
                  H k γ₁ γ₂ := by ring
            _ = c_norm * φ x *
                  (Complex.exp (∑ j : Fin d,
                    ((k j : ℤ) : ℂ) * ((u j : ℂ) + Complex.I * (torusMode m' β ξ j : ℂ))) *
                    H k γ₁ γ₂) := by rw [hexp_combine]; ring
        · intro y _ hy
          have hnot : ¬ (∀ j : Fin d, (((x j : ℤ) - (y j : ℤ) - k j) : ℤ) % (m' : ℤ) = 0) :=
            fun h => hy ((hcond_iff y).mp h)
          exact ite_eq_right_iff.mpr fun h => absurd h hnot
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      simp only [evalSymbolExp, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      by_cases hγ : γ₁ = γ₂
      · simp only [hγ, ↓reduceIte, mul_one]; ring
      · simp only [hγ, ↓reduceIte, mul_zero, sub_zero]
    · intro δ _ hδ
      refine Finset.sum_eq_zero fun y _ => ?_
      simp [U, periodicDFTMatrix, hδ]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hlhs, hrhs]

/-- Exact determinant factorization of `periodicCubeMatrix H E m' u (-β)` into `(m')^d`
characteristic symbol factors. -/
private lemma periodicCubeMatrix_det_eq_prod {d b : ℕ} (H : Symbol d b) (E : ℂ)
    {m' : ℕ} (hm' : 0 < m') (u β : Fin d → ℝ) :
    (periodicCubeMatrix H E m' u (-β)).det =
      ∏ ξ : Fin d → Fin m', charPolySymbol H E u (torusMode m' β ξ) := by
  set eSwap := Equiv.prodComm (Fin d → Fin m') (Fin b)
  set T' := (periodicCubeMatrix H E m' u (-β)).submatrix eSwap.symm eSwap.symm
  set U := periodicDFTMatrix (b := b) m' β
  have hdet_swap : T'.det = (periodicCubeMatrix H E m' u (-β)).det :=
    Matrix.det_reindex_self eSwap (periodicCubeMatrix H E m' u (-β))
  have hU : Uᴴ * U = 1 := periodicDFTMatrix_conjTranspose_mul_self hm' β
  have hU_det : (Uᴴ * T' * U).det = T'.det := by
    calc (Uᴴ * T' * U).det
        = Uᴴ.det * T'.det * U.det := by rw [Matrix.det_mul, Matrix.det_mul]
      _ = (Uᴴ.det * U.det) * T'.det := by ring
      _ = (Uᴴ * U).det * T'.det := by rw [Matrix.det_mul]
      _ = T'.det := by rw [hU, Matrix.det_one, one_mul]
  rw [← hdet_swap, ← hU_det, periodicCubeMatrix_dft_blockDiagonal H E hm' u β,
    Matrix.det_blockDiagonal]
  rfl

private lemma matrix_mul_comm_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (h : A * B = 1) : B * A = 1 := by
  have hdet_ne : B.det ≠ 0 := by
    intro h0
    have h1 : (A * B).det = 0 := by rw [Matrix.det_mul, h0, mul_zero]
    rw [h, Matrix.det_one] at h1
    exact one_ne_zero h1
  have hdet : IsUnit B.det := isUnit_iff_ne_zero.mpr hdet_ne
  have hA : A = B⁻¹ := by
    calc A = A * (B * B⁻¹) := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
      _ = (A * B) * B⁻¹ := (Matrix.mul_assoc A B B⁻¹).symm
      _ = B⁻¹ := by rw [h, Matrix.one_mul]
  rw [hA, Matrix.mul_nonsing_inv _ hdet]

private lemma charpoly_blockDiagonal_eq_prod {o n : Type*} [Fintype o] [DecidableEq o]
    [Fintype n] [DecidableEq n] (M : o → Matrix n n ℂ) :
    (Matrix.blockDiagonal M).charpoly = ∏ k : o, (M k).charpoly := by
  have hcm : (Matrix.blockDiagonal M).charmatrix =
      Matrix.blockDiagonal (fun k => (M k).charmatrix) := by
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    by_cases hk : k₁ = k₂
    · subst hk
      by_cases hi : i₁ = i₂ <;>
        simp [Matrix.charmatrix, Matrix.blockDiagonal_apply, hi]
    · have hne : (i₁, k₁) ≠ (i₂, k₂) := fun h => hk (congrArg Prod.snd h)
      simp [Matrix.charmatrix, Matrix.blockDiagonal_apply, hk, hne]
  simp only [Matrix.charpoly, hcm, Matrix.det_blockDiagonal]

/-- Exact block-DFT decomposition of the clipped log singular-value sum of
`(periodicCubeMatrix H E m' u (-β))ᴴ`. -/
private lemma periodicCubeMatrix_clipLog_sum_eq {d b : ℕ} (H : Symbol d b) (E : ℂ)
    {m' : ℕ} (hm' : 0 < m') (u β : Fin d → ℝ) (Q : ℝ) :
    (∑ j ∈ Finset.range (Fintype.card ((Fin d → Fin m') × Fin b)),
      AmoebaRonkin.Foundations.WeylSingularValues.clipLog Q
        ((Matrix.toEuclideanLin (periodicCubeMatrix H E m' u (-β))ᴴ).singularValues j)) =
    ∑ ξ : Fin d → Fin m',
      ∑ l ∈ Finset.range b,
        AmoebaRonkin.Foundations.WeylSingularValues.clipLog Q
          ((Matrix.toEuclideanLin
            (evalSymbolExp H u (torusMode m' β ξ) -
              E • (1 : Matrix (Fin b) (Fin b) ℂ))ᴴ).singularValues l) := by
  set T := periodicCubeMatrix H E m' u (-β)
  set eSwap := Equiv.prodComm (Fin d → Fin m') (Fin b)
  set T' := T.submatrix eSwap.symm eSwap.symm
  set U := periodicDFTMatrix (b := b) m' β
  set Z : (Fin d → Fin m') → Matrix (Fin b) (Fin b) ℂ := fun ξ =>
    evalSymbolExp H u (torusMode m' β ξ) - E • (1 : Matrix (Fin b) (Fin b) ℂ)
  have hU1 : Uᴴ * U = 1 := periodicDFTMatrix_conjTranspose_mul_self hm' β
  have hU2 : U * Uᴴ = 1 := matrix_mul_comm_eq_one hU1
  have hdft : Uᴴ * T' * U = Matrix.blockDiagonal Z :=
    periodicCubeMatrix_dft_blockDiagonal H E hm' u β
  have hgram_dft : Uᴴ * (T' * T'ᴴ) * U = Matrix.blockDiagonal (fun ξ => Z ξ * (Z ξ)ᴴ) := by
    have hdft_adj : Uᴴ * T'ᴴ * U = Matrix.blockDiagonal (fun ξ => (Z ξ)ᴴ) := by
      have := congrArg Matrix.conjTranspose hdft
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc, Matrix.blockDiagonal_conjTranspose] using this
    calc Uᴴ * (T' * T'ᴴ) * U
        = (Uᴴ * T' * U) * (Uᴴ * T'ᴴ * U) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc U Uᴴ (T'ᴴ * U), hU2, Matrix.one_mul]
      _ = Matrix.blockDiagonal Z * Matrix.blockDiagonal (fun ξ => (Z ξ)ᴴ) := by
            rw [hdft, hdft_adj]
      _ = Matrix.blockDiagonal (fun ξ => Z ξ * (Z ξ)ᴴ) :=
            (Matrix.blockDiagonal_mul Z (fun ξ => (Z ξ)ᴴ)).symm
  have hchar_sim : (Uᴴ * (T' * T'ᴴ) * U).charpoly = (T * Tᴴ).charpoly := by
    have h1 : (Uᴴ * (T' * T'ᴴ) * U).charpoly = (T' * T'ᴴ).charpoly := by
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU2, Matrix.one_mul]
    have h2 : T' * T'ᴴ = (T * Tᴴ).submatrix eSwap.symm eSwap.symm := by
      ext p q
      simp only [T', Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
      exact (Equiv.sum_comp eSwap.symm fun r => T (eSwap.symm p) r * star (T (eSwap.symm q) r))
    rw [h1, h2]
    exact Matrix.charpoly_reindex eSwap (T * Tᴴ)
  have hchar_blk : (Matrix.blockDiagonal (fun ξ => Z ξ * (Z ξ)ᴴ)).charpoly =
      ∏ ξ : Fin d → Fin m', (Z ξ * (Z ξ)ᴴ).charpoly :=
    charpoly_blockDiagonal_eq_prod (fun ξ => Z ξ * (Z ξ)ᴴ)
  rw [sum_clipLog_singularValues_eq_charpoly_roots Tᴴ Q,
    Matrix.conjTranspose_conjTranspose, ← hchar_sim, hgram_dft, hchar_blk]
  rw [Polynomial.roots_prod (fun ξ : Fin d → Fin m' => (Z ξ * (Z ξ)ᴴ).charpoly) Finset.univ
    (Finset.prod_ne_zero_iff.mpr fun ξ _ => (Matrix.charpoly_monic (Z ξ * (Z ξ)ᴴ)).ne_zero)]
  rw [Multiset.map_bind]
  simp only [Multiset.sum_bind, ← Finset.sum_map_val]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  have hrhs_eq := sum_clipLog_singularValues_eq_charpoly_roots (Z ξ)ᴴ Q
  rw [Fintype.card_fin, Matrix.conjTranspose_conjTranspose] at hrhs_eq
  exact hrhs_eq.symm

private instance torusFactor_isFiniteMeasure :
    IsFiniteMeasure
      (ENNReal.ofReal (2 * Real.pi)⁻¹ •
        (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) := by
  refine ⟨?_⟩
  simp [Measure.smul_apply, Real.volume_Ioc, ENNReal.mul_lt_top]

/-- Pushforward subdivision identity for `torusMode m' · ξ` on `torusProbMeasure d`:
`∑_{ξ : (Fin m')^d} (torusProbMeasure d).map (fun β => torusMode m' β ξ) = (m'^d) • torusProbMeasure d`,
expressed directly at the integral level for any integrable `h : (Fin d → ℝ) → ℝ`. -/
private lemma torusMode_map_eq_restrict {d : ℕ} {m' : ℕ} (hm' : 0 < m')
    (ξ : Fin d → Fin m') :
    let J : Fin d → Set ℝ := fun j =>
      Set.Ioc (2 * Real.pi * ((ξ j : ℕ) : ℝ) / (m' : ℝ))
              (2 * Real.pi * (((ξ j : ℕ) : ℝ) + 1) / (m' : ℝ))
    (torusProbMeasure d).map (fun β => torusMode m' β ξ) =
      ENNReal.ofReal ((m' : ℝ) ^ d) • (torusProbMeasure d).restrict (Set.univ.pi J) := by
  intro J
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'
  have hm'_ne : (m' : ℝ) ≠ 0 := ne_of_gt hm'_pos
  set μ₁ : Measure ℝ :=
    ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  have h1D : ∀ (j : Fin d) {s : Set ℝ}, MeasurableSet s →
      μ₁ ((fun t : ℝ => (t + 2 * Real.pi * ((ξ j : ℕ) : ℝ)) / (m' : ℝ)) ⁻¹' s) =
      ENNReal.ofReal (m' : ℝ) * (μ₁.restrict (J j)) s := by
    intro j s hs
    simp only [μ₁, Measure.smul_apply, Measure.restrict_apply hs, smul_eq_mul]
    have hset : ((fun t : ℝ => (t + 2 * Real.pi * ((ξ j : ℕ) : ℝ)) / (m' : ℝ)) ⁻¹' s) ∩
        Set.Ioc (0 : ℝ) (2 * Real.pi) =
        ((m' : ℝ)⁻¹ * ·) ⁻¹'
          ((· + 2 * Real.pi * ((ξ j : ℕ) : ℝ) / (m' : ℝ)) ⁻¹' (s ∩ J j)) := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, J]
      have hlin : (t + 2 * Real.pi * ((ξ j : ℕ) : ℝ)) / (m' : ℝ) =
          (m' : ℝ)⁻¹ * t + 2 * Real.pi * ((ξ j : ℕ) : ℝ) / (m' : ℝ) := by
        field_simp [hm'_ne]
      rw [hlin]
      refine ⟨fun ⟨hms, ht0, ht1⟩ => ⟨hms, ?_, ?_⟩, fun ⟨hms, hy0, hy1⟩ => ⟨hms, ?_, ?_⟩⟩
      · have : 2 * Real.pi * ((ξ j : ℕ) : ℝ) / (m' : ℝ) <
            (t + 2 * Real.pi * ((ξ j : ℕ) : ℝ)) / (m' : ℝ) :=
          div_lt_div_of_pos_right (by linarith) hm'_pos
        linarith
      · have : (t + 2 * Real.pi * ((ξ j : ℕ) : ℝ)) / (m' : ℝ) ≤
            2 * Real.pi * (((ξ j : ℕ) : ℝ) + 1) / (m' : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hm'_pos)
        linarith
      · have hgt : 2 * Real.pi * ((ξ j : ℕ) : ℝ) / (m' : ℝ) <
            (t + 2 * Real.pi * ((ξ j : ℕ) : ℝ)) / (m' : ℝ) := by linarith
        have := (div_lt_div_iff_of_pos_right hm'_pos).mp hgt
        linarith
      · have hle : (t + 2 * Real.pi * ((ξ j : ℕ) : ℝ)) / (m' : ℝ) ≤
            2 * Real.pi * (((ξ j : ℕ) : ℝ) + 1) / (m' : ℝ) := by linarith
        have := (div_le_div_iff_of_pos_right hm'_pos).mp hle
        linarith
    have hsub_J : J j ⊆ Set.Ioc (0 : ℝ) (2 * Real.pi) := by
      intro y hy
      simp only [J, Set.mem_Ioc] at hy ⊢
      have hξ_nn : (0 : ℝ) ≤ ((ξ j : ℕ) : ℝ) := Nat.cast_nonneg _
      have hξ_le : ((ξ j : ℕ) : ℝ) + 1 ≤ (m' : ℝ) := by
        have hsucc : (ξ j : ℕ) + 1 ≤ m' := Nat.succ_le_of_lt (ξ j).2
        have hr := Nat.cast_le (α := ℝ).mpr hsucc
        simpa using hr
      constructor
      · exact lt_of_le_of_lt (by positivity) hy.1
      · refine le_trans hy.2 ?_
        rw [div_le_iff₀ hm'_pos]
        nlinarith [Real.pi_pos]
    have hinter_eq : s ∩ J j ∩ Set.Ioc (0 : ℝ) (2 * Real.pi) = s ∩ J j :=
      Set.inter_eq_self_of_subset_left (Set.inter_subset_right.trans hsub_J)
    have hmeas_pre : MeasurableSet
        ((fun t : ℝ => (t + 2 * Real.pi * ((ξ j : ℕ) : ℝ)) / (m' : ℝ)) ⁻¹' s) :=
      (((measurable_id.add measurable_const).div_const _) hs)
    rw [Measure.restrict_apply hmeas_pre,
      Measure.restrict_apply (hs.inter measurableSet_Ioc), hset, hinter_eq,
      Real.volume_preimage_mul_left (inv_ne_zero hm'_ne), inv_inv, abs_of_pos hm'_pos,
      measure_preimage_add_right]
    ring
  have hmeas_mode : Measurable (fun β : Fin d → ℝ => torusMode m' β ξ) := by
    refine Measurable.of_eval fun j => ?_
    simp only [torusMode]
    exact ((measurable_pi_apply j).add measurable_const).div_const _
  let ν : Fin d → Measure ℝ := fun j =>
    ENNReal.ofReal (m' : ℝ) • (μ₁.restrict (J j))
  have : ∀ j : Fin d, SigmaFinite (ν j) := fun j => by
    refine @IsFiniteMeasure.toSigmaFinite _ _ (ν j) ⟨?_⟩
    dsimp only [ν, μ₁]
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      Measure.smul_apply, smul_eq_mul]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    refine lt_of_le_of_lt (measure_mono (Set.subset_univ (J j))) ?_
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hLHS : (torusProbMeasure d).map (fun β => torusMode m' β ξ) = Measure.pi ν := by
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hmeas_mode (MeasurableSet.univ_pi hs)]
    have hpre : (fun β : Fin d → ℝ => torusMode m' β ξ) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun j => (fun t : ℝ => (t + 2 * Real.pi * ((ξ j : ℕ) : ℝ)) / (m' : ℝ)) ⁻¹' s j) := by
      ext β; simp [torusMode]
    rw [hpre, torusProbMeasure, Measure.pi_pi]
    refine Finset.prod_congr rfl fun j _ => ?_
    dsimp only [ν]
    rw [Measure.smul_apply, smul_eq_mul]
    exact h1D j (hs j)
  have hRHS : ENNReal.ofReal ((m' : ℝ) ^ d) • (torusProbMeasure d).restrict (Set.univ.pi J) =
      Measure.pi ν := by
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (MeasurableSet.univ_pi hs),
      ← Set.pi_inter_distrib, torusProbMeasure, Measure.pi_pi,
      ENNReal.ofReal_pow (le_of_lt hm'_pos)]
    have hpow : ENNReal.ofReal (m' : ℝ) ^ d = ∏ _j : Fin d, ENNReal.ofReal (m' : ℝ) := by
      simp [Finset.prod_const]
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [ν, μ₁, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (hs j)]
  exact hLHS.trans hRHS.symm

private lemma Ioc_subdivision_union {m' : ℕ} (hm' : 0 < m') :
    (⋃ r : Fin m',
      Set.Ioc (2 * Real.pi * ((r : ℕ) : ℝ) / (m' : ℝ))
              (2 * Real.pi * (((r : ℕ) : ℝ) + 1) / (m' : ℝ))) =
    Set.Ioc (0 : ℝ) (2 * Real.pi) := by
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'
  ext x
  simp only [Set.mem_iUnion, Set.mem_Ioc]
  constructor
  · rintro ⟨r, hr1, hr2⟩
    have hr_nn : (0 : ℝ) ≤ ((r : ℕ) : ℝ) := Nat.cast_nonneg _
    have hr_le : ((r : ℕ) : ℝ) + 1 ≤ (m' : ℝ) := by exact_mod_cast Nat.succ_le_of_lt r.2
    refine ⟨lt_of_le_of_lt (by positivity) hr1, le_trans hr2 ?_⟩
    rw [div_le_iff₀ hm'_pos]
    nlinarith [Real.pi_pos]
  · rintro ⟨hx0, hx1⟩
    set y : ℝ := (m' : ℝ) * x / (2 * Real.pi)
    have hy0 : 0 < y := by positivity
    have hy_le : y ≤ (m' : ℝ) := by
      simp only [y]
      rw [div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hx1 (le_of_lt hm'_pos)
    set k : ℕ := Nat.ceil y - 1
    have hceil_pos : 1 ≤ Nat.ceil y := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hy0).ne'
    have hceil_le : Nat.ceil y ≤ m' := Nat.ceil_le.mpr hy_le
    have hk_lt : k < m' := by omega
    refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
    · simp only
      have hk_lt_y : (k : ℝ) < y := by
        have h1 : ((Nat.ceil y : ℕ) : ℝ) - 1 < y := by
          have := Nat.ceil_lt_add_one (le_of_lt hy0)
          linarith
        have h2 : (k : ℝ) = ((Nat.ceil y : ℕ) : ℝ) - 1 := by
          simp [k, Nat.cast_sub hceil_pos]
        linarith
      simp only [y] at hk_lt_y
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hk_lt_y
      rw [div_lt_iff₀ hm'_pos]
      linarith
    · simp only
      have hy_le_k1 : y ≤ (k : ℝ) + 1 := by
        have h2 : (k : ℝ) + 1 = ((Nat.ceil y : ℕ) : ℝ) := by
          simp [k, Nat.cast_sub hceil_pos]
        rw [h2]
        exact Nat.le_ceil y
      simp only [y] at hy_le_k1
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hy_le_k1
      rw [le_div_iff₀ hm'_pos]
      linarith

private lemma integral_sum_torusMode {d : ℕ} {m' : ℕ} (hm' : 0 < m')
    {h : (Fin d → ℝ) → ℝ} (hh : Integrable h (torusProbMeasure d)) :
    (∀ ξ : Fin d → Fin m', Integrable (fun β => h (torusMode m' β ξ)) (torusProbMeasure d)) ∧
    (∫ β, (∑ ξ : Fin d → Fin m', h (torusMode m' β ξ)) ∂(torusProbMeasure d)) =
      ((m' : ℝ) ^ d) * ∫ θ, h θ ∂(torusProbMeasure d) := by
  have hm'_nn : (0 : ℝ) ≤ (m' : ℝ) ^ d := by positivity
  let box : (Fin d → Fin m') → Set (Fin d → ℝ) := fun ξ =>
    Set.univ.pi fun j =>
      Set.Ioc (2 * Real.pi * ((ξ j : ℕ) : ℝ) / (m' : ℝ))
              (2 * Real.pi * (((ξ j : ℕ) : ℝ) + 1) / (m' : ℝ))
  have hbox_meas : ∀ ξ : Fin d → Fin m', MeasurableSet (box ξ) :=
    fun ξ => MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hmeas_mode : ∀ ξ : Fin d → Fin m', Measurable (fun β : Fin d → ℝ => torusMode m' β ξ) := by
    intro ξ
    refine Measurable.of_eval fun j => ?_
    simp only [torusMode]
    exact ((measurable_pi_apply j).add measurable_const).div_const _
  have hint_ξ : ∀ ξ : Fin d → Fin m',
      Integrable (fun β => h (torusMode m' β ξ)) (torusProbMeasure d) := by
    intro ξ
    have hmap := torusMode_map_eq_restrict hm' ξ
    have hint_map : Integrable h ((torusProbMeasure d).map (fun β => torusMode m' β ξ)) := by
      rw [hmap]
      exact hh.restrict.smul_measure ENNReal.ofReal_ne_top
    exact (integrable_map_measure hint_map.aestronglyMeasurable
      (hmeas_mode ξ).aemeasurable).mp hint_map
  refine ⟨hint_ξ, ?_⟩
  rw [integral_finsetSum Finset.univ (fun ξ _ => hint_ξ ξ)]
  have hterm : ∀ ξ : Fin d → Fin m',
      (∫ β, h (torusMode m' β ξ) ∂(torusProbMeasure d)) =
      ((m' : ℝ) ^ d) * ∫ θ in box ξ, h θ ∂(torusProbMeasure d) := by
    intro ξ
    have hmap := torusMode_map_eq_restrict hm' ξ
    have hint_map : Integrable h ((torusProbMeasure d).map (fun β => torusMode m' β ξ)) := by
      rw [hmap]
      exact hh.restrict.smul_measure ENNReal.ofReal_ne_top
    rw [← integral_map (hmeas_mode ξ).aemeasurable hint_map.aestronglyMeasurable, hmap,
      integral_smul_measure, ENNReal.toReal_ofReal hm'_nn, smul_eq_mul]
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  have hdisj : Pairwise fun ξ₁ ξ₂ : Fin d → Fin m' => Disjoint (box ξ₁) (box ξ₂) := by
    intro ξ₁ ξ₂ hne
    rw [Set.disjoint_left]
    intro θ h1 h2
    apply hne
    ext j
    have hj1 := h1 j (Set.mem_univ j)
    have hj2 := h2 j (Set.mem_univ j)
    simp only [Set.mem_Ioc] at hj1 hj2
    have hm'_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'
    have hlt1 : (2 * Real.pi * ((ξ₁ j : ℕ) : ℝ)) < 2 * Real.pi * (((ξ₂ j : ℕ) : ℝ) + 1) :=
      (div_lt_div_iff_of_pos_right hm'_pos).mp (lt_of_lt_of_le hj1.1 hj2.2)
    have hlt2 : (2 * Real.pi * ((ξ₂ j : ℕ) : ℝ)) < 2 * Real.pi * (((ξ₁ j : ℕ) : ℝ) + 1) :=
      (div_lt_div_iff_of_pos_right hm'_pos).mp (lt_of_lt_of_le hj2.1 hj1.2)
    have hr1 : ((ξ₁ j : ℕ) : ℝ) < ((ξ₂ j : ℕ) : ℝ) + 1 := by nlinarith [Real.pi_pos]
    have hr2 : ((ξ₂ j : ℕ) : ℝ) < ((ξ₁ j : ℕ) : ℝ) + 1 := by nlinarith [Real.pi_pos]
    have hn1 : (ξ₁ j : ℕ) < (ξ₂ j : ℕ) + 1 := by exact_mod_cast hr1
    have hn2 : (ξ₂ j : ℕ) < (ξ₁ j : ℕ) + 1 := by exact_mod_cast hr2
    omega
  have hiUnion_box : (⋃ ξ ∈ (Finset.univ : Finset (Fin d → Fin m')), box ξ) =
      Set.univ.pi (fun _ : Fin d => Set.Ioc (0 : ℝ) (2 * Real.pi)) := by
    ext θ
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, box, Set.mem_univ_pi]
    rw [← Ioc_subdivision_union hm']
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨ξ, hξ⟩ j => ⟨ξ j, hξ j⟩, fun h => ⟨fun j => (h j).choose, fun j => (h j).choose_spec⟩⟩
  rw [← integral_biUnion_finset Finset.univ (fun ξ _ => hbox_meas ξ)
    (fun ξ₁ _ ξ₂ _ hne => hdisj hne) (fun _ _ => hh.integrableOn), hiUnion_box]
  have hcompl0 : torusProbMeasure d
      ((Set.univ.pi fun _ : Fin d => Set.Ioc (0 : ℝ) (2 * Real.pi))ᶜ) = 0 := by
    have hfull : torusProbMeasure d
        (Set.univ.pi fun _ : Fin d => Set.Ioc (0 : ℝ) (2 * Real.pi)) = 1 := by
      rw [torusProbMeasure, Measure.pi_pi]
      refine Finset.prod_eq_one fun _ _ => ?_
      rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioc,
        Set.inter_self, Real.volume_Ioc, sub_zero,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 * Real.pi)⁻¹),
        inv_mul_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0), ENNReal.ofReal_one]
    have : IsProbabilityMeasure (torusProbMeasure d) :=
      AmoebaRonkin.Pipeline.WP1_Ronkin.torusProbMeasure_isProbability d
    rw [prob_compl_eq_zero_iff (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)]
    exact hfull
  have hae_mem : ∀ᵐ θ ∂(torusProbMeasure d),
      θ ∈ Set.univ.pi (fun _ : Fin d => Set.Ioc (0 : ℝ) (2 * Real.pi)) := by
    rw [ae_iff]
    exact hcompl0
  rw [Measure.restrict_eq_self_of_ae_mem hae_mem]

private lemma continuous_charPolySymbol {d b : ℕ} (H : Symbol d b) (E : ℂ) (u : Fin d → ℝ) :
    Continuous (fun θ : Fin d → ℝ => charPolySymbol H E u θ) := by
  simp only [charPolySymbol, evalSymbolExp]
  refine Continuous.matrix_det ?_
  refine continuous_matrix fun α γ => ?_
  simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  refine Continuous.sub ?_ continuous_const
  refine continuous_finsetSum _ fun k _ => ?_
  refine Continuous.mul ?_ continuous_const
  refine Complex.continuous_exp.comp (continuous_finsetSum _ fun j _ => ?_)
  exact continuous_const.mul (continuous_const.add
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply j))))

/-- Uniform clipped-logarithm Ronkin excess bound: if `0 < s₀ ≤ 1 / 2`, then
`∫ log(max s₀ ‖P_E(e^{u+iθ})‖) dm(θ) ≤ R_E(u) + (C_tail * 2^β / (1 - (2^β)⁻¹)) * s₀^β`. -/
private lemma integral_log_max_le_ronkin_add_tail {d b : ℕ} (H : Symbol d b) (E : ℂ)
    {C_tail β_exp : ℝ} (hC : 0 < C_tail) (hβ : 0 < β_exp)
    (htail : ∀ (u : Fin d → ℝ) (s : ℝ), 0 < s → s ≤ 1 →
      torusProbMeasure d {θ : Fin d → ℝ | ‖charPolySymbol H E u θ‖ < s} ≤
        ENNReal.ofReal (C_tail * s ^ β_exp))
    (hint : ∀ u : Fin d → ℝ,
      Integrable (fun θ => Real.log ‖charPolySymbol H E u θ‖) (torusProbMeasure d))
    (u : Fin d → ℝ) {s₀ : ℝ} (hs₀_pos : 0 < s₀) (hs₀_le : s₀ ≤ 1 / 2) :
    Integrable (fun θ => Real.log (max s₀ ‖charPolySymbol H E u θ‖)) (torusProbMeasure d) ∧
    (∫ θ, Real.log (max s₀ ‖charPolySymbol H E u θ‖) ∂(torusProbMeasure d)) ≤
      ronkinReal H E u + (C_tail * (2 : ℝ) ^ β_exp / (1 - ((2 : ℝ) ^ β_exp)⁻¹)) * s₀ ^ β_exp := by
  have : IsProbabilityMeasure (torusProbMeasure d) :=
    AmoebaRonkin.Pipeline.WP1_Ronkin.torusProbMeasure_isProbability d
  have hcont_poly : Continuous (fun θ : Fin d → ℝ => charPolySymbol H E u θ) :=
    continuous_charPolySymbol H E u
  set M_poly : ℝ :=
    ((Finset.univ : Finset (Equiv.Perm (Fin b))).card : ℝ) *
      ((∑ k ∈ H.support, ∑ α : Fin b, ∑ γ : Fin b,
        Real.exp (∑ j : Fin d, |(k j : ℝ) * u j|) * ‖H k α γ‖) + ‖E‖ + 1) ^ b
  have hpoly_bdd : ∀ θ : Fin d → ℝ, ‖charPolySymbol H E u θ‖ ≤ M_poly := by
    intro θ
    set Z := evalSymbolExp H u θ - E • (1 : Matrix (Fin b) (Fin b) ℂ)
    set B_ent : ℝ := (∑ k ∈ H.support, ∑ α : Fin b, ∑ γ : Fin b,
        Real.exp (∑ j : Fin d, |(k j : ℝ) * u j|) * ‖H k α γ‖) + ‖E‖ + 1
    have hB_nn : 0 ≤ B_ent := by positivity
    have hent : ∀ α γ : Fin b, ‖Z α γ‖ ≤ B_ent := by
      intro α γ
      simp only [Z, evalSymbolExp, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      calc ‖(∑ k ∈ H.support,
              Complex.exp (∑ j : Fin d, ((k j : ℤ) : ℂ) * ((u j : ℂ) + Complex.I * (θ j : ℂ))) *
                H k α γ) - (if α = γ then E else 0)‖
          ≤ ‖∑ k ∈ H.support,
              Complex.exp (∑ j : Fin d, ((k j : ℤ) : ℂ) * ((u j : ℂ) + Complex.I * (θ j : ℂ))) *
                H k α γ‖ + ‖if α = γ then E else 0‖ := norm_sub_le _ _
        _ ≤ (∑ k ∈ H.support,
              Real.exp (∑ j : Fin d, |(k j : ℝ) * u j|) * ‖H k α γ‖) + ‖E‖ := by
            refine add_le_add ?_ (by split_ifs <;> simp)
            refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ => ?_)
            rw [norm_mul, Complex.norm_exp]
            refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
            simp only [Complex.re_sum]
            refine Finset.sum_le_sum fun j _ => ?_
            have hre : (((k j : ℤ) : ℂ) * ((u j : ℂ) + Complex.I * (θ j : ℂ))).re =
                (k j : ℝ) * u j := by
              simp [Complex.mul_re]
            rw [hre]
            exact le_abs_self _
        _ ≤ B_ent := by
            simp only [B_ent]
            have hle1 : (∑ k ∈ H.support,
                Real.exp (∑ j : Fin d, |(k j : ℝ) * u j|) * ‖H k α γ‖) ≤
                ∑ k ∈ H.support, ∑ α' : Fin b, ∑ γ' : Fin b,
                  Real.exp (∑ j : Fin d, |(k j : ℝ) * u j|) * ‖H k α' γ'‖ := by
              refine Finset.sum_le_sum fun k _ => ?_
              have h1 := Finset.single_le_sum
                (f := fun γ' : Fin b => Real.exp (∑ j : Fin d, |(k j : ℝ) * u j|) * ‖H k α γ'‖)
                (fun _ _ => by positivity) (Finset.mem_univ γ)
              have h2 := Finset.single_le_sum
                (f := fun α' : Fin b => ∑ γ' : Fin b,
                  Real.exp (∑ j : Fin d, |(k j : ℝ) * u j|) * ‖H k α' γ'‖)
                (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ α)
              exact le_trans h1 h2
            linarith
    change ‖Z.det‖ ≤ M_poly
    rw [Matrix.det_apply]
    calc ‖∑ σ : Equiv.Perm (Fin b), Equiv.Perm.sign σ • ∏ i : Fin b, Z (σ i) i‖
        ≤ ∑ σ : Equiv.Perm (Fin b), ‖Equiv.Perm.sign σ • ∏ i : Fin b, Z (σ i) i‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin b), B_ent ^ b := by
          refine Finset.sum_le_sum fun σ _ => ?_
          have hsign : ‖Equiv.Perm.sign σ • ∏ i : Fin b, Z (σ i) i‖ =
              ‖∏ i : Fin b, Z (σ i) i‖ := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [hsign, norm_prod]
          calc ∏ i : Fin b, ‖Z (σ i) i‖
              ≤ ∏ _i : Fin b, B_ent := by
                gcongr with i _
                exact hent (σ i) i
            _ = B_ent ^ b := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = M_poly := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcont_log : Continuous (fun θ : Fin d → ℝ =>
      Real.log (max s₀ ‖charPolySymbol H E u θ‖)) := by
    refine Continuous.log (continuous_const.max hcont_poly.norm) fun θ => ?_
    exact ne_of_gt (lt_of_lt_of_le hs₀_pos (le_max_left _ _))
  have hint_max : Integrable (fun θ => Real.log (max s₀ ‖charPolySymbol H E u θ‖))
      (torusProbMeasure d) := by
    refine Integrable.of_bound hcont_log.aestronglyMeasurable
      (max |Real.log s₀| |Real.log (max s₀ M_poly)|) (Filter.Eventually.of_forall fun θ => ?_)
    rw [Real.norm_eq_abs]
    have hlo : Real.log s₀ ≤ Real.log (max s₀ ‖charPolySymbol H E u θ‖) :=
      Real.log_le_log hs₀_pos (le_max_left _ _)
    have hhi : Real.log (max s₀ ‖charPolySymbol H E u θ‖) ≤ Real.log (max s₀ M_poly) :=
      Real.log_le_log (lt_of_lt_of_le hs₀_pos (le_max_left _ _))
        (max_le_max_left s₀ (hpoly_bdd θ))
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Real.log s₀), le_max_left |Real.log s₀| |Real.log (max s₀ M_poly)|]
    · linarith [le_abs_self (Real.log (max s₀ M_poly)),
        le_max_right |Real.log s₀| |Real.log (max s₀ M_poly)|]
  refine ⟨hint_max, ?_⟩
  let Δ : (Fin d → ℝ) → ℝ := fun θ =>
    max 0 (Real.log (max s₀ ‖charPolySymbol H E u θ‖) - Real.log ‖charPolySymbol H E u θ‖)
  have hint_Δ : Integrable Δ (torusProbMeasure d) :=
    (integrable_const (0 : ℝ)).sup (hint_max.sub (hint u))
  have hdiff_le : (∫ θ, Real.log (max s₀ ‖charPolySymbol H E u θ‖) ∂(torusProbMeasure d)) -
      ronkinReal H E u ≤ ∫ θ, Δ θ ∂(torusProbMeasure d) := by
    rw [ronkinReal, ← integral_sub hint_max (hint u)]
    exact integral_mono (hint_max.sub (hint u)) hint_Δ fun θ => le_max_right _ _
  -- Pointwise telescoping indicator bound on ENNReal.ofReal (Δ θ)
  let E_n : ℕ → Set (Fin d → ℝ) := fun n =>
    {θ : Fin d → ℝ | ‖charPolySymbol H E u θ‖ < 2 * s₀ / (2 : ℝ) ^ n}
  have hE_meas : ∀ n : ℕ, MeasurableSet (E_n n) := fun n =>
    measurableSet_lt hcont_poly.norm.measurable measurable_const
  have hpt : ∀ θ : Fin d → ℝ,
      ENNReal.ofReal (Δ θ) ≤ ∑' n : ℕ, Set.indicator (E_n n) 1 θ := by
    intro θ
    set x := ‖charPolySymbol H E u θ‖
    by_cases hx0 : x = 0
    · have hΔ0 : Δ θ = 0 := by
        dsimp only [Δ]
        rw [show ‖charPolySymbol H E u θ‖ = 0 from hx0, max_eq_left (le_of_lt hs₀_pos),
          Real.log_zero, sub_zero]
        exact max_eq_left (Real.log_nonpos (le_of_lt hs₀_pos) (by linarith))
      simp [hΔ0]
    · have hx_pos : 0 < x := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
      by_cases hxs : s₀ ≤ x
      · have hΔ0 : Δ θ = 0 := by
          simp only [Δ, show ‖charPolySymbol H E u θ‖ = x from rfl, max_eq_right hxs, sub_self,
            max_self]
        simp [hΔ0]
      · have hlt_s : x < s₀ := lt_of_not_ge hxs
        have hdiv_gt1 : 1 < s₀ / x := (one_lt_div hx_pos).mpr hlt_s
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
        have hlog2_le1 : Real.log 2 ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        set N : ℕ := Nat.floor (Real.log (s₀ / x) / Real.log 2)
        have hlog_lt : Real.log (s₀ / x) < (N + 1 : ℝ) := by
          have h1 : Real.log (s₀ / x) / Real.log 2 < (N : ℝ) + 1 := Nat.lt_floor_add_one _
          have h2 : Real.log (s₀ / x) < ((N : ℝ) + 1) * Real.log 2 :=
            (div_lt_iff₀ hlog2_pos).mp h1
          have hN1 : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
          nlinarith
        have hΔ_le : Δ θ ≤ (N + 1 : ℝ) := by
          simp only [Δ, show ‖charPolySymbol H E u θ‖ = x from rfl,
            max_eq_left (le_of_lt hlt_s)]
          rw [← Real.log_div (ne_of_gt hs₀_pos) (ne_of_gt hx_pos)]
          exact max_le (by positivity) (le_of_lt hlog_lt)
        have hmem_n : ∀ n ∈ Finset.range (N + 1), θ ∈ E_n n := by
          intro n hn
          rw [Finset.mem_range] at hn
          have hn_le : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : n ≤ N)
          have hfl : (N : ℝ) ≤ Real.log (s₀ / x) / Real.log 2 :=
            Nat.floor_le (div_nonneg (le_of_lt (Real.log_pos hdiv_gt1)) (le_of_lt hlog2_pos))
          have hmul : (n : ℝ) * Real.log 2 ≤ Real.log (s₀ / x) :=
            (le_div_iff₀ hlog2_pos).mp (le_trans hn_le hfl)
          have hpow : (2 : ℝ) ^ n ≤ s₀ / x := by
            rw [← Real.log_le_log_iff (by positivity) (lt_trans zero_lt_one hdiv_gt1),
              Real.log_pow]
            exact hmul
          have hx_le : x ≤ s₀ / (2 : ℝ) ^ n := by
            rw [le_div_iff₀ (by positivity), mul_comm]
            exact (le_div_iff₀ hx_pos).mp hpow
          have hstrict : s₀ / (2 : ℝ) ^ n < 2 * s₀ / (2 : ℝ) ^ n :=
            div_lt_div_of_pos_right (by linarith) (by positivity)
          exact lt_of_le_of_lt hx_le hstrict
        calc ENNReal.ofReal (Δ θ)
            ≤ ENNReal.ofReal (N + 1 : ℝ) := ENNReal.ofReal_le_ofReal hΔ_le
          _ = ∑ n ∈ Finset.range (N + 1), (1 : ENNReal) := by
              simp [ENNReal.ofReal_add]
          _ ≤ ∑ n ∈ Finset.range (N + 1),
                Set.indicator (E_n n) 1 θ := by
              refine Finset.sum_le_sum fun n hn => ?_
              rw [Set.indicator_of_mem (hmem_n n hn), Pi.one_apply]
          _ ≤ ∑' n : ℕ, Set.indicator (E_n n) 1 θ :=
              ENNReal.sum_le_tsum (Finset.range (N + 1))
  set r : ℝ := ((2 : ℝ) ^ β_exp)⁻¹
  have h2β_gt1 : (1 : ℝ) < (2 : ℝ) ^ β_exp := Real.one_lt_rpow one_lt_two hβ
  have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < 1 := inv_lt_one_of_one_lt₀ h2β_gt1
  have hlint : (∫⁻ θ, ENNReal.ofReal (Δ θ) ∂(torusProbMeasure d)) ≤
      ENNReal.ofReal ((C_tail * (2 : ℝ) ^ β_exp / (1 - r)) * s₀ ^ β_exp) := by
    calc (∫⁻ θ, ENNReal.ofReal (Δ θ) ∂(torusProbMeasure d))
        ≤ ∫⁻ θ, (∑' n : ℕ, Set.indicator (E_n n) 1 θ)
            ∂(torusProbMeasure d) := lintegral_mono hpt
      _ = ∑' n : ℕ, ∫⁻ θ, Set.indicator (E_n n) 1 θ
            ∂(torusProbMeasure d) :=
          lintegral_tsum fun n => (measurable_const.indicator (hE_meas n)).aemeasurable
      _ = ∑' n : ℕ, torusProbMeasure d (E_n n) := by
          congr 1; ext n
          rw [lintegral_indicator_one (hE_meas n)]
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (C_tail * (2 * s₀) ^ β_exp * r ^ n) := by
          refine ENNReal.tsum_le_tsum fun n => ?_
          have hsn_pos : 0 < 2 * s₀ / (2 : ℝ) ^ n := by positivity
          have hsn_le1 : 2 * s₀ / (2 : ℝ) ^ n ≤ 1 := by
            have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ one_le_two
            calc 2 * s₀ / (2 : ℝ) ^ n ≤ 2 * s₀ / 1 :=
                  div_le_div_of_nonneg_left (by positivity) zero_lt_one hpow1
              _ ≤ 1 := by linarith
          calc torusProbMeasure d (E_n n)
              ≤ ENNReal.ofReal (C_tail * (2 * s₀ / (2 : ℝ) ^ n) ^ β_exp) :=
                htail u _ hsn_pos hsn_le1
            _ = ENNReal.ofReal (C_tail * (2 * s₀) ^ β_exp * r ^ n) := by
                congr 1
                rw [Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv,
                  ← mul_assoc, ← Real.rpow_natCast 2 n, ← Real.rpow_mul two_pos.le,
                  mul_comm (n : ℝ) β_exp, Real.rpow_mul two_pos.le, Real.rpow_natCast,
                  inv_pow]
      _ = ENNReal.ofReal ((C_tail * (2 : ℝ) ^ β_exp / (1 - r)) * s₀ ^ β_exp) := by
          have hsumm : Summable (fun n : ℕ => C_tail * (2 * s₀) ^ β_exp * r ^ n) :=
            (summable_geometric_of_lt_one (le_of_lt hr_pos) hr_lt1).mul_left _
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsumm,
            tsum_mul_left, tsum_geometric_of_lt_one (le_of_lt hr_pos) hr_lt1,
            Real.mul_rpow two_pos.le (le_of_lt hs₀_pos)]
          congr 1
          ring
  have hΔ_int_eq : (∫ θ, Δ θ ∂(torusProbMeasure d)) =
      (∫⁻ θ, ENNReal.ofReal (Δ θ) ∂(torusProbMeasure d)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun θ => le_max_left _ _)
      hint_Δ.aestronglyMeasurable
  have hΔ_int_le : (∫ θ, Δ θ ∂(torusProbMeasure d)) ≤
      (C_tail * (2 : ℝ) ^ β_exp / (1 - r)) * s₀ ^ β_exp := by
    rw [hΔ_int_eq]
    have hnn : 0 ≤ (C_tail * (2 : ℝ) ^ β_exp / (1 - r)) * s₀ ^ β_exp :=
      mul_nonneg (div_nonneg (by positivity) (by linarith)) (by positivity)
    calc (∫⁻ θ, ENNReal.ofReal (Δ θ) ∂(torusProbMeasure d)).toReal
        ≤ (ENNReal.ofReal ((C_tail * (2 : ℝ) ^ β_exp / (1 - r)) * s₀ ^ β_exp)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
      _ = (C_tail * (2 : ℝ) ^ β_exp / (1 - r)) * s₀ ^ β_exp := ENNReal.toReal_ofReal hnn
  linarith

/-- Existence of a frequency twist `α` on a cube of side `m' > 0` whose clipped log singular-value
sum is at most `(m')^d R_E(u) + (m')^d * C_exc * s₀^β`. -/
private lemma exists_twist_clipLog_le_ronkin_add_tail {d b : ℕ} (hb : 1 ≤ b)
    (H : Symbol d b) (E : ℂ) {m' : ℕ} (hm' : 0 < m')
    {C_tail β_exp : ℝ} (hC : 0 < C_tail) (hβ : 0 < β_exp)
    (htail : ∀ (u : Fin d → ℝ) (s : ℝ), 0 < s → s ≤ 1 →
      torusProbMeasure d {θ : Fin d → ℝ | ‖charPolySymbol H E u θ‖ < s} ≤
        ENNReal.ofReal (C_tail * s ^ β_exp))
    (hint : ∀ u : Fin d → ℝ,
      Integrable (fun θ => Real.log ‖charPolySymbol H E u θ‖) (torusProbMeasure d))
    (u : Fin d → ℝ) {Q M_op : ℝ} (hQ : 0 ≤ Q) (hM : 1 ≤ M_op)
    (hZ_op : ∀ (θ : Fin d → ℝ) (l : ℕ),
      (Matrix.toEuclideanLin
        (evalSymbolExp H u θ - E • (1 : Matrix (Fin b) (Fin b) ℂ))ᴴ).singularValues l ≤ M_op)
    (hs₀_le : M_op ^ (b - 1) * Real.exp (-Q) ≤ 1 / 2) :
    ∃ α : Fin d → ℝ,
      (∑ j ∈ Finset.range (Fintype.card ((Fin d → Fin m') × Fin b)),
        AmoebaRonkin.Foundations.WeylSingularValues.clipLog Q
          ((Matrix.toEuclideanLin (periodicCubeMatrix H E m' u α)ᴴ).singularValues j)) ≤
      ((m' : ℝ) ^ d) *
        (ronkinReal H E u +
          (C_tail * (2 : ℝ) ^ β_exp / (1 - ((2 : ℝ) ^ β_exp)⁻¹)) *
            (M_op ^ (b - 1) * Real.exp (-Q)) ^ β_exp) := by
  have : IsProbabilityMeasure (torusProbMeasure d) :=
    AmoebaRonkin.Pipeline.WP1_Ronkin.torusProbMeasure_isProbability d
  set s₀ : ℝ := M_op ^ (b - 1) * Real.exp (-Q)
  have hs₀_pos : 0 < s₀ := by
    have : 0 < M_op := lt_of_lt_of_le zero_lt_one hM
    positivity
  obtain ⟨hint_max, hint_bound⟩ :=
    integral_log_max_le_ronkin_add_tail H E hC hβ htail hint u hs₀_pos hs₀_le
  obtain ⟨hint_ξ, havg⟩ := integral_sum_torusMode hm' hint_max
  let F : (Fin d → ℝ) → ℝ := fun β =>
    ∑ ξ : Fin d → Fin m', Real.log (max s₀ ‖charPolySymbol H E u (torusMode m' β ξ)‖)
  have hint_F : Integrable F (torusProbMeasure d) :=
    integrable_finsetSum Finset.univ fun ξ _ => hint_ξ ξ
  have hex_β : ∃ β : Fin d → ℝ, F β ≤ ∫ β', F β' ∂(torusProbMeasure d) := by
    by_contra hall
    push Not at hall
    set μ_mean : ℝ := ∫ β', F β' ∂(torusProbMeasure d)
    have hint_diff : Integrable (fun β => F β - μ_mean) (torusProbMeasure d) :=
      hint_F.sub (integrable_const μ_mean)
    have hint_zero : ∫ β, (F β - μ_mean) ∂(torusProbMeasure d) = 0 := by
      rw [integral_sub hint_F (integrable_const μ_mean), integral_const, probReal_univ,
        one_smul, sub_self]
    have hae_nn : 0 ≤ᵐ[torusProbMeasure d] (fun β => F β - μ_mean) :=
      Filter.Eventually.of_forall fun β => le_of_lt (sub_pos.mpr (hall β))
    have hae_eq0 : (fun β => F β - μ_mean) =ᵐ[torusProbMeasure d] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hae_nn hint_diff).mp hint_zero
    have hae_false : ∀ᵐ _β ∂(torusProbMeasure d), False := by
      filter_upwards [hae_eq0] with β hβ0
      exact ne_of_gt (sub_pos.mpr (hall β)) hβ0
    rw [ae_iff] at hae_false
    simp only [not_false_eq_true, Set.ofPred_true, measure_univ] at hae_false
    exact one_ne_zero hae_false
  obtain ⟨β, hβ_le⟩ := hex_β
  refine ⟨-β, ?_⟩
  rw [periodicCubeMatrix_clipLog_sum_eq H E hm' u β Q]
  calc (∑ ξ : Fin d → Fin m',
          ∑ l ∈ Finset.range b,
            AmoebaRonkin.Foundations.WeylSingularValues.clipLog Q
              ((Matrix.toEuclideanLin
                (evalSymbolExp H u (torusMode m' β ξ) -
                  E • (1 : Matrix (Fin b) (Fin b) ℂ))ᴴ).singularValues l))
      ≤ F β := by
        refine Finset.sum_le_sum fun ξ _ => ?_
        set W := (evalSymbolExp H u (torusMode m' β ξ) - E • (1 : Matrix (Fin b) (Fin b) ℂ))ᴴ
        have hW_det : ‖W.det‖ = ‖charPolySymbol H E u (torusMode m' β ξ)‖ := by
          dsimp only [W, charPolySymbol]
          rw [Matrix.det_conjTranspose, norm_star]
        rw [← hW_det]
        exact sum_clipLog_le_log_max_det hb W hQ hM (hZ_op (torusMode m' β ξ))
    _ ≤ ∫ β', F β' ∂(torusProbMeasure d) := hβ_le
    _ = ((m' : ℝ) ^ d) *
          ∫ θ, Real.log (max s₀ ‖charPolySymbol H E u θ‖) ∂(torusProbMeasure d) := havg
    _ ≤ ((m' : ℝ) ^ d) *
          (ronkinReal H E u +
            (C_tail * (2 : ℝ) ^ β_exp / (1 - ((2 : ℝ) ^ β_exp)⁻¹)) * s₀ ^ β_exp) :=
        mul_le_mul_of_nonneg_left hint_bound (by positivity)

/-- Existence of a frequency twist `α` on a cube of side `m' > 0` with nonzero determinant and
`log ‖(periodicCubeMatrix H E m' u α).det‖ ≥ (m')^d R_E(u)` (Lemma 2.2 final sentence & §3). -/
private lemma exists_twist_det_ge_ronkin {d b : ℕ} (H : Symbol d b) (E : ℂ)
    {m' : ℕ} (hm' : 0 < m')
    {C_tail β_exp : ℝ} (hC : 0 < C_tail) (hβ : 0 < β_exp)
    (htail : ∀ (u : Fin d → ℝ) (s : ℝ), 0 < s → s ≤ 1 →
      torusProbMeasure d {θ : Fin d → ℝ | ‖charPolySymbol H E u θ‖ < s} ≤
        ENNReal.ofReal (C_tail * s ^ β_exp))
    (hint : ∀ u : Fin d → ℝ,
      Integrable (fun θ => Real.log ‖charPolySymbol H E u θ‖) (torusProbMeasure d))
    (u : Fin d → ℝ) :
    ∃ α : Fin d → ℝ,
      (periodicCubeMatrix H E m' u α).det ≠ 0 ∧
      ((m' : ℝ) ^ d) * ronkinReal H E u ≤
        Real.log ‖(periodicCubeMatrix H E m' u α).det‖ := by
  have : IsProbabilityMeasure (torusProbMeasure d) :=
    AmoebaRonkin.Pipeline.WP1_Ronkin.torusProbMeasure_isProbability d
  have hzero_meas : torusProbMeasure d {θ : Fin d → ℝ | charPolySymbol H E u θ = 0} = 0 := by
    apply le_antisymm _ zero_le
    rw [← ENNReal.ofReal_zero]
    by_contra hgt
    push Not at hgt
    set δ := (torusProbMeasure d {θ : Fin d → ℝ | charPolySymbol H E u θ = 0}).toReal
    have hδ_pos : 0 < δ :=
      ENNReal.toReal_pos (ne_of_gt (lt_of_le_of_lt zero_le hgt)) (measure_ne_top _ _)
    -- Pick k : ℕ large enough that C_tail * (1 / 2^k)^β < δ
    have h2β_gt1 : (1 : ℝ) < (2 : ℝ) ^ β_exp := Real.one_lt_rpow one_lt_two hβ
    have htend : Tendsto (fun k : ℕ => C_tail * (((2 : ℝ) ^ β_exp)⁻¹) ^ k) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by positivity) (inv_lt_one_of_one_lt₀ h2β_gt1)).const_mul C_tail
    obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hδ_pos)).exists
    set s : ℝ := ((2 : ℝ) ^ k)⁻¹
    have hs_pos : 0 < s := by positivity
    have hs_le1 : s ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
    have hsub : {θ : Fin d → ℝ | charPolySymbol H E u θ = 0} ⊆
        {θ : Fin d → ℝ | ‖charPolySymbol H E u θ‖ < s} := by
      intro θ hθ
      change charPolySymbol H E u θ = 0 at hθ
      change ‖charPolySymbol H E u θ‖ < s
      rw [hθ, norm_zero]
      exact hs_pos
    have hmeas_le : torusProbMeasure d {θ : Fin d → ℝ | charPolySymbol H E u θ = 0} ≤
        ENNReal.ofReal (C_tail * s ^ β_exp) :=
      le_trans (measure_mono hsub) (htail u s hs_pos hs_le1)
    have hs_pow : C_tail * s ^ β_exp = C_tail * (((2 : ℝ) ^ β_exp)⁻¹) ^ k := by
      simp only [s]
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast 2 k,
        ← Real.rpow_mul two_pos.le, mul_comm (k : ℝ) β_exp, Real.rpow_mul two_pos.le,
        Real.rpow_natCast, inv_pow]
    have hδ_le : δ ≤ C_tail * (((2 : ℝ) ^ β_exp)⁻¹) ^ k := by
      rw [← hs_pow]
      calc δ ≤ (ENNReal.ofReal (C_tail * s ^ β_exp)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
        _ = C_tail * s ^ β_exp := ENNReal.toReal_ofReal (by positivity)
    linarith
  let Z_bad : Set (Fin d → ℝ) :=
    ⋃ ξ : Fin d → Fin m', {β : Fin d → ℝ | charPolySymbol H E u (torusMode m' β ξ) = 0}
  have hZ_bad_zero : torusProbMeasure d Z_bad = 0 := by
    apply le_antisymm _ zero_le
    refine le_trans (measure_iUnion_le _) ?_
    suffices ∀ ξ : Fin d → Fin m',
        torusProbMeasure d {β : Fin d → ℝ | charPolySymbol H E u (torusMode m' β ξ) = 0} = 0 by
      simp [this]
    intro ξ
    have hmeas_mode : Measurable (fun β : Fin d → ℝ => torusMode m' β ξ) := by
      refine Measurable.of_eval fun j => ?_
      simp only [torusMode]
      exact ((measurable_pi_apply j).add measurable_const).div_const _
    have hcont_poly : Continuous (fun θ : Fin d → ℝ => charPolySymbol H E u θ) :=
      continuous_charPolySymbol H E u
    have hzero_mset : MeasurableSet {θ : Fin d → ℝ | charPolySymbol H E u θ = 0} :=
      (isClosed_singleton.preimage hcont_poly).measurableSet
    have hpre : {β : Fin d → ℝ | charPolySymbol H E u (torusMode m' β ξ) = 0} =
        (fun β => torusMode m' β ξ) ⁻¹' {θ : Fin d → ℝ | charPolySymbol H E u θ = 0} := rfl
    rw [hpre, ← Measure.map_apply hmeas_mode hzero_mset, torusMode_map_eq_restrict hm' ξ,
      Measure.smul_apply, smul_eq_mul]
    have hle0 : ((torusProbMeasure d).restrict
        (Set.univ.pi fun j =>
          Set.Ioc (2 * Real.pi * ((ξ j : ℕ) : ℝ) / (m' : ℝ))
                  (2 * Real.pi * (((ξ j : ℕ) : ℝ) + 1) / (m' : ℝ))))
        {θ | charPolySymbol H E u θ = 0} ≤ 0 := by
      rw [← hzero_meas]
      exact Measure.restrict_apply_le _ _
    rw [nonpos_iff_eq_zero.mp hle0, mul_zero]
  obtain ⟨hint_ξ, havg⟩ := integral_sum_torusMode hm' (hint u)
  let F : (Fin d → ℝ) → ℝ := fun β =>
    ∑ ξ : Fin d → Fin m', Real.log ‖charPolySymbol H E u (torusMode m' β ξ)‖
  have hint_F : Integrable F (torusProbMeasure d) :=
    integrable_finsetSum Finset.univ fun ξ _ => hint_ξ ξ
  set M_target : ℝ := ((m' : ℝ) ^ d) * ronkinReal H E u
  have havg_eq : ∫ β, F β ∂(torusProbMeasure d) = M_target := havg
  have hex_good : ∃ β : Fin d → ℝ, β ∉ Z_bad ∧ M_target ≤ F β := by
    by_contra hall
    push Not at hall
    have hae_lt : ∀ᵐ β ∂(torusProbMeasure d), F β < M_target := by
      rw [ae_iff]
      refine nonpos_iff_eq_zero.mp (le_trans (measure_mono ?_) (le_of_eq hZ_bad_zero))
      intro β hβ
      by_contra hnotbad
      exact hβ (hall β hnotbad)
    have hint_diff : Integrable (fun β => M_target - F β) (torusProbMeasure d) :=
      (integrable_const M_target).sub hint_F
    have hint_zero : ∫ β, (M_target - F β) ∂(torusProbMeasure d) = 0 := by
      rw [integral_sub (integrable_const M_target) hint_F, integral_const, probReal_univ,
        one_smul, havg_eq, sub_self]
    have hae_nn : 0 ≤ᵐ[torusProbMeasure d] (fun β => M_target - F β) := by
      filter_upwards [hae_lt] with β hβ
      exact le_of_lt (sub_pos.mpr hβ)
    have hae_eq0 : (fun β => M_target - F β) =ᵐ[torusProbMeasure d] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hae_nn hint_diff).mp hint_zero
    have hae_false : ∀ᵐ _β ∂(torusProbMeasure d), False := by
      filter_upwards [hae_lt, hae_eq0] with β hlt h0
      exact ne_of_gt (sub_pos.mpr hlt) h0
    rw [ae_iff] at hae_false
    simp only [not_false_eq_true, Set.ofPred_true, measure_univ] at hae_false
    exact one_ne_zero hae_false
  obtain ⟨β, hnotbad, hF_ge⟩ := hex_good
  have hne_ξ : ∀ ξ : Fin d → Fin m', charPolySymbol H E u (torusMode m' β ξ) ≠ 0 := by
    intro ξ h0
    apply hnotbad
    exact Set.mem_iUnion.mpr ⟨ξ, h0⟩
  refine ⟨-β, ?_, ?_⟩
  · rw [periodicCubeMatrix_det_eq_prod H E hm' u β]
    exact Finset.prod_ne_zero_iff.mpr fun ξ _ => hne_ξ ξ
  · rw [periodicCubeMatrix_det_eq_prod H E hm' u β, norm_prod,
      Real.log_prod fun ξ _ => norm_ne_zero_iff.mpr (hne_ξ ξ)]
    exact hF_ge

/-! ### Stage 3: Hyperplane Slabs, Dyadic Cube Partition & Unified Local Volume Bound -/

private lemma exp_neg_one_and_log_four_bounds :
    Real.exp (-1 : ℝ) ≤ 1 / 2 ∧ (1 : ℝ) ≤ Real.log 4 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 2 : ℝ))
    linarith
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [Real.exp_neg] at hhalf
    have hpos := Real.exp_pos (1 / 2 : ℝ)
    have h1 := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 2) hpos).mp hhalf
    norm_num at h1
    exact h1
  have hexp1_le4 : Real.exp 1 ≤ 4 := by
    have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 2 * 2 :=
      mul_le_mul hexp_half hexp_half (le_of_lt (Real.exp_pos _)) (by norm_num)
    rw [← Real.exp_add] at hsq
    norm_num at hsq
    exact hsq
  refine ⟨?_, ?_⟩
  · rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h2
  · rw [← Real.log_exp (1 : ℝ)]
    exact Real.log_le_log (Real.exp_pos 1) hexp1_le4

private lemma exists_pow_two_bounds :
    ∀ n : ℕ, 1 ≤ n → ∃ K : ℕ, n < 2 ^ K ∧ 2 ^ K ≤ 4 * n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst h1; exact ⟨1, by norm_num, by norm_num⟩
    · obtain ⟨K', hlt, hle⟩ := ih (n / 2) (Nat.div_lt_self (by omega) (by norm_num)) (by omega)
      refine ⟨K' + 1, ?_, ?_⟩ <;> simp only [pow_succ] <;> omega

private lemma int_le_of_real_le {a b : ℤ} (h : (a : ℝ) ≤ (b : ℝ)) : a ≤ b :=
  (Int.cast_le (R := ℝ)).mp h

private lemma int_lt_of_real_lt {a b : ℤ} (h : (a : ℝ) < (b : ℝ)) : a < b :=
  (Int.cast_lt (R := ℝ)).mp h

private lemma int_sub_lt_of_natAbs_lt {a b : ℤ} {r : ℕ} (h : (a - b).natAbs < r) :
    -(r : ℤ) < a - b ∧ a - b < (r : ℤ) := by
  omega

private lemma real_abs_le_of_natAbs_lt {k : ℤ} {r : ℕ} (h : k.natAbs < r) :
    |(k : ℝ)| ≤ (r : ℝ) := by
  have h1 : -(r : ℤ) ≤ k := by omega
  have h2 : k ≤ (r : ℤ) := by omega
  have hr1 := (Int.cast_le (R := ℝ)).mpr h1
  have hr2 := (Int.cast_le (R := ℝ)).mpr h2
  push_cast at hr1 hr2
  exact abs_le.mpr ⟨hr1, hr2⟩

private lemma real_sub_abs_le_nat {a b : ℤ} {n : ℕ}
    (h1 : -(n : ℤ) ≤ a - b) (h2 : a - b ≤ (n : ℤ)) :
    |(a : ℝ) - (b : ℝ)| ≤ (n : ℝ) := by
  have hr1 := (Int.cast_le (R := ℝ)).mpr h1
  have hr2 := (Int.cast_le (R := ℝ)).mpr h2
  rw [Int.cast_neg, Int.cast_natCast, Int.cast_sub] at hr1
  rw [Int.cast_sub, Int.cast_natCast] at hr2
  exact abs_le.mpr ⟨hr1, hr2⟩

private lemma euclidDot_abs_le_mul_euclidNorm {d : ℕ} (a b : Fin d → ℝ) :
    |euclidDot a b| ≤ euclidNorm a * euclidNorm b := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have hsq : (euclidDot a b) ^ 2 ≤ (euclidNorm a * euclidNorm b) ^ 2 := by
    rw [mul_pow, euclidNorm, euclidNorm,
      Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (a i)),
      Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (b i))]
    exact hcs
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

private lemma euclidNorm_le_card_mul_pi_norm {d : ℕ} (v : Fin d → ℝ) :
    euclidNorm v ≤ (d : ℝ) * ‖v‖ := by
  have hnn : 0 ≤ (d : ℝ) * ‖v‖ := mul_nonneg (Nat.cast_nonneg d) (norm_nonneg v)
  rw [euclidNorm, ← Real.sqrt_sq hnn]
  apply Real.sqrt_le_sqrt
  calc ∑ i : Fin d, (v i) ^ 2
      ≤ ∑ _i : Fin d, ‖v‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hi : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hi 2
    _ = (d : ℝ) * ‖v‖ ^ 2 := by simp
    _ ≤ ((d : ℝ) * ‖v‖) ^ 2 := by
        rw [mul_pow]
        have hd_le : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
          rcases Nat.eq_zero_or_pos d with rfl | hd_pos
          · norm_num
          · have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd_pos
            nlinarith
        exact mul_le_mul_of_nonneg_right hd_le (sq_nonneg ‖v‖)

private lemma pi_norm_le_euclidNorm {d : ℕ} (v : Fin d → ℝ) (j : Fin d) :
    |v j| ≤ euclidNorm v := by
  rw [euclidNorm, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  exact Finset.single_le_sum (f := fun i : Fin d => (v i) ^ 2)
    (fun i _ => sq_nonneg (v i)) (Finset.mem_univ j)

private lemma euclidNorm_add_le {d : ℕ} (u v : Fin d → ℝ) :
    euclidNorm (u + v) ≤ euclidNorm u + euclidNorm v := by
  have hnn : 0 ≤ euclidNorm u + euclidNorm v :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq hnn, euclidNorm]
  apply Real.sqrt_le_sqrt
  have hsum : ∑ i : Fin d, ((u + v) i) ^ 2 =
      (∑ i : Fin d, (u i) ^ 2) + 2 * euclidDot u v + (∑ i : Fin d, (v i) ^ 2) := by
    simp only [euclidDot, Pi.add_apply]
    have : ∀ i : Fin d, (u i + v i) ^ 2 = (u i) ^ 2 + 2 * (u i * v i) + (v i) ^ 2 :=
      fun i => by ring
    simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hu_sq : ∑ i : Fin d, (u i) ^ 2 = (euclidNorm u) ^ 2 :=
    (Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (u i))).symm
  have hv_sq : ∑ i : Fin d, (v i) ^ 2 = (euclidNorm v) ^ 2 :=
    (Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (v i))).symm
  have hdot : euclidDot u v ≤ euclidNorm u * euclidNorm v :=
    le_trans (le_abs_self _) (euclidDot_abs_le_mul_euclidNorm u v)
  rw [hsum, hu_sq, hv_sq]
  nlinarith

/-- Lattice point count in a hyperplane slab `|⟨n, x⟩ - c₀| ≤ H_slab` intersected with
`[-R_box, R_box]^d` (`‖n‖_2 = 1`, `R_box ≥ 0`, `H_slab ≥ 1`). -/
private lemma card_hyperplaneSlab_le {d : ℕ} (hd : 1 ≤ d)
    (n : Fin d → ℝ) (hn : euclidNorm n = 1) (c₀ : ℝ)
    {R_box : ℤ} (hR : 0 ≤ R_box) {H_slab : ℝ} (hH : 1 ≤ H_slab)
    (S : Finset (Fin d → ℤ))
    (hS_box : ∀ x ∈ S, ∀ j : Fin d, -R_box ≤ x j ∧ x j ≤ R_box)
    (hS_slab : ∀ x ∈ S, |euclidDot n (siteToReal x) - c₀| ≤ H_slab) :
    (S.card : ℝ) ≤ (2 * (d : ℝ) + 2) * (2 * (R_box : ℝ) + 1) ^ (d - 1) * H_slab := by
  have hne : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hsum_sq : ∑ j : Fin d, (n j) ^ 2 = 1 := by
    have h1 := congrArg (· ^ 2) hn
    rwa [euclidNorm, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg (n j)), one_pow] at h1
  obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image Finset.univ (fun j : Fin d => |n j|)
    Finset.univ_nonempty
  have hnj₀_ge : (1 : ℝ) / (d : ℝ) ≤ |n j₀| := by
    by_contra hlt
    have hlt' : |n j₀| < 1 / (d : ℝ) := lt_of_not_ge hlt
    have h1_le : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ hd_ge1 (le_of_lt hd_pos)
    have hsq_lt : |n j₀| ^ 2 < 1 / (d : ℝ) := by
      have : |n j₀| * |n j₀| ≤ |n j₀| * 1 :=
        mul_le_mul_of_nonneg_left (le_trans (le_of_lt hlt') h1_le) (abs_nonneg _)
      nlinarith
    have hsum_lt : ∑ j : Fin d, (n j) ^ 2 < 1 := by
      calc ∑ j : Fin d, (n j) ^ 2
          ≤ ∑ _j : Fin d, |n j₀| ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hj₀_max j (Finset.mem_univ j)) 2
        _ = (d : ℝ) * |n j₀| ^ 2 := by simp
        _ < (d : ℝ) * (1 / (d : ℝ)) := mul_lt_mul_of_pos_left hsq_lt hd_pos
        _ = 1 := mul_one_div_cancel (ne_of_gt hd_pos)
    linarith
  have hnj₀_pos : 0 < |n j₀| := lt_of_lt_of_le (by positivity) hnj₀_ge
  have hnj₀_ne : n j₀ ≠ 0 := abs_pos.mp hnj₀_pos
  set K_w : ℕ := Nat.floor (2 * (d : ℝ) * H_slab) + 2
  let baseGrid : Finset ({j : Fin d // j ≠ j₀} → ℤ) :=
    Fintype.piFinset fun _ => Finset.Icc (-R_box) R_box
  let fiber : ({j : Fin d // j ≠ j₀} → ℤ) → Finset (Fin d → ℤ) := fun m =>
    let rest : ℝ := ∑ j : {j : Fin d // j ≠ j₀}, n j.1 * (m j : ℝ)
    let center : ℝ := (c₀ - rest) / n j₀
    let a : ℤ := Int.floor (center - (d : ℝ) * H_slab)
    (Finset.Ico a (a + (K_w : ℤ))).image (fun z₀ : ℤ => fun j : Fin d =>
      if h : j = j₀ then z₀ else m ⟨j, h⟩)
  have hsub : S ⊆ baseGrid.biUnion fiber := by
    intro x hx
    rw [Finset.mem_biUnion]
    let m : {j : Fin d // j ≠ j₀} → ℤ := fun j => x j.1
    have hm_mem : m ∈ baseGrid := by
      simp only [baseGrid, Fintype.mem_piFinset, Finset.mem_Icc]
      intro j
      exact hS_box x hx j.1
    refine ⟨m, hm_mem, ?_⟩
    simp only [fiber, Finset.mem_image]
    set rest : ℝ := ∑ j : {j : Fin d // j ≠ j₀}, n j.1 * (m j : ℝ)
    set center : ℝ := (c₀ - rest) / n j₀
    set a : ℤ := Int.floor (center - (d : ℝ) * H_slab)
    have hdot_split : euclidDot n (siteToReal x) = n j₀ * (x j₀ : ℝ) + rest := by
      simp only [euclidDot, siteToReal]
      rw [← Finset.add_sum_erase Finset.univ (fun j : Fin d => n j * (x j : ℝ))
        (Finset.mem_univ j₀)]
      congr 1
      have hbij : (∑ j ∈ Finset.univ.erase j₀, n j * (x j : ℝ)) =
          ∑ j : {j : Fin d // j ≠ j₀}, n j.1 * (x j.1 : ℝ) := by
        rw [← Finset.sum_subtype (Finset.univ.erase j₀)
          (fun j => by simp [Finset.mem_erase, ne_comm]) (fun j => n j * (x j : ℝ))]
      exact hbij
    have hslab := hS_slab x hx
    rw [hdot_split] at hslab
    have hdist : |(x j₀ : ℝ) - center| ≤ (d : ℝ) * H_slab := by
      have heq : (x j₀ : ℝ) - center = (n j₀ * (x j₀ : ℝ) + rest - c₀) / n j₀ := by
        simp only [center]; field_simp [hnj₀_ne]; ring
      rw [heq, abs_div]
      calc |n j₀ * (x j₀ : ℝ) + rest - c₀| / |n j₀|
          ≤ H_slab / |n j₀| := div_le_div_of_nonneg_right hslab (le_of_lt hnj₀_pos)
        _ ≤ H_slab / (1 / (d : ℝ)) :=
            div_le_div_of_nonneg_left (by linarith) (by positivity) hnj₀_ge
        _ = (d : ℝ) * H_slab := by field_simp [ne_of_gt hd_pos]
    rw [abs_le] at hdist
    have ha_le : (a : ℝ) ≤ center - (d : ℝ) * H_slab := Int.floor_le _
    have ha_gt : center - (d : ℝ) * H_slab - 1 < (a : ℝ) := by
      have := Int.lt_floor_add_one (center - (d : ℝ) * H_slab)
      linarith
    have hKw_gt : 2 * (d : ℝ) * H_slab + 1 < (K_w : ℝ) := by
      simp only [K_w, Nat.cast_add, Nat.cast_ofNat]
      linarith [Nat.lt_floor_add_one (2 * (d : ℝ) * H_slab)]
    have hx_lo : a ≤ x j₀ := int_le_of_real_le (by linarith)
    have hx_hi : x j₀ < a + (K_w : ℤ) := by
      apply int_lt_of_real_lt
      push_cast
      linarith
    refine ⟨x j₀, Finset.mem_Ico.mpr ⟨hx_lo, hx_hi⟩, ?_⟩
    ext j
    by_cases hj : j = j₀
    · subst hj; simp
    · simp [hj, m]
  have hcard_base : baseGrid.card = (Finset.Icc (-R_box) R_box).card ^ (d - 1) := by
    have hsub_card : Fintype.card {j : Fin d // j ≠ j₀} = d - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    simp [baseGrid, Fintype.card_piFinset, hsub_card]
  have hcard_nat : S.card ≤ (Finset.Icc (-R_box) R_box).card ^ (d - 1) * K_w := by
    calc S.card
        ≤ (baseGrid.biUnion fiber).card := Finset.card_le_card hsub
      _ ≤ ∑ m ∈ baseGrid, (fiber m).card := Finset.card_biUnion_le
      _ ≤ ∑ _m ∈ baseGrid, K_w := by
          refine Finset.sum_le_sum fun m _ => ?_
          refine le_trans Finset.card_image_le ?_
          simp [Int.card_Ico]
      _ = baseGrid.card * K_w := by simp
      _ = (Finset.Icc (-R_box) R_box).card ^ (d - 1) * K_w := by rw [hcard_base]
  have hIcc_r : ((Finset.Icc (-R_box) R_box).card : ℝ) = 2 * (R_box : ℝ) + 1 := by
    have hIcc_z : ((Finset.Icc (-R_box) R_box).card : ℤ) = 2 * R_box + 1 := by
      rw [Int.card_Icc]
      have : R_box + 1 - (-R_box) = 2 * R_box + 1 := by ring
      rw [this, Int.toNat_of_nonneg (by omega)]
    have hr := congrArg (Int.cast (R := ℝ)) hIcc_z
    rw [Int.cast_natCast] at hr
    push_cast at hr
    exact hr
  have hKw_r : (K_w : ℝ) ≤ (2 * (d : ℝ) + 2) * H_slab := by
    have h1 : (K_w : ℝ) ≤ 2 * (d : ℝ) * H_slab + 2 := by
      simp only [K_w, Nat.cast_add, Nat.cast_ofNat]
      linarith [Nat.floor_le (by positivity : 0 ≤ 2 * (d : ℝ) * H_slab)]
    nlinarith
  have hcast : (S.card : ℝ) ≤
      (((Finset.Icc (-R_box) R_box).card : ℝ) ^ (d - 1)) * (K_w : ℝ) := by
    have := Nat.cast_le (α := ℝ).mpr hcard_nat
    simpa using this
  rw [hIcc_r] at hcast
  calc (S.card : ℝ)
      ≤ (2 * (R_box : ℝ) + 1) ^ (d - 1) * (K_w : ℝ) := hcast
    _ ≤ (2 * (R_box : ℝ) + 1) ^ (d - 1) * ((2 * (d : ℝ) + 2) * H_slab) :=
        mul_le_mul_of_nonneg_left hKw_r (pow_nonneg (by positivity) _)
    _ = (2 * (d : ℝ) + 2) * (2 * (R_box : ℝ) + 1) ^ (d - 1) * H_slab := by ring

/-- Half-open dyadic cube `[-o + idx_j * 2^l, -o + (idx_j + 1) * 2^l)` in `ℤ^d`. -/
private def dyadicCube {d : ℕ} (o : ℤ) (l : ℕ) (idx : Fin d → ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun j : Fin d =>
    let base : ℤ := -o + ((idx j * 2 ^ l : ℕ) : ℤ)
    Finset.Ico base (base + ((2 ^ l : ℕ) : ℤ))

private lemma dyadicCube_card {d : ℕ} (o : ℤ) (l : ℕ) (idx : Fin d → ℕ) :
    (dyadicCube o l idx).card = (2 ^ l) ^ d := by
  simp only [dyadicCube, Fintype.card_piFinset, Int.card_Ico, add_sub_cancel_left,
    Int.toNat_natCast, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma mem_dyadicCube_iff {d : ℕ} (o : ℤ) (l : ℕ) (idx : Fin d → ℕ) (y : Fin d → ℤ) :
    y ∈ dyadicCube o l idx ↔
      ∀ j : Fin d, -o ≤ y j ∧ (y j + o).toNat / (2 ^ l) = idx j := by
  simp only [dyadicCube, Fintype.mem_piFinset, Finset.mem_Ico]
  have hpow_pos : 0 < 2 ^ l := pow_pos (by norm_num) l
  constructor
  · intro hy j
    obtain ⟨hlo, hhi⟩ := hy j
    have hlo' : -o ≤ y j := by
      have : (0 : ℤ) ≤ ((idx j * 2 ^ l : ℕ) : ℤ) := Int.natCast_nonneg _
      linarith
    have hnn : 0 ≤ y j + o := by linarith
    have htoNat : ((y j + o).toNat : ℤ) = y j + o := Int.toNat_of_nonneg hnn
    have hm_lo : idx j * 2 ^ l ≤ (y j + o).toNat := by
      apply Int.ofNat_le.mp
      rw [htoNat]; linarith
    have hm_hi : (y j + o).toNat < idx j * 2 ^ l + 2 ^ l := by
      apply Int.ofNat_lt.mp
      rw [htoNat]
      have hhi' : y j + o < ((idx j * 2 ^ l : ℕ) : ℤ) + ((2 ^ l : ℕ) : ℤ) := by linarith
      simpa only [Nat.cast_add] using hhi'
    have hdiv_eq : (y j + o).toNat / 2 ^ l = idx j := by
      set m_val := (y j + o).toNat
      set q_val := m_val / 2 ^ l
      have hdm : q_val * 2 ^ l + m_val % 2 ^ l = m_val := by
        rw [mul_comm]; exact Nat.div_add_mod m_val (2 ^ l)
      have hmod : m_val % 2 ^ l < 2 ^ l := Nat.mod_lt m_val hpow_pos
      have hle1 : q_val ≤ idx j := by
        by_contra hgt
        have h1 : idx j + 1 ≤ q_val := by omega
        have h2 : (idx j + 1) * 2 ^ l ≤ q_val * 2 ^ l := Nat.mul_le_mul_right (2 ^ l) h1
        rw [add_mul, one_mul] at h2
        omega
      have hle2 : idx j ≤ q_val := by
        by_contra hgt
        have h1 : q_val + 1 ≤ idx j := by omega
        have h2 : (q_val + 1) * 2 ^ l ≤ idx j * 2 ^ l := Nat.mul_le_mul_right (2 ^ l) h1
        rw [add_mul, one_mul] at h2
        omega
      omega
    exact ⟨hlo', hdiv_eq⟩
  · intro hy j
    obtain ⟨hlo', hdiv⟩ := hy j
    have hnn : 0 ≤ y j + o := by linarith
    have htoNat : ((y j + o).toNat : ℤ) = y j + o := Int.toNat_of_nonneg hnn
    have hdm : idx j * 2 ^ l + (y j + o).toNat % 2 ^ l = (y j + o).toNat := by
      rw [mul_comm, ← hdiv]; exact Nat.div_add_mod (y j + o).toNat (2 ^ l)
    have hmod := Nat.mod_lt (y j + o).toNat hpow_pos
    have hm_lo : idx j * 2 ^ l ≤ (y j + o).toNat := by omega
    have hm_hi : (y j + o).toNat < idx j * 2 ^ l + 2 ^ l := by omega
    have hz_lo : ((idx j * 2 ^ l : ℕ) : ℤ) ≤ y j + o := by
      rw [← htoNat]; exact Int.ofNat_le.mpr hm_lo
    have hz_hi : y j + o < ((idx j * 2 ^ l : ℕ) : ℤ) + ((2 ^ l : ℕ) : ℤ) := by
      rw [← htoNat]
      have := Int.ofNat_lt.mpr hm_hi
      simpa only [Nat.cast_add] using this
    constructor <;> linarith

private def dyadicIdxOf {d : ℕ} (o : ℤ) (l : ℕ) (x : Fin d → ℤ) : Fin d → ℕ :=
  fun j => (x j + o).toNat / (2 ^ l)

private def dyadicIsGood {d : ℕ} (Ω_cells : Finset (Fin d → ℤ)) (G : PiecewiseAffineCut d)
    (o : ℤ) (l : ℕ) (idx : Fin d → ℕ) : Prop :=
  dyadicCube o l idx ⊆ Ω_cells ∧
  ∀ x ∈ dyadicCube o l idx, ∀ y ∈ dyadicCube o l idx, ∀ i : Fin G.numPlanes,
    (euclidDot (G.normals i) (siteToReal x) - G.offsets i ≥ 0 ↔
     euclidDot (G.normals i) (siteToReal y) - G.offsets i ≥ 0)

/-- Single-scale surface-area bound for maximal dyadic cubes at scale `l ≤ K` whose parent at
scale `l + 1` fails `dyadicIsGood` (either leaving `Ω_cells` or crossing one of `G.numPlanes`
hyperplanes). -/
private lemma dyadic_bad_children_surface_le {d : ℕ} (hd : 2 ≤ d)
    (Ω_cells : Finset (Fin d → ℤ)) (G : PiecewiseAffineCut d)
    (K : ℕ) (hΩ_box : ∀ x ∈ Ω_cells, ∀ j : Fin d,
      -((2 ^ K : ℕ) : ℤ) ≤ x j ∧ x j < ((2 ^ K : ℕ) : ℤ))
    {B_bdry : ℝ}
    (hbdry_tube : ∀ l : ℕ, l ≤ K →
      ∀ (P_set : Finset (Fin d → ℕ)),
        (∀ pIdx ∈ P_set,
          (∀ j : Fin d, pIdx j < 2 ^ (K - l)) ∧
          ((dyadicCube ((2 ^ K : ℕ) : ℤ) (l + 1) pIdx ∩ Ω_cells).Nonempty) ∧
          ¬ (dyadicCube ((2 ^ K : ℕ) : ℤ) (l + 1) pIdx ⊆ Ω_cells)) →
        (((P_set.biUnion (dyadicCube ((2 ^ K : ℕ) : ℤ) (l + 1))).card : ℕ) : ℝ) ≤
          B_bdry * ((2 ^ (l + 1) : ℕ) : ℝ))
    {l : ℕ} (hl_le : l ≤ K) (Cubes_l : Finset (Fin d → ℕ))
    (hCubes_l : ∀ idx ∈ Cubes_l, ∃ x ∈ Ω_cells,
      idx = dyadicIdxOf ((2 ^ K : ℕ) : ℤ) l x ∧
      ¬ dyadicIsGood Ω_cells G ((2 ^ K : ℕ) : ℤ) (l + 1)
          (dyadicIdxOf ((2 ^ K : ℕ) : ℤ) (l + 1) x)) :
    (Cubes_l.card : ℝ) * (((2 ^ l : ℕ) : ℝ) ^ (d - 1)) ≤
      ((2 : ℝ) ^ d) *
        (B_bdry + (G.numPlanes : ℝ) * (2 * (d : ℝ) + 2) * (d : ℝ) *
          (2 * ((2 ^ K : ℕ) : ℝ) + 1) ^ (d - 1)) := by
  classical
  have hd1 : 1 ≤ d := by omega
  let o : ℤ := ((2 ^ K : ℕ) : ℤ)
  have ho_nn : 0 ≤ o := Int.natCast_nonneg _
  let parentIdx : (Fin d → ℕ) → (Fin d → ℕ) := fun idx j => idx j / 2
  let Parents_l : Finset (Fin d → ℕ) := Cubes_l.image parentIdx
  have hchild_bound : Cubes_l.card ≤ (2 ^ d) * Parents_l.card := by
    let childBox : (Fin d → ℕ) → Finset (Fin d → ℕ) := fun pIdx =>
      Fintype.piFinset fun j : Fin d => Finset.Ico (2 * pIdx j) (2 * pIdx j + 2)
    have hsub_ch : Cubes_l ⊆ Parents_l.biUnion childBox := by
      intro idx hidx
      rw [Finset.mem_biUnion]
      refine ⟨parentIdx idx, Finset.mem_image_of_mem parentIdx hidx, ?_⟩
      simp only [childBox, Fintype.mem_piFinset, Finset.mem_Ico]
      intro j
      have hdm := Nat.div_add_mod (idx j) 2
      have hmod := Nat.mod_lt (idx j) (by norm_num : 0 < 2)
      dsimp only [parentIdx]
      omega
    calc Cubes_l.card
        ≤ (Parents_l.biUnion childBox).card := Finset.card_le_card hsub_ch
      _ ≤ ∑ pIdx ∈ Parents_l, (childBox pIdx).card := Finset.card_biUnion_le
      _ = ∑ _pIdx ∈ Parents_l, 2 ^ d := by
          refine Finset.sum_congr rfl fun pIdx _ => ?_
          simp [childBox, Fintype.card_piFinset]
      _ = (2 ^ d) * Parents_l.card := by simp [mul_comm]
  let P_bdry := Parents_l.filter (fun pIdx => ¬ (dyadicCube o (l + 1) pIdx ⊆ Ω_cells))
  let P_cut := Parents_l.filter (fun pIdx => dyadicCube o (l + 1) pIdx ⊆ Ω_cells)
  have hP_card_eq : Parents_l.card = P_bdry.card + P_cut.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext pIdx
      simp only [P_bdry, P_cut, Finset.mem_union, Finset.mem_filter]
      tauto
    · rw [Finset.disjoint_left]
      intro pIdx h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact h1.2 h2.2
  have hparent_props : ∀ pIdx ∈ Parents_l,
      (∀ j : Fin d, pIdx j < 2 ^ (K - l)) ∧
      (dyadicCube o (l + 1) pIdx ∩ Ω_cells).Nonempty ∧
      ¬ dyadicIsGood Ω_cells G o (l + 1) pIdx := by
    intro pIdx hpIdx
    rw [Finset.mem_image] at hpIdx
    obtain ⟨idx, hidx, rfl⟩ := hpIdx
    obtain ⟨x, hx, rfl, hnot_good⟩ := hCubes_l idx hidx
    have hp_eq : parentIdx (dyadicIdxOf o l x) = dyadicIdxOf o (l + 1) x := by
      ext j
      simp [parentIdx, dyadicIdxOf, pow_succ, Nat.div_div_eq_div_mul]
    rw [hp_eq]
    refine ⟨?_, ?_, hnot_good⟩
    · intro j
      dsimp only [dyadicIdxOf]
      obtain ⟨hlo, hhi⟩ := hΩ_box x hx j
      have hlt_nat : (x j + o).toNat < 2 ^ (K + 1) := by
        apply Int.ofNat_lt.mp
        rw [Int.toNat_of_nonneg (by dsimp only [o] at *; linarith)]
        have : ((2 ^ (K + 1) : ℕ) : ℤ) = 2 * o := by simp [o, pow_succ]; ring
        dsimp only [o] at *; linarith
      have hsplit : 2 ^ (K + 1) = 2 ^ (K - l) * 2 ^ (l + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hsplit] at hlt_nat
      exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt_nat)
    · refine ⟨x, Finset.mem_inter.mpr ⟨?_, hx⟩⟩
      rw [mem_dyadicCube_iff]
      exact fun j => ⟨(hΩ_box x hx j).1, rfl⟩
  have hbiUnion_card : ∀ P_sub : Finset (Fin d → ℕ),
      (P_sub.biUnion (dyadicCube o (l + 1))).card = P_sub.card * (2 ^ (l + 1)) ^ d := by
    intro P_sub
    rw [Finset.card_biUnion]
    · simp [dyadicCube_card]
    · intro p₁ _ p₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      rw [mem_dyadicCube_iff] at hz₁ hz₂
      apply hne
      ext j
      exact ((hz₁ j).2).symm.trans (hz₂ j).2
  have hP_bdry_bound : ((P_bdry.card : ℝ) * (((2 ^ (l + 1) : ℕ) : ℝ) ^ d)) ≤
      B_bdry * ((2 ^ (l + 1) : ℕ) : ℝ) := by
    have h1 : (((P_bdry.biUnion (dyadicCube o (l + 1))).card : ℕ) : ℝ) ≤
        B_bdry * ((2 ^ (l + 1) : ℕ) : ℝ) := by
      refine hbdry_tube l hl_le P_bdry fun pIdx hp => ?_
      obtain ⟨hpP, hpnot⟩ := Finset.mem_filter.mp hp
      obtain ⟨h1, h2, _⟩ := hparent_props pIdx hpP
      exact ⟨h1, h2, hpnot⟩
    rw [hbiUnion_card P_bdry] at h1
    push_cast at h1 ⊢
    exact h1
  let s_next : ℝ := ((2 ^ (l + 1) : ℕ) : ℝ)
  have hs_next_ge1 : (1 : ℝ) ≤ s_next :=
    Nat.one_le_cast.mpr (Nat.one_le_pow _ 2 (by norm_num))
  have hH_slab_ge1 : (1 : ℝ) ≤ (d : ℝ) * s_next :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hd1) hs_next_ge1
  let ambBox : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun _ : Fin d => Finset.Icc (-o) o
  let slab : Fin G.numPlanes → Finset (Fin d → ℤ) := fun i =>
    ambBox.filter (fun z =>
      |euclidDot (G.normals i) (siteToReal z) - G.offsets i| ≤ (d : ℝ) * s_next)
  have hP_cut_sub : P_cut.biUnion (dyadicCube o (l + 1)) ⊆
      Finset.univ.biUnion slab := by
    intro z hz
    rw [Finset.mem_biUnion] at hz
    obtain ⟨pIdx, hp_cut, hzp⟩ := hz
    obtain ⟨hpP, hpsub⟩ := Finset.mem_filter.mp hp_cut
    obtain ⟨hp_idx_lt, _, hp_not_good⟩ := hparent_props pIdx hpP
    have hz_amb : z ∈ ambBox := by
      simp only [ambBox, Fintype.mem_piFinset, Finset.mem_Icc]
      intro j
      simp only [dyadicCube, Fintype.mem_piFinset, Finset.mem_Ico] at hzp
      obtain ⟨hzlo, hzhi⟩ := hzp j
      have hlo' : -o ≤ z j := by
        have : (0 : ℤ) ≤ ((pIdx j * 2 ^ (l + 1) : ℕ) : ℤ) := Int.natCast_nonneg _
        linarith
      have hhi_nat : (pIdx j + 1) * 2 ^ (l + 1) ≤ 2 ^ (K + 1) := by
        have h1 : pIdx j + 1 ≤ 2 ^ (K - l) := Nat.succ_le_of_lt (hp_idx_lt j)
        have h2 : 2 ^ (K + 1) = 2 ^ (K - l) * 2 ^ (l + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [h2]
        exact Nat.mul_le_mul_right _ h1
      have hhi_z : -o + ((pIdx j * 2 ^ (l + 1) : ℕ) : ℤ) + ((2 ^ (l + 1) : ℕ) : ℤ) ≤ o := by
        have hhi_nat' : pIdx j * 2 ^ (l + 1) + 2 ^ (l + 1) ≤ 2 ^ K + 2 ^ K := by
          rw [add_mul, one_mul, pow_succ 2 K] at hhi_nat
          linarith
        have h1 := Int.ofNat_le.mpr hhi_nat'
        rw [Nat.cast_add, Nat.cast_add] at h1
        dsimp only [o]
        linarith
      exact ⟨hlo', le_of_lt (lt_of_lt_of_le hzhi hhi_z)⟩
    have hcross : ∃ (x₁ x₂ : Fin d → ℤ) (i : Fin G.numPlanes),
        x₁ ∈ dyadicCube o (l + 1) pIdx ∧ x₂ ∈ dyadicCube o (l + 1) pIdx ∧
        euclidDot (G.normals i) (siteToReal x₁) - G.offsets i ≥ 0 ∧
        euclidDot (G.normals i) (siteToReal x₂) - G.offsets i < 0 := by
      by_contra hno
      apply hp_not_good
      refine ⟨hpsub, fun y₁ hy₁ y₂ hy₂ i => ?_⟩
      constructor
      · intro h1
        by_contra h2
        exact hno ⟨y₁, y₂, i, hy₁, hy₂, h1, lt_of_not_ge h2⟩
      · intro h2
        by_contra h1
        exact hno ⟨y₂, y₁, i, hy₂, hy₁, h2, lt_of_not_ge h1⟩
    obtain ⟨x₁, x₂, i, hx₁, hx₂, hge0, hlt0⟩ := hcross
    have hcube_dist : ∀ w ∈ dyadicCube o (l + 1) pIdx,
        |euclidDot (G.normals i) (siteToReal z - siteToReal w)| ≤ (d : ℝ) * s_next := by
      intro w hw
      have hpi_le : ‖siteToReal z - siteToReal w‖ ≤ s_next := by
        rw [pi_norm_le_iff_of_nonneg (by linarith)]
        intro j
        simp only [dyadicCube, Fintype.mem_piFinset, Finset.mem_Ico] at hzp hw
        obtain ⟨hz1, hz2⟩ := hzp j
        obtain ⟨hw1, hw2⟩ := hw j
        change |(z j : ℝ) - (w j : ℝ)| ≤ ((2 ^ (l + 1) : ℕ) : ℝ)
        exact real_sub_abs_le_nat (by linarith) (by linarith)
      calc |euclidDot (G.normals i) (siteToReal z - siteToReal w)|
          ≤ euclidNorm (G.normals i) * euclidNorm (siteToReal z - siteToReal w) :=
            euclidDot_abs_le_mul_euclidNorm _ _
        _ = euclidNorm (siteToReal z - siteToReal w) := by
            rw [G.hnormal_unit i, one_mul]
        _ ≤ (d : ℝ) * ‖siteToReal z - siteToReal w‖ :=
            euclidNorm_le_card_mul_pi_norm _
        _ ≤ (d : ℝ) * s_next :=
            mul_le_mul_of_nonneg_left hpi_le (Nat.cast_nonneg d)
    have hdot_sub : ∀ w : Fin d → ℤ,
        euclidDot (G.normals i) (siteToReal z - siteToReal w) =
        (euclidDot (G.normals i) (siteToReal z) - G.offsets i) -
        (euclidDot (G.normals i) (siteToReal w) - G.offsets i) := by
      intro w
      simp only [euclidDot, siteToReal, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      ring
    have hd1' := hcube_dist x₁ hx₁
    have hd2' := hcube_dist x₂ hx₂
    rw [hdot_sub x₁, abs_le] at hd1'
    rw [hdot_sub x₂, abs_le] at hd2'
    rw [Finset.mem_biUnion]
    refine ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hz_amb, ?_⟩⟩
    rw [abs_le]
    constructor <;> linarith
  have hP_cut_bound : ((P_cut.card : ℝ) * (s_next ^ d)) ≤
      ((G.numPlanes : ℝ) * (2 * (d : ℝ) + 2) * (d : ℝ) *
        (2 * ((2 ^ K : ℕ) : ℝ) + 1) ^ (d - 1)) * s_next := by
    have hcard_cut : (P_cut.biUnion (dyadicCube o (l + 1))).card ≤
        ∑ i : Fin G.numPlanes, (slab i).card :=
      le_trans (Finset.card_le_card hP_cut_sub) Finset.card_biUnion_le
    have hcast_cut : (((P_cut.biUnion (dyadicCube o (l + 1))).card : ℕ) : ℝ) ≤
        ∑ i : Fin G.numPlanes, ((slab i).card : ℝ) := by
      have := Nat.cast_le (α := ℝ).mpr hcard_cut
      simpa using this
    rw [hbiUnion_card P_cut, Nat.cast_mul, Nat.cast_pow] at hcast_cut
    calc (P_cut.card : ℝ) * s_next ^ d
        ≤ ∑ i : Fin G.numPlanes, ((slab i).card : ℝ) := hcast_cut
      _ ≤ ∑ _i : Fin G.numPlanes,
            (2 * (d : ℝ) + 2) * (2 * (o : ℝ) + 1) ^ (d - 1) * ((d : ℝ) * s_next) := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine card_hyperplaneSlab_le hd1 (G.normals i) (G.hnormal_unit i)
            (G.offsets i) ho_nn hH_slab_ge1 (slab i) ?_ ?_
          · intro z hz j
            have hz_amb := (Finset.mem_filter.mp hz).1
            simp only [ambBox, Fintype.mem_piFinset, Finset.mem_Icc] at hz_amb
            exact hz_amb j
          · intro z hz
            exact (Finset.mem_filter.mp hz).2
      _ = ((G.numPlanes : ℝ) * (2 * (d : ℝ) + 2) * (d : ℝ) *
            (2 * ((2 ^ K : ℕ) : ℝ) + 1) ^ (d - 1)) * s_next := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, o]
          push_cast; ring
  have hs_next_pos : 0 < s_next := lt_of_lt_of_le zero_lt_one hs_next_ge1
  have hP_total : (Parents_l.card : ℝ) * (s_next ^ (d - 1)) ≤
      B_bdry + (G.numPlanes : ℝ) * (2 * (d : ℝ) + 2) * (d : ℝ) *
        (2 * ((2 ^ K : ℕ) : ℝ) + 1) ^ (d - 1) := by
    have hpow_d : s_next ^ (d - 1) * s_next = s_next ^ d := by
      conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_add, pow_one]
    have hlhs_eq : ((Parents_l.card : ℝ) * (s_next ^ (d - 1))) * s_next =
        (P_bdry.card : ℝ) * s_next ^ d + (P_cut.card : ℝ) * s_next ^ d := by
      rw [mul_assoc, hpow_d, hP_card_eq]
      push_cast; ring
    have hsum_P : ((Parents_l.card : ℝ) * (s_next ^ (d - 1))) * s_next ≤
        (B_bdry + (G.numPlanes : ℝ) * (2 * (d : ℝ) + 2) * (d : ℝ) *
          (2 * ((2 ^ K : ℕ) : ℝ) + 1) ^ (d - 1)) * s_next := by
      rw [hlhs_eq, add_mul]
      exact add_le_add (by simpa [s_next] using hP_bdry_bound) hP_cut_bound
    exact le_of_mul_le_mul_right hsum_P hs_next_pos
  have h2l_le : (((2 ^ l : ℕ) : ℝ) ^ (d - 1)) ≤ s_next ^ (d - 1) := by
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    exact Nat.cast_le.mpr (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ l))
  have hchild_r : (Cubes_l.card : ℝ) ≤ ((2 : ℝ) ^ d) * (Parents_l.card : ℝ) := by
    have := Nat.cast_le (α := ℝ).mpr hchild_bound
    simpa using this
  calc (Cubes_l.card : ℝ) * (((2 ^ l : ℕ) : ℝ) ^ (d - 1))
      ≤ (((2 : ℝ) ^ d) * (Parents_l.card : ℝ)) * (s_next ^ (d - 1)) :=
        mul_le_mul hchild_r h2l_le (by positivity) (by positivity)
    _ = ((2 : ℝ) ^ d) * ((Parents_l.card : ℝ) * (s_next ^ (d - 1))) := by ring
    _ ≤ ((2 : ℝ) ^ d) *
          (B_bdry + (G.numPlanes : ℝ) * (2 * (d : ℝ) + 2) * (d : ℝ) *
            (2 * ((2 ^ K : ℕ) : ℝ) + 1) ^ (d - 1)) :=
        mul_le_mul_of_nonneg_left hP_total (by positivity)

/-- Maximal dyadic cube decomposition of `Ω_cells ⊆ [-2^K, 2^K)^d` avoiding `G.numPlanes`
hyperplanes, with surface area sum controlled by `B_bdry` and `G.numPlanes`. -/
private lemma exists_dyadic_cube_partition {d : ℕ} (hd : 2 ≤ d)
    (Ω_cells : Finset (Fin d → ℤ)) (G : PiecewiseAffineCut d)
    (K : ℕ) (hΩ_box : ∀ x ∈ Ω_cells, ∀ j : Fin d,
      -((2 ^ K : ℕ) : ℤ) ≤ x j ∧ x j < ((2 ^ K : ℕ) : ℤ))
    {B_bdry : ℝ} (_hB_nn : 0 ≤ B_bdry)
    (hbdry_tube : ∀ l : ℕ, l ≤ K →
      ∀ (P_set : Finset (Fin d → ℕ)),
        (∀ pIdx ∈ P_set,
          (∀ j : Fin d, pIdx j < 2 ^ (K - l)) ∧
          ((dyadicCube ((2 ^ K : ℕ) : ℤ) (l + 1) pIdx ∩ Ω_cells).Nonempty) ∧
          ¬ (dyadicCube ((2 ^ K : ℕ) : ℤ) (l + 1) pIdx ⊆ Ω_cells)) →
        (((P_set.biUnion (dyadicCube ((2 ^ K : ℕ) : ℤ) (l + 1))).card : ℕ) : ℝ) ≤
          B_bdry * ((2 ^ (l + 1) : ℕ) : ℝ)) :
    ∃ (M_cubes : ℕ) (base : Fin M_cubes → (Fin d → ℤ))
      (side : Fin M_cubes → ℕ) (gradVal : Fin M_cubes → (Fin d → ℝ)),
      let cube : Fin M_cubes → Finset (Fin d → ℤ) := fun r =>
        Fintype.piFinset fun j : Fin d =>
          Finset.Ico (base r j) (base r j + ((side r : ℕ) : ℤ))
      (∀ r : Fin M_cubes, 1 ≤ side r) ∧
      (∀ r₁ r₂ : Fin M_cubes, r₁ ≠ r₂ → Disjoint (cube r₁) (cube r₂)) ∧
      (Finset.univ.biUnion cube = Ω_cells) ∧
      (∀ r : Fin M_cubes, euclidNorm (gradVal r) ≤ 1 ∧
        ∀ x ∈ cube r, G.grad (siteToReal x) = gradVal r ∧
          ∀ y ∈ cube r, G.g (siteToReal x) - G.g (siteToReal y) =
            euclidDot (gradVal r) (siteToReal x - siteToReal y)) ∧
      (∑ r : Fin M_cubes, ((side r : ℝ) ^ (d - 1))) ≤
        ((2 * ((2 ^ K : ℕ) : ℝ)) ^ (d - 1)) +
          ((K + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ d) *
            (B_bdry + (G.numPlanes : ℝ) * (2 * (d : ℝ) + 2) * (d : ℝ) *
              (2 * ((2 ^ K : ℕ) : ℝ) + 1) ^ (d - 1)) := by
  classical
  let K_top : ℕ := K + 1
  let o : ℤ := ((2 ^ K : ℕ) : ℤ)
  have hx_mem_own : ∀ x ∈ Ω_cells, ∀ l : ℕ, x ∈ dyadicCube o l (dyadicIdxOf o l x) := by
    intro x hx l
    rw [mem_dyadicCube_iff]
    exact fun j => ⟨(hΩ_box x hx j).1, rfl⟩
  have hcube_mono : ∀ {l₁ l₂ : ℕ} (hl : l₁ ≤ l₂) (x : Fin d → ℤ),
      dyadicCube o l₁ (dyadicIdxOf o l₁ x) ⊆ dyadicCube o l₂ (dyadicIdxOf o l₂ x) := by
    intro l₁ l₂ hl x y hy
    rw [mem_dyadicCube_iff] at hy ⊢
    intro j
    obtain ⟨hlo, hdiv⟩ := hy j
    refine ⟨hlo, ?_⟩
    have hsplit : 2 ^ l₂ = 2 ^ l₁ * 2 ^ (l₂ - l₁) := by
      rw [← pow_add, Nat.add_sub_of_le hl]
    rw [hsplit, ← Nat.div_div_eq_div_mul, hdiv]
    simp only [dyadicIdxOf]
    rw [hsplit, ← Nat.div_div_eq_div_mul]
  have hisGood_mono : ∀ {l₁ l₂ : ℕ} (hl : l₁ ≤ l₂) (x : Fin d → ℤ),
      dyadicIsGood Ω_cells G o l₂ (dyadicIdxOf o l₂ x) →
      dyadicIsGood Ω_cells G o l₁ (dyadicIdxOf o l₁ x) := by
    intro l₁ l₂ hl x ⟨hsub, hside⟩
    have hinc := hcube_mono hl x
    exact ⟨hinc.trans hsub, fun y hy z hz i => hside y (hinc hy) z (hinc hz) i⟩
  have hisGood_zero : ∀ x ∈ Ω_cells, dyadicIsGood Ω_cells G o 0 (dyadicIdxOf o 0 x) := by
    intro x hx
    have hsing : ∀ y ∈ dyadicCube o 0 (dyadicIdxOf o 0 x), y = x := by
      intro y hy
      rw [mem_dyadicCube_iff] at hy
      ext j
      obtain ⟨hylo, hydiv⟩ := hy j
      simp only [dyadicIdxOf, pow_zero, Nat.div_one] at hydiv
      have hxlo : -o ≤ x j := (hΩ_box x hx j).1
      have h1 : ((y j + o).toNat : ℤ) = y j + o := Int.toNat_of_nonneg (by linarith)
      have h2 : ((x j + o).toNat : ℤ) = x j + o := Int.toNat_of_nonneg (by linarith)
      have h3 : ((y j + o).toNat : ℤ) = ((x j + o).toNat : ℤ) := by rw [hydiv]
      linarith
    refine ⟨fun y hy => (hsing y hy) ▸ hx, fun y hy z hz i => ?_⟩
    rw [hsing y hy, hsing z hz]
  let goodScales : (Fin d → ℤ) → Finset ℕ := fun x =>
    (Finset.range (K_top + 1)).filter (fun l => dyadicIsGood Ω_cells G o l (dyadicIdxOf o l x))
  have hgood_ne : ∀ x ∈ Ω_cells, (goodScales x).Nonempty := by
    intro x hx
    exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ K_top),
      hisGood_zero x hx⟩⟩
  let maxScale : {x : Fin d → ℤ // x ∈ Ω_cells} → ℕ := fun x =>
    (goodScales x.1).max' (hgood_ne x.1 x.2)
  let cubeTag : {x : Fin d → ℤ // x ∈ Ω_cells} → ℕ × (Fin d → ℕ) := fun x =>
    (maxScale x, dyadicIdxOf o (maxScale x) x.1)
  have htag_good : ∀ x : {x // x ∈ Ω_cells},
      maxScale x ≤ K_top ∧ dyadicIsGood Ω_cells G o (maxScale x) (dyadicIdxOf o (maxScale x) x.1) := by
    intro x
    have hmem := Finset.max'_mem (goodScales x.1) (hgood_ne x.1 x.2)
    rw [Finset.mem_filter, Finset.mem_range] at hmem
    exact ⟨Nat.le_of_lt_succ hmem.1, hmem.2⟩
  have htag_not_good_succ : ∀ x : {x // x ∈ Ω_cells},
      maxScale x < K_top →
      ¬ dyadicIsGood Ω_cells G o (maxScale x + 1) (dyadicIdxOf o (maxScale x + 1) x.1) := by
    intro x hlt hgood
    have hmem : maxScale x + 1 ∈ goodScales x.1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.add_lt_add_right hlt 1), hgood⟩
    have hle : maxScale x + 1 ≤ maxScale x :=
      Finset.le_max' (goodScales x.1) (maxScale x + 1) hmem
    exact Nat.not_succ_le_self (maxScale x) hle
  have htag_const_on_cube : ∀ (x y : {x // x ∈ Ω_cells}),
      y.1 ∈ dyadicCube o (maxScale x) (dyadicIdxOf o (maxScale x) x.1) → cubeTag y = cubeTag x := by
    intro x y hy
    have hidx_eq : dyadicIdxOf o (maxScale x) y.1 = dyadicIdxOf o (maxScale x) x.1 := by
      ext j
      exact ((mem_dyadicCube_iff o (maxScale x) _ y.1).mp hy j).2
    have hy_good : dyadicIsGood Ω_cells G o (maxScale x) (dyadicIdxOf o (maxScale x) y.1) := by
      rw [hidx_eq]; exact (htag_good x).2
    have hle : maxScale x ≤ maxScale y := by
      refine Finset.le_max' (goodScales y.1) (maxScale x) ?_
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (htag_good x).1), hy_good⟩
    have hge : maxScale y ≤ maxScale x := by
      by_contra hnot
      have hlt : maxScale x + 1 ≤ maxScale y := Nat.succ_le_of_lt (lt_of_not_ge hnot)
      have hlt_top : maxScale x < K_top := lt_of_lt_of_le (lt_of_not_ge hnot) (htag_good y).1
      have hy_succ_good :
          dyadicIsGood Ω_cells G o (maxScale x + 1) (dyadicIdxOf o (maxScale x + 1) y.1) :=
        hisGood_mono hlt y.1 (htag_good y).2
      have hidx_succ_eq :
          dyadicIdxOf o (maxScale x + 1) y.1 = dyadicIdxOf o (maxScale x + 1) x.1 := by
        ext j
        have h1 : dyadicIdxOf o (maxScale x + 1) y.1 j = dyadicIdxOf o (maxScale x) y.1 j / 2 := by
          simp [dyadicIdxOf, pow_succ, Nat.div_div_eq_div_mul]
        have h2 : dyadicIdxOf o (maxScale x + 1) x.1 j = dyadicIdxOf o (maxScale x) x.1 j / 2 := by
          simp [dyadicIdxOf, pow_succ, Nat.div_div_eq_div_mul]
        rw [h1, h2, hidx_eq]
      rw [hidx_succ_eq] at hy_succ_good
      exact htag_not_good_succ x hlt_top hy_succ_good
    have hscale_eq : maxScale y = maxScale x := le_antisymm hge hle
    simp only [cubeTag, hscale_eq, hidx_eq]
  obtain ⟨Cubes, hCubes_def⟩ : ∃ Cubes : Finset (ℕ × (Fin d → ℕ)),
      Cubes = Ω_cells.attach.image cubeTag := ⟨_, rfl⟩
  let M_cubes : ℕ := Cubes.card
  let eCubes : Fin M_cubes ≃ {q // q ∈ Cubes} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe Cubes)).symm
  let base : Fin M_cubes → (Fin d → ℤ) := fun r j =>
    -o + (((eCubes r).1.2 j * 2 ^ (eCubes r).1.1 : ℕ) : ℤ)
  let side : Fin M_cubes → ℕ := fun r => 2 ^ (eCubes r).1.1
  have hcube_eq : ∀ r : Fin M_cubes,
      Fintype.piFinset (fun j : Fin d => Finset.Ico (base r j) (base r j + ((side r : ℕ) : ℤ))) =
      dyadicCube o (eCubes r).1.1 (eCubes r).1.2 := fun _ => rfl
  have hrep : ∀ r : Fin M_cubes, ∃ x : {x // x ∈ Ω_cells}, cubeTag x = (eCubes r).1 := by
    intro r
    have hmem : (eCubes r).1 ∈ Ω_cells.attach.image cubeTag := hCubes_def ▸ (eCubes r).2
    rw [Finset.mem_image] at hmem
    obtain ⟨x, _, hx⟩ := hmem
    exact ⟨x, hx⟩
  let gradVal : Fin M_cubes → (Fin d → ℝ) := fun r =>
    G.grad (siteToReal (hrep r).choose.1)
  refine ⟨M_cubes, base, side, gradVal, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. 1 ≤ side r
    intro r
    exact Nat.one_le_pow _ 2 (by norm_num)
  · -- 2. Pairwise disjointness
    intro r₁ r₂ hne
    dsimp only
    rw [hcube_eq r₁, hcube_eq r₂, Finset.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨x₁, hx₁⟩ := hrep r₁
    obtain ⟨x₂, hx₂⟩ := hrep r₂
    have hz_in : z ∈ Ω_cells := by
      have hg₁ := (htag_good x₁).2.1
      have : dyadicCube o (eCubes r₁).1.1 (eCubes r₁).1.2 =
          dyadicCube o (maxScale x₁) (dyadicIdxOf o (maxScale x₁) x₁.1) := by
        rw [← hx₁]
      exact hg₁ (this ▸ hz₁)
    have h1 : cubeTag ⟨z, hz_in⟩ = (eCubes r₁).1 := by
      rw [← hx₁]
      apply htag_const_on_cube x₁ ⟨z, hz_in⟩
      have : dyadicCube o (maxScale x₁) (dyadicIdxOf o (maxScale x₁) x₁.1) =
          dyadicCube o (eCubes r₁).1.1 (eCubes r₁).1.2 := by rw [← hx₁]
      rwa [this]
    have h2 : cubeTag ⟨z, hz_in⟩ = (eCubes r₂).1 := by
      rw [← hx₂]
      apply htag_const_on_cube x₂ ⟨z, hz_in⟩
      have : dyadicCube o (maxScale x₂) (dyadicIdxOf o (maxScale x₂) x₂.1) =
          dyadicCube o (eCubes r₂).1.1 (eCubes r₂).1.2 := by rw [← hx₂]
      rwa [this]
    apply hne
    apply eCubes.injective
    exact Subtype.ext (h1.symm.trans h2)
  · -- 3. Union equals Ω_cells
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, hzr⟩
      rw [hcube_eq r] at hzr
      obtain ⟨x, hx⟩ := hrep r
      have : dyadicCube o (eCubes r).1.1 (eCubes r).1.2 =
          dyadicCube o (maxScale x) (dyadicIdxOf o (maxScale x) x.1) := by rw [← hx]
      exact (htag_good x).2.1 (this ▸ hzr)
    · intro hz
      have hq_mem : cubeTag ⟨z, hz⟩ ∈ Cubes := by
        rw [hCubes_def]
        exact Finset.mem_image.mpr ⟨⟨z, hz⟩, Finset.mem_attach _ _, rfl⟩
      let r := eCubes.symm ⟨cubeTag ⟨z, hz⟩, hq_mem⟩
      refine ⟨r, ?_⟩
      rw [hcube_eq r]
      have hr_eq : (eCubes r).1 = cubeTag ⟨z, hz⟩ := by simp [r]
      have : dyadicCube o (eCubes r).1.1 (eCubes r).1.2 =
          dyadicCube o (maxScale ⟨z, hz⟩) (dyadicIdxOf o (maxScale ⟨z, hz⟩) z) := by
        rw [hr_eq]
      rw [this]
      exact hx_mem_own z hz _
  · -- 4. Piecewise affine constancy of G on each cube
    dsimp only
    intro r
    refine ⟨G.hgrad_bound _, ?_⟩
    intro x hx
    rw [hcube_eq r] at hx
    let x₀ := (hrep r).choose
    have hx₀_eq : cubeTag x₀ = (eCubes r).1 := (hrep r).choose_spec
    have hcube_x₀ : dyadicCube o (eCubes r).1.1 (eCubes r).1.2 =
        dyadicCube o (maxScale x₀) (dyadicIdxOf o (maxScale x₀) x₀.1) := by rw [← hx₀_eq]
    have hx' : x ∈ dyadicCube o (maxScale x₀) (dyadicIdxOf o (maxScale x₀) x₀.1) := hcube_x₀ ▸ hx
    have hx₀_in : x₀.1 ∈ dyadicCube o (maxScale x₀) (dyadicIdxOf o (maxScale x₀) x₀.1) :=
      hx_mem_own x₀.1 x₀.2 _
    have hgood_x₀ := (htag_good x₀).2.2
    have hgrad_eq : G.grad (siteToReal x) = gradVal r :=
      (G.hpiecewise (siteToReal x) (siteToReal x₀.1)
        (fun i => hgood_x₀ x hx' x₀.1 hx₀_in i)).2
    refine ⟨hgrad_eq, fun y hy => ?_⟩
    rw [hcube_eq r] at hy
    have hy' : y ∈ dyadicCube o (maxScale x₀) (dyadicIdxOf o (maxScale x₀) x₀.1) := hcube_x₀ ▸ hy
    rw [← hgrad_eq]
    exact (G.hpiecewise (siteToReal x) (siteToReal y)
      (fun i => hgood_x₀ x hx' y hy' i)).1
  · -- 5. Surface area sum bound across scales l ≤ K_top
    have hsum_eq : (∑ r : Fin M_cubes, ((side r : ℝ) ^ (d - 1))) =
        ∑ q ∈ Cubes, (((2 ^ q.1 : ℕ) : ℝ) ^ (d - 1)) := by
      have h1 : (∑ r : Fin M_cubes, ((side r : ℝ) ^ (d - 1))) =
          ∑ q : {q // q ∈ Cubes}, (((2 ^ q.1.1 : ℕ) : ℝ) ^ (d - 1)) :=
        Equiv.sum_comp eCubes fun q => (((2 ^ q.1.1 : ℕ) : ℝ) ^ (d - 1))
      exact h1.trans (Finset.sum_coe_sort Cubes (fun q => (((2 ^ q.1 : ℕ) : ℝ) ^ (d - 1))))
    rw [hsum_eq]
    have hpart_scales : Cubes = (Finset.range (K_top + 1)).biUnion
        (fun l => Cubes.filter (fun q => q.1 = l)) := by
      ext q
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      refine ⟨fun hq => ⟨q.1, ?_, hq, rfl⟩, fun ⟨_, _, hq, _⟩ => hq⟩
      rw [hCubes_def, Finset.mem_image] at hq
      obtain ⟨x, _, hxeq⟩ := hq
      rw [← hxeq]
      exact Nat.lt_succ_of_le (htag_good x).1
    rw [hpart_scales, Finset.sum_biUnion]
    swap
    · intro l₁ _ l₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro q h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
    rw [Finset.sum_range_succ, add_comm]
    -- Bound top scale l = K_top (at most 1 cube)
    have htop_le : (∑ q ∈ Cubes.filter (fun q => q.1 = K_top),
        (((2 ^ q.1 : ℕ) : ℝ) ^ (d - 1))) ≤ ((2 * ((2 ^ K : ℕ) : ℝ)) ^ (d - 1)) := by
      have hsub_top : Cubes.filter (fun q => q.1 = K_top) ⊆ {(K_top, fun _ => 0)} := by
        intro q hq
        rw [Finset.mem_filter] at hq
        obtain ⟨hqC, hq1⟩ := hq
        rw [hCubes_def, Finset.mem_image] at hqC
        obtain ⟨x, _, hx_eq⟩ := hqC
        rw [Finset.mem_singleton]
        rcases q with ⟨ql, qidx⟩
        dsimp only at hq1
        subst hq1
        have hidx0 : qidx = fun _ => 0 := by
          have h2 := congrArg Prod.snd hx_eq
          have h1 : maxScale x = K_top := congrArg Prod.fst hx_eq
          dsimp only [cubeTag] at h2
          rw [h1] at h2
          rw [← h2]
          ext j
          dsimp only [dyadicIdxOf]
          obtain ⟨hlo, hhi⟩ := hΩ_box x.1 x.2 j
          have hlt_nat : (x.1 j + o).toNat < 2 ^ K_top := by
            apply Int.ofNat_lt.mp
            rw [Int.toNat_of_nonneg (by dsimp only [o] at *; linarith)]
            have : ((2 ^ K_top : ℕ) : ℤ) = 2 * o := by simp [K_top, o, pow_succ]; ring
            dsimp only [o] at *; linarith
          exact Nat.div_eq_of_lt hlt_nat
        rw [hidx0]
      calc (∑ q ∈ Cubes.filter (fun q => q.1 = K_top), (((2 ^ q.1 : ℕ) : ℝ) ^ (d - 1)))
          ≤ ∑ q ∈ ({(K_top, fun _ : Fin d => 0)} : Finset (ℕ × (Fin d → ℕ))),
              (((2 ^ q.1 : ℕ) : ℝ) ^ (d - 1)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_top (fun _ _ _ => by positivity)
        _ = ((2 * ((2 ^ K : ℕ) : ℝ)) ^ (d - 1)) := by
            simp only [Finset.sum_singleton, K_top, pow_succ]
            push_cast
            congr 1; ring
    -- Bound each scale l < K_top (i.e. l ≤ K) via dyadic_bad_children_surface_le
    let perScaleBound : ℝ :=
      ((2 : ℝ) ^ d) *
        (B_bdry + (G.numPlanes : ℝ) * (2 * (d : ℝ) + 2) * (d : ℝ) *
          (2 * ((2 ^ K : ℕ) : ℝ) + 1) ^ (d - 1))
    have hscale_le : ∀ l ∈ Finset.range K_top,
        (∑ q ∈ Cubes.filter (fun q => q.1 = l), (((2 ^ q.1 : ℕ) : ℝ) ^ (d - 1))) ≤
          perScaleBound := by
      intro l hl_mem
      have hl_lt : l < K_top := Finset.mem_range.mp hl_mem
      have hl_le : l ≤ K := Nat.le_of_lt_succ hl_lt
      let Idxs_l : Finset (Fin d → ℕ) := (Cubes.filter (fun q => q.1 = l)).image Prod.snd
      have hcard_idxs : (Cubes.filter (fun q => q.1 = l)).card = Idxs_l.card := by
        symm
        refine Finset.card_image_of_injOn fun q₁ hq₁ q₂ hq₂ hsnd => ?_
        have h1 : q₁.1 = l := (Finset.mem_filter.mp hq₁).2
        have h2 : q₂.1 = l := (Finset.mem_filter.mp hq₂).2
        exact Prod.ext (h1.trans h2.symm) hsnd
      have hsum_l : (∑ q ∈ Cubes.filter (fun q => q.1 = l), (((2 ^ q.1 : ℕ) : ℝ) ^ (d - 1))) =
          (Idxs_l.card : ℝ) * (((2 ^ l : ℕ) : ℝ) ^ (d - 1)) := by
        calc (∑ q ∈ Cubes.filter (fun q => q.1 = l), (((2 ^ q.1 : ℕ) : ℝ) ^ (d - 1)))
            = ∑ _q ∈ Cubes.filter (fun q => q.1 = l), (((2 ^ l : ℕ) : ℝ) ^ (d - 1)) := by
              refine Finset.sum_congr rfl fun q hq => ?_
              rw [(Finset.mem_filter.mp hq).2]
          _ = (Idxs_l.card : ℝ) * (((2 ^ l : ℕ) : ℝ) ^ (d - 1)) := by
              rw [Finset.sum_const, hcard_idxs, nsmul_eq_mul]
      rw [hsum_l]
      refine dyadic_bad_children_surface_le hd Ω_cells G K hΩ_box hbdry_tube hl_le Idxs_l ?_
      intro idx hidx
      rw [Finset.mem_image] at hidx
      obtain ⟨q, hq, rfl⟩ := hidx
      obtain ⟨hqC, hq1⟩ := Finset.mem_filter.mp hq
      rw [hCubes_def, Finset.mem_image] at hqC
      obtain ⟨x, _, hx_eq⟩ := hqC
      have hxl : maxScale x = l := (congrArg Prod.fst hx_eq).trans hq1
      have hq2 : q.2 = dyadicIdxOf o l x.1 := by
        have := congrArg Prod.snd hx_eq
        dsimp only [cubeTag] at this
        rw [hxl] at this
        exact this.symm
      refine ⟨x.1, x.2, hq2, ?_⟩
      have hbad := htag_not_good_succ x (hxl ▸ hl_lt)
      rwa [hxl] at hbad
    have hsum_rest : (∑ l ∈ Finset.range K_top,
        ∑ q ∈ Cubes.filter (fun q => q.1 = l), (((2 ^ q.1 : ℕ) : ℝ) ^ (d - 1))) ≤
        ((K + 1 : ℕ) : ℝ) * perScaleBound := by
      calc (∑ l ∈ Finset.range K_top,
              ∑ q ∈ Cubes.filter (fun q => q.1 = l), (((2 ^ q.1 : ℕ) : ℝ) ^ (d - 1)))
          ≤ ∑ _l ∈ Finset.range K_top, perScaleBound := Finset.sum_le_sum hscale_le
        _ = ((K + 1 : ℕ) : ℝ) * perScaleBound := by
            simp [Finset.sum_const, K_top]
    linarith

/-! ### Stage 3b: Operator Norm Helpers & Unified Block-Gram / Weyl / DFT Local Volume Bound -/

private def symbolBaseConst {d b : ℕ} (H : Symbol d b) (E : ℂ) : ℝ :=
  ((b + 1 : ℕ) : ℝ) *
    ((∑ k ∈ H.support, ∑ α₁ : Fin b, ∑ α₂ : Fin b, ‖H k α₁ α₂‖) + ‖E‖ + 1)

private def symbolOpBound {d b : ℕ} (H : Symbol d b) (E : ℂ) (V_u : ℝ) : ℝ :=
  symbolBaseConst H E * Real.exp ((d : ℝ) * (symbolRange H : ℝ) * V_u)

private lemma one_le_symbolBaseConst {d b : ℕ} (H : Symbol d b) (E : ℂ) :
    1 ≤ symbolBaseConst H E := by
  have hb1 : (1 : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 b
  have hsum_nn : 0 ≤ (∑ k ∈ H.support, ∑ α₁ : Fin b, ∑ α₂ : Fin b, ‖H k α₁ α₂‖) + ‖E‖ := by
    positivity
  simp only [symbolBaseConst]
  nlinarith

private lemma one_le_symbolOpBound {d b : ℕ} (H : Symbol d b) (E : ℂ) {V_u : ℝ} (hV : 0 ≤ V_u) :
    1 ≤ symbolOpBound H E V_u := by
  have h1 := one_le_symbolBaseConst H E
  have h2 : (1 : ℝ) ≤ Real.exp ((d : ℝ) * (symbolRange H : ℝ) * V_u) :=
    Real.one_le_exp (by positivity)
  exact one_le_mul_of_one_le_of_one_le h1 h2

private lemma symbolRange_pos {d b : ℕ} (H : Symbol d b) : 1 ≤ symbolRange H := by
  simp [symbolRange]

private lemma support_coord_lt_symbolRange {d b : ℕ} (H : Symbol d b) {k : Fin d → ℤ}
    (hk : k ∈ H.support) (j : Fin d) :
    (k j).natAbs < symbolRange H := by
  simp only [symbolRange]
  have h1 : (k j).natAbs ≤ Finset.univ.sup (fun i : Fin d => (k i).natAbs) :=
    Finset.le_sup (f := fun i : Fin d => (k i).natAbs) (Finset.mem_univ j)
  have h2 : Finset.univ.sup (fun i : Fin d => (k i).natAbs) ≤
      H.support.sup (fun k' => Finset.univ.sup (fun i : Fin d => (k' i).natAbs)) :=
    Finset.le_sup (f := fun k' : Fin d → ℤ => Finset.univ.sup (fun i : Fin d => (k' i).natAbs)) hk
  omega

private lemma support_maxDistInt_lt_symbolRange {d b : ℕ} (H : Symbol d b)
    {x y : Fin d → ℤ} (hxy : x - y ∈ H.support) :
    maxDistInt x y < symbolRange H := by
  have hr0 := symbolRange_pos H
  simp only [maxDistInt]
  rw [Finset.sup_lt_iff (by omega : 0 < symbolRange H)]
  intro j _
  exact support_coord_lt_symbolRange H hxy j

private lemma periodicCubeMatrix_row_col_sum_le {d b : ℕ} (H : Symbol d b) (E : ℂ)
    {m' : ℕ} (hm' : 0 < m') (u α : Fin d → ℝ) {V_u : ℝ} (hV : 0 ≤ V_u)
    (hu : ∀ j : Fin d, |u j| ≤ V_u) :
    (∀ p : (Fin d → Fin m') × Fin b,
      ∑ q : (Fin d → Fin m') × Fin b, ‖periodicCubeMatrix H E m' u α p q‖ ≤
        symbolOpBound H E V_u) ∧
    (∀ q : (Fin d → Fin m') × Fin b,
      ∑ p : (Fin d → Fin m') × Fin b, ‖periodicCubeMatrix H E m' u α p q‖ ≤
        symbolOpBound H E V_u) := by
  have hm'_pos_z : (0 : ℤ) < (m' : ℤ) := by exact_mod_cast hm'
  set E_exp : ℝ := Real.exp ((d : ℝ) * (symbolRange H : ℝ) * V_u)
  have hE_exp_ge1 : 1 ≤ E_exp := Real.one_le_exp (by positivity)
  have hexp_bound : ∀ (k : Fin d → ℤ), k ∈ H.support → ∀ (wrap : Fin d → ℤ),
      ‖Complex.exp (∑ j : Fin d,
        (((k j : ℤ) : ℂ) * (u j : ℂ) + Complex.I * ((wrap j : ℤ) : ℂ) * (α j : ℂ)))‖ ≤ E_exp := by
    intro k hk wrap
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.re_sum]
    calc ∑ j : Fin d,
          (((k j : ℤ) : ℂ) * (u j : ℂ) + Complex.I * ((wrap j : ℤ) : ℂ) * (α j : ℂ)).re
        ≤ ∑ _j : Fin d, (symbolRange H : ℝ) * V_u := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hre : (((k j : ℤ) : ℂ) * (u j : ℂ) +
              Complex.I * ((wrap j : ℤ) : ℂ) * (α j : ℂ)).re = (k j : ℝ) * u j := by
            simp [Complex.add_re, Complex.mul_re]
          rw [hre]
          have hkj : |(k j : ℝ)| ≤ (symbolRange H : ℝ) :=
            real_abs_le_of_natAbs_lt (support_coord_lt_symbolRange H hk j)
          calc (k j : ℝ) * u j ≤ |(k j : ℝ) * u j| := le_abs_self _
            _ = |(k j : ℝ)| * |u j| := abs_mul _ _
            _ ≤ (symbolRange H : ℝ) * V_u :=
                mul_le_mul hkj (hu j) (abs_nonneg _) (Nat.cast_nonneg _)
      _ = (d : ℝ) * (symbolRange H : ℝ) * V_u := by simp [mul_assoc]
  have hbase_le : ((∑ k ∈ H.support, ∑ α₁ : Fin b, ∑ α₂ : Fin b, ‖H k α₁ α₂‖) + ‖E‖) * E_exp ≤
      symbolOpBound H E V_u := by
    dsimp only [symbolOpBound, symbolBaseConst, E_exp]
    refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
    have hb1 : (1 : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 b
    have hnn : 0 ≤ (∑ k ∈ H.support, ∑ α₁ : Fin b, ∑ α₂ : Fin b, ‖H k α₁ α₂‖) + ‖E‖ := by
      positivity
    nlinarith
  constructor
  · intro p
    calc ∑ q : (Fin d → Fin m') × Fin b, ‖periodicCubeMatrix H E m' u α p q‖
        ≤ (∑ q : (Fin d → Fin m') × Fin b,
            ∑ k ∈ H.support,
              if ∀ j : Fin d, (((p.1 j : ℤ) - (q.1 j : ℤ) - k j) : ℤ) % (m' : ℤ) = 0 then
                E_exp * ‖H k p.2 q.2‖
              else 0) +
          (∑ q : (Fin d → Fin m') × Fin b, if p = q then ‖E‖ else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun q _ => ?_
          simp only [periodicCubeMatrix, Matrix.of_apply]
          refine le_trans (norm_sub_le _ _) (add_le_add ?_ ?_)
          · refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k hk => ?_)
            split_ifs with hmod
            · rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (hexp_bound k hk _) (norm_nonneg _)
            · simp
          · split_ifs <;> simp
      _ ≤ (∑ k ∈ H.support, ∑ α₂ : Fin b, E_exp * ‖H k p.2 α₂‖) + ‖E‖ := by
          refine add_le_add ?_ (by simp)
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun k _ => ?_
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_le_sum fun α₂ _ => ?_
          let y_k : Fin d → Fin m' := fun j =>
            ⟨(((p.1 j : ℤ) - k j) % (m' : ℤ)).toNat, by
              have hlt := Int.emod_lt_of_pos ((p.1 j : ℤ) - k j) hm'_pos_z
              have hnn := Int.emod_nonneg ((p.1 j : ℤ) - k j) (ne_of_gt hm'_pos_z)
              omega⟩
          rw [Finset.sum_eq_single y_k]
          · split_ifs
            · exact le_rfl
            · positivity
          · intro y _ hy
            refine ite_eq_right_iff.mpr fun hmod => absurd ?_ hy
            ext j
            have hj_mod : ((p.1 j : ℤ) - (y j : ℤ) - k j) % (m' : ℤ) = 0 := hmod j
            have hsub : (((p.1 j : ℤ) - k j) - (y j : ℤ)) % (m' : ℤ) = 0 := by
              have : (p.1 j : ℤ) - (y j : ℤ) - k j = ((p.1 j : ℤ) - k j) - (y j : ℤ) := by ring
              rwa [← this]
            have heq_mod := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hsub
            have hy_mod : (y j : ℤ) % (m' : ℤ) = (y j : ℤ) :=
              Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (y j).2)
            have hyk_val : ((y_k j : ℕ) : ℤ) = ((p.1 j : ℤ) - k j) % (m' : ℤ) :=
              Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hm'_pos_z))
            have hz : ((y j : ℕ) : ℤ) = ((y_k j : ℕ) : ℤ) := by linarith
            omega
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
      _ ≤ ((∑ k ∈ H.support, ∑ α₁ : Fin b, ∑ α₂ : Fin b, ‖H k α₁ α₂‖) + ‖E‖) * E_exp := by
          have h1 : (∑ k ∈ H.support, ∑ α₂ : Fin b, E_exp * ‖H k p.2 α₂‖) ≤
              (∑ k ∈ H.support, ∑ α₁ : Fin b, ∑ α₂ : Fin b, ‖H k α₁ α₂‖) * E_exp := by
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun k _ => ?_
            rw [← Finset.mul_sum, mul_comm E_exp]
            refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
            exact Finset.single_le_sum (f := fun α₁ : Fin b => ∑ α₂ : Fin b, ‖H k α₁ α₂‖)
              (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ p.2)
          have hE_le : ‖E‖ ≤ ‖E‖ * E_exp := le_mul_of_one_le_right (norm_nonneg E) hE_exp_ge1
          linarith
      _ ≤ symbolOpBound H E V_u := hbase_le
  · intro q
    calc ∑ p : (Fin d → Fin m') × Fin b, ‖periodicCubeMatrix H E m' u α p q‖
        ≤ (∑ p : (Fin d → Fin m') × Fin b,
            ∑ k ∈ H.support,
              if ∀ j : Fin d, (((p.1 j : ℤ) - (q.1 j : ℤ) - k j) : ℤ) % (m' : ℤ) = 0 then
                E_exp * ‖H k p.2 q.2‖
              else 0) +
          (∑ p : (Fin d → Fin m') × Fin b, if p = q then ‖E‖ else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun p _ => ?_
          simp only [periodicCubeMatrix, Matrix.of_apply]
          refine le_trans (norm_sub_le _ _) (add_le_add ?_ ?_)
          · refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k hk => ?_)
            split_ifs with hmod
            · rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (hexp_bound k hk _) (norm_nonneg _)
            · simp
          · split_ifs <;> simp
      _ ≤ (∑ k ∈ H.support, ∑ α₁ : Fin b, E_exp * ‖H k α₁ q.2‖) + ‖E‖ := by
          refine add_le_add ?_ (by simp)
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun k _ => ?_
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_le_sum fun α₁ _ => ?_
          let x_k : Fin d → Fin m' := fun j =>
            ⟨(((q.1 j : ℤ) + k j) % (m' : ℤ)).toNat, by
              have hlt := Int.emod_lt_of_pos ((q.1 j : ℤ) + k j) hm'_pos_z
              have hnn := Int.emod_nonneg ((q.1 j : ℤ) + k j) (ne_of_gt hm'_pos_z)
              omega⟩
          rw [Finset.sum_eq_single x_k]
          · split_ifs
            · exact le_rfl
            · positivity
          · intro x _ hx
            refine ite_eq_right_iff.mpr fun hmod => absurd ?_ hx
            ext j
            have hj_mod : ((x j : ℤ) - (q.1 j : ℤ) - k j) % (m' : ℤ) = 0 := hmod j
            have hsub : ((x j : ℤ) - ((q.1 j : ℤ) + k j)) % (m' : ℤ) = 0 := by
              have : (x j : ℤ) - (q.1 j : ℤ) - k j = (x j : ℤ) - ((q.1 j : ℤ) + k j) := by ring
              rwa [← this]
            have heq_mod := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hsub
            have hx_mod : (x j : ℤ) % (m' : ℤ) = (x j : ℤ) :=
              Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (x j).2)
            have hxk_val : ((x_k j : ℕ) : ℤ) = ((q.1 j : ℤ) + k j) % (m' : ℤ) :=
              Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hm'_pos_z))
            have hz : ((x j : ℕ) : ℤ) = ((x_k j : ℕ) : ℤ) := by linarith
            omega
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
      _ ≤ ((∑ k ∈ H.support, ∑ α₁ : Fin b, ∑ α₂ : Fin b, ‖H k α₁ α₂‖) + ‖E‖) * E_exp := by
          have h1 : (∑ k ∈ H.support, ∑ α₁ : Fin b, E_exp * ‖H k α₁ q.2‖) ≤
              (∑ k ∈ H.support, ∑ α₁ : Fin b, ∑ α₂ : Fin b, ‖H k α₁ α₂‖) * E_exp := by
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun k _ => ?_
            rw [← Finset.mul_sum, mul_comm E_exp]
            refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
            refine Finset.sum_le_sum fun α₁ _ => ?_
            exact Finset.single_le_sum (f := fun α₂ : Fin b => ‖H k α₁ α₂‖)
              (fun _ _ => norm_nonneg _) (Finset.mem_univ q.2)
          have hE_le : ‖E‖ ≤ ‖E‖ * E_exp := le_mul_of_one_le_right (norm_nonneg E) hE_exp_ge1
          linarith
      _ ≤ symbolOpBound H E V_u := hbase_le

private lemma evalSymbolExp_singularValues_le {d b : ℕ} (H : Symbol d b) (E : ℂ)
    (u θ : Fin d → ℝ) {V_u : ℝ} (hV : 0 ≤ V_u) (hu : ∀ j : Fin d, |u j| ≤ V_u) :
    ∀ l : ℕ, (Matrix.toEuclideanLin
      (evalSymbolExp H u θ - E • (1 : Matrix (Fin b) (Fin b) ℂ))ᴴ).singularValues l ≤
      symbolOpBound H E V_u := by
  set Z := evalSymbolExp H u θ - E • (1 : Matrix (Fin b) (Fin b) ℂ)
  set E_exp : ℝ := Real.exp ((d : ℝ) * (symbolRange H : ℝ) * V_u)
  have hE_exp_ge1 : 1 ≤ E_exp := Real.one_le_exp (by positivity)
  have hent : ∀ α₁ α₂ : Fin b,
      ‖Z α₁ α₂‖ ≤ ((∑ k ∈ H.support, ‖H k α₁ α₂‖) + ‖E‖) * E_exp := by
    intro α₁ α₂
    simp only [Z, evalSymbolExp, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    calc ‖(∑ k ∈ H.support,
            Complex.exp (∑ j : Fin d, ((k j : ℤ) : ℂ) * ((u j : ℂ) + Complex.I * (θ j : ℂ))) *
              H k α₁ α₂) - (if α₁ = α₂ then E else 0)‖
        ≤ (∑ k ∈ H.support, E_exp * ‖H k α₁ α₂‖) + ‖E‖ := by
          refine le_trans (norm_sub_le _ _) (add_le_add ?_ (by split_ifs <;> simp))
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k hk => ?_)
          rw [norm_mul, Complex.norm_exp]
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
          simp only [Complex.re_sum]
          calc ∑ j : Fin d, (((k j : ℤ) : ℂ) * ((u j : ℂ) + Complex.I * (θ j : ℂ))).re
              ≤ ∑ _j : Fin d, (symbolRange H : ℝ) * V_u := by
                refine Finset.sum_le_sum fun j _ => ?_
                have hre : (((k j : ℤ) : ℂ) * ((u j : ℂ) + Complex.I * (θ j : ℂ))).re =
                    (k j : ℝ) * u j := by simp [Complex.mul_re]
                rw [hre]
                have hkj : |(k j : ℝ)| ≤ (symbolRange H : ℝ) :=
                  real_abs_le_of_natAbs_lt (support_coord_lt_symbolRange H hk j)
                calc (k j : ℝ) * u j ≤ |(k j : ℝ) * u j| := le_abs_self _
                  _ = |(k j : ℝ)| * |u j| := abs_mul _ _
                  _ ≤ (symbolRange H : ℝ) * V_u :=
                      mul_le_mul hkj (hu j) (abs_nonneg _) (Nat.cast_nonneg _)
            _ = (d : ℝ) * (symbolRange H : ℝ) * V_u := by simp [mul_assoc]
      _ ≤ ((∑ k ∈ H.support, ‖H k α₁ α₂‖) + ‖E‖) * E_exp := by
          rw [← Finset.mul_sum, add_mul, mul_comm (∑ k ∈ H.support, ‖H k α₁ α₂‖) E_exp]
          have : ‖E‖ ≤ ‖E‖ * E_exp := le_mul_of_one_le_right (norm_nonneg E) hE_exp_ge1
          linarith
  refine singularValues_le_of_row_col_sum Zᴴ
    (le_trans zero_le_one (one_le_symbolOpBound H E hV)) (fun α₂ => ?_) (fun α₁ => ?_)
  · calc ∑ α₁ : Fin b, ‖Zᴴ α₂ α₁‖
        = ∑ α₁ : Fin b, ‖Z α₁ α₂‖ := by simp
      _ ≤ ∑ α₁ : Fin b, ((∑ k ∈ H.support, ‖H k α₁ α₂‖) + ‖E‖) * E_exp :=
          Finset.sum_le_sum fun α₁ _ => hent α₁ α₂
      _ ≤ symbolOpBound H E V_u := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Finset.sum_comm]
          simp only [symbolOpBound, symbolBaseConst]
          refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
          have h1 : (∑ k ∈ H.support, ∑ α₁ : Fin b, ‖H k α₁ α₂‖) ≤
              ∑ k ∈ H.support, ∑ α₁ : Fin b, ∑ α₂' : Fin b, ‖H k α₁ α₂'‖ := by
            refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun α₁ _ => ?_
            exact Finset.single_le_sum (f := fun α₂' : Fin b => ‖H k α₁ α₂'‖)
              (fun _ _ => norm_nonneg _) (Finset.mem_univ α₂)
          have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
          have hE_nn : (0 : ℝ) ≤ ‖E‖ := norm_nonneg E
          have hsum_nn : 0 ≤ ∑ k ∈ H.support, ∑ α₁ : Fin b, ∑ α₂' : Fin b, ‖H k α₁ α₂'‖ :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => norm_nonneg _
          push_cast; nlinarith
  · calc ∑ α₂ : Fin b, ‖Zᴴ α₂ α₁‖
        = ∑ α₂ : Fin b, ‖Z α₁ α₂‖ := by simp
      _ ≤ ∑ α₂ : Fin b, ((∑ k ∈ H.support, ‖H k α₁ α₂‖) + ‖E‖) * E_exp :=
          Finset.sum_le_sum fun α₂ _ => hent α₁ α₂
      _ ≤ symbolOpBound H E V_u := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Finset.sum_comm]
          simp only [symbolOpBound, symbolBaseConst]
          refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
          have h1 : (∑ k ∈ H.support, ∑ α₂ : Fin b, ‖H k α₁ α₂‖) ≤
              ∑ k ∈ H.support, ∑ α₁' : Fin b, ∑ α₂ : Fin b, ‖H k α₁' α₂‖ := by
            refine Finset.sum_le_sum fun k _ => ?_
            exact Finset.single_le_sum (f := fun α₁' : Fin b => ∑ α₂ : Fin b, ‖H k α₁' α₂‖)
              (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ α₁)
          have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
          have hE_nn : (0 : ℝ) ≤ ‖E‖ := norm_nonneg E
          have hsum_nn : 0 ≤ ∑ k ∈ H.support, ∑ α₁' : Fin b, ∑ α₂ : Fin b, ‖H k α₁' α₂‖ :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => norm_nonneg _
          push_cast; nlinarith

private lemma norm_gram_det_eq_sq_prod_singularValues {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℂ) :
    ‖(A * Aᴴ).det‖ =
      (∏ j ∈ Finset.range (Fintype.card m),
        (Matrix.toEuclideanLin Aᴴ).singularValues j) ^ 2 := by
  set W := Aᴴ
  have hWW : Wᴴ * W = A * Aᴴ := by simp [W]
  have hHerm : (Wᴴ * W).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hEqLin : LinearMap.adjoint (Matrix.toEuclideanLin W) ∘ₗ Matrix.toEuclideanLin W =
      Matrix.toEuclideanLin (Wᴴ * W) := by
    ext v j
    rw [LinearMap.comp_apply, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have heig_eq : (Matrix.toEuclideanLin W).isSymmetric_adjoint_comp_self.eigenvalues
      finrank_euclideanSpace = hHerm.eigenvalues₀ :=
    eigenvalues_congr_symm hEqLin _ _ finrank_euclideanSpace
  rw [← hWW, hHerm.det_eq_prod_eigenvalues, norm_prod]
  let eFin : m ≃ Fin (Fintype.card m) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))).symm
  have hreidx : (∏ i : m, ‖(RCLike.ofReal (hHerm.eigenvalues i) : ℂ)‖) =
      ∏ idx : Fin (Fintype.card m), ‖(RCLike.ofReal (hHerm.eigenvalues₀ idx) : ℂ)‖ := by
    simpa [Matrix.IsHermitian.eigenvalues, eFin] using
      (Equiv.prod_comp eFin fun idx : Fin (Fintype.card m) =>
        ‖(RCLike.ofReal (hHerm.eigenvalues₀ idx) : ℂ)‖)
  rw [hreidx]
  have hprod_eq : (∏ idx : Fin (Fintype.card m), ‖(RCLike.ofReal (hHerm.eigenvalues₀ idx) : ℂ)‖) =
      ∏ idx : Fin (Fintype.card m), ((Matrix.toEuclideanLin W).singularValues idx) ^ 2 := by
    refine Finset.prod_congr rfl fun idx _ => ?_
    rw [RCLike.norm_ofReal]
    have hsq := (Matrix.toEuclideanLin W).sq_singularValues_fin finrank_euclideanSpace idx
    rw [heig_eq] at hsq
    rw [← hsq, abs_of_nonneg (sq_nonneg _)]
  rw [hprod_eq, Finset.prod_pow, Fin.prod_univ_eq_prod_range]

private lemma sum_clipLog_singularValues_eq_of_gram_eq {m n₁ n₂ : Type*}
    [Fintype m] [DecidableEq m] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (B₁ : Matrix m n₁ ℂ) (B₂ : Matrix m n₂ ℂ) (hgram : B₁ * B₁ᴴ = B₂ * B₂ᴴ) (Q : ℝ) :
    (∑ j ∈ Finset.range (Fintype.card m),
      AmoebaRonkin.Foundations.WeylSingularValues.clipLog Q
        ((Matrix.toEuclideanLin B₁ᴴ).singularValues j)) =
    (∑ j ∈ Finset.range (Fintype.card m),
      AmoebaRonkin.Foundations.WeylSingularValues.clipLog Q
        ((Matrix.toEuclideanLin B₂ᴴ).singularValues j)) := by
  have hEqLin : LinearMap.adjoint (Matrix.toEuclideanLin B₁ᴴ) ∘ₗ Matrix.toEuclideanLin B₁ᴴ =
      LinearMap.adjoint (Matrix.toEuclideanLin B₂ᴴ) ∘ₗ Matrix.toEuclideanLin B₂ᴴ := by
    ext v j
    simp only [LinearMap.comp_apply, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_conjTranspose, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hgram]
  have heig := eigenvalues_congr_symm hEqLin
    (Matrix.toEuclideanLin B₁ᴴ).isSymmetric_adjoint_comp_self
    (Matrix.toEuclideanLin B₂ᴴ).isSymmetric_adjoint_comp_self finrank_euclideanSpace
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [(Matrix.toEuclideanLin B₁ᴴ).singularValues_fin finrank_euclideanSpace idx,
    (Matrix.toEuclideanLin B₂ᴴ).singularValues_fin finrank_euclideanSpace idx, heig]

private lemma rank_conjTranspose_sub_le_card_bad_rows {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℂ) (S_bad : Finset m)
    (hgood : ∀ p : m, p ∉ S_bad → ∀ col : n, A p col = B p col) :
    (Aᴴ - Bᴴ).rank ≤ S_bad.card := by
  let U_mat : Matrix n {p : m // p ∈ S_bad} ℂ := Matrix.of fun col s => (Aᴴ - Bᴴ) col s.1
  let W_mat : Matrix {p : m // p ∈ S_bad} m ℂ := Matrix.of fun s p => if s.1 = p then 1 else 0
  have hfac : Aᴴ - Bᴴ = U_mat * W_mat := by
    ext col p
    rw [Matrix.mul_apply]
    simp only [U_mat, W_mat, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    by_cases hp : p ∈ S_bad
    · rw [Finset.sum_eq_single (⟨p, hp⟩ : {p : m // p ∈ S_bad})]
      · simp
      · intro s _ hs
        have hne : s.1 ≠ p := fun heq => hs (Subtype.ext heq)
        simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [Finset.sum_eq_zero]
      · simp only [Matrix.sub_apply, Matrix.conjTranspose_apply, sub_eq_zero, star_inj]
        exact hgood p hp col
      · intro s _
        have hne : s.1 ≠ p := fun heq => hp (heq ▸ s.2)
        simp [hne]
  calc (Aᴴ - Bᴴ).rank
      = (U_mat * W_mat).rank := by rw [hfac]
    _ ≤ U_mat.rank := Matrix.rank_mul_le_left U_mat W_mat
    _ ≤ Fintype.card {p : m // p ∈ S_bad} := Matrix.rank_le_card_width U_mat
    _ = S_bad.card := Fintype.card_coe S_bad

private lemma clipped_log_singularValues_conjTranspose_pert {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (hcard : Fintype.card m ≤ Fintype.card n)
    (A B : Matrix m n ℂ) {k : ℕ} {Q M_op : ℝ}
    (hrank' : (Aᴴ - Bᴴ).rank ≤ k) (hQ : 0 ≤ Q) (hM : 1 ≤ M_op)
    (hA : ∀ j : ℕ, (Matrix.toEuclideanLin Aᴴ).singularValues j ≤ M_op)
    (hB : ∀ j : ℕ, (Matrix.toEuclideanLin Bᴴ).singularValues j ≤ M_op) :
    |(∑ j ∈ Finset.range (Fintype.card m),
        AmoebaRonkin.Foundations.WeylSingularValues.clipLog Q
          ((Matrix.toEuclideanLin Aᴴ).singularValues j)) -
      (∑ j ∈ Finset.range (Fintype.card m),
        AmoebaRonkin.Foundations.WeylSingularValues.clipLog Q
          ((Matrix.toEuclideanLin Bᴴ).singularValues j))| ≤
      (k : ℝ) * (Q + Real.log M_op) := by
  have hpert := AmoebaRonkin.Foundations.WeylSingularValues.clipped_log_singularValues_rank_pert
    Aᴴ Bᴴ hrank' hQ hM hA hB
  have hsplit : ∀ f : ℕ → ℝ,
      (∑ j ∈ Finset.range (Fintype.card n), f j) =
      (∑ j ∈ Finset.range (Fintype.card m), f j) +
      (∑ j ∈ Finset.Ico (Fintype.card m) (Fintype.card n), f j) := by
    intro f
    have hunion : Finset.range (Fintype.card n) =
        Finset.range (Fintype.card m) ∪ Finset.Ico (Fintype.card m) (Fintype.card n) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range (Fintype.card m))
        (Finset.Ico (Fintype.card m) (Fintype.card n)) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2
      omega
    rw [hunion, Finset.sum_union hdisj]
  have htail_eq :
      (∑ j ∈ Finset.Ico (Fintype.card m) (Fintype.card n),
        AmoebaRonkin.Foundations.WeylSingularValues.clipLog Q
          ((Matrix.toEuclideanLin Aᴴ).singularValues j)) =
      (∑ j ∈ Finset.Ico (Fintype.card m) (Fintype.card n),
        AmoebaRonkin.Foundations.WeylSingularValues.clipLog Q
          ((Matrix.toEuclideanLin Bᴴ).singularValues j)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hle : Fintype.card m ≤ j := (Finset.mem_Ico.mp hj).1
    have hfin : Module.finrank ℂ (EuclideanSpace ℂ m) = Fintype.card m := finrank_euclideanSpace
    rw [(Matrix.toEuclideanLin Aᴴ).singularValues_of_finrank_le (hfin ▸ hle),
      (Matrix.toEuclideanLin Bᴴ).singularValues_of_finrank_le (hfin ▸ hle)]
  rw [hsplit, hsplit, htail_eq, add_sub_add_right_eq_sub] at hpert
  exact hpert

/-- Count of boundary cells of an integer cube `[base, base + m_side)^d` failing the `r0`-interior
condition `∀ j, base j + r0 ≤ x j ∧ x j + r0 ≤ base j + m_side` is at most
`2 * d * r0 * m_side ^ (d - 1)`. -/
private lemma card_cubeBoundary_le {d : ℕ} (_hd : 1 ≤ d) (base : Fin d → ℤ)
    (m_side r0 : ℕ) :
    ((Fintype.piFinset (fun j : Fin d => Finset.Ico (base j) (base j + (m_side : ℤ)))).filter
      (fun x => ¬ (∀ j : Fin d,
        base j + (r0 : ℤ) ≤ x j ∧ x j + (r0 : ℤ) ≤ base j + (m_side : ℤ)))).card ≤
    2 * d * r0 * m_side ^ (d - 1) := by
  let faceBox : (j₀ : Fin d) → Bool → Finset (Fin d → ℤ) := fun j₀ side_b =>
    Fintype.piFinset fun j : Fin d =>
      if j = j₀ then
        if side_b then Finset.Ico (base j) (base j + (r0 : ℤ))
        else Finset.Ico (base j + (m_side : ℤ) - (r0 : ℤ)) (base j + (m_side : ℤ))
      else Finset.Ico (base j) (base j + (m_side : ℤ))
  have hface_card : ∀ (j₀ : Fin d) (side_b : Bool),
      (faceBox j₀ side_b).card = r0 * m_side ^ (d - 1) := by
    intro j₀ side_b
    simp only [faceBox, Fintype.card_piFinset]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    have hj₀ : (if j₀ = j₀ then
        if side_b then Finset.Ico (base j₀) (base j₀ + (r0 : ℤ))
        else Finset.Ico (base j₀ + (m_side : ℤ) - (r0 : ℤ)) (base j₀ + (m_side : ℤ))
      else Finset.Ico (base j₀) (base j₀ + (m_side : ℤ))).card = r0 := by
      cases side_b <;> simp [Int.card_Ico]
    rw [hj₀]
    congr 1
    have herase : ∀ j ∈ Finset.univ.erase j₀,
        (if j = j₀ then
          if side_b then Finset.Ico (base j) (base j + (r0 : ℤ))
          else Finset.Ico (base j + (m_side : ℤ) - (r0 : ℤ)) (base j + (m_side : ℤ))
        else Finset.Ico (base j) (base j + (m_side : ℤ))).card = m_side := by
      intro j hj
      have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      simp [hne, Int.card_Ico]
    rw [Finset.prod_congr rfl herase, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
  have hsub :
      (Fintype.piFinset (fun j : Fin d => Finset.Ico (base j) (base j + (m_side : ℤ)))).filter
        (fun x => ¬ (∀ j : Fin d,
          base j + (r0 : ℤ) ≤ x j ∧ x j + (r0 : ℤ) ≤ base j + (m_side : ℤ))) ⊆
      Finset.univ.biUnion (fun j₀ : Fin d => Finset.univ.biUnion (fun side_b : Bool =>
        faceBox j₀ side_b)) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hxcube, hnot⟩ := hx
    push Not at hnot
    obtain ⟨j₀, hj₀⟩ := hnot
    simp only [Fintype.mem_piFinset, Finset.mem_Ico] at hxcube
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    by_cases hlo : base j₀ + (r0 : ℤ) ≤ x j₀
    · have hhi : base j₀ + (m_side : ℤ) < x j₀ + (r0 : ℤ) := hj₀ hlo
      refine ⟨j₀, false, ?_⟩
      simp only [faceBox, Fintype.mem_piFinset]
      intro j
      by_cases hj : j = j₀
      · subst hj
        simp only [↓reduceIte, Bool.false_eq_true, Finset.mem_Ico]
        exact ⟨by omega, (hxcube j).2⟩
      · simp only [hj, ↓reduceIte, Finset.mem_Ico]
        exact hxcube j
    · refine ⟨j₀, true, ?_⟩
      simp only [faceBox, Fintype.mem_piFinset]
      intro j
      by_cases hj : j = j₀
      · subst hj
        simp only [↓reduceIte, Finset.mem_Ico]
        exact ⟨(hxcube j).1, by omega⟩
      · simp only [hj, ↓reduceIte, Finset.mem_Ico]
        exact hxcube j
  calc _ ≤ (Finset.univ.biUnion (fun j₀ : Fin d => Finset.univ.biUnion (fun side_b : Bool =>
            faceBox j₀ side_b))).card := Finset.card_le_card hsub
    _ ≤ ∑ j₀ : Fin d, ∑ side_b : Bool, (faceBox j₀ side_b).card := by
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun j₀ _ => ?_)
        exact Finset.card_biUnion_le
    _ = 2 * d * r0 * m_side ^ (d - 1) := by
        simp only [hface_card, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
          Fintype.card_fin, smul_eq_mul]
        ring

/-- On an `r_0`-interior row `p` of an integer cube `[base_r, base_r + m_side)^d ⊆ Ω_cells`,
the periodic block-Toeplitz cube operator `periodicCubeMatrix` agrees on all columns
`q : Orbital Ω_cells b` with the exact finite-range tilted symbol entry (no seam wrap-around). -/
private lemma periodicCubeMatrix_interior_comparison {d b : ℕ}
    (H : Symbol d b) (E : ℂ) (Ω_cells : Finset (Fin d → ℤ))
    (base_r : Fin d → ℤ) (m_side : ℕ) (u_r α_r : Fin d → ℝ)
    (cube_r : Finset (Fin d → ℤ))
    (hcube_def : cube_r = Fintype.piFinset fun j : Fin d =>
      Finset.Ico (base_r j) (base_r j + ((m_side : ℕ) : ℤ)))
    (hcube_sub : cube_r ⊆ Ω_cells)
    (eOrb : ({x : Fin d → ℤ // x ∈ cube_r} × Fin b) ≃ ((Fin d → Fin m_side) × Fin b))
    (heOrb_coord : ∀ (s : {x : Fin d → ℤ // x ∈ cube_r} × Fin b) (j : Fin d),
      (((eOrb s).1 j : ℕ) : ℤ) = s.1.1 j - base_r j)
    (heOrb_orb : ∀ s : {x : Fin d → ℤ // x ∈ cube_r} × Fin b, (eOrb s).2 = s.2)
    (p : {x : Fin d → ℤ // x ∈ cube_r} × Fin b)
    (hp_int : ∀ j : Fin d, base_r j + (symbolRange H : ℤ) ≤ p.1.1 j ∧
      p.1.1 j + (symbolRange H : ℤ) ≤ base_r j + ((m_side : ℕ) : ℤ))
    (q : Orbital Ω_cells b) :
    (if hq : q.1.1 ∈ cube_r then
      (periodicCubeMatrix H E m_side u_r α_r) (eOrb p) (eOrb (⟨q.1.1, hq⟩, q.2))
    else 0) =
    if maxDistInt p.1.1 q.1.1 < symbolRange H then
      Complex.exp (∑ j : Fin d, (((p.1.1 j - q.1.1 j : ℤ) : ℂ) * (u_r j : ℂ))) *
        H (p.1.1 - q.1.1) p.2 q.2 -
        (if ((⟨p.1.1, hcube_sub p.1.2⟩, p.2) : Orbital Ω_cells b) = q then E else 0)
    else 0 := by
  let embRow_r : ({x : Fin d → ℤ // x ∈ cube_r} × Fin b) → Orbital Ω_cells b :=
    fun s => (⟨s.1.1, hcube_sub s.1.2⟩, s.2)
  have hembRow_inj : Function.Injective embRow_r := by
    intro p₁ p₂ h
    rcases p₁ with ⟨⟨x₁, hx₁⟩, α₁⟩
    rcases p₂ with ⟨⟨x₂, hx₂⟩, α₂⟩
    injection h with h1 h2
    injection h1 with hx
    subst hx h2
    rfl
  by_cases hdist : maxDistInt p.1.1 q.1.1 < symbolRange H
  · have hq_cube : q.1.1 ∈ cube_r := by
      rw [hcube_def]
      simp only [Fintype.mem_piFinset, Finset.mem_Ico]
      intro j
      obtain ⟨hplo, hphi⟩ := hp_int j
      have hj_lt : (p.1.1 j - q.1.1 j).natAbs < symbolRange H :=
        lt_of_le_of_lt (Finset.le_sup (f := fun i : Fin d => (p.1.1 i - q.1.1 i).natAbs)
          (Finset.mem_univ j)) hdist
      obtain ⟨hd1_j, hd2_j⟩ := int_sub_lt_of_natAbs_lt hj_lt
      exact ⟨by linarith, by linarith⟩
    simp only [hq_cube, ↓reduceDIte, hdist, ↓reduceIte]
    let q_r : {x : Fin d → ℤ // x ∈ cube_r} × Fin b := (⟨q.1.1, hq_cube⟩, q.2)
    change (periodicCubeMatrix H E m_side u_r α_r) (eOrb p) (eOrb q_r) =
      Complex.exp (∑ j : Fin d, (((p.1.1 j - q.1.1 j : ℤ) : ℂ) * (u_r j : ℂ))) *
        H (p.1.1 - q.1.1) p.2 q.2 - (if embRow_r p = q then E else 0)
    have hk_mod_iff : ∀ k ∈ H.support,
        ((∀ j : Fin d,
          ((((eOrb p).1 j : ℤ) - ((eOrb q_r).1 j : ℤ) - k j) : ℤ) % (m_side : ℤ) = 0) ↔
          k = p.1.1 - q.1.1) := by
      intro k hk
      constructor
      · intro hmod
        ext j
        have hj := hmod j
        rw [heOrb_coord p j, heOrb_coord q_r j] at hj
        have hdiff_eq : (p.1.1 j - base_r j) - (q_r.1.1 j - base_r j) - k j =
            p.1.1 j - q.1.1 j - k j := by dsimp only [q_r]; ring
        rw [hdiff_eq] at hj
        have hkj_lt : (k j).natAbs < symbolRange H := support_coord_lt_symbolRange H hk j
        have hkj_bd : -(symbolRange H : ℤ) < k j ∧ k j < (symbolRange H : ℤ) := by omega
        obtain ⟨hplo, hphi⟩ := hp_int j
        have hqj_mem := hq_cube
        rw [hcube_def] at hqj_mem
        simp only [Fintype.mem_piFinset, Finset.mem_Ico] at hqj_mem
        obtain ⟨hqlo, hqhi⟩ := hqj_mem j
        have hsmall : -((m_side : ℤ) - 1) ≤ p.1.1 j - q.1.1 j - k j ∧
            p.1.1 j - q.1.1 j - k j ≤ (m_side : ℤ) - 1 := ⟨by linarith, by linarith⟩
        obtain ⟨m_div, hm_div⟩ := Int.dvd_of_emod_eq_zero hj
        have hm0 : m_div = 0 := by nlinarith
        rw [hm0, mul_zero] at hm_div
        change k j = p.1.1 j - q.1.1 j
        linarith
      · rintro rfl j
        rw [heOrb_coord p j, heOrb_coord q_r j]
        change ((p.1.1 j - base_r j) - (q.1.1 j - base_r j) - (p.1.1 j - q.1.1 j)) %
          (m_side : ℤ) = 0
        have : (p.1.1 j - base_r j) - (q.1.1 j - base_r j) - (p.1.1 j - q.1.1 j) = 0 := by
          ring
        rw [this, Int.zero_emod]
    simp only [periodicCubeMatrix, Matrix.of_apply, heOrb_orb p, heOrb_orb q_r]
    have hqr_emb : embRow_r q_r = q := Prod.ext (Subtype.ext rfl) rfl
    have hdiag : (eOrb p = eOrb q_r) ↔ (embRow_r p = q) := by
      rw [eOrb.apply_eq_iff_eq]
      exact ⟨fun hpq => by rw [hpq, hqr_emb],
        fun hemb => hembRow_inj (hemb.trans hqr_emb.symm)⟩
    simp only [hdiag]
    congr 1
    by_cases hsupp : p.1.1 - q.1.1 ∈ H.support
    · rw [Finset.sum_eq_single (p.1.1 - q.1.1)]
      · rw [ite_eq_left_iff.mpr fun hnot =>
          absurd ((hk_mod_iff _ hsupp).mpr rfl) hnot]
        have hwrap0 : ∀ i : Fin d,
            (((eOrb p).1 i : ℤ) - ((eOrb q_r).1 i : ℤ) - (p.1.1 - q.1.1) i) /
              (m_side : ℤ) = 0 := by
          intro i
          rw [heOrb_coord p i, heOrb_coord q_r i]
          change ((p.1.1 i - base_r i) - (q.1.1 i - base_r i) - (p.1.1 i - q.1.1 i)) /
            (m_side : ℤ) = 0
          have : (p.1.1 i - base_r i) - (q.1.1 i - base_r i) - (p.1.1 i - q.1.1 i) = 0 := by
            ring
          rw [this, Int.zero_ediv]
        congr 1
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hwrap0 j]
        simp [Pi.sub_apply]
      · intro k hk hne
        exact ite_eq_right_iff.mpr fun hmod => absurd ((hk_mod_iff k hk).mp hmod) hne
      · intro hnot; exact absurd hsupp hnot
    · have hH0 : H (p.1.1 - q.1.1) = 0 := Finsupp.notMem_support_iff.mp hsupp
      rw [hH0, Matrix.zero_apply, mul_zero]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hne : k ≠ p.1.1 - q.1.1 := fun heq => hsupp (heq ▸ hk)
      exact ite_eq_right_iff.mpr fun hmod => absurd ((hk_mod_iff k hk).mp hmod) hne
  · simp only [hdist, ↓reduceIte]
    split_ifs with hq_cube
    · let q_r : {x : Fin d → ℤ // x ∈ cube_r} × Fin b := (⟨q.1.1, hq_cube⟩, q.2)
      change (periodicCubeMatrix H E m_side u_r α_r) (eOrb p) (eOrb q_r) = 0
      simp only [periodicCubeMatrix, Matrix.of_apply]
      have hne_pq : eOrb p ≠ eOrb q_r := by
        intro heq
        have hpq := eOrb.injective heq
        have hcell : p.1.1 = q.1.1 := congrArg (fun s : {x // x ∈ cube_r} × Fin b => s.1.1) hpq
        have hd0 : maxDistInt p.1.1 q.1.1 = 0 := by
          rw [hcell]; simp [maxDistInt]
        have := symbolRange_pos H
        omega
      simp only [hne_pq, ↓reduceIte, sub_zero]
      refine Finset.sum_eq_zero fun k hk => ?_
      refine ite_eq_right_iff.mpr fun hmod => ?_
      exfalso
      have hk_eq : k = p.1.1 - q.1.1 := by
        ext j
        have hj := hmod j
        rw [heOrb_coord p j, heOrb_coord q_r j] at hj
        have hdiff_eq : (p.1.1 j - base_r j) - (q_r.1.1 j - base_r j) - k j =
            p.1.1 j - q.1.1 j - k j := by dsimp only [q_r]; ring
        rw [hdiff_eq] at hj
        have hkj_lt : (k j).natAbs < symbolRange H := support_coord_lt_symbolRange H hk j
        have hkj_bd : -(symbolRange H : ℤ) < k j ∧ k j < (symbolRange H : ℤ) := by omega
        obtain ⟨hplo, hphi⟩ := hp_int j
        have hqj_mem := hq_cube
        rw [hcube_def] at hqj_mem
        simp only [Fintype.mem_piFinset, Finset.mem_Ico] at hqj_mem
        obtain ⟨hqlo, hqhi⟩ := hqj_mem j
        have hsmall : -((m_side : ℤ) - 1) ≤ p.1.1 j - q.1.1 j - k j ∧
            p.1.1 j - q.1.1 j - k j ≤ (m_side : ℤ) - 1 := ⟨by linarith, by linarith⟩
        obtain ⟨m_div, hm_div⟩ := Int.dvd_of_emod_eq_zero hj
        have hm0 : m_div = 0 := by nlinarith
        rw [hm0, mul_zero] at hm_div
        change k j = p.1.1 j - q.1.1 j
        linarith
      exact hdist (support_maxDistInt_lt_symbolRange H (hk_eq ▸ hk))
    · rfl

/-- Identity augmentation of a cube row block `V_blk_r` on omitted rows `HR_r` preserves the
Gram determinant modulus `‖(A_r * A_rᴴ).det‖ = ‖(V_blk_r * V_blk_rᴴ).det‖`. -/
private lemma cube_augmented_gram_det_eq {d b : ℕ}
    (Ω_cells : Finset (Fin d → ℤ)) (cube_r : Finset (Fin d → ℤ))
    (hcube_sub : cube_r ⊆ Ω_cells)
    (M_big : Matrix (Orbital Ω_cells b) (Orbital Ω_cells b) ℂ)
    (HR HC : Finset (Orbital Ω_cells b))
    {k M_cubes : ℕ}
    (eR : Fin k ≃ {x // x ∈ (Finset.univ \ HR : Finset (Orbital Ω_cells b))})
    (eC : Fin k ≃ {x // x ∈ (Finset.univ \ HC : Finset (Orbital Ω_cells b))})
    (part : Fin k → Fin M_cubes) (r : Fin M_cubes)
    (hpart_iff : ∀ i : Fin k, part i = r ↔ ((eR i).1).1.1 ∈ cube_r)
    (A_r : Matrix ({x : Fin d → ℤ // x ∈ cube_r} × Fin b)
      (Orbital Ω_cells b ⊕
        {p : {x : Fin d → ℤ // x ∈ cube_r} × Fin b //
          p ∈ Finset.univ.filter (fun p : {x : Fin d → ℤ // x ∈ cube_r} × Fin b =>
            ((⟨p.1.1, hcube_sub p.1.2⟩, p.2) : Orbital Ω_cells b) ∈ HR)}) ℂ)
    (hA_inl : ∀ p q, A_r p (Sum.inl q) =
      if ((⟨p.1.1, hcube_sub p.1.2⟩, p.2) : Orbital Ω_cells b) ∈ Finset.univ \ HR ∧
          q ∈ Finset.univ \ HC then
        M_big (⟨p.1.1, hcube_sub p.1.2⟩, p.2) q
      else 0)
    (hA_inr : ∀ p h, A_r p (Sum.inr h) = if p = h.1 then 1 else 0) :
    let V_blk_r : Matrix {i : Fin k // part i = r} (Fin k) ℂ :=
      (M_big.submatrix (fun i => (eR i).1) (fun j => (eC j).1)).submatrix (fun i => i.1) id
    ‖(A_r * A_rᴴ).det‖ = ‖(V_blk_r * V_blk_rᴴ).det‖ := by
  intro V_blk_r
  let embRow_r : ({x : Fin d → ℤ // x ∈ cube_r} × Fin b) → Orbital Ω_cells b :=
    fun p => (⟨p.1.1, hcube_sub p.1.2⟩, p.2)
  let HR_r : Finset ({x : Fin d → ℤ // x ∈ cube_r} × Fin b) :=
    Finset.univ.filter (fun p => embRow_r p ∈ HR)
  let retR : Finset (Orbital Ω_cells b) := Finset.univ \ HR
  let retC : Finset (Orbital Ω_cells b) := Finset.univ \ HC
  let eSplit : ({i : Fin k // part i = r} ⊕
      {p : {x : Fin d → ℤ // x ∈ cube_r} × Fin b // p ∈ HR_r}) ≃
      ({x : Fin d → ℤ // x ∈ cube_r} × Fin b) :=
    { toFun := fun s =>
        match s with
        | Sum.inl i => (⟨((eR i.1).1).1.1, (hpart_iff i.1).mp i.2⟩, ((eR i.1).1).2)
        | Sum.inr h => h.1
      invFun := fun p =>
        if hp : p ∈ HR_r then Sum.inr ⟨p, hp⟩
        else
          have hp_notHR : embRow_r p ∉ HR := by
            intro hmem
            exact hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hmem⟩)
          have hp_ret : embRow_r p ∈ retR :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp_notHR⟩
          let idx := eR.symm ⟨embRow_r p, hp_ret⟩
          Sum.inl ⟨idx, (hpart_iff idx).mpr (by
            have hval : (eR idx).1 = embRow_r p := by simp [idx]
            rw [hval]
            exact p.1.2)⟩
      left_inv := fun s => by
        rcases s with ⟨i, hi⟩ | ⟨p, hp⟩
        · dsimp only
          set p_i : {x : Fin d → ℤ // x ∈ cube_r} × Fin b :=
            (⟨((eR i).1).1.1, (hpart_iff i).mp hi⟩, ((eR i).1).2)
          have hemb_eq : embRow_r p_i = (eR i).1 := by
            rcases h : (eR i).1 with ⟨⟨x, hx⟩, α⟩
            ext <;> simp [p_i, embRow_r, h]
          have hnot_HR : p_i ∉ HR_r := by
            intro hmem
            have h1 : embRow_r p_i ∈ HR := (Finset.mem_filter.mp hmem).2
            rw [hemb_eq] at h1
            exact (Finset.mem_sdiff.mp (eR i).2).2 h1
          simp only [hnot_HR, ↓reduceDIte]
          congr 1
          apply Subtype.ext
          apply eR.injective
          apply Subtype.ext
          simp [hemb_eq]
        · simp [hp]
      right_inv := fun p => by
        dsimp only
        by_cases hp : p ∈ HR_r
        · simp [hp]
        · simp only [hp, ↓reduceDIte]
          rcases p with ⟨⟨x, hx⟩, α⟩
          ext <;> simp [embRow_r] }
  have hAA_blocks : (A_r * A_rᴴ).submatrix eSplit eSplit =
      Matrix.fromBlocks (V_blk_r * V_blk_rᴴ) 0 0 1 := by
    ext s₁ s₂
    rcases s₁ with i₁ | h₁ <;> rcases s₂ with i₂ | h₂
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.mul_apply,
        Matrix.conjTranspose_apply]
      rw [Fintype.sum_sum_type]
      have hemb1 : embRow_r (eSplit (Sum.inl i₁)) = (eR i₁.1).1 := by
        rcases h : (eR i₁.1).1 with ⟨⟨x, hx⟩, α⟩
        ext <;> simp [eSplit, embRow_r, h]
      have hemb2 : embRow_r (eSplit (Sum.inl i₂)) = (eR i₂.1).1 := by
        rcases h : (eR i₂.1).1 with ⟨⟨x, hx⟩, α⟩
        ext <;> simp [eSplit, embRow_r, h]
      have hret1 : (eR i₁.1).1 ∈ retR := (eR i₁.1).2
      have hret2 : (eR i₂.1).1 ∈ retR := (eR i₂.1).2
      have hinr0 : (∑ h : {p : {x : Fin d → ℤ // x ∈ cube_r} × Fin b // p ∈ HR_r},
          A_r (eSplit (Sum.inl i₁)) (Sum.inr h) *
            star (A_r (eSplit (Sum.inl i₂)) (Sum.inr h))) = 0 := by
        refine Finset.sum_eq_zero fun h _ => ?_
        have hne1 : eSplit (Sum.inl i₁) ≠ h.1 := by
          intro heq
          have hHR : embRow_r h.1 ∈ HR := (Finset.mem_filter.mp h.2).2
          rw [← heq, hemb1] at hHR
          exact (Finset.mem_sdiff.mp hret1).2 hHR
        rw [hA_inr]; simp [hne1]
      have hinl_eq : (∑ q : Orbital Ω_cells b,
          A_r (eSplit (Sum.inl i₁)) (Sum.inl q) *
            star (A_r (eSplit (Sum.inl i₂)) (Sum.inl q))) =
          ∑ q ∈ retC, M_big (eR i₁.1).1 q * star (M_big (eR i₂.1).1 q) := by
        rw [← Finset.sum_subset (Finset.subset_univ retC)]
        · refine Finset.sum_congr rfl fun q hq => ?_
          rw [hA_inl, hA_inl]
          change (if embRow_r (eSplit (Sum.inl i₁)) ∈ retR ∧ q ∈ retC then
              M_big (embRow_r (eSplit (Sum.inl i₁))) q else 0) *
            star (if embRow_r (eSplit (Sum.inl i₂)) ∈ retR ∧ q ∈ retC then
              M_big (embRow_r (eSplit (Sum.inl i₂))) q else 0) = _
          simp [hemb1, hemb2, hret1, hret2, hq]
        · intro q _ hqnot
          rw [hA_inl]
          change (if embRow_r (eSplit (Sum.inl i₁)) ∈ retR ∧ q ∈ retC then _ else 0) * _ = 0
          simp [hqnot]
      have hreidx_C : (∑ j : Fin k, V_blk_r i₁ j * star (V_blk_r i₂ j)) =
          ∑ q ∈ retC, M_big (eR i₁.1).1 q * star (M_big (eR i₂.1).1 q) := by
        have h1 := Equiv.sum_comp eC fun q : {q // q ∈ retC} =>
          M_big (eR i₁.1).1 q.1 * star (M_big (eR i₂.1).1 q.1)
        exact h1.trans (Finset.sum_coe_sort retC
          (fun q => M_big (eR i₁.1).1 q * star (M_big (eR i₂.1).1 q)))
      rw [hinr0, add_zero, hinl_eq, ← hreidx_C]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
        Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Fintype.sum_sum_type]
      have hemb1 : embRow_r (eSplit (Sum.inl i₁)) = (eR i₁.1).1 := by
        rcases h : (eR i₁.1).1 with ⟨⟨x, hx⟩, α⟩
        ext <;> simp [eSplit, embRow_r, h]
      have hnot2 : embRow_r (eSplit (Sum.inr h₂)) ∉ retR := by
        intro hret
        exact (Finset.mem_sdiff.mp hret).2 (Finset.mem_filter.mp h₂.2).2
      have hne12 : eSplit (Sum.inl i₁) ≠ h₂.1 := by
        intro heq
        have hHR : embRow_r h₂.1 ∈ HR := (Finset.mem_filter.mp h₂.2).2
        rw [← heq, hemb1] at hHR
        exact (Finset.mem_sdiff.mp (eR i₁.1).2).2 hHR
      have hsum1 : (∑ q : Orbital Ω_cells b,
          A_r (eSplit (Sum.inl i₁)) (Sum.inl q) *
            star (A_r (eSplit (Sum.inr h₂)) (Sum.inl q))) = 0 :=
        Finset.sum_eq_zero fun q _ => by
          rw [hA_inl (eSplit (Sum.inr h₂)) q]
          change _ * star (if embRow_r (eSplit (Sum.inr h₂)) ∈ retR ∧ q ∈ retC then _ else 0) = 0
          simp [hnot2]
      have hsum2 : (∑ h : {p : {x : Fin d → ℤ // x ∈ cube_r} × Fin b // p ∈ HR_r},
          A_r (eSplit (Sum.inl i₁)) (Sum.inr h) *
            star (A_r (eSplit (Sum.inr h₂)) (Sum.inr h))) = 0 := by
        refine Finset.sum_eq_zero fun h _ => ?_
        rw [hA_inr, hA_inr]
        by_cases hh : h = h₂
        · subst hh; simp [hne12]
        · have hne2 : h₂.1 ≠ h.1 := fun heq => hh (Subtype.ext heq.symm)
          simp [eSplit, hne2]
      rw [hsum1, hsum2, add_zero]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Fintype.sum_sum_type]
      have hemb2 : embRow_r (eSplit (Sum.inl i₂)) = (eR i₂.1).1 := by
        rcases h : (eR i₂.1).1 with ⟨⟨x, hx⟩, α⟩
        ext <;> simp [eSplit, embRow_r, h]
      have hnot1 : embRow_r (eSplit (Sum.inr h₁)) ∉ retR := by
        intro hret
        exact (Finset.mem_sdiff.mp hret).2 (Finset.mem_filter.mp h₁.2).2
      have hne21 : eSplit (Sum.inl i₂) ≠ h₁.1 := by
        intro heq
        have hHR : embRow_r h₁.1 ∈ HR := (Finset.mem_filter.mp h₁.2).2
        rw [← heq, hemb2] at hHR
        exact (Finset.mem_sdiff.mp (eR i₂.1).2).2 hHR
      have hsum1 : (∑ q : Orbital Ω_cells b,
          A_r (eSplit (Sum.inr h₁)) (Sum.inl q) *
            star (A_r (eSplit (Sum.inl i₂)) (Sum.inl q))) = 0 :=
        Finset.sum_eq_zero fun q _ => by
          rw [hA_inl (eSplit (Sum.inr h₁)) q]
          change (if embRow_r (eSplit (Sum.inr h₁)) ∈ retR ∧ q ∈ retC then _ else 0) * _ = 0
          simp [hnot1]
      have hsum2 : (∑ h : {p : {x : Fin d → ℤ // x ∈ cube_r} × Fin b // p ∈ HR_r},
          A_r (eSplit (Sum.inr h₁)) (Sum.inr h) *
            star (A_r (eSplit (Sum.inl i₂)) (Sum.inr h))) = 0 := by
        refine Finset.sum_eq_zero fun h _ => ?_
        rw [hA_inr, hA_inr]
        by_cases hh : h = h₁
        · subst hh; simp [hne21]
        · have hne1 : h₁.1 ≠ h.1 := fun heq => hh (Subtype.ext heq.symm)
          simp [eSplit, hne1]
      rw [hsum1, hsum2, add_zero]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.one_apply,
        Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Fintype.sum_sum_type]
      have hnot1 : embRow_r (eSplit (Sum.inr h₁)) ∉ retR := by
        intro hret
        exact (Finset.mem_sdiff.mp hret).2 (Finset.mem_filter.mp h₁.2).2
      have hsum1 : (∑ q : Orbital Ω_cells b,
          A_r (eSplit (Sum.inr h₁)) (Sum.inl q) *
            star (A_r (eSplit (Sum.inr h₂)) (Sum.inl q))) = 0 :=
        Finset.sum_eq_zero fun q _ => by
          rw [hA_inl (eSplit (Sum.inr h₁)) q]
          change (if embRow_r (eSplit (Sum.inr h₁)) ∈ retR ∧ q ∈ retC then _ else 0) * _ = 0
          simp [hnot1]
      have hsum2 : (∑ h : {p : {x : Fin d → ℤ // x ∈ cube_r} × Fin b // p ∈ HR_r},
          A_r (eSplit (Sum.inr h₁)) (Sum.inr h) *
            star (A_r (eSplit (Sum.inr h₂)) (Sum.inr h))) =
          if h₁ = h₂ then 1 else 0 := by
        rw [Finset.sum_eq_single h₁]
        · rw [hA_inr, hA_inr]
          by_cases hh : h₁ = h₂
          · subst hh; simp [eSplit]
          · have hne : h₂.1 ≠ h₁.1 := fun heq => hh (Subtype.ext heq.symm)
            simp [eSplit, hh, hne]
        · intro h _ hh
          rw [hA_inr]
          have hne : h₁.1 ≠ h.1 := fun heq => hh (Subtype.ext heq).symm
          simp [eSplit, hne]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [hsum1, zero_add, hsum2]
  have h1 : ((A_r * A_rᴴ).submatrix eSplit eSplit).det = (A_r * A_rᴴ).det :=
    Matrix.det_reindex_self eSplit.symm (A_r * A_rᴴ)
  rw [← h1, hAA_blocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

/-- Per-cube Weyl rank-perturbation bound comparing `(1/2) log ‖(V_blk_r * V_blk_rᴴ).det‖` to the
clipped-log singular value sum of `periodicCubeMatrix` on `[base_r, base_r + m_side)^d`. -/
private lemma cube_block_gram_le_periodic_clipLog {d b : ℕ} (hd1 : 1 ≤ d)
    (H : Symbol d b) (E : ℂ) (Ω_cells : Finset (Fin d → ℤ))
    (base_r : Fin d → ℤ) (m_side : ℕ) (u_r α_r : Fin d → ℝ)
    (cube_r : Finset (Fin d → ℤ))
    (hcube_def : cube_r = Fintype.piFinset fun j : Fin d =>
      Finset.Ico (base_r j) (base_r j + ((m_side : ℕ) : ℤ)))
    (hcube_sub : cube_r ⊆ Ω_cells)
    (M_op Q : ℝ) (hQ_nn : 0 ≤ Q) (hM_op_ge1 : 1 ≤ M_op)
    (M_big : Matrix (Orbital Ω_cells b) (Orbital Ω_cells b) ℂ)
    (hM_row : ∀ p : Orbital Ω_cells b, ∑ q : Orbital Ω_cells b, ‖M_big p q‖ ≤ M_op)
    (hM_col : ∀ q : Orbital Ω_cells b, ∑ p : Orbital Ω_cells b, ‖M_big p q‖ ≤ M_op)
    (hT_rc :
      (∀ p' : (Fin d → Fin m_side) × Fin b,
        ∑ q' : (Fin d → Fin m_side) × Fin b,
          ‖periodicCubeMatrix H E m_side u_r α_r p' q'‖ ≤ M_op) ∧
      (∀ q' : (Fin d → Fin m_side) × Fin b,
        ∑ p' : (Fin d → Fin m_side) × Fin b,
          ‖periodicCubeMatrix H E m_side u_r α_r p' q'‖ ≤ M_op))
    (hM_int_r : ∀ p : Orbital Ω_cells b,
      p.1.1 ∈ cube_r →
      (∀ j : Fin d, base_r j + (symbolRange H : ℤ) ≤ p.1.1 j ∧
        p.1.1 j + (symbolRange H : ℤ) ≤ base_r j + ((m_side : ℕ) : ℤ)) →
      ∀ q : Orbital Ω_cells b,
        M_big p q =
          if maxDistInt p.1.1 q.1.1 < symbolRange H then
            Complex.exp (∑ j : Fin d,
              (((p.1.1 j - q.1.1 j : ℤ) : ℂ) * (u_r j : ℂ))) *
              H (p.1.1 - q.1.1) p.2 q.2 - (if p = q then E else 0)
          else 0)
    (HR HC : Finset (Orbital Ω_cells b))
    {k M_cubes : ℕ}
    (eR : Fin k ≃ {x // x ∈ (Finset.univ \ HR : Finset (Orbital Ω_cells b))})
    (eC : Fin k ≃ {x // x ∈ (Finset.univ \ HC : Finset (Orbital Ω_cells b))})
    (part : Fin k → Fin M_cubes) (r : Fin M_cubes)
    (hpart_iff : ∀ i : Fin k, part i = r ↔ ((eR i).1).1.1 ∈ cube_r)
    (hblk_pos_r : 0 < ‖(((M_big.submatrix (fun i => (eR i).1) (fun j => (eC j).1)).submatrix
      (fun i : {i : Fin k // part i = r} => i.1) id) *
      (((M_big.submatrix (fun i => (eR i).1) (fun j => (eC j).1)).submatrix
      (fun i : {i : Fin k // part i = r} => i.1) id))ᴴ).det‖) :
    let embRow_r : ({x : Fin d → ℤ // x ∈ cube_r} × Fin b) → Orbital Ω_cells b :=
      fun p => (⟨p.1.1, hcube_sub p.1.2⟩, p.2)
    let HR_r : Finset ({x : Fin d → ℤ // x ∈ cube_r} × Fin b) :=
      Finset.univ.filter (fun p => embRow_r p ∈ HR)
    let NearHC_r : Finset ({x : Fin d → ℤ // x ∈ cube_r} × Fin b) :=
      Finset.univ.filter (fun p => ∃ q ∈ HC, maxDistInt p.1.1 q.1.1 < symbolRange H)
    let V_blk_r : Matrix {i : Fin k // part i = r} (Fin k) ℂ :=
      (M_big.submatrix (fun i => (eR i).1) (fun j => (eC j).1)).submatrix (fun i => i.1) id
    (1 / 2 : ℝ) * Real.log ‖(V_blk_r * V_blk_rᴴ).det‖ ≤
      (∑ j ∈ Finset.range (Fintype.card ((Fin d → Fin m_side) × Fin b)),
        AmoebaRonkin.Foundations.WeylSingularValues.clipLog Q
          ((Matrix.toEuclideanLin (periodicCubeMatrix H E m_side u_r α_r)ᴴ).singularValues j)) +
      (((HR_r.card + (2 * d * symbolRange H * b * m_side ^ (d - 1)) + NearHC_r.card : ℕ) : ℝ) *
        (Q + Real.log M_op)) := by
  intro embRow_r HR_r NearHC_r V_blk_r
  let r0 : ℕ := symbolRange H
  let retR : Finset (Orbital Ω_cells b) := Finset.univ \ HR
  let retC : Finset (Orbital Ω_cells b) := Finset.univ \ HC
  let Bdry_r : Finset ({x : Fin d → ℤ // x ∈ cube_r} × Fin b) :=
    Finset.univ.filter (fun p =>
      ¬ (∀ j : Fin d, base_r j + (r0 : ℤ) ≤ p.1.1 j ∧
          p.1.1 j + (r0 : ℤ) ≤ base_r j + ((m_side : ℕ) : ℤ)))
  have hM_op_pos : 0 < M_op := lt_of_lt_of_le zero_lt_one hM_op_ge1
  have hmem_cube : ∀ z : Fin d → ℤ,
      z ∈ cube_r ↔
        z ∈ Fintype.piFinset fun j : Fin d =>
          Finset.Ico (base_r j) (base_r j + ((m_side : ℕ) : ℤ)) :=
    fun z => by rw [hcube_def]
  have hembRow_cell : ∀ p : {x : Fin d → ℤ // x ∈ cube_r} × Fin b,
      (embRow_r p).1.1 = p.1.1 := fun _ => rfl
  have hembRow_orb : ∀ p : {x : Fin d → ℤ // x ∈ cube_r} × Fin b,
      (embRow_r p).2 = p.2 := fun _ => rfl
  have hembRow_inj : Function.Injective embRow_r := by
    intro p₁ p₂ h
    rcases p₁ with ⟨⟨x₁, hx₁⟩, α₁⟩
    rcases p₂ with ⟨⟨x₂, hx₂⟩, α₂⟩
    injection h with h1 h2
    injection h1 with hx
    subst hx h2
    rfl
  let cubeEquiv : {x : Fin d → ℤ // x ∈ cube_r} ≃ (Fin d → Fin m_side) :=
    { toFun := fun x j =>
        ⟨(x.1 j - base_r j).toNat, by
          have hx := (hmem_cube x.1).mp x.2
          simp only [Fintype.mem_piFinset, Finset.mem_Ico] at hx
          obtain ⟨h1, h2⟩ := hx j
          apply Int.ofNat_lt.mp
          rw [Int.toNat_of_nonneg (by linarith)]
          linarith⟩
      invFun := fun y =>
        ⟨fun j => base_r j + ((y j : ℕ) : ℤ), by
          rw [hcube_def]
          simp only [Fintype.mem_piFinset, Finset.mem_Ico]
          intro j
          have hy := (y j).2
          exact ⟨by omega, by omega⟩⟩
      left_inv := fun x => by
        apply Subtype.ext
        ext j
        dsimp only
        have hx := (hmem_cube x.1).mp x.2
        simp only [Fintype.mem_piFinset, Finset.mem_Ico] at hx
        obtain ⟨h1, _⟩ := hx j
        rw [Int.toNat_of_nonneg (by linarith)]
        ring
      right_inv := fun y => by
        ext j
        simp }
  let eOrb : ({x : Fin d → ℤ // x ∈ cube_r} × Fin b) ≃ ((Fin d → Fin m_side) × Fin b) :=
    Equiv.prodCongr cubeEquiv (Equiv.refl (Fin b))
  have heOrb_coord : ∀ (s : {x : Fin d → ℤ // x ∈ cube_r} × Fin b) (j : Fin d),
      (((eOrb s).1 j : ℕ) : ℤ) = s.1.1 j - base_r j := by
    intro s j
    have hx := (hmem_cube s.1.1).mp s.1.2
    simp only [Fintype.mem_piFinset, Finset.mem_Ico] at hx
    exact Int.toNat_of_nonneg (by linarith [(hx j).1])
  have heOrb_orb : ∀ s : {x : Fin d → ℤ // x ∈ cube_r} × Fin b, (eOrb s).2 = s.2 :=
    fun _ => rfl
  have hcard_le : Fintype.card ({x : Fin d → ℤ // x ∈ cube_r} × Fin b) ≤
      Fintype.card (Orbital Ω_cells b ⊕ {p : {x : Fin d → ℤ // x ∈ cube_r} × Fin b // p ∈ HR_r}) := by
    rw [Fintype.card_sum]
    exact le_trans (Fintype.card_le_of_injective embRow_r hembRow_inj)
      (Nat.le_add_right _ _)
  obtain ⟨A_r, hA_r_def⟩ :
      ∃ M : Matrix ({x : Fin d → ℤ // x ∈ cube_r} × Fin b)
        (Orbital Ω_cells b ⊕ {p : {x : Fin d → ℤ // x ∈ cube_r} × Fin b // p ∈ HR_r}) ℂ,
      M = Matrix.of fun p => Sum.elim
        (fun q => if embRow_r p ∈ retR ∧ q ∈ retC then M_big (embRow_r p) q else 0)
        (fun h => if p = h.1 then 1 else 0) := ⟨_, rfl⟩
  have hA_inl : ∀ p q, A_r p (Sum.inl q) =
      if embRow_r p ∈ retR ∧ q ∈ retC then M_big (embRow_r p) q else 0 :=
    fun p q => by rw [hA_r_def]; rfl
  have hA_inr : ∀ p h, A_r p (Sum.inr h) = if p = h.1 then 1 else 0 :=
    fun p h => by rw [hA_r_def]; rfl
  let T_per := periodicCubeMatrix H E m_side u_r α_r
  let T_cube : Matrix ({x : Fin d → ℤ // x ∈ cube_r} × Fin b)
      ({x : Fin d → ℤ // x ∈ cube_r} × Fin b) ℂ :=
    T_per.submatrix eOrb eOrb
  obtain ⟨B_r, hB_r_def⟩ :
      ∃ M : Matrix ({x : Fin d → ℤ // x ∈ cube_r} × Fin b)
        (Orbital Ω_cells b ⊕ {p : {x : Fin d → ℤ // x ∈ cube_r} × Fin b // p ∈ HR_r}) ℂ,
      M = Matrix.of fun p => Sum.elim
        (fun q => if hq : q.1.1 ∈ cube_r then T_cube p (⟨q.1.1, hq⟩, q.2) else 0)
        (fun _ => 0) := ⟨_, rfl⟩
  have hB_inl : ∀ p q, B_r p (Sum.inl q) =
      if hq : q.1.1 ∈ cube_r then T_cube p (⟨q.1.1, hq⟩, q.2) else 0 :=
    fun p q => by rw [hB_r_def]; rfl
  have hB_inr : ∀ p h, B_r p (Sum.inr h) = 0 :=
    fun p h => by rw [hB_r_def]; rfl
  have hAA_det : ‖(A_r * A_rᴴ).det‖ = ‖(V_blk_r * V_blk_rᴴ).det‖ :=
    cube_augmented_gram_det_eq Ω_cells cube_r hcube_sub M_big HR HC eR eC
      part r hpart_iff A_r hA_inl hA_inr
  have hAA_prod := norm_gram_det_eq_sq_prod_singularValues A_r
  rw [hAA_det] at hAA_prod
  have hprod_pos : 0 < ∏ j ∈ Finset.range (Fintype.card ({x : Fin d → ℤ // x ∈ cube_r} × Fin b)),
      (Matrix.toEuclideanLin A_rᴴ).singularValues j := by
    by_contra hnot
    have h0 : (∏ j ∈ Finset.range (Fintype.card ({x : Fin d → ℤ // x ∈ cube_r} × Fin b)),
        (Matrix.toEuclideanLin A_rᴴ).singularValues j) = 0 :=
      le_antisymm (not_lt.mp hnot)
        (Finset.prod_nonneg fun j _ => (Matrix.toEuclideanLin A_rᴴ).singularValues_nonneg j)
    have hsq0 : ‖(V_blk_r * V_blk_rᴴ).det‖ = 0 := by rw [hAA_prod, h0, zero_pow (by norm_num)]
    linarith [hblk_pos_r]
  have hlog_le_clipA : (1 / 2 : ℝ) * Real.log ‖(V_blk_r * V_blk_rᴴ).det‖ ≤
      ∑ j ∈ Finset.range (Fintype.card ({x : Fin d → ℤ // x ∈ cube_r} × Fin b)),
        AmoebaRonkin.Foundations.WeylSingularValues.clipLog Q
          ((Matrix.toEuclideanLin A_rᴴ).singularValues j) := by
    rw [hAA_prod, Real.log_pow, Nat.cast_ofNat]
    have hhalf_eq : (1 / 2 : ℝ) *
        (2 * Real.log (∏ j ∈ Finset.range (Fintype.card ({x : Fin d → ℤ // x ∈ cube_r} × Fin b)),
          (Matrix.toEuclideanLin A_rᴴ).singularValues j)) =
        Real.log (∏ j ∈ Finset.range (Fintype.card ({x : Fin d → ℤ // x ∈ cube_r} × Fin b)),
          (Matrix.toEuclideanLin A_rᴴ).singularValues j) := by ring
    rw [hhalf_eq, Real.log_prod fun j hj => by
      intro h0
      exact ne_of_gt hprod_pos (Finset.prod_eq_zero hj h0)]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj_pos : 0 < (Matrix.toEuclideanLin A_rᴴ).singularValues j := by
      refine lt_of_le_of_ne ((Matrix.toEuclideanLin A_rᴴ).singularValues_nonneg j) fun h0 => ?_
      exact ne_of_gt hprod_pos (Finset.prod_eq_zero hj h0.symm)
    simp only [AmoebaRonkin.Foundations.WeylSingularValues.clipLog, not_le.mpr hj_pos, ↓reduceIte]
    exact le_max_right _ _
  have hBB_gram : B_r * B_rᴴ = T_cube * T_cubeᴴ := by
    ext p₁ p₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Fintype.sum_sum_type]
    have hsum_inr0 : (∑ h : {p : {x : Fin d → ℤ // x ∈ cube_r} × Fin b // p ∈ HR_r},
        B_r p₁ (Sum.inr h) * star (B_r p₂ (Sum.inr h))) = 0 :=
      Finset.sum_eq_zero fun h _ => by rw [hB_inr, zero_mul]
    let subCubeOrbs : Finset (Orbital Ω_cells b) :=
      Finset.univ.image embRow_r
    have hsub_zero : ∀ q : Orbital Ω_cells b, q ∉ subCubeOrbs →
        B_r p₁ (Sum.inl q) * star (B_r p₂ (Sum.inl q)) = 0 := by
      intro q hqnot
      by_cases hq : q.1.1 ∈ cube_r
      · exfalso
        apply hqnot
        rw [Finset.mem_image]
        refine ⟨(⟨q.1.1, hq⟩, q.2), Finset.mem_univ _, ?_⟩
        rcases q with ⟨⟨x, hx⟩, α⟩
        rfl
      · rw [hB_inl]; simp [hq]
    have hsum_inl : (∑ q : Orbital Ω_cells b,
        B_r p₁ (Sum.inl q) * star (B_r p₂ (Sum.inl q))) =
        ∑ p : {x : Fin d → ℤ // x ∈ cube_r} × Fin b, T_cube p₁ p * star (T_cube p₂ p) := by
      rw [← Finset.sum_subset (Finset.subset_univ subCubeOrbs) fun q _ => hsub_zero q,
        Finset.sum_image (f := fun q => B_r p₁ (Sum.inl q) * star (B_r p₂ (Sum.inl q)))
          fun p _ p' _ h => hembRow_inj h]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hB_inl, hB_inl]
      simp [embRow_r, p.1.2]
    rw [hsum_inl, hsum_inr0, add_zero]
  have hclip_B_eq :
      (∑ j ∈ Finset.range (Fintype.card ({x : Fin d → ℤ // x ∈ cube_r} × Fin b)),
        AmoebaRonkin.Foundations.WeylSingularValues.clipLog Q
          ((Matrix.toEuclideanLin B_rᴴ).singularValues j)) =
      (∑ j ∈ Finset.range (Fintype.card ((Fin d → Fin m_side) × Fin b)),
        AmoebaRonkin.Foundations.WeylSingularValues.clipLog Q
          ((Matrix.toEuclideanLin T_perᴴ).singularValues j)) := by
    rw [sum_clipLog_singularValues_eq_of_gram_eq B_r T_cube hBB_gram Q,
      sum_clipLog_singularValues_eq_charpoly_roots T_cubeᴴ Q,
      sum_clipLog_singularValues_eq_charpoly_roots T_perᴴ Q,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]
    have hsub_gram : T_cube * T_cubeᴴ = (T_per * T_perᴴ).submatrix eOrb eOrb := by
      ext p₁ p₂
      simp only [T_cube, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp eOrb fun s => T_per (eOrb p₁) s * star (T_per (eOrb p₂) s)
    have hchar : ((T_per * T_perᴴ).submatrix eOrb eOrb).charpoly =
        (T_per * T_perᴴ).charpoly :=
      Matrix.charpoly_reindex eOrb.symm (T_per * T_perᴴ)
    rw [hsub_gram, hchar]
  have hA_op : ∀ j : ℕ, (Matrix.toEuclideanLin A_rᴴ).singularValues j ≤ M_op := by
    refine singularValues_le_of_row_col_sum A_rᴴ (le_of_lt hM_op_pos)
      (fun col => ?_) (fun p => ?_)
    · rcases col with q | h
      · calc ∑ p : {x : Fin d → ℤ // x ∈ cube_r} × Fin b, ‖A_rᴴ (Sum.inl q) p‖
            ≤ ∑ p : {x : Fin d → ℤ // x ∈ cube_r} × Fin b, ‖M_big (embRow_r p) q‖ := by
              refine Finset.sum_le_sum fun p _ => ?_
              rw [Matrix.conjTranspose_apply, norm_star, hA_inl]
              split_ifs
              · exact le_rfl
              · simp
          _ = ∑ p' ∈ Finset.univ.image embRow_r, ‖M_big p' q‖ :=
              (Finset.sum_image (f := fun p' => ‖M_big p' q‖) (s := Finset.univ)
                fun _ _ _ _ h => hembRow_inj h).symm
          _ ≤ ∑ p' : Orbital Ω_cells b, ‖M_big p' q‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun _ _ _ => norm_nonneg _)
          _ ≤ M_op := hM_col q
      · calc ∑ p : {x : Fin d → ℤ // x ∈ cube_r} × Fin b, ‖A_rᴴ (Sum.inr h) p‖
            = ∑ p : {x : Fin d → ℤ // x ∈ cube_r} × Fin b,
                if p = h.1 then (1 : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Matrix.conjTranspose_apply, norm_star, hA_inr]
              split_ifs with hpeq
              · simp
              · simp
          _ = 1 := by simp
          _ ≤ M_op := hM_op_ge1
    · rw [Fintype.sum_sum_type]
      by_cases hpHR : p ∈ HR_r
      · have hnot_ret : embRow_r p ∉ retR := fun hret =>
          (Finset.mem_sdiff.mp hret).2 (Finset.mem_filter.mp hpHR).2
        have h1 : (∑ q : Orbital Ω_cells b, ‖A_rᴴ (Sum.inl q) p‖) = 0 :=
          Finset.sum_eq_zero fun q _ => by
            rw [Matrix.conjTranspose_apply, norm_star, hA_inl]
            simp [hnot_ret]
        have h2 : (∑ h : {p' : {x : Fin d → ℤ // x ∈ cube_r} × Fin b // p' ∈ HR_r},
            ‖A_rᴴ (Sum.inr h) p‖) = 1 := by
          rw [Finset.sum_eq_single (⟨p, hpHR⟩ :
            {p' : {x : Fin d → ℤ // x ∈ cube_r} × Fin b // p' ∈ HR_r})]
          · rw [Matrix.conjTranspose_apply, norm_star, hA_inr]
            simp
          · intro h _ hh
            rw [Matrix.conjTranspose_apply, norm_star, hA_inr]
            have hne : p ≠ h.1 := fun heq => hh (Subtype.ext heq.symm)
            simp [hne]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        linarith
      · have h2 : (∑ h : {p' : {x : Fin d → ℤ // x ∈ cube_r} × Fin b // p' ∈ HR_r},
            ‖A_rᴴ (Sum.inr h) p‖) = 0 := by
          refine Finset.sum_eq_zero fun h _ => ?_
          rw [Matrix.conjTranspose_apply, norm_star, hA_inr]
          have hne : p ≠ h.1 := fun heq => hpHR (heq ▸ h.2)
          simp [hne]
        have h1 : (∑ q : Orbital Ω_cells b, ‖A_rᴴ (Sum.inl q) p‖) ≤ M_op := by
          calc ∑ q : Orbital Ω_cells b, ‖A_rᴴ (Sum.inl q) p‖
              ≤ ∑ q : Orbital Ω_cells b, ‖M_big (embRow_r p) q‖ := by
                refine Finset.sum_le_sum fun q _ => ?_
                rw [Matrix.conjTranspose_apply, norm_star, hA_inl]
                split_ifs
                · exact le_rfl
                · simp
            _ ≤ M_op := hM_row (embRow_r p)
        linarith
  have hB_op : ∀ j : ℕ, (Matrix.toEuclideanLin B_rᴴ).singularValues j ≤ M_op := by
    refine singularValues_le_of_row_col_sum B_rᴴ (le_of_lt hM_op_pos)
      (fun col => ?_) (fun p => ?_)
    · rcases col with q | h_col
      · by_cases hq : q.1.1 ∈ cube_r
        · calc ∑ p : {x : Fin d → ℤ // x ∈ cube_r} × Fin b, ‖B_rᴴ (Sum.inl q) p‖
              = ∑ p : {x : Fin d → ℤ // x ∈ cube_r} × Fin b,
                  ‖T_per (eOrb p) (eOrb (⟨q.1.1, hq⟩, q.2))‖ := by
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [Matrix.conjTranspose_apply, norm_star, hB_inl]
                simp [hq, T_cube]
            _ = ∑ p' : (Fin d → Fin m_side) × Fin b,
                  ‖T_per p' (eOrb (⟨q.1.1, hq⟩, q.2))‖ :=
                Equiv.sum_comp eOrb fun p' => ‖T_per p' (eOrb (⟨q.1.1, hq⟩, q.2))‖
            _ ≤ M_op := hT_rc.2 _
        · have h0 : (∑ p : {x : Fin d → ℤ // x ∈ cube_r} × Fin b, ‖B_rᴴ (Sum.inl q) p‖) = 0 :=
            Finset.sum_eq_zero fun p _ => by
              rw [Matrix.conjTranspose_apply, norm_star, hB_inl]
              simp [hq]
          linarith
      · have h0 : (∑ p : {x : Fin d → ℤ // x ∈ cube_r} × Fin b, ‖B_rᴴ (Sum.inr h_col) p‖) = 0 :=
          Finset.sum_eq_zero fun p _ => by
            rw [Matrix.conjTranspose_apply, norm_star, hB_inr, norm_zero]
        linarith
    · rw [Fintype.sum_sum_type]
      have h2 : (∑ h : {p' : {x : Fin d → ℤ // x ∈ cube_r} × Fin b // p' ∈ HR_r},
          ‖B_rᴴ (Sum.inr h) p‖) = 0 :=
        Finset.sum_eq_zero fun h _ => by
          rw [Matrix.conjTranspose_apply, norm_star, hB_inr, norm_zero]
      let subCubeOrbs : Finset (Orbital Ω_cells b) := Finset.univ.image embRow_r
      have hsub0 : ∀ q : Orbital Ω_cells b, q ∉ subCubeOrbs → ‖B_rᴴ (Sum.inl q) p‖ = 0 := by
        intro q hqnot
        by_cases hq : q.1.1 ∈ cube_r
        · exfalso
          apply hqnot
          rw [Finset.mem_image]
          exact ⟨(⟨q.1.1, hq⟩, q.2), Finset.mem_univ _, by rcases q with ⟨⟨x, hx⟩, α⟩; rfl⟩
        · rw [Matrix.conjTranspose_apply, norm_star, hB_inl]
          simp [hq]
      have h1 : (∑ q : Orbital Ω_cells b, ‖B_rᴴ (Sum.inl q) p‖) ≤ M_op := by
        rw [← Finset.sum_subset (Finset.subset_univ subCubeOrbs) fun q _ => hsub0 q,
          Finset.sum_image (f := fun q => ‖B_rᴴ (Sum.inl q) p‖)
            fun _ _ _ _ h => hembRow_inj h]
        calc ∑ q' : {x : Fin d → ℤ // x ∈ cube_r} × Fin b, ‖B_rᴴ (Sum.inl (embRow_r q')) p‖
            = ∑ q' : {x : Fin d → ℤ // x ∈ cube_r} × Fin b, ‖T_per (eOrb p) (eOrb q')‖ := by
              refine Finset.sum_congr rfl fun q' _ => ?_
              rw [Matrix.conjTranspose_apply, norm_star, hB_inl]
              simp [embRow_r, q'.1.2, T_cube]
          _ = ∑ q'' : (Fin d → Fin m_side) × Fin b, ‖T_per (eOrb p) q''‖ :=
              Equiv.sum_comp eOrb fun q'' => ‖T_per (eOrb p) q''‖
          _ ≤ M_op := hT_rc.1 _
      linarith
  let S_bad : Finset ({x : Fin d → ℤ // x ∈ cube_r} × Fin b) := HR_r ∪ Bdry_r ∪ NearHC_r
  have hgood_AB : ∀ p : {x : Fin d → ℤ // x ∈ cube_r} × Fin b, p ∉ S_bad →
      ∀ col : Orbital Ω_cells b ⊕ {p : {x : Fin d → ℤ // x ∈ cube_r} × Fin b // p ∈ HR_r},
        A_r p col = B_r p col := by
    intro p hp_good col
    have hp_notHR : p ∉ HR_r :=
      fun h => hp_good (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hp_notBdry : p ∉ Bdry_r :=
      fun h => hp_good (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hp_notHC : p ∉ NearHC_r :=
      fun h => hp_good (Finset.mem_union_right _ h)
    have hp_int : ∀ j : Fin d, base_r j + (r0 : ℤ) ≤ p.1.1 j ∧
        p.1.1 j + (r0 : ℤ) ≤ base_r j + ((m_side : ℕ) : ℤ) := by
      by_contra hnot
      exact hp_notBdry (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hnot⟩)
    have hp_retR : embRow_r p ∈ retR := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hHR => ?_⟩
      exact hp_notHR (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hHR⟩)
    have hp_farHC : ∀ q ∈ HC, r0 ≤ maxDistInt p.1.1 q.1.1 := by
      intro q hqHC
      by_contra hlt
      exact hp_notHC (Finset.mem_filter.mpr ⟨Finset.mem_univ p, q, hqHC, lt_of_not_ge hlt⟩)
    rcases col with q | h
    · have hB_val : B_r p (Sum.inl q) =
          if maxDistInt p.1.1 q.1.1 < symbolRange H then
            Complex.exp (∑ j : Fin d, (((p.1.1 j - q.1.1 j : ℤ) : ℂ) * (u_r j : ℂ))) *
              H (p.1.1 - q.1.1) p.2 q.2 - (if embRow_r p = q then E else 0)
          else 0 := by
        rw [hB_inl]
        exact periodicCubeMatrix_interior_comparison H E Ω_cells base_r m_side u_r α_r
          cube_r hcube_def hcube_sub eOrb heOrb_coord heOrb_orb p hp_int q
      rw [hB_val, hA_inl]
      by_cases hdist : maxDistInt p.1.1 q.1.1 < symbolRange H
      · have hq_notHC : q ∉ HC := fun hqHC => not_lt_of_ge (hp_farHC q hqHC) hdist
        have hq_retC : q ∈ retC := Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, hq_notHC⟩
        simp only [hp_retR, hq_retC, and_self, hdist, ↓reduceIte]
        rw [hM_int_r (embRow_r p) p.1.2 hp_int q]
        simp only [hembRow_cell, hembRow_orb, hdist, ↓reduceIte]
      · simp only [hdist, ↓reduceIte]
        split_ifs with hret
        · rw [hM_int_r (embRow_r p) p.1.2 hp_int q]
          simp only [hembRow_cell, hdist, ↓reduceIte]
        · rfl
    · have hne : p ≠ h.1 := fun heq => hp_notHR (heq ▸ h.2)
      rw [hA_inr, hB_inr]; simp [hne]
  have hBdry_card : Bdry_r.card ≤ 2 * d * r0 * b * m_side ^ (d - 1) := by
    let bdryCells := cube_r.filter (fun x =>
      ¬ (∀ j : Fin d, base_r j + (r0 : ℤ) ≤ x j ∧
          x j + (r0 : ℤ) ≤ base_r j + ((m_side : ℕ) : ℤ)))
    have hmap_le : Bdry_r.card ≤ bdryCells.card * b := by
      let proj : ({x : Fin d → ℤ // x ∈ cube_r} × Fin b) → (Fin d → ℤ) × Fin b :=
        fun p => (p.1.1, p.2)
      have hproj_inj : Function.Injective proj := by
        intro p₁ p₂ h
        rcases p₁ with ⟨⟨x₁, hx₁⟩, α₁⟩
        rcases p₂ with ⟨⟨x₂, hx₂⟩, α₂⟩
        injection h with hx hα
        subst hx hα; rfl
      have himg_sub : Bdry_r.image proj ⊆ bdryCells ×ˢ Finset.univ := by
        intro y hy
        rw [Finset.mem_image] at hy
        obtain ⟨p, hp, rfl⟩ := hy
        have hnot := (Finset.mem_filter.mp hp).2
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨p.1.2, hnot⟩, Finset.mem_univ _⟩
      rw [← Finset.card_image_of_injective _ hproj_inj]
      calc (Bdry_r.image proj).card
          ≤ (bdryCells ×ˢ (Finset.univ : Finset (Fin b))).card := Finset.card_le_card himg_sub
        _ = bdryCells.card * b := by simp [Finset.card_product]
    have hbdry_cells_le : bdryCells.card ≤ 2 * d * r0 * m_side ^ (d - 1) := by
      dsimp only [bdryCells]
      rw [hcube_def]
      exact card_cubeBoundary_le hd1 base_r m_side r0
    calc Bdry_r.card
        ≤ bdryCells.card * b := hmap_le
      _ ≤ (2 * d * r0 * m_side ^ (d - 1)) * b := Nat.mul_le_mul_right b hbdry_cells_le
      _ = 2 * d * r0 * b * m_side ^ (d - 1) := by ring
  have hS_bad_card : S_bad.card ≤
      HR_r.card + (2 * d * r0 * b * m_side ^ (d - 1)) + NearHC_r.card := by
    calc S_bad.card
        ≤ (HR_r ∪ Bdry_r).card + NearHC_r.card := Finset.card_union_le _ _
      _ ≤ HR_r.card + Bdry_r.card + NearHC_r.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ HR_r.card + (2 * d * r0 * b * m_side ^ (d - 1)) + NearHC_r.card := by
          omega
  have hrank_AB : (A_rᴴ - B_rᴴ).rank ≤
      HR_r.card + (2 * d * r0 * b * m_side ^ (d - 1)) + NearHC_r.card :=
    le_trans (rank_conjTranspose_sub_le_card_bad_rows A_r B_r S_bad hgood_AB) hS_bad_card
  have hweyl := clipped_log_singularValues_conjTranspose_pert hcard_le A_r B_r
    hrank_AB hQ_nn hM_op_ge1 hA_op hB_op
  have hdiff_AB :
      (∑ j ∈ Finset.range (Fintype.card ({x : Fin d → ℤ // x ∈ cube_r} × Fin b)),
        AmoebaRonkin.Foundations.WeylSingularValues.clipLog Q
          ((Matrix.toEuclideanLin A_rᴴ).singularValues j)) ≤
      (∑ j ∈ Finset.range (Fintype.card ({x : Fin d → ℤ // x ∈ cube_r} × Fin b)),
        AmoebaRonkin.Foundations.WeylSingularValues.clipLog Q
          ((Matrix.toEuclideanLin B_rᴴ).singularValues j)) +
      (((HR_r.card + (2 * d * r0 * b * m_side ^ (d - 1)) + NearHC_r.card : ℕ) : ℝ) *
        (Q + Real.log M_op)) := by
    linarith [(abs_le.mp hweyl).2]
  calc (1 / 2 : ℝ) * Real.log ‖(V_blk_r * V_blk_rᴴ).det‖
      ≤ ∑ j ∈ Finset.range (Fintype.card ({x : Fin d → ℤ // x ∈ cube_r} × Fin b)),
          AmoebaRonkin.Foundations.WeylSingularValues.clipLog Q
            ((Matrix.toEuclideanLin A_rᴴ).singularValues j) := hlog_le_clipA
    _ ≤ (∑ j ∈ Finset.range (Fintype.card ({x : Fin d → ℤ // x ∈ cube_r} × Fin b)),
          AmoebaRonkin.Foundations.WeylSingularValues.clipLog Q
            ((Matrix.toEuclideanLin B_rᴴ).singularValues j)) +
        (((HR_r.card + (2 * d * r0 * b * m_side ^ (d - 1)) + NearHC_r.card : ℕ) : ℝ) *
          (Q + Real.log M_op)) := hdiff_AB
    _ = (∑ j ∈ Finset.range (Fintype.card ((Fin d → Fin m_side) × Fin b)),
          AmoebaRonkin.Foundations.WeylSingularValues.clipLog Q
            ((Matrix.toEuclideanLin T_perᴴ).singularValues j)) +
        (((HR_r.card + (2 * d * r0 * b * m_side ^ (d - 1)) + NearHC_r.card : ℕ) : ℝ) *
          (Q + Real.log M_op)) := by rw [hclip_B_eq]

/-- Unified block-Gram Fischer + Weyl rank perturbation + periodic torus DFT upper bound on the
log-determinant modulus of a retained orbital minor over a dyadic cube partition of `Ω_cells`. -/
private lemma local_volume_from_dyadic_partition {d b : ℕ} (hd : 2 ≤ d) (hb : 1 ≤ b)
    (H : Symbol d b) (E : ℂ)
    {C_tail β_exp : ℝ} (hC_tail : 0 < C_tail) (hβ_exp : 0 < β_exp)
    (htail : ∀ (u : Fin d → ℝ) (s : ℝ), 0 < s → s ≤ 1 →
      torusProbMeasure d {θ : Fin d → ℝ | ‖charPolySymbol H E u θ‖ < s} ≤
        ENNReal.ofReal (C_tail * s ^ β_exp))
    (hint : ∀ u : Fin d → ℝ,
      Integrable (fun θ => Real.log ‖charPolySymbol H E u θ‖) (torusProbMeasure d))
    {L : ℕ} (hL : 2 ≤ L) {U : ℝ} (hU : 1 ≤ U) (u : Fin d → ℝ) (hu : euclidNorm u ≤ U)
    (Ω_cells : Finset (Fin d → ℤ))
    {M_cubes : ℕ} (base : Fin M_cubes → (Fin d → ℤ))
    (side : Fin M_cubes → ℕ) (gradVal : Fin M_cubes → (Fin d → ℝ))
    (hside : ∀ r : Fin M_cubes, 1 ≤ side r)
    (hdisj : ∀ r₁ r₂ : Fin M_cubes, r₁ ≠ r₂ →
      Disjoint
        (Fintype.piFinset fun j : Fin d => Finset.Ico (base r₁ j) (base r₁ j + ((side r₁ : ℕ) : ℤ)))
        (Fintype.piFinset fun j : Fin d => Finset.Ico (base r₂ j) (base r₂ j + ((side r₂ : ℕ) : ℤ))))
    (hpart : (Finset.univ.biUnion fun r : Fin M_cubes =>
      Fintype.piFinset fun j : Fin d => Finset.Ico (base r j) (base r j + ((side r : ℕ) : ℤ))) =
      Ω_cells)
    (hgrad_le : ∀ r : Fin M_cubes, euclidNorm (gradVal r) ≤ 1)
    (M_big : Matrix (Orbital Ω_cells b) (Orbital Ω_cells b) ℂ)
    (hM_row : ∀ p : Orbital Ω_cells b,
      ∑ q : Orbital Ω_cells b, ‖M_big p q‖ ≤ symbolOpBound H E (U + 2))
    (hM_col : ∀ q : Orbital Ω_cells b,
      ∑ p : Orbital Ω_cells b, ‖M_big p q‖ ≤ symbolOpBound H E (U + 2))
    (hM_int : ∀ (r : Fin M_cubes) (p : Orbital Ω_cells b),
      p.1.1 ∈ (Fintype.piFinset fun j : Fin d =>
        Finset.Ico (base r j) (base r j + ((side r : ℕ) : ℤ))) →
      (∀ j : Fin d, base r j + (symbolRange H : ℤ) ≤ p.1.1 j ∧
        p.1.1 j + (symbolRange H : ℤ) ≤ base r j + ((side r : ℕ) : ℤ)) →
      ∀ q : Orbital Ω_cells b,
        M_big p q =
          if maxDistInt p.1.1 q.1.1 < symbolRange H then
            Complex.exp (∑ j : Fin d,
              (((p.1.1 j - q.1.1 j : ℤ) : ℂ) * ((u j + gradVal r j : ℝ) : ℂ))) *
              H (p.1.1 - q.1.1) p.2 q.2 - (if p = q then E else 0)
          else 0)
    (HR HC : Finset (Orbital Ω_cells b)) (hcard_H : HR.card = HC.card)
    {k : ℕ} (eR : Fin k ≃ {x // x ∈ (Finset.univ \ HR : Finset (Orbital Ω_cells b))})
    (eC : Fin k ≃ {x // x ∈ (Finset.univ \ HC : Finset (Orbital Ω_cells b))})
    (hD : (M_big.submatrix (fun i => (eR i).1) (fun j => (eC j).1)).det ≠ 0) :
    let C_op : ℝ := Real.log (symbolBaseConst H E) + 3 * (d : ℝ) * (symbolRange H : ℝ) + 1
    let C_Q : ℝ := ((b : ℝ) + 1) * C_op + 1 + (d : ℝ) / β_exp
    let C_exc : ℝ := C_tail * (2 : ℝ) ^ β_exp / (1 - ((2 : ℝ) ^ β_exp)⁻¹)
    let r0 : ℕ := symbolRange H
    Real.log ‖(M_big.submatrix (fun i => (eR i).1) (fun j => (eC j).1)).det‖ ≤
      (∑ r : Fin M_cubes, ((side r : ℝ) ^ d) * ronkinReal H E (u + gradVal r)) +
      (((1 + (((2 * r0 + 1) ^ d * b : ℕ) : ℝ)) * (HR.card : ℝ)) +
        (((2 * d * r0 * b : ℕ) : ℝ) * ∑ r : Fin M_cubes, ((side r : ℝ) ^ (d - 1)))) *
        (C_Q * (U + Real.log (2 * (L : ℝ)))) +
      (Ω_cells.card : ℝ) * C_exc * (((2 * (L : ℝ)) ^ d)⁻¹) := by
  intro C_op C_Q C_exc r0
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  let cube : Fin M_cubes → Finset (Fin d → ℤ) := fun r =>
    Fintype.piFinset fun j : Fin d => Finset.Ico (base r j) (base r j + ((side r : ℕ) : ℤ))
  have hcubes_sub : ∀ r : Fin M_cubes, cube r ⊆ Ω_cells := by
    intro r x hx
    rw [← hpart, Finset.mem_biUnion]
    exact ⟨r, Finset.mem_univ r, hx⟩
  have hcube_card : ∀ r : Fin M_cubes, (cube r).card = (side r) ^ d := by
    intro r
    simp [cube, Fintype.card_piFinset, Int.card_Ico]
  -- Unique cube index containing each cell of Ω_cells
  have hex_cube : ∀ x : {x : Fin d → ℤ // x ∈ Ω_cells}, ∃ r : Fin M_cubes, x.1 ∈ cube r := by
    intro x
    have hx : x.1 ∈ Finset.univ.biUnion cube := hpart.symm ▸ x.2
    rw [Finset.mem_biUnion] at hx
    obtain ⟨r, _, hxr⟩ := hx
    exact ⟨r, hxr⟩
  let partCell : {x : Fin d → ℤ // x ∈ Ω_cells} → Fin M_cubes := fun x => (hex_cube x).choose
  have hpartCell_iff : ∀ (x : {x : Fin d → ℤ // x ∈ Ω_cells}) (r : Fin M_cubes),
      partCell x = r ↔ x.1 ∈ cube r := by
    intro x r
    have hmem : x.1 ∈ cube (partCell x) := (hex_cube x).choose_spec
    constructor
    · rintro rfl; exact hmem
    · intro hxr
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj (partCell x) r hne) hmem hxr
  let retR : Finset (Orbital Ω_cells b) := Finset.univ \ HR
  let retC : Finset (Orbital Ω_cells b) := Finset.univ \ HC
  let V : Matrix (Fin k) (Fin k) ℂ :=
    M_big.submatrix (fun i => (eR i).1) (fun j => (eC j).1)
  let part : Fin k → Fin M_cubes := fun i => partCell ((eR i).1).1
  -- Block-Gram Fischer determinant inequality
  have hfischer := AmoebaRonkin.Foundations.FischerDet.fischer_block_gram_prod part V
  have hVV_det : ‖(V * Vᴴ).det‖ = ‖V.det‖ ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_conjTranspose, norm_mul, norm_star, sq]
  rw [hVV_det] at hfischer
  have hD_pos : 0 < ‖V.det‖ := norm_pos_iff.mpr hD
  have hD_sq_pos : 0 < ‖V.det‖ ^ 2 := sq_pos_of_pos hD_pos
  let V_blk : (r : Fin M_cubes) → Matrix {i : Fin k // part i = r} (Fin k) ℂ :=
    fun r => V.submatrix (fun i => i.1) id
  have hblk_pos : ∀ r : Fin M_cubes, 0 < ‖(V_blk r * (V_blk r)ᴴ).det‖ := by
    intro r
    by_contra hnot
    have h0 : ‖(V_blk r * (V_blk r)ᴴ).det‖ = 0 :=
      le_antisymm (not_lt.mp hnot) (norm_nonneg _)
    have hprod0 : (∏ r' : Fin M_cubes, ‖(V_blk r' * (V_blk r')ᴴ).det‖) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) h0
    linarith
  have hlog_fischer : Real.log ‖V.det‖ ≤
      ∑ r : Fin M_cubes, (1 / 2 : ℝ) * Real.log ‖(V_blk r * (V_blk r)ᴴ).det‖ := by
    have hlog2 : Real.log (‖V.det‖ ^ 2) ≤
        Real.log (∏ r : Fin M_cubes, ‖(V_blk r * (V_blk r)ᴴ).det‖) :=
      Real.log_le_log hD_sq_pos hfischer
    rw [Real.log_pow, Nat.cast_ofNat,
      Real.log_prod fun r _ => ne_of_gt (hblk_pos r)] at hlog2
    have hmul : 2 * Real.log ‖V.det‖ ≤
        2 * ∑ r : Fin M_cubes, (1 / 2 : ℝ) * Real.log ‖(V_blk r * (V_blk r)ᴴ).det‖ := by
      rw [Finset.mul_sum]
      refine le_trans hlog2 (le_of_eq (Finset.sum_congr rfl fun r _ => ?_))
      ring
    linarith
  -- Parameters M_op, Q, s₀
  set M_op : ℝ := symbolOpBound H E (U + 2)
  have hU2_nn : 0 ≤ U + 2 := by linarith
  have hM_op_ge1 : 1 ≤ M_op := one_le_symbolOpBound H E hU2_nn
  have hM_op_pos : 0 < M_op := lt_of_lt_of_le zero_lt_one hM_op_ge1
  have hlog2L_ge1 : (1 : ℝ) ≤ Real.log (2 * (L : ℝ)) := by
    have hL2 : (4 : ℝ) ≤ 2 * (L : ℝ) := by
      have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      linarith
    exact le_trans exp_neg_one_and_log_four_bounds.2 (Real.log_le_log (by norm_num) hL2)
  have hlog_M_op : Real.log M_op ≤ C_op * U := by
    simp only [M_op, symbolOpBound]
    rw [Real.log_mul (ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_symbolBaseConst H E)))
      (Real.exp_ne_zero _), Real.log_exp]
    have hlog_base_nn : 0 ≤ Real.log (symbolBaseConst H E) :=
      Real.log_nonneg (one_le_symbolBaseConst H E)
    have hU2_le : U + 2 ≤ 3 * U := by linarith
    have hdr_nn : 0 ≤ (d : ℝ) * (symbolRange H : ℝ) := by positivity
    simp only [C_op]
    nlinarith
  set Q : ℝ := (b : ℝ) * Real.log M_op + 1 + ((d : ℝ) / β_exp) * Real.log (2 * (L : ℝ))
  have hQ_nn : 0 ≤ Q := by
    have hlogM_nn : 0 ≤ Real.log M_op := Real.log_nonneg hM_op_ge1
    have : 0 ≤ ((d : ℝ) / β_exp) * Real.log (2 * (L : ℝ)) :=
      mul_nonneg (by positivity) (by linarith)
    positivity
  have hQM_le : Q + Real.log M_op ≤ C_Q * (U + Real.log (2 * (L : ℝ))) := by
    have hC_op_nn : 0 ≤ C_op := by
      have hlog_base_nn : 0 ≤ Real.log (symbolBaseConst H E) :=
        Real.log_nonneg (one_le_symbolBaseConst H E)
      dsimp only [C_op]; positivity
    have hdβ_nn : 0 ≤ (d : ℝ) / β_exp := by positivity
    have hb1_nn : (0 : ℝ) ≤ (b : ℝ) + 1 := by positivity
    have hterm1 : ((b : ℝ) + 1) * Real.log M_op ≤ ((b : ℝ) + 1) * C_op * U := by
      calc ((b : ℝ) + 1) * Real.log M_op
          ≤ ((b : ℝ) + 1) * (C_op * U) := mul_le_mul_of_nonneg_left hlog_M_op hb1_nn
        _ = ((b : ℝ) + 1) * C_op * U := by ring
    have hterm1' : ((b : ℝ) + 1) * C_op * U ≤
        ((b : ℝ) + 1) * C_op * (U + Real.log (2 * (L : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hb1_nn hC_op_nn)
    have hterm2 : (1 : ℝ) ≤ 1 * (U + Real.log (2 * (L : ℝ))) := by linarith
    have hterm3 : ((d : ℝ) / β_exp) * Real.log (2 * (L : ℝ)) ≤
        ((d : ℝ) / β_exp) * (U + Real.log (2 * (L : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) hdβ_nn
    dsimp only [Q, C_Q]
    linarith
  set s₀ : ℝ := M_op ^ (b - 1) * Real.exp (-Q)
  have hs₀_exp_le : s₀ ≤ Real.exp (-1 - ((d : ℝ) / β_exp) * Real.log (2 * (L : ℝ))) := by
    have hpow_le : M_op ^ (b - 1) ≤ Real.exp ((b : ℝ) * Real.log M_op) := by
      calc M_op ^ (b - 1)
          ≤ M_op ^ b := pow_le_pow_right₀ hM_op_ge1 (Nat.sub_le b 1)
        _ = Real.exp ((b : ℝ) * Real.log M_op) := by
            rw [mul_comm, Real.exp_mul, Real.exp_log hM_op_pos, Real.rpow_natCast]
    calc s₀ = M_op ^ (b - 1) * Real.exp (-Q) := rfl
      _ ≤ Real.exp ((b : ℝ) * Real.log M_op) * Real.exp (-Q) :=
          mul_le_mul_of_nonneg_right hpow_le (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-1 - ((d : ℝ) / β_exp) * Real.log (2 * (L : ℝ))) := by
          rw [← Real.exp_add]
          congr 1
          simp only [Q]; ring
  have hs₀_le_half : s₀ ≤ 1 / 2 := by
    have h1 : Real.exp (-1 - ((d : ℝ) / β_exp) * Real.log (2 * (L : ℝ))) ≤ Real.exp (-1) := by
      apply Real.exp_le_exp.mpr
      have : 0 ≤ ((d : ℝ) / β_exp) * Real.log (2 * (L : ℝ)) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    exact le_trans hs₀_exp_le (le_trans h1 exp_neg_one_and_log_four_bounds.1)
  have hs₀_pow_le : s₀ ^ β_exp ≤ ((2 * (L : ℝ)) ^ d)⁻¹ := by
    have hs₀_nn : 0 ≤ s₀ := by positivity
    have h2L_pos : (0 : ℝ) < 2 * (L : ℝ) := by positivity
    calc s₀ ^ β_exp
        ≤ (Real.exp (-1 - ((d : ℝ) / β_exp) * Real.log (2 * (L : ℝ)))) ^ β_exp :=
          Real.rpow_le_rpow hs₀_nn hs₀_exp_le (le_of_lt hβ_exp)
      _ ≤ (Real.exp (-(((d : ℝ) / β_exp) * Real.log (2 * (L : ℝ))))) ^ β_exp := by
          apply Real.rpow_le_rpow (le_of_lt (Real.exp_pos _)) _ (le_of_lt hβ_exp)
          apply Real.exp_le_exp.mpr; linarith
      _ = Real.exp (-((d : ℝ) * Real.log (2 * (L : ℝ)))) := by
          rw [← Real.exp_mul]
          congr 1
          field_simp [ne_of_gt hβ_exp]
      _ = ((2 * (L : ℝ)) ^ d)⁻¹ := by
          rw [Real.exp_neg, mul_comm (d : ℝ), Real.exp_mul, Real.exp_log h2L_pos,
            Real.rpow_natCast]
  -- Define per-cube hole sets HR_r and NearHC_r
  let embRow : (r : Fin M_cubes) → ({x : Fin d → ℤ // x ∈ cube r} × Fin b) → Orbital Ω_cells b :=
    fun r p => (⟨p.1.1, hcubes_sub r p.1.2⟩, p.2)
  have hembRow_inj : ∀ r : Fin M_cubes, Function.Injective (embRow r) := by
    intro r p₁ p₂ h
    rcases p₁ with ⟨⟨x₁, hx₁⟩, α₁⟩
    rcases p₂ with ⟨⟨x₂, hx₂⟩, α₂⟩
    injection h with h1 h2
    injection h1 with hx
    subst hx h2
    rfl
  let HR_r : (r : Fin M_cubes) → Finset ({x : Fin d → ℤ // x ∈ cube r} × Fin b) :=
    fun r => Finset.univ.filter (fun p => embRow r p ∈ HR)
  let NearHC_r : (r : Fin M_cubes) → Finset ({x : Fin d → ℤ // x ∈ cube r} × Fin b) :=
    fun r => Finset.univ.filter (fun p => ∃ q ∈ HC, maxDistInt p.1.1 q.1.1 < r0)
  -- Per-cube log Gram determinant bound
  have hcube_bound : ∀ r : Fin M_cubes,
      (1 / 2 : ℝ) * Real.log ‖(V_blk r * (V_blk r)ᴴ).det‖ ≤
        ((side r : ℝ) ^ d) * (ronkinReal H E (u + gradVal r) + C_exc * (((2 * (L : ℝ)) ^ d)⁻¹)) +
        (((HR_r r).card + (2 * d * r0 * b * (side r) ^ (d - 1)) + (NearHC_r r).card : ℕ) : ℝ) *
          (C_Q * (U + Real.log (2 * (L : ℝ)))) := by
    intro r
    have hm_pos : 0 < side r := lt_of_lt_of_le zero_lt_one (hside r)
    have hur_coord : ∀ j : Fin d, |(u + gradVal r) j| ≤ U + 2 := by
      intro j
      calc |(u + gradVal r) j|
          ≤ euclidNorm (u + gradVal r) := pi_norm_le_euclidNorm _ j
        _ ≤ euclidNorm u + euclidNorm (gradVal r) := euclidNorm_add_le _ _
        _ ≤ U + 1 := add_le_add hu (hgrad_le r)
        _ ≤ U + 2 := by linarith
    obtain ⟨α_r, hα_r⟩ := exists_twist_clipLog_le_ronkin_add_tail hb H E hm_pos
      hC_tail hβ_exp htail hint (u + gradVal r) hQ_nn hM_op_ge1
      (fun θ => evalSymbolExp_singularValues_le H E (u + gradVal r) θ hU2_nn hur_coord)
      hs₀_le_half
    have hT_per_rc := periodicCubeMatrix_row_col_sum_le H E hm_pos (u + gradVal r) α_r
      hU2_nn hur_coord
    have hgram_le := cube_block_gram_le_periodic_clipLog hd1 H E Ω_cells
      (base r) (side r) (u + gradVal r) α_r (cube r) rfl (hcubes_sub r)
      M_op Q hQ_nn hM_op_ge1 M_big hM_row hM_col hT_per_rc (hM_int r)
      HR HC eR eC part r (fun i => hpartCell_iff ((eR i).1).1 r) (hblk_pos r)
    calc (1 / 2 : ℝ) * Real.log ‖(V_blk r * (V_blk r)ᴴ).det‖
        ≤ (∑ j ∈ Finset.range (Fintype.card ((Fin d → Fin (side r)) × Fin b)),
            AmoebaRonkin.Foundations.WeylSingularValues.clipLog Q
              ((Matrix.toEuclideanLin
                (periodicCubeMatrix H E (side r) (u + gradVal r) α_r)ᴴ).singularValues j)) +
          (((HR_r r).card + (2 * d * r0 * b * (side r) ^ (d - 1)) + (NearHC_r r).card : ℕ) : ℝ) *
            (Q + Real.log M_op) := hgram_le
      _ ≤ ((side r : ℝ) ^ d) * (ronkinReal H E (u + gradVal r) + C_exc * s₀ ^ β_exp) +
          (((HR_r r).card + (2 * d * r0 * b * (side r) ^ (d - 1)) + (NearHC_r r).card : ℕ) : ℝ) *
            (C_Q * (U + Real.log (2 * (L : ℝ)))) := by
          refine add_le_add hα_r ?_
          exact mul_le_mul_of_nonneg_left hQM_le (Nat.cast_nonneg _)
      _ ≤ ((side r : ℝ) ^ d) *
            (ronkinReal H E (u + gradVal r) + C_exc * (((2 * (L : ℝ)) ^ d)⁻¹)) +
          (((HR_r r).card + (2 * d * r0 * b * (side r) ^ (d - 1)) + (NearHC_r r).card : ℕ) : ℝ) *
            (C_Q * (U + Real.log (2 * (L : ℝ)))) := by
          refine add_le_add ?_ le_rfl
          refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
          have hC_exc_nn : 0 ≤ C_exc := by
            have h2β_gt1 : (1 : ℝ) < (2 : ℝ) ^ β_exp := Real.one_lt_rpow one_lt_two hβ_exp
            have hr_lt1 : ((2 : ℝ) ^ β_exp)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2β_gt1
            dsimp [C_exc]
            exact div_nonneg (by positivity) (by linarith)
          exact mul_le_mul_of_nonneg_left hs₀_pow_le hC_exc_nn
  -- Sum hcube_bound over r : Fin M_cubes
  have hsum_HR : (∑ r : Fin M_cubes, (HR_r r).card) ≤ HR.card := by
    have hdisj_img : Pairwise fun r₁ r₂ : Fin M_cubes =>
        Disjoint ((HR_r r₁).image (embRow r₁)) ((HR_r r₂).image (embRow r₂)) := by
      intro r₁ r₂ hne
      rw [Finset.disjoint_left]
      intro q h1 h2
      rw [Finset.mem_image] at h1 h2
      obtain ⟨p₁, _, hp₁⟩ := h1
      obtain ⟨p₂, _, hp₂⟩ := h2
      have hx1 : q.1.1 ∈ cube r₁ := by rw [← hp₁]; exact p₁.1.2
      have hx2 : q.1.1 ∈ cube r₂ := by rw [← hp₂]; exact p₂.1.2
      exact Finset.disjoint_left.mp (hdisj r₁ r₂ hne) hx1 hx2
    calc ∑ r : Fin M_cubes, (HR_r r).card
        = ∑ r : Fin M_cubes, ((HR_r r).image (embRow r)).card := by
          refine Finset.sum_congr rfl fun r _ => ?_
          exact (Finset.card_image_of_injective _ (hembRow_inj r)).symm
      _ = (Finset.univ.biUnion fun r : Fin M_cubes => (HR_r r).image (embRow r)).card :=
          (Finset.card_biUnion fun r₁ _ r₂ _ hne => hdisj_img hne).symm
      _ ≤ HR.card := by
          apply Finset.card_le_card
          intro q hq
          rw [Finset.mem_biUnion] at hq
          obtain ⟨r, _, hqr⟩ := hq
          rw [Finset.mem_image] at hqr
          obtain ⟨p, hp, rfl⟩ := hqr
          exact (Finset.mem_filter.mp hp).2
  have hsum_NearHC : (∑ r : Fin M_cubes, (NearHC_r r).card) ≤
      (2 * r0 + 1) ^ d * b * HR.card := by
    let allNear : Finset (Orbital Ω_cells b) :=
      Finset.univ.filter (fun p => ∃ q ∈ HC, maxDistInt p.1.1 q.1.1 < r0)
    have hdisj_img : Pairwise fun r₁ r₂ : Fin M_cubes =>
        Disjoint ((NearHC_r r₁).image (embRow r₁)) ((NearHC_r r₂).image (embRow r₂)) := by
      intro r₁ r₂ hne
      rw [Finset.disjoint_left]
      intro q h1 h2
      rw [Finset.mem_image] at h1 h2
      obtain ⟨p₁, _, hp₁⟩ := h1
      obtain ⟨p₂, _, hp₂⟩ := h2
      have hx1 : q.1.1 ∈ cube r₁ := by rw [← hp₁]; exact p₁.1.2
      have hx2 : q.1.1 ∈ cube r₂ := by rw [← hp₂]; exact p₂.1.2
      exact Finset.disjoint_left.mp (hdisj r₁ r₂ hne) hx1 hx2
    have hsum_le_all : (∑ r : Fin M_cubes, (NearHC_r r).card) ≤ allNear.card := by
      calc ∑ r : Fin M_cubes, (NearHC_r r).card
          = ∑ r : Fin M_cubes, ((NearHC_r r).image (embRow r)).card := by
            refine Finset.sum_congr rfl fun r _ =>
              (Finset.card_image_of_injective _ (hembRow_inj r)).symm
        _ = (Finset.univ.biUnion fun r : Fin M_cubes => (NearHC_r r).image (embRow r)).card :=
            (Finset.card_biUnion fun r₁ _ r₂ _ hne => hdisj_img hne).symm
        _ ≤ allNear.card := by
            apply Finset.card_le_card
            intro p' hp'
            rw [Finset.mem_biUnion] at hp'
            obtain ⟨r, _, hpr⟩ := hp'
            rw [Finset.mem_image] at hpr
            obtain ⟨p, hp, rfl⟩ := hpr
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
    let rawBall : (Fin d → ℤ) → Finset ((Fin d → ℤ) × Fin b) := fun y =>
      (Fintype.piFinset fun j : Fin d => Finset.Icc (y j - (r0 : ℤ)) (y j + (r0 : ℤ))) ×ˢ
        Finset.univ
    have hrawBall_card : ∀ y : Fin d → ℤ, (rawBall y).card = (2 * r0 + 1) ^ d * b := by
      intro y
      have hIcc : ∀ j : Fin d,
          (Finset.Icc (y j - (r0 : ℤ)) (y j + (r0 : ℤ))).card = 2 * r0 + 1 := by
        intro j
        rw [Int.card_Icc]
        have : (y j + (r0 : ℤ)) + 1 - (y j - (r0 : ℤ)) = ((2 * r0 + 1 : ℕ) : ℤ) := by
          push_cast; ring
        rw [this, Int.toNat_natCast]
      simp only [rawBall, Finset.card_product, Fintype.card_piFinset, hIcc, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    let toRaw : Orbital Ω_cells b → (Fin d → ℤ) × Fin b := fun p => (p.1.1, p.2)
    have htoRaw_inj : Function.Injective toRaw := by
      intro p₁ p₂ h
      rcases p₁ with ⟨⟨x₁, hx₁⟩, α₁⟩
      rcases p₂ with ⟨⟨x₂, hx₂⟩, α₂⟩
      injection h with hx hα
      subst hx hα; rfl
    have hall_sub : allNear.image toRaw ⊆ HC.biUnion (fun q => rawBall q.1.1) := by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨p, hp, rfl⟩ := hz
      obtain ⟨_, q, hqHC, hlt⟩ := Finset.mem_filter.mp hp
      rw [Finset.mem_biUnion]
      refine ⟨q, hqHC, Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩⟩
      simp only [Fintype.mem_piFinset, Finset.mem_Icc]
      intro j
      dsimp only [toRaw]
      have hj_lt : (p.1.1 j - q.1.1 j).natAbs < r0 :=
        lt_of_le_of_lt (Finset.le_sup (f := fun i : Fin d => (p.1.1 i - q.1.1 i).natAbs)
          (Finset.mem_univ j)) hlt
      obtain ⟨hd1_j, hd2_j⟩ := int_sub_lt_of_natAbs_lt hj_lt
      exact ⟨by linarith, by linarith⟩
    calc (∑ r : Fin M_cubes, (NearHC_r r).card)
        ≤ allNear.card := hsum_le_all
      _ = (allNear.image toRaw).card := (Finset.card_image_of_injective _ htoRaw_inj).symm
      _ ≤ (HC.biUnion fun q => rawBall q.1.1).card := Finset.card_le_card hall_sub
      _ ≤ ∑ q ∈ HC, (rawBall q.1.1).card := Finset.card_biUnion_le
      _ = HC.card * ((2 * r0 + 1) ^ d * b) := by simp [hrawBall_card]
      _ = (2 * r0 + 1) ^ d * b * HR.card := by rw [hcard_H, mul_comm]
  have hsum_vol : (∑ r : Fin M_cubes, ((side r : ℝ) ^ d)) = (Ω_cells.card : ℝ) := by
    have hnat : (∑ r : Fin M_cubes, (side r) ^ d) = Ω_cells.card := by
      rw [← hpart, Finset.card_biUnion fun r₁ _ r₂ _ hne => hdisj r₁ r₂ hne]
      exact Finset.sum_congr rfl fun r _ => (hcube_card r).symm
    have hr := congrArg (fun n : ℕ => (n : ℝ)) hnat
    simpa using hr
  have hCQ_nn : 0 ≤ C_Q * (U + Real.log (2 * (L : ℝ))) := by
    have hC_op_nn : 0 ≤ C_op := by
      have : 0 ≤ Real.log (symbolBaseConst H E) :=
        Real.log_nonneg (one_le_symbolBaseConst H E)
      simp only [C_op]; positivity
    have hCQ0 : 0 ≤ C_Q := by simp only [C_Q]; positivity
    exact mul_nonneg hCQ0 (by linarith)
  change Real.log ‖V.det‖ ≤ _
  calc Real.log ‖V.det‖
      ≤ ∑ r : Fin M_cubes, (1 / 2 : ℝ) * Real.log ‖(V_blk r * (V_blk r)ᴴ).det‖ := hlog_fischer
    _ ≤ ∑ r : Fin M_cubes,
          (((side r : ℝ) ^ d) *
            (ronkinReal H E (u + gradVal r) + C_exc * (((2 * (L : ℝ)) ^ d)⁻¹)) +
          (((HR_r r).card + (2 * d * r0 * b * (side r) ^ (d - 1)) + (NearHC_r r).card : ℕ) : ℝ) *
            (C_Q * (U + Real.log (2 * (L : ℝ))))) :=
        Finset.sum_le_sum fun r _ => hcube_bound r
    _ = (∑ r : Fin M_cubes, ((side r : ℝ) ^ d) * ronkinReal H E (u + gradVal r)) +
        (∑ r : Fin M_cubes, ((side r : ℝ) ^ d)) * (C_exc * (((2 * (L : ℝ)) ^ d)⁻¹)) +
        ((∑ r : Fin M_cubes, ((HR_r r).card : ℝ)) +
         (((2 * d * r0 * b : ℕ) : ℝ) * ∑ r : Fin M_cubes, ((side r : ℝ) ^ (d - 1))) +
         (∑ r : Fin M_cubes, ((NearHC_r r).card : ℝ))) *
          (C_Q * (U + Real.log (2 * (L : ℝ)))) := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Nat.cast_add, Nat.cast_mul,
          Nat.cast_pow, ← Finset.mul_sum]
    _ ≤ (∑ r : Fin M_cubes, ((side r : ℝ) ^ d) * ronkinReal H E (u + gradVal r)) +
        (((1 + (((2 * r0 + 1) ^ d * b : ℕ) : ℝ)) * (HR.card : ℝ)) +
          (((2 * d * r0 * b : ℕ) : ℝ) * ∑ r : Fin M_cubes, ((side r : ℝ) ^ (d - 1)))) *
          (C_Q * (U + Real.log (2 * (L : ℝ)))) +
        (Ω_cells.card : ℝ) * C_exc * (((2 * (L : ℝ)) ^ d)⁻¹) := by
        rw [hsum_vol]
        have hHR_r : (∑ r : Fin M_cubes, ((HR_r r).card : ℝ)) ≤ (HR.card : ℝ) := by
          have := Nat.cast_le (α := ℝ).mpr hsum_HR
          simpa using this
        have hHC_r : (∑ r : Fin M_cubes, ((NearHC_r r).card : ℝ)) ≤
            (((2 * r0 + 1) ^ d * b : ℕ) : ℝ) * (HR.card : ℝ) := by
          have := Nat.cast_le (α := ℝ).mpr hsum_NearHC
          simpa using this
        have hsum_k : (∑ r : Fin M_cubes, ((HR_r r).card : ℝ)) +
            (((2 * d * r0 * b : ℕ) : ℝ) * ∑ r : Fin M_cubes, ((side r : ℝ) ^ (d - 1))) +
            (∑ r : Fin M_cubes, ((NearHC_r r).card : ℝ)) ≤
            (((1 + (((2 * r0 + 1) ^ d * b : ℕ) : ℝ)) * (HR.card : ℝ)) +
              (((2 * d * r0 * b : ℕ) : ℝ) * ∑ r : Fin M_cubes, ((side r : ℝ) ^ (d - 1)))) := by
          linarith
        have hprod_k := mul_le_mul_of_nonneg_right hsum_k hCQ_nn
        linarith

private lemma dyadic_scale_log_bound {R_nat L : ℕ} (hR_ge1 : 1 ≤ R_nat) (hL : 2 ≤ L)
    {C_box : ℝ} (hC_box_ge4 : 4 ≤ C_box) (hR_le : 4 * (R_nat : ℝ) ≤ C_box * (L : ℝ)) :
    ∃ K : ℕ, R_nat < 2 ^ K ∧
      ((2 ^ K : ℕ) : ℝ) ≤ C_box * (L : ℝ) ∧
      ((K + 1 : ℕ) : ℝ) ≤
        ((Real.log (2 * C_box) + 2) / Real.log 2 + 2) * Real.log (2 * (L : ℝ)) := by
  obtain ⟨K, hR_lt_2K, h2K_le⟩ := exists_pow_two_bounds R_nat hR_ge1
  have hL_ge2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hlog2L_ge1 : (1 : ℝ) ≤ Real.log (2 * (L : ℝ)) :=
    le_trans exp_neg_one_and_log_four_bounds.2 (Real.log_le_log (by norm_num) (by linarith))
  have h2K_real_le : ((2 ^ K : ℕ) : ℝ) ≤ C_box * (L : ℝ) := by
    have h1 : ((2 ^ K : ℕ) : ℝ) ≤ 4 * (R_nat : ℝ) := by exact_mod_cast h2K_le
    linarith
  have hK1_le : ((K + 1 : ℕ) : ℝ) ≤
      ((Real.log (2 * C_box) + 2) / Real.log 2 + 2) * Real.log (2 * (L : ℝ)) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h1 : (K : ℝ) * Real.log 2 ≤ Real.log (C_box * (L : ℝ)) := by
      have hpow_pos : (0 : ℝ) < ((2 ^ K : ℕ) : ℝ) := by positivity
      have hlog := Real.log_le_log hpow_pos h2K_real_le
      simpa using hlog
    have h2 : Real.log (C_box * (L : ℝ)) ≤
        (Real.log (2 * C_box) + 2) * Real.log (2 * (L : ℝ)) := by
      have hlog2C_nn : 0 ≤ Real.log (2 * C_box) := Real.log_nonneg (by linarith)
      calc Real.log (C_box * (L : ℝ))
          ≤ Real.log ((2 * C_box) * (2 * (L : ℝ))) :=
            Real.log_le_log (by nlinarith) (by nlinarith)
        _ = Real.log (2 * C_box) + Real.log (2 * (L : ℝ)) :=
            Real.log_mul (by linarith) (by linarith)
        _ ≤ (Real.log (2 * C_box) + 2) * Real.log (2 * (L : ℝ)) := by nlinarith
    have hK_le : (K : ℝ) ≤ ((Real.log (2 * C_box) + 2) / Real.log 2) *
        Real.log (2 * (L : ℝ)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
      exact le_trans h1 h2
    push_cast
    linarith
  exact ⟨K, hR_lt_2K, h2K_real_le, hK1_le⟩

private lemma coreCells_dyadic_bdry_tube_le {d : ℕ} (hd : 2 ≤ d)
    (P : RadialProfile d) (w : ℕ → ℝ)
    (hw : w = defaultCollarWidth d ∨ (d = 2 ∧ w = planarCollarWidth))
    {L K : ℕ} (hL : 2 ≤ L)
    {C_box : ℝ} (_hC_box_nn : 0 ≤ C_box) (h2K_le : ((2 ^ K : ℕ) : ℝ) ≤ C_box * (L : ℝ))
    {l : ℕ} (hl_le : l ≤ K) (P_set : Finset (Fin d → ℕ))
    (hP_set : ∀ pIdx ∈ P_set,
      (∀ j : Fin d, pIdx j < 2 ^ (K - l)) ∧
      ((dyadicCube ((2 ^ K : ℕ) : ℤ) (l + 1) pIdx ∩ coreCells P w L).Nonempty) ∧
      ¬ (dyadicCube ((2 ^ K : ℕ) : ℤ) (l + 1) pIdx ⊆ coreCells P w L)) :
    (((P_set.biUnion (dyadicCube ((2 ^ K : ℕ) : ℤ) (l + 1))).card : ℕ) : ℝ) ≤
      ((2 * (d : ℝ) * (2 * profileLipConst P + 2) ^ d *
        ((2 + 8 * profileLipConst P * C_box) ^ (d - 1)) * (2 * profileLipConst P)) *
        (L : ℝ) ^ (d - 1)) * ((2 ^ (l + 1) : ℕ) : ℝ) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hCF1, _, _, _, hFinvLip⟩ := profileLipConst_props P
  obtain ⟨hw1, hwL⟩ := collarWidth_bounds hd hw (by omega : 1 ≤ L)
  let CF := profileLipConst P
  let s' : ℝ := ((2 ^ (l + 1) : ℕ) : ℝ)
  have hs'_ge1 : 1 ≤ s' := Nat.one_le_cast.mpr (Nat.one_le_pow _ 2 (by norm_num))
  have hs'_le : s' ≤ 2 * C_box * (L : ℝ) := by
    have h1 : 2 ^ (l + 1) ≤ 2 * 2 ^ K := by
      rw [pow_succ']
      exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) hl_le)
    have h2 : s' ≤ 2 * ((2 ^ K : ℕ) : ℝ) := by
      have hr := Nat.cast_le (α := ℝ).mpr h1
      simpa [s'] using hr
    linarith
  let R_out : ℝ := ((L : ℝ) - w L) + CF * s'
  let h_th : ℝ := 2 * CF * s'
  have hR_out_nn : 0 ≤ R_out := by
    have : 0 ≤ (L : ℝ) - w L := by linarith
    have : 0 ≤ CF * s' := by positivity
    dsimp only [R_out]; linarith
  have hh_th_ge1 : 1 ≤ h_th := by dsimp only [h_th]; nlinarith
  have hshell : ∀ z ∈ P_set.biUnion (dyadicCube ((2 ^ K : ℕ) : ℤ) (l + 1)),
      R_out - h_th ≤ ‖radialMapInv P.ρ (siteToReal z - (L : ℝ) • P.c)‖ ∧
      ‖radialMapInv P.ρ (siteToReal z - (L : ℝ) • P.c)‖ ≤ R_out := by
    intro z hz
    rw [Finset.mem_biUnion] at hz
    obtain ⟨pIdx, hpIdx, hzp⟩ := hz
    obtain ⟨_, ⟨x₁, hx₁_inter⟩, hnot_sub⟩ := hP_set pIdx hpIdx
    obtain ⟨hx₁_cube, hx₁_core⟩ := Finset.mem_inter.mp hx₁_inter
    obtain ⟨x₂, hx₂_cube, hx₂_not_core⟩ := Finset.not_subset.mp hnot_sub
    have hg_x₁ : ‖radialMapInv P.ρ (siteToReal x₁ - (L : ℝ) • P.c)‖ < (L : ℝ) - w L :=
      (mem_coreCells_iff P (by linarith) x₁).mp hx₁_core
    have hg_x₂ : (L : ℝ) - w L ≤ ‖radialMapInv P.ρ (siteToReal x₂ - (L : ℝ) • P.c)‖ :=
      not_lt.mp (fun hlt => hx₂_not_core ((mem_coreCells_iff P (by linarith) x₂).mpr hlt))
    have hdist_cube : ∀ y ∈ dyadicCube ((2 ^ K : ℕ) : ℤ) (l + 1) pIdx,
        ‖siteToReal z - siteToReal y‖ ≤ s' := by
      intro y hy
      rw [pi_norm_le_iff_of_nonneg (by linarith)]
      intro j
      simp only [dyadicCube, Fintype.mem_piFinset, Finset.mem_Ico] at hzp hy
      obtain ⟨hz1, hz2⟩ := hzp j
      obtain ⟨hy1, hy2⟩ := hy j
      change |(z j : ℝ) - (y j : ℝ)| ≤ ((2 ^ (l + 1) : ℕ) : ℝ)
      exact real_sub_abs_le_nat (by linarith) (by linarith)
    have hlip1 : ‖radialMapInv P.ρ (siteToReal z - (L : ℝ) • P.c)‖ -
        ‖radialMapInv P.ρ (siteToReal x₁ - (L : ℝ) • P.c)‖ ≤ CF * s' := by
      have hsub : (siteToReal z - (L : ℝ) • P.c) - (siteToReal x₁ - (L : ℝ) • P.c) =
          siteToReal z - siteToReal x₁ := by abel
      calc _ ≤ ‖radialMapInv P.ρ (siteToReal z - (L : ℝ) • P.c) -
                radialMapInv P.ρ (siteToReal x₁ - (L : ℝ) • P.c)‖ := norm_sub_norm_le _ _
        _ ≤ CF * ‖siteToReal z - siteToReal x₁‖ := by rw [← hsub]; exact hFinvLip _ _
        _ ≤ CF * s' := mul_le_mul_of_nonneg_left (hdist_cube x₁ hx₁_cube) (by linarith)
    have hlip2 : ‖radialMapInv P.ρ (siteToReal x₂ - (L : ℝ) • P.c)‖ -
        ‖radialMapInv P.ρ (siteToReal z - (L : ℝ) • P.c)‖ ≤ CF * s' := by
      have hsub : (siteToReal x₂ - (L : ℝ) • P.c) - (siteToReal z - (L : ℝ) • P.c) =
          -(siteToReal z - siteToReal x₂) := by abel
      calc _ ≤ ‖radialMapInv P.ρ (siteToReal x₂ - (L : ℝ) • P.c) -
                radialMapInv P.ρ (siteToReal z - (L : ℝ) • P.c)‖ := norm_sub_norm_le _ _
        _ ≤ CF * ‖siteToReal z - siteToReal x₂‖ := by
            have := hFinvLip (siteToReal x₂ - (L : ℝ) • P.c) (siteToReal z - (L : ℝ) • P.c)
            rwa [hsub, norm_neg] at this
        _ ≤ CF * s' := mul_le_mul_of_nonneg_left (hdist_cube x₂ hx₂_cube) (by linarith)
    exact ⟨by dsimp [R_out, h_th]; linarith, by dsimp [R_out]; linarith⟩
  have hcard := card_radialShell_le hd1 P ((L : ℝ) • P.c) hR_out_nn hh_th_ge1 _ hshell
  have h2R_le : 2 * R_out + h_th ≤ (2 + 8 * CF * C_box) * (L : ℝ) := by
    dsimp only [R_out, h_th]
    have : 4 * CF * s' ≤ 8 * CF * C_box * (L : ℝ) := by nlinarith
    linarith
  calc (((P_set.biUnion (dyadicCube ((2 ^ K : ℕ) : ℤ) (l + 1))).card : ℕ) : ℝ)
      ≤ 2 * (d : ℝ) * (2 * CF + 2) ^ d * (2 * R_out + h_th) ^ (d - 1) * h_th := hcard
    _ ≤ 2 * (d : ℝ) * (2 * CF + 2) ^ d *
          (((2 + 8 * CF * C_box) * (L : ℝ)) ^ (d - 1)) * (2 * CF * s') := by gcongr
    _ = ((2 * (d : ℝ) * (2 * CF + 2) ^ d *
          ((2 + 8 * CF * C_box) ^ (d - 1)) * (2 * CF)) *
          (L : ℝ) ^ (d - 1)) * s' := by
        rw [mul_pow]; ring

private lemma tilted_cleanMatrix_op_and_interior {d b : ℕ}
    (H : Symbol d b) (E : ℂ) {U : ℝ} (hU : 1 ≤ U)
    (u : Fin d → ℝ) (hu : euclidNorm u ≤ U) (G : PiecewiseAffineCut d)
    (Ω_cells : Finset (Fin d → ℤ))
    {M_cubes : ℕ} (base : Fin M_cubes → (Fin d → ℤ))
    (side : Fin M_cubes → ℕ) (gradVal : Fin M_cubes → (Fin d → ℝ))
    (hpiece : ∀ r : Fin M_cubes, euclidNorm (gradVal r) ≤ 1 ∧
      ∀ x ∈ (Fintype.piFinset fun j : Fin d =>
        Finset.Ico (base r j) (base r j + ((side r : ℕ) : ℤ))),
        G.grad (siteToReal x) = gradVal r ∧
        ∀ y ∈ (Fintype.piFinset fun j : Fin d =>
          Finset.Ico (base r j) (base r j + ((side r : ℕ) : ℤ))),
          G.g (siteToReal x) - G.g (siteToReal y) =
            euclidDot (gradVal r) (siteToReal x - siteToReal y))
    (M_big : Matrix (Orbital Ω_cells b) (Orbital Ω_cells b) ℂ)
    (hM_def : ∀ p q : Orbital Ω_cells b,
      M_big p q =
        Complex.exp ((((euclidDot u (siteToReal p.1.1) + G.g (siteToReal p.1.1)) -
          (euclidDot u (siteToReal q.1.1) + G.g (siteToReal q.1.1)) : ℝ) : ℂ)) *
          ((cleanMatrix H Ω_cells -
            E • (1 : Matrix (Orbital Ω_cells b) (Orbital Ω_cells b) ℂ)) p q)) :
    (∀ p : Orbital Ω_cells b,
      ∑ q : Orbital Ω_cells b, ‖M_big p q‖ ≤ symbolOpBound H E (U + 2)) ∧
    (∀ q : Orbital Ω_cells b,
      ∑ p : Orbital Ω_cells b, ‖M_big p q‖ ≤ symbolOpBound H E (U + 2)) ∧
    (∀ (r : Fin M_cubes) (p : Orbital Ω_cells b),
      p.1.1 ∈ (Fintype.piFinset fun j : Fin d =>
        Finset.Ico (base r j) (base r j + ((side r : ℕ) : ℤ))) →
      (∀ j : Fin d, base r j + (symbolRange H : ℤ) ≤ p.1.1 j ∧
        p.1.1 j + (symbolRange H : ℤ) ≤ base r j + ((side r : ℕ) : ℤ)) →
      ∀ q : Orbital Ω_cells b,
        M_big p q =
          if maxDistInt p.1.1 q.1.1 < symbolRange H then
            Complex.exp (∑ j : Fin d,
              (((p.1.1 j - q.1.1 j : ℤ) : ℂ) * ((u j + gradVal r j : ℝ) : ℂ))) *
              H (p.1.1 - q.1.1) p.2 q.2 - (if p = q then E else 0)
          else 0) := by
  let r0 : ℕ := symbolRange H
  let tiltFn : Orbital Ω_cells b → ℝ :=
    fun orb => euclidDot u (siteToReal orb.1.1) + G.g (siteToReal orb.1.1)
  have htilt_diff : ∀ p q : Orbital Ω_cells b,
      maxDistInt p.1.1 q.1.1 < r0 →
      |tiltFn p - tiltFn q| ≤ (d : ℝ) * (r0 : ℝ) * (U + 2) := by
    intro p q hdist
    have hpi_le : ‖siteToReal p.1.1 - siteToReal q.1.1‖ ≤ (r0 : ℝ) := by
      rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg r0)]
      intro j
      have hj : (p.1.1 j - q.1.1 j).natAbs < r0 :=
        lt_of_le_of_lt (Finset.le_sup (f := fun i : Fin d => (p.1.1 i - q.1.1 i).natAbs)
          (Finset.mem_univ j)) hdist
      have hsub_cast : (p.1.1 j : ℝ) - (q.1.1 j : ℝ) = ((p.1.1 j - q.1.1 j : ℤ) : ℝ) :=
        (Int.cast_sub _ _).symm
      rw [Pi.sub_apply, siteToReal, siteToReal, Real.norm_eq_abs, hsub_cast]
      exact real_abs_le_of_natAbs_lt hj
    have heucl : euclidNorm (siteToReal p.1.1 - siteToReal q.1.1) ≤ (d : ℝ) * (r0 : ℝ) :=
      le_trans (euclidNorm_le_card_mul_pi_norm _)
        (mul_le_mul_of_nonneg_left hpi_le (Nat.cast_nonneg d))
    have hdiff_eq : tiltFn p - tiltFn q =
        euclidDot u (siteToReal p.1.1 - siteToReal q.1.1) +
          (G.g (siteToReal p.1.1) - G.g (siteToReal q.1.1)) := by
      dsimp only [tiltFn]
      simp only [euclidDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hdiff_eq]
    calc |euclidDot u (siteToReal p.1.1 - siteToReal q.1.1) +
            (G.g (siteToReal p.1.1) - G.g (siteToReal q.1.1))|
        ≤ |euclidDot u (siteToReal p.1.1 - siteToReal q.1.1)| +
            |G.g (siteToReal p.1.1) - G.g (siteToReal q.1.1)| := abs_add_le _ _
      _ ≤ euclidNorm u * euclidNorm (siteToReal p.1.1 - siteToReal q.1.1) +
            euclidNorm (siteToReal p.1.1 - siteToReal q.1.1) :=
          add_le_add (euclidDot_abs_le_mul_euclidNorm _ _) (G.hlip _ _)
      _ ≤ (U + 1) * ((d : ℝ) * (r0 : ℝ)) := by
          have heucl_nn : 0 ≤ euclidNorm (siteToReal p.1.1 - siteToReal q.1.1) :=
            Real.sqrt_nonneg _
          nlinarith
      _ ≤ (d : ℝ) * (r0 : ℝ) * (U + 2) := by
          have : 0 ≤ (d : ℝ) * (r0 : ℝ) := by positivity
          nlinarith
  let E_exp : ℝ := Real.exp ((d : ℝ) * (r0 : ℝ) * (U + 2))
  have hE_exp_ge1 : 1 ≤ E_exp := Real.one_le_exp (by
    have : 0 ≤ (d : ℝ) * (r0 : ℝ) := by positivity
    nlinarith)
  have hM_entry_le : ∀ p q : Orbital Ω_cells b,
      ‖M_big p q‖ ≤
        (∑ k ∈ H.support, if p.1.1 - q.1.1 = k then E_exp * ‖H k p.2 q.2‖ else 0) +
        (if p = q then ‖E‖ else 0) := by
    intro p q
    rw [hM_def p q]
    simp only [cleanMatrix, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [mul_sub]
    refine le_trans (norm_sub_le _ _) (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_exp]
      by_cases hsupp : p.1.1 - q.1.1 ∈ H.support
      · rw [Finset.sum_eq_single (p.1.1 - q.1.1)]
        · simp only [↓reduceIte]
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
          simpa [tiltFn] using le_trans (le_abs_self _)
            (htilt_diff p q (support_maxDistInt_lt_symbolRange H hsupp))
        · intro k _ hne; simp [hne.symm]
        · intro hnot; exact absurd hsupp hnot
      · have h0 : H (p.1.1 - q.1.1) = 0 := Finsupp.notMem_support_iff.mp hsupp
        rw [h0, Matrix.zero_apply, norm_zero, mul_zero]
        refine Finset.sum_nonneg fun k _ => ?_
        split_ifs <;> positivity
    · split_ifs with hpq
      · subst hpq; simp
      · simp
  refine ⟨?_, ?_, ?_⟩
  · intro p
    calc ∑ q : Orbital Ω_cells b, ‖M_big p q‖
        ≤ (∑ q : Orbital Ω_cells b,
            ∑ k ∈ H.support, if p.1.1 - q.1.1 = k then E_exp * ‖H k p.2 q.2‖ else 0) +
          (∑ q : Orbital Ω_cells b, if p = q then ‖E‖ else 0) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun q _ => hM_entry_le p q
      _ ≤ (∑ k ∈ H.support, ∑ α₂ : Fin b, E_exp * ‖H k p.2 α₂‖) + ‖E‖ := by
          refine add_le_add ?_ (by simp)
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun k _ => ?_
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_le_sum fun α₂ _ => ?_
          by_cases hmem : p.1.1 - k ∈ Ω_cells
          · rw [Finset.sum_eq_single ⟨p.1.1 - k, hmem⟩]
            · split_ifs
              · exact le_rfl
              · positivity
            · intro y _ hy
              refine ite_eq_right_iff.mpr fun heq => absurd ?_ hy
              apply Subtype.ext
              ext j; have := congrFun heq j; simp only [Pi.sub_apply] at this ⊢; linarith
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          · rw [Finset.sum_eq_zero]
            · positivity
            · intro y _
              refine ite_eq_right_iff.mpr fun heq => absurd ?_ hmem
              have hy_eq : y.1 = p.1.1 - k := by
                ext j; have := congrFun heq j; simp only [Pi.sub_apply] at this ⊢; linarith
              rw [← hy_eq]; exact y.2
      _ ≤ symbolOpBound H E (U + 2) := by
          have h1 : (∑ k ∈ H.support, ∑ α₂ : Fin b, E_exp * ‖H k p.2 α₂‖) ≤
              (∑ k ∈ H.support, ∑ α₁ : Fin b, ∑ α₂ : Fin b, ‖H k α₁ α₂‖) * E_exp := by
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun k _ => ?_
            rw [← Finset.mul_sum, mul_comm E_exp]
            refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
            exact Finset.single_le_sum (f := fun α₁ : Fin b => ∑ α₂ : Fin b, ‖H k α₁ α₂‖)
              (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ p.2)
          have hE_le : ‖E‖ ≤ ‖E‖ * E_exp := le_mul_of_one_le_right (norm_nonneg E) hE_exp_ge1
          have hbase : ((∑ k ∈ H.support, ∑ α₁ : Fin b, ∑ α₂ : Fin b, ‖H k α₁ α₂‖) + ‖E‖) *
              E_exp ≤ symbolOpBound H E (U + 2) := by
            dsimp only [symbolOpBound, symbolBaseConst, E_exp, r0]
            refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
            have hb1 : (1 : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 b
            have hnn : 0 ≤ (∑ k ∈ H.support, ∑ α₁ : Fin b, ∑ α₂ : Fin b, ‖H k α₁ α₂‖) + ‖E‖ := by
              positivity
            nlinarith
          linarith
  · intro q
    calc ∑ p : Orbital Ω_cells b, ‖M_big p q‖
        ≤ (∑ p : Orbital Ω_cells b,
            ∑ k ∈ H.support, if p.1.1 - q.1.1 = k then E_exp * ‖H k p.2 q.2‖ else 0) +
          (∑ p : Orbital Ω_cells b, if p = q then ‖E‖ else 0) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun p _ => hM_entry_le p q
      _ ≤ (∑ k ∈ H.support, ∑ α₁ : Fin b, E_exp * ‖H k α₁ q.2‖) + ‖E‖ := by
          refine add_le_add ?_ (by simp)
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun k _ => ?_
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_le_sum fun α₁ _ => ?_
          by_cases hmem : q.1.1 + k ∈ Ω_cells
          · rw [Finset.sum_eq_single ⟨q.1.1 + k, hmem⟩]
            · split_ifs
              · exact le_rfl
              · positivity
            · intro x _ hx
              refine ite_eq_right_iff.mpr fun heq => absurd ?_ hx
              apply Subtype.ext
              ext j; have := congrFun heq j; simp only [Pi.sub_apply, Pi.add_apply] at this ⊢
              linarith
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          · rw [Finset.sum_eq_zero]
            · positivity
            · intro x _
              refine ite_eq_right_iff.mpr fun heq => absurd ?_ hmem
              have hx_eq : x.1 = q.1.1 + k := by
                ext j; have := congrFun heq j; simp only [Pi.sub_apply, Pi.add_apply] at this ⊢
                linarith
              rw [← hx_eq]; exact x.2
      _ ≤ symbolOpBound H E (U + 2) := by
          have h1 : (∑ k ∈ H.support, ∑ α₁ : Fin b, E_exp * ‖H k α₁ q.2‖) ≤
              (∑ k ∈ H.support, ∑ α₁ : Fin b, ∑ α₂ : Fin b, ‖H k α₁ α₂‖) * E_exp := by
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun k _ => ?_
            rw [← Finset.mul_sum, mul_comm E_exp]
            refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
            refine Finset.sum_le_sum fun α₁ _ => ?_
            exact Finset.single_le_sum (f := fun α₂ : Fin b => ‖H k α₁ α₂‖)
              (fun _ _ => norm_nonneg _) (Finset.mem_univ q.2)
          have hE_le : ‖E‖ ≤ ‖E‖ * E_exp := le_mul_of_one_le_right (norm_nonneg E) hE_exp_ge1
          have hbase : ((∑ k ∈ H.support, ∑ α₁ : Fin b, ∑ α₂ : Fin b, ‖H k α₁ α₂‖) + ‖E‖) *
              E_exp ≤ symbolOpBound H E (U + 2) := by
            dsimp only [symbolOpBound, symbolBaseConst, E_exp, r0]
            refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
            have hb1 : (1 : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 b
            have hnn : 0 ≤ (∑ k ∈ H.support, ∑ α₁ : Fin b, ∑ α₂ : Fin b, ‖H k α₁ α₂‖) + ‖E‖ := by
              positivity
            nlinarith
          linarith
  · intro r p hp_cube hp_int q
    rw [hM_def p q]
    simp only [cleanMatrix, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hdist : maxDistInt p.1.1 q.1.1 < r0
    · simp only [r0] at hdist
      simp only [hdist, ↓reduceIte]
      have hq_cube : q.1.1 ∈ (Fintype.piFinset fun j : Fin d =>
          Finset.Ico (base r j) (base r j + ((side r : ℕ) : ℤ))) := by
        simp only [Fintype.mem_piFinset, Finset.mem_Ico]
        intro j
        obtain ⟨hplo, hphi⟩ := hp_int j
        have hj : (p.1.1 j - q.1.1 j).natAbs < symbolRange H :=
          lt_of_le_of_lt (Finset.le_sup (f := fun i : Fin d => (p.1.1 i - q.1.1 i).natAbs)
            (Finset.mem_univ j)) hdist
        obtain ⟨hd1_j, hd2_j⟩ := int_sub_lt_of_natAbs_lt hj
        exact ⟨by linarith, by linarith⟩
      have hg_aff : G.g (siteToReal p.1.1) - G.g (siteToReal q.1.1) =
          euclidDot (gradVal r) (siteToReal p.1.1 - siteToReal q.1.1) :=
        ((hpiece r).2 p.1.1 hp_cube).2 q.1.1 hq_cube
      have htilt_aff :
          ((((euclidDot u (siteToReal p.1.1) + G.g (siteToReal p.1.1)) -
            (euclidDot u (siteToReal q.1.1) + G.g (siteToReal q.1.1)) : ℝ) : ℂ)) =
          ∑ j : Fin d, (((p.1.1 j - q.1.1 j : ℤ) : ℂ) * ((u j + gradVal r j : ℝ) : ℂ)) := by
        have hr : (euclidDot u (siteToReal p.1.1) + G.g (siteToReal p.1.1)) -
            (euclidDot u (siteToReal q.1.1) + G.g (siteToReal q.1.1)) =
            ∑ j : Fin d, ((p.1.1 j - q.1.1 j : ℤ) : ℝ) * (u j + gradVal r j) := by
          calc (euclidDot u (siteToReal p.1.1) + G.g (siteToReal p.1.1)) -
                (euclidDot u (siteToReal q.1.1) + G.g (siteToReal q.1.1))
              = (euclidDot u (siteToReal p.1.1) - euclidDot u (siteToReal q.1.1)) +
                  (G.g (siteToReal p.1.1) - G.g (siteToReal q.1.1)) := by ring
            _ = (euclidDot u (siteToReal p.1.1) - euclidDot u (siteToReal q.1.1)) +
                  euclidDot (gradVal r) (siteToReal p.1.1 - siteToReal q.1.1) := by rw [hg_aff]
            _ = ∑ j : Fin d, ((p.1.1 j - q.1.1 j : ℤ) : ℝ) * (u j + gradVal r j) := by
                simp only [euclidDot, siteToReal, Pi.sub_apply, Int.cast_sub,
                  ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j _ => by ring
        rw [hr]
        push_cast; rfl
      rw [mul_sub]
      congr 1
      · rw [htilt_aff]
      · by_cases hpq : p = q
        · subst hpq; simp
        · simp [hpq]
    · simp only [r0] at hdist
      simp only [hdist, ↓reduceIte]
      have hne_pq : p ≠ q := by
        intro hpq
        subst hpq
        have : maxDistInt p.1.1 p.1.1 = 0 := by simp [maxDistInt]
        have := symbolRange_pos H
        omega
      have hnot_supp : p.1.1 - q.1.1 ∉ H.support :=
        fun hs => hdist (support_maxDistInt_lt_symbolRange H hs)
      have hH0 : H (p.1.1 - q.1.1) = 0 := Finsupp.notMem_support_iff.mp hnot_supp
      simp [hne_pq, hH0]

/-- **Lemma 2.2** (Core local volume estimate):
In the core `A_L`, omitting at most `C1 * L^{d-1}` row orbitals and the same number of column
orbitals, for any tilt `u` with `‖u‖_2 ≤ U` (`U ≥ 1`) and any `G : PiecewiseAffineCut d` with
`G.numPlanes ≤ C2`, the tilted submatrix determinant `D_{u,G}` satisfies
`log ‖D_{u,G}‖ ≤ ∑_{x ∈ A_L} R_E(u + ∇G(x)) + C_vol * L^{d-1} * (U + log(2L)) * log(2L)`. -/
theorem lemma_2_2_local_volume {d b : ℕ} (hd : 2 ≤ d) (hb : 1 ≤ b)
    (H : Symbol d b) (E : ℂ)
    (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (hS : S.Nonempty) (hc_ne : ∀ k ∈ S, c k ≠ 0)
    (hexp : ∀ u θ : Fin d → ℝ,
      charPolySymbol H E u θ =
        ∑ k ∈ S, c k * Complex.exp (∑ j : Fin d, ((k j : ℤ) : ℂ) * ((u j : ℂ) + Complex.I * (θ j : ℂ))))
    (hzero : (0 : Fin d → ℝ) ∈ convexHull ℝ ((S.image siteToReal : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)))
    (P : RadialProfile d) (w : ℕ → ℝ)
    (hw : w = defaultCollarWidth d ∨ (d = 2 ∧ w = planarCollarWidth))
    (C1 : ℝ) (C2 : ℕ) :
    ∃ C_vol : ℝ, 0 < C_vol ∧
      ∀ (L : ℕ), 2 ≤ L →
      ∀ (U : ℝ), 1 ≤ U →
      ∀ (u : Fin d → ℝ), euclidNorm u ≤ U →
      ∀ (G : PiecewiseAffineCut d), G.numPlanes ≤ C2 →
      ∀ (HR HC : Finset (Orbital (coreCells P w L) b)),
        HR.card = HC.card →
        (HR.card : ℝ) ≤ C1 * (L : ℝ) ^ (d - 1) →
        let retR : Finset (Orbital (coreCells P w L) b) := Finset.univ \ HR
        let retC : Finset (Orbital (coreCells P w L) b) := Finset.univ \ HC
        let k := retR.card
        ∀ (eR : Fin k ≃ {x // x ∈ retR}) (eC : Fin k ≃ {x // x ∈ retC}),
          let tiltFn : Orbital (coreCells P w L) b → ℝ :=
            fun orb => euclidDot u (siteToReal orb.1.1) + G.g (siteToReal orb.1.1)
          let A_mat := cleanMatrix H (coreCells P w L) - E • (1 : Matrix _ _ ℂ)
          let D := (subTiltMatrix tiltFn A_mat (fun i => (eR i).1) (fun j => (eC j).1)).det
          D ≠ 0 →
          Real.log ‖D‖ ≤
            (∑ x ∈ coreCells P w L, ronkinReal H E (u + G.grad (siteToReal x))) +
              C_vol * (L : ℝ) ^ (d - 1) * (U + Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ)) := by
  obtain ⟨⟨C_tail, β_exp, hC_tail, hβ_exp, htail⟩, hint, _, _, _⟩ :=
    AmoebaRonkin.Pipeline.WP1_Ronkin.lemma_2_1_ronkin_properties H E S c hS hc_ne hexp hzero
  obtain ⟨hCF1, _, _, _, _⟩ := profileLipConst_props P
  have hM_pos : 0 < P.M := lt_of_lt_of_le P.hm P.hM
  have hPc_nn : 0 ≤ ‖P.c‖ := norm_nonneg P.c
  let r0 : ℕ := symbolRange H
  obtain ⟨C1', hC1'_def⟩ : ∃ x : ℝ, x = max 1 C1 := ⟨_, rfl⟩
  obtain ⟨C_box, hC_box_def⟩ : ∃ x : ℝ, x = 4 * (P.M + ‖P.c‖ + 3) := ⟨_, rfl⟩
  have hC_box_ge4 : 4 ≤ C_box := by rw [hC_box_def]; linarith
  obtain ⟨C_bdry, hC_bdry_def⟩ : ∃ x : ℝ,
      x = 2 * (d : ℝ) * (2 * profileLipConst P + 2) ^ d *
        ((2 + 8 * profileLipConst P * C_box) ^ (d - 1)) * (2 * profileLipConst P) := ⟨_, rfl⟩
  have hC_bdry_nn : 0 ≤ C_bdry := by rw [hC_bdry_def]; positivity
  obtain ⟨C_plane, hC_plane_def⟩ : ∃ x : ℝ,
      x = (C2 : ℝ) * (2 * (d : ℝ) + 2) * (d : ℝ) * ((2 * C_box + 1) ^ (d - 1)) := ⟨_, rfl⟩
  have hC_plane_nn : 0 ≤ C_plane := by rw [hC_plane_def]; positivity
  obtain ⟨C_K, hC_K_def⟩ : ∃ x : ℝ,
      x = (Real.log (2 * C_box) + 2) / Real.log 2 + 2 := ⟨_, rfl⟩
  have hC_K_pos : 0 < C_K := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog_nn : 0 ≤ Real.log (2 * C_box) := Real.log_nonneg (by linarith)
    rw [hC_K_def]; positivity
  obtain ⟨C_surf, hC_surf_def⟩ : ∃ x : ℝ,
      x = (2 * C_box) ^ (d - 1) + C_K * ((2 : ℝ) ^ d) * (C_bdry + C_plane) := ⟨_, rfl⟩
  have hC_surf_nn : 0 ≤ C_surf := by rw [hC_surf_def]; positivity
  let C_op : ℝ := Real.log (symbolBaseConst H E) + 3 * (d : ℝ) * (r0 : ℝ) + 1
  let C_Q : ℝ := ((b : ℝ) + 1) * C_op + 1 + (d : ℝ) / β_exp
  let C_exc : ℝ := C_tail * (2 : ℝ) ^ β_exp / (1 - ((2 : ℝ) ^ β_exp)⁻¹)
  have hC_exc_nn : 0 ≤ C_exc := by
    have h2β_gt1 : (1 : ℝ) < (2 : ℝ) ^ β_exp := Real.one_lt_rpow one_lt_two hβ_exp
    have hr_lt1 : ((2 : ℝ) ^ β_exp)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2β_gt1
    dsimp only [C_exc]
    exact div_nonneg (by positivity) (by linarith)
  have hC_Q_nn : 0 ≤ C_Q := by
    have : 0 ≤ Real.log (symbolBaseConst H E) :=
      Real.log_nonneg (one_le_symbolBaseConst H E)
    dsimp only [C_Q, C_op]; positivity
  obtain ⟨C_rank, hC_rank_def⟩ : ∃ x : ℝ,
      x = (1 + (((2 * r0 + 1) ^ d * b : ℕ) : ℝ)) * C1' +
        (((2 * d * r0 * b : ℕ) : ℝ)) * C_surf := ⟨_, rfl⟩
  have hC1'_ge1 : 1 ≤ C1' := by rw [hC1'_def]; exact le_max_left 1 C1
  have hC_rank_nn : 0 ≤ C_rank := by rw [hC_rank_def]; positivity
  obtain ⟨C_vol, hC_vol_def⟩ : ∃ x : ℝ,
      x = C_rank * C_Q + (2 * C_box) ^ d * C_exc + 1 := ⟨_, rfl⟩
  have hC_vol_pos : 0 < C_vol := by rw [hC_vol_def]; positivity
  refine ⟨C_vol, hC_vol_pos, ?_⟩
  intro L hL U hU u hu G hG_planes HR HC hcard_H hHR_le retR retC k eR eC tiltFn A_mat D hD
  have hL_ge2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by linarith
  have hlog2L_ge1 : (1 : ℝ) ≤ Real.log (2 * (L : ℝ)) :=
    le_trans exp_neg_one_and_log_four_bounds.2 (Real.log_le_log (by norm_num) (by linarith))
  by_cases hA_empty : coreCells P w L = ∅
  · have hk0 : k = 0 := by
      dsimp only [k, retR]
      have : (Finset.univ : Finset (Orbital (coreCells P w L) b)) = ∅ := by
        rw [Finset.univ_eq_empty_iff]
        exact ⟨fun orb => Finset.notMem_empty orb.1.1 (hA_empty ▸ orb.1.2)⟩
      simp [this]
    have hD1 : D = 1 :=
      Matrix.det_eq_one_of_card_eq_zero (by rw [Fintype.card_fin]; exact hk0)
    rw [hD1, norm_one, Real.log_one, hA_empty, Finset.sum_empty, zero_add]
    have hUlog_nn : 0 ≤ U + Real.log (2 * (L : ℝ)) := by linarith
    positivity
  · let R_nat : ℕ := Nat.ceil ((P.M + ‖P.c‖) * (L : ℝ)) + 2
    have hR_nat_le : 4 * (R_nat : ℝ) ≤ C_box * (L : ℝ) := by
      have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ (P.M + ‖P.c‖) * (L : ℝ))
      have h1 : (R_nat : ℝ) ≤ (P.M + ‖P.c‖ + 3) * (L : ℝ) := by
        simp only [R_nat, Nat.cast_add, Nat.cast_ofNat]
        nlinarith
      rw [hC_box_def]; linarith
    obtain ⟨K, hR_lt_2K, h2K_real_le, hK1_le_raw⟩ :=
      dyadic_scale_log_bound (by omega : 1 ≤ R_nat) hL hC_box_ge4 hR_nat_le
    have hK1_le : ((K + 1 : ℕ) : ℝ) ≤ C_K * Real.log (2 * (L : ℝ)) := by
      rwa [← hC_K_def] at hK1_le_raw
    have hcore_in_box : ∀ x ∈ coreCells P w L, ∀ j : Fin d,
        -((2 ^ K : ℕ) : ℤ) ≤ x j ∧ x j < ((2 ^ K : ℕ) : ℤ) := by
      intro x hx j
      have hxΛ : x ∈ latticeCells P L := (Finset.mem_filter.mp hx).1
      have hlt := (mem_latticeCells_iff P L x).mp hxΛ
      have h1 : ‖siteToReal x - (L : ℝ) • P.c‖ < P.M * (L : ℝ) := by
        have hb := (norm_radialMapInv_bounds P (siteToReal x - (L : ℝ) • P.c)).1
        linarith [(div_lt_iff₀ hM_pos).mp (lt_of_le_of_lt hb hlt)]
      have h2 : ‖siteToReal x‖ ≤ (P.M + ‖P.c‖) * (L : ℝ) := by
        calc ‖siteToReal x‖
            ≤ ‖siteToReal x - (L : ℝ) • P.c‖ + ‖(L : ℝ) • P.c‖ := by
              calc ‖siteToReal x‖ = ‖(siteToReal x - (L : ℝ) • P.c) + (L : ℝ) • P.c‖ := by
                    rw [sub_add_cancel]
                _ ≤ _ := norm_add_le _ _
          _ ≤ P.M * (L : ℝ) + (L : ℝ) * ‖P.c‖ := by
              rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg L)]
              linarith
          _ = (P.M + ‖P.c‖) * (L : ℝ) := by ring
      have h3 : |(x j : ℝ)| ≤ (R_nat : ℝ) := by
        have hj : |(x j : ℝ)| ≤ ‖siteToReal x‖ := by
          simpa [siteToReal, Real.norm_eq_abs] using norm_le_pi_norm (siteToReal x) j
        have hceil : (P.M + ‖P.c‖) * (L : ℝ) ≤ (Nat.ceil ((P.M + ‖P.c‖) * (L : ℝ)) : ℝ) :=
          Nat.le_ceil _
        simp only [R_nat, Nat.cast_add, Nat.cast_ofNat]
        linarith
      rw [abs_le] at h3
      have hR_lt_z : (R_nat : ℤ) < ((2 ^ K : ℕ) : ℤ) := Int.ofNat_lt.mpr hR_lt_2K
      have hlo_z : -(R_nat : ℤ) ≤ x j := int_le_of_real_le (by push_cast; linarith)
      have hhi_z : x j ≤ (R_nat : ℤ) := int_le_of_real_le (by push_cast; linarith)
      omega
    obtain ⟨M_cubes, base, side, gradVal, hside, hdisj, hpart, hpiece, hsurf⟩ :=
      exists_dyadic_cube_partition hd (coreCells P w L) G K hcore_in_box
        (mul_nonneg hC_bdry_nn (by positivity) : 0 ≤ C_bdry * (L : ℝ) ^ (d - 1))
        (fun l hl P_set hP => by
          rw [hC_bdry_def]
          exact coreCells_dyadic_bdry_tube_le hd P w hw hL (by linarith) h2K_real_le hl P_set hP)
    have hsurf_bound : (∑ r : Fin M_cubes, ((side r : ℝ) ^ (d - 1))) ≤
        C_surf * (L : ℝ) ^ (d - 1) * Real.log (2 * (L : ℝ)) := by
      have htop1 : ((2 * ((2 ^ K : ℕ) : ℝ)) ^ (d - 1)) ≤
          ((2 * C_box) ^ (d - 1)) * (L : ℝ) ^ (d - 1) * Real.log (2 * (L : ℝ)) := by
        have h1 : ((2 * ((2 ^ K : ℕ) : ℝ)) ^ (d - 1)) ≤ ((2 * C_box * (L : ℝ)) ^ (d - 1)) :=
          pow_le_pow_left₀ (by positivity) (by linarith [h2K_real_le]) (d - 1)
        rw [mul_pow (2 * C_box) (L : ℝ) (d - 1)] at h1
        exact le_trans h1 (le_mul_of_one_le_right (by positivity) hlog2L_ge1)
      have hpl_le : (G.numPlanes : ℝ) * (2 * (d : ℝ) + 2) * (d : ℝ) *
          (2 * ((2 ^ K : ℕ) : ℝ) + 1) ^ (d - 1) ≤ C_plane * (L : ℝ) ^ (d - 1) := by
        have hG_r : (G.numPlanes : ℝ) ≤ (C2 : ℝ) := Nat.cast_le.mpr hG_planes
        have hbox1 : 2 * ((2 ^ K : ℕ) : ℝ) + 1 ≤ (2 * C_box + 1) * (L : ℝ) := by
          calc 2 * ((2 ^ K : ℕ) : ℝ) + 1
              ≤ 2 * (C_box * (L : ℝ)) + (L : ℝ) := add_le_add (by linarith [h2K_real_le]) hL_ge1
            _ = (2 * C_box + 1) * (L : ℝ) := by ring
        calc (G.numPlanes : ℝ) * (2 * (d : ℝ) + 2) * (d : ℝ) *
              (2 * ((2 ^ K : ℕ) : ℝ) + 1) ^ (d - 1)
            ≤ (C2 : ℝ) * (2 * (d : ℝ) + 2) * (d : ℝ) *
                (((2 * C_box + 1) * (L : ℝ)) ^ (d - 1)) := by gcongr
          _ = C_plane * (L : ℝ) ^ (d - 1) := by
              rw [mul_pow, hC_plane_def]; ring
      calc (∑ r : Fin M_cubes, ((side r : ℝ) ^ (d - 1)))
          ≤ ((2 * ((2 ^ K : ℕ) : ℝ)) ^ (d - 1)) +
              ((K + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ d) *
                (C_bdry * (L : ℝ) ^ (d - 1) + (G.numPlanes : ℝ) * (2 * (d : ℝ) + 2) * (d : ℝ) *
                  (2 * ((2 ^ K : ℕ) : ℝ) + 1) ^ (d - 1)) := hsurf
        _ ≤ ((2 * C_box) ^ (d - 1)) * (L : ℝ) ^ (d - 1) * Real.log (2 * (L : ℝ)) +
              (C_K * Real.log (2 * (L : ℝ))) * ((2 : ℝ) ^ d) *
                (C_bdry * (L : ℝ) ^ (d - 1) + C_plane * (L : ℝ) ^ (d - 1)) := by
            refine add_le_add htop1 ?_
            exact mul_le_mul
              (mul_le_mul_of_nonneg_right hK1_le (by positivity))
              (add_le_add le_rfl hpl_le) (by positivity) (by positivity)
        _ = C_surf * (L : ℝ) ^ (d - 1) * Real.log (2 * (L : ℝ)) := by
            rw [hC_surf_def]; ring
    obtain ⟨M_big, hM_big_def⟩ :
        ∃ M : Matrix (Orbital (coreCells P w L) b) (Orbital (coreCells P w L) b) ℂ,
        M = Matrix.of fun p q =>
          Complex.exp (((tiltFn p - tiltFn q : ℝ) : ℂ)) * A_mat p q := ⟨_, rfl⟩
    have hsubTilt_eq : subTiltMatrix tiltFn A_mat (fun i => (eR i).1) (fun j => (eC j).1) =
        M_big.submatrix (fun i => (eR i).1) (fun j => (eC j).1) := by
      rw [hM_big_def]; rfl
    obtain ⟨hM_row, hM_col, hM_int⟩ :=
      tilted_cleanMatrix_op_and_interior H E hU u hu G (coreCells P w L)
        base side gradVal hpiece M_big (fun p q => by rw [hM_big_def]; rfl)
    have hmain := local_volume_from_dyadic_partition hd hb H E hC_tail hβ_exp htail hint
      hL hU u hu (coreCells P w L) base side gradVal hside hdisj hpart
      (fun r => (hpiece r).1) M_big hM_row hM_col hM_int HR HC hcard_H eR eC
      (hsubTilt_eq ▸ hD)
    have hronkin_sum : (∑ r : Fin M_cubes, ((side r : ℝ) ^ d) * ronkinReal H E (u + gradVal r)) =
        ∑ x ∈ coreCells P w L, ronkinReal H E (u + G.grad (siteToReal x)) := by
      rw [← hpart, Finset.sum_biUnion fun r₁ _ r₂ _ hne => hdisj r₁ r₂ hne]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hconst : ∀ x ∈ (Fintype.piFinset fun j : Fin d =>
          Finset.Ico (base r j) (base r j + ((side r : ℕ) : ℤ))),
          ronkinReal H E (u + G.grad (siteToReal x)) = ronkinReal H E (u + gradVal r) := by
        intro x hx
        rw [((hpiece r).2 x hx).1]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      congr 1
      simp [Fintype.card_piFinset, Int.card_Ico]
    have hcard_core_le : ((coreCells P w L).card : ℝ) ≤ (2 * C_box) ^ d * (L : ℝ) ^ d := by
      let boxK : Finset (Fin d → ℤ) :=
        Fintype.piFinset fun _ : Fin d =>
          Finset.Ico (-((2 ^ K : ℕ) : ℤ)) (((2 ^ K : ℕ) : ℤ))
      have hsub_K : coreCells P w L ⊆ boxK := by
        intro x hx
        simp only [boxK, Fintype.mem_piFinset, Finset.mem_Ico]
        exact hcore_in_box x hx
      have hcard_boxK : (boxK.card : ℝ) = (2 * ((2 ^ K : ℕ) : ℝ)) ^ d := by
        have h1 : boxK.card = (2 * (2 ^ K)) ^ d := by
          simp only [boxK, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
          congr 1
          rw [Int.card_Ico]
          have : ((2 ^ K : ℕ) : ℤ) - (-((2 ^ K : ℕ) : ℤ)) = ((2 * 2 ^ K : ℕ) : ℤ) := by
            push_cast; ring
          rw [this, Int.toNat_natCast]
        have hr := congrArg (fun n : ℕ => (n : ℝ)) h1
        rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] at hr
        exact hr
      calc ((coreCells P w L).card : ℝ)
          ≤ (boxK.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub_K)
        _ = (2 * ((2 ^ K : ℕ) : ℝ)) ^ d := hcard_boxK
        _ ≤ (2 * C_box * (L : ℝ)) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d
        _ = (2 * C_box) ^ d * (L : ℝ) ^ d := mul_pow _ _ _
    have hHR_le' : (HR.card : ℝ) ≤ C1' * (L : ℝ) ^ (d - 1) * Real.log (2 * (L : ℝ)) := by
      have hC1_le : C1 ≤ C1' := by rw [hC1'_def]; exact le_max_right 1 C1
      have h1 : (HR.card : ℝ) ≤ C1' * (L : ℝ) ^ (d - 1) :=
        le_trans hHR_le (mul_le_mul_of_nonneg_right hC1_le (by positivity))
      exact le_trans h1 (le_mul_of_one_le_right (by positivity) hlog2L_ge1)
    have herr1 :
        (((1 + (((2 * r0 + 1) ^ d * b : ℕ) : ℝ)) * (HR.card : ℝ)) +
          (((2 * d * r0 * b : ℕ) : ℝ) * ∑ r : Fin M_cubes, ((side r : ℝ) ^ (d - 1)))) *
          (C_Q * (U + Real.log (2 * (L : ℝ)))) ≤
        (C_rank * C_Q) * (L : ℝ) ^ (d - 1) *
          (U + Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ)) := by
      have hk_le :
          ((1 + (((2 * r0 + 1) ^ d * b : ℕ) : ℝ)) * (HR.card : ℝ)) +
            (((2 * d * r0 * b : ℕ) : ℝ) * ∑ r : Fin M_cubes, ((side r : ℝ) ^ (d - 1))) ≤
          C_rank * (L : ℝ) ^ (d - 1) * Real.log (2 * (L : ℝ)) := by
        calc _ ≤ (1 + (((2 * r0 + 1) ^ d * b : ℕ) : ℝ)) *
                  (C1' * (L : ℝ) ^ (d - 1) * Real.log (2 * (L : ℝ))) +
                (((2 * d * r0 * b : ℕ) : ℝ)) *
                  (C_surf * (L : ℝ) ^ (d - 1) * Real.log (2 * (L : ℝ))) :=
              add_le_add (mul_le_mul_of_nonneg_left hHR_le' (by positivity))
                (mul_le_mul_of_nonneg_left hsurf_bound (by positivity))
          _ = C_rank * (L : ℝ) ^ (d - 1) * Real.log (2 * (L : ℝ)) := by
              rw [hC_rank_def]; ring
      have hCQ_term_nn : 0 ≤ C_Q * (U + Real.log (2 * (L : ℝ))) :=
        mul_nonneg hC_Q_nn (by linarith)
      calc _ ≤ (C_rank * (L : ℝ) ^ (d - 1) * Real.log (2 * (L : ℝ))) *
                (C_Q * (U + Real.log (2 * (L : ℝ)))) :=
              mul_le_mul_of_nonneg_right hk_le hCQ_term_nn
        _ = (C_rank * C_Q) * (L : ℝ) ^ (d - 1) *
              (U + Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ)) := by ring
    have herr2 : ((coreCells P w L).card : ℝ) * C_exc * (((2 * (L : ℝ)) ^ d)⁻¹) ≤
        ((2 * C_box) ^ d * C_exc + 1) * (L : ℝ) ^ (d - 1) *
          (U + Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ)) := by
      have h1 : ((coreCells P w L).card : ℝ) * C_exc * (((2 * (L : ℝ)) ^ d)⁻¹) ≤
          (2 * C_box) ^ d * C_exc := by
        have hLd_le : (L : ℝ) ^ d ≤ (2 * (L : ℝ)) ^ d :=
          pow_le_pow_left₀ (by linarith) (by linarith) d
        have hprod1 : (L : ℝ) ^ d * (((2 * (L : ℝ)) ^ d)⁻¹) ≤ 1 := by
          rw [← div_eq_mul_inv]
          exact div_le_one_of_le₀ hLd_le (by positivity)
        calc ((coreCells P w L).card : ℝ) * C_exc * (((2 * (L : ℝ)) ^ d)⁻¹)
            ≤ ((2 * C_box) ^ d * (L : ℝ) ^ d) * C_exc * (((2 * (L : ℝ)) ^ d)⁻¹) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hcard_core_le hC_exc_nn) (by positivity)
          _ = ((2 * C_box) ^ d * C_exc) * ((L : ℝ) ^ d * (((2 * (L : ℝ)) ^ d)⁻¹)) := by ring
          _ ≤ ((2 * C_box) ^ d * C_exc) * 1 :=
              mul_le_mul_of_nonneg_left hprod1 (by positivity)
          _ = (2 * C_box) ^ d * C_exc := mul_one _
      have hbig_ge1 : (1 : ℝ) ≤
          (L : ℝ) ^ (d - 1) * (U + Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ)) := by
        have hpow_ge1 : (1 : ℝ) ≤ (L : ℝ) ^ (d - 1) := one_le_pow₀ hL_ge1
        have hUlog_ge1 : (1 : ℝ) ≤ U + Real.log (2 * (L : ℝ)) := by linarith
        exact one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hpow_ge1 hUlog_ge1) hlog2L_ge1
      calc ((coreCells P w L).card : ℝ) * C_exc * (((2 * (L : ℝ)) ^ d)⁻¹)
          ≤ (2 * C_box) ^ d * C_exc + 1 := by linarith
        _ ≤ ((2 * C_box) ^ d * C_exc + 1) *
              ((L : ℝ) ^ (d - 1) * (U + Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ))) :=
            le_mul_of_one_le_right (by positivity) hbig_ge1
        _ = ((2 * C_box) ^ d * C_exc + 1) * (L : ℝ) ^ (d - 1) *
              (U + Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ)) := by ring
    dsimp only [D]
    rw [hsubTilt_eq]
    rw [hronkin_sum] at hmain
    have hsum_err :
        (C_rank * C_Q) * (L : ℝ) ^ (d - 1) *
          (U + Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ)) +
        ((2 * C_box) ^ d * C_exc + 1) * (L : ℝ) ^ (d - 1) *
          (U + Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ)) =
        C_vol * (L : ℝ) ^ (d - 1) *
          (U + Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ)) := by
      rw [hC_vol_def]; ring
    linarith

/-- Periodic twisted block-Toeplitz operator on a cube `(Fin d → Fin m')` of side `m'`, with
real frequency twist `α : Fin d → ℝ` placed in the seam gauge (phases only on wrap-around edges
so the interior block on `A_L` is the exact tilted matrix; Section 3). -/
def twistedPeriodicMatrix {d b : ℕ} (H : Symbol d b) (E : ℂ) (m' : ℕ)
    (u α : Fin d → ℝ) :
    Matrix ((Fin d → Fin m') × Fin b) ((Fin d → Fin m') × Fin b) ℂ :=
  Matrix.of fun p q =>
    (∑ k ∈ H.support,
      if ∀ j : Fin d, (((p.1 j : ℤ) - (q.1 j : ℤ) - k j) : ℤ) % (m' : ℤ) = 0 then
        let wrap : Fin d → ℤ := fun i => ((p.1 i : ℤ) - (q.1 i : ℤ) - k i) / (m' : ℤ)
        Complex.exp (∑ j : Fin d,
          (((k j : ℤ) : ℂ) * (u j : ℂ) + Complex.I * ((wrap j : ℤ) : ℂ) * (α j : ℂ))) * H k p.2 q.2
      else 0) - (if p = q then E else 0)

private lemma extCells_dyadic_bdry_tube_le {d : ℕ} (hd : 2 ≤ d)
    (P : RadialProfile d) (w : ℕ → ℝ)
    (hw : w = defaultCollarWidth d ∨ (d = 2 ∧ w = planarCollarWidth))
    {L m' K : ℕ} (hL : 2 ≤ L) (shift : Fin d → ℤ)
    {C_box : ℝ} (_hC_box_nn : 0 ≤ C_box) (h2K_le : ((2 ^ K : ℕ) : ℝ) ≤ C_box * (L : ℝ))
    (extCells : Finset (Fin d → ℤ))
    (hext_def : extCells =
      (Fintype.piFinset fun _ : Fin d => Finset.Ico (0 : ℤ) (m' : ℤ)) \
        ((coreCells P w L).image (fun x => x + shift)))
    {l : ℕ} (hl_le : l ≤ K) (P_set : Finset (Fin d → ℕ))
    (hP_set : ∀ pIdx ∈ P_set,
      (∀ j : Fin d, pIdx j < 2 ^ (K - l)) ∧
      ((dyadicCube ((2 ^ K : ℕ) : ℤ) (l + 1) pIdx ∩ extCells).Nonempty) ∧
      ¬ (dyadicCube ((2 ^ K : ℕ) : ℤ) (l + 1) pIdx ⊆ extCells)) :
    (((P_set.biUnion (dyadicCube ((2 ^ K : ℕ) : ℤ) (l + 1))).card : ℕ) : ℝ) ≤
      (((2 * (d : ℝ) * (2 * profileLipConst P + 2) ^ d *
          ((2 + 8 * profileLipConst P * C_box) ^ (d - 1)) * (2 * profileLipConst P)) +
        (2 * (d : ℝ) * (2 * (d : ℝ) + 2) * ((2 * C_box + 1) ^ (d - 1)))) *
        (L : ℝ) ^ (d - 1)) * ((2 ^ (l + 1) : ℕ) : ℝ) := by
  classical
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hCF1, _, _, _, hFinvLip⟩ := profileLipConst_props P
  obtain ⟨hw1, hwL⟩ := collarWidth_bounds hd hw (by omega : 1 ≤ L)
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by
    have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  let CF := profileLipConst P
  let o : ℤ := ((2 ^ K : ℕ) : ℤ)
  let s' : ℝ := ((2 ^ (l + 1) : ℕ) : ℝ)
  have hs'_ge1 : 1 ≤ s' := Nat.one_le_cast.mpr (Nat.one_le_pow _ 2 (by norm_num))
  have hs'_le : s' ≤ 2 * C_box * (L : ℝ) := by
    have h1 : 2 ^ (l + 1) ≤ 2 * 2 ^ K := by
      rw [pow_succ']
      exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) hl_le)
    have h2 : s' ≤ 2 * ((2 ^ K : ℕ) : ℝ) := by
      have hr := Nat.cast_le (α := ℝ).mpr h1
      simpa [s'] using hr
    linarith
  let boxCells : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun _ : Fin d => Finset.Ico (0 : ℤ) (m' : ℤ)
  let A_shifted : Finset (Fin d → ℤ) := (coreCells P w L).image (fun x => x + shift)
  have hext_eq : extCells = boxCells \ A_shifted := hext_def
  let P_inA := P_set.filter (fun pIdx =>
    (dyadicCube o (l + 1) pIdx ∩ A_shifted).Nonempty)
  let P_outBox := P_set.filter (fun pIdx =>
    ¬ (dyadicCube o (l + 1) pIdx ⊆ boxCells))
  have hU_sub : P_set.biUnion (dyadicCube o (l + 1)) ⊆
      (P_inA.biUnion (dyadicCube o (l + 1))) ∪
      (P_outBox.biUnion (dyadicCube o (l + 1))) := by
    intro z hz
    rw [Finset.mem_biUnion] at hz
    obtain ⟨pIdx, hpIdx, hzp⟩ := hz
    obtain ⟨_, _, hnot_sub⟩ := hP_set pIdx hpIdx
    obtain ⟨y, hy_cube, hy_not_ext⟩ := Finset.not_subset.mp hnot_sub
    rw [hext_eq] at hy_not_ext
    rw [Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion]
    by_cases hy_box : y ∈ boxCells
    · have hyA : y ∈ A_shifted := by
        by_contra hnotA
        exact hy_not_ext (Finset.mem_sdiff.mpr ⟨hy_box, hnotA⟩)
      exact Or.inl ⟨pIdx, Finset.mem_filter.mpr ⟨hpIdx, ⟨y, Finset.mem_inter.mpr ⟨hy_cube, hyA⟩⟩⟩, hzp⟩
    · exact Or.inr ⟨pIdx, Finset.mem_filter.mpr ⟨hpIdx, fun hsub => hy_box (hsub hy_cube)⟩, hzp⟩
  have hP_inA_bound :
      (((P_inA.biUnion (dyadicCube o (l + 1))).card : ℕ) : ℝ) ≤
        (2 * (d : ℝ) * (2 * CF + 2) ^ d *
          ((2 + 8 * CF * C_box) ^ (d - 1)) * (2 * CF)) * (L : ℝ) ^ (d - 1) * s' := by
    let v_shift : Fin d → ℝ := siteToReal shift + (L : ℝ) • P.c
    let R_out : ℝ := ((L : ℝ) - w L) + CF * s'
    let h_th : ℝ := 2 * CF * s'
    have hR_out_nn : 0 ≤ R_out := by
      have : 0 ≤ (L : ℝ) - w L := by linarith
      have : 0 ≤ CF * s' := by positivity
      dsimp only [R_out]; linarith
    have hh_th_ge1 : 1 ≤ h_th := by dsimp only [h_th]; nlinarith
    have hshell : ∀ z ∈ P_inA.biUnion (dyadicCube o (l + 1)),
        R_out - h_th ≤ ‖radialMapInv P.ρ (siteToReal z - v_shift)‖ ∧
        ‖radialMapInv P.ρ (siteToReal z - v_shift)‖ ≤ R_out := by
      intro z hz
      rw [Finset.mem_biUnion] at hz
      obtain ⟨pIdx, hp_inA, hzp⟩ := hz
      obtain ⟨hpIdx, ⟨y₁, hy₁_inter⟩⟩ := Finset.mem_filter.mp hp_inA
      obtain ⟨hy₁_cube, hy₁_A⟩ := Finset.mem_inter.mp hy₁_inter
      obtain ⟨_, ⟨y₂, hy₂_inter⟩, _⟩ := hP_set pIdx hpIdx
      obtain ⟨hy₂_cube, hy₂_ext⟩ := Finset.mem_inter.mp hy₂_inter
      rw [hext_eq] at hy₂_ext
      have hy₂_notA : y₂ ∉ A_shifted := (Finset.mem_sdiff.mp hy₂_ext).2
      have hy₁_core : y₁ - shift ∈ coreCells P w L := by
        rw [Finset.mem_image] at hy₁_A
        obtain ⟨x, hx, hxy⟩ := hy₁_A
        have : y₁ - shift = x := by
          ext j; have := congrFun hxy j; simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
          linarith
        rwa [this]
      have hy₂_not_core : y₂ - shift ∉ coreCells P w L := by
        intro hcore
        apply hy₂_notA
        rw [Finset.mem_image]
        refine ⟨y₂ - shift, hcore, ?_⟩
        ext j; simp
      have hsite_sub : ∀ w' : Fin d → ℤ,
          siteToReal (w' - shift) - (L : ℝ) • P.c = siteToReal w' - v_shift := by
        intro w'
        ext j; simp [siteToReal, v_shift]; ring
      have hg_y₁ : ‖radialMapInv P.ρ (siteToReal y₁ - v_shift)‖ < (L : ℝ) - w L := by
        rw [← hsite_sub y₁]
        exact (mem_coreCells_iff P (by linarith) (y₁ - shift)).mp hy₁_core
      have hg_y₂ : (L : ℝ) - w L ≤ ‖radialMapInv P.ρ (siteToReal y₂ - v_shift)‖ := by
        rw [← hsite_sub y₂]
        exact not_lt.mp fun hlt =>
          hy₂_not_core ((mem_coreCells_iff P (by linarith) (y₂ - shift)).mpr hlt)
      have hdist_cube : ∀ y ∈ dyadicCube o (l + 1) pIdx,
          ‖siteToReal z - siteToReal y‖ ≤ s' := by
        intro y hy
        rw [pi_norm_le_iff_of_nonneg (by linarith)]
        intro j
        simp only [dyadicCube, Fintype.mem_piFinset, Finset.mem_Ico] at hzp hy
        obtain ⟨hz1, hz2⟩ := hzp j
        obtain ⟨hy1, hy2⟩ := hy j
        change |(z j : ℝ) - (y j : ℝ)| ≤ ((2 ^ (l + 1) : ℕ) : ℝ)
        exact real_sub_abs_le_nat (by linarith) (by linarith)
      have hlip1 : ‖radialMapInv P.ρ (siteToReal z - v_shift)‖ -
          ‖radialMapInv P.ρ (siteToReal y₁ - v_shift)‖ ≤ CF * s' := by
        have hsub : (siteToReal z - v_shift) - (siteToReal y₁ - v_shift) =
            siteToReal z - siteToReal y₁ := by abel
        calc _ ≤ ‖radialMapInv P.ρ (siteToReal z - v_shift) -
                  radialMapInv P.ρ (siteToReal y₁ - v_shift)‖ := norm_sub_norm_le _ _
          _ ≤ CF * ‖siteToReal z - siteToReal y₁‖ := by rw [← hsub]; exact hFinvLip _ _
          _ ≤ CF * s' := mul_le_mul_of_nonneg_left (hdist_cube y₁ hy₁_cube) (by linarith)
      have hlip2 : ‖radialMapInv P.ρ (siteToReal y₂ - v_shift)‖ -
          ‖radialMapInv P.ρ (siteToReal z - v_shift)‖ ≤ CF * s' := by
        have hsub : (siteToReal y₂ - v_shift) - (siteToReal z - v_shift) =
            -(siteToReal z - siteToReal y₂) := by abel
        calc _ ≤ ‖radialMapInv P.ρ (siteToReal y₂ - v_shift) -
                  radialMapInv P.ρ (siteToReal z - v_shift)‖ := norm_sub_norm_le _ _
          _ ≤ CF * ‖siteToReal z - siteToReal y₂‖ := by
              have := hFinvLip (siteToReal y₂ - v_shift) (siteToReal z - v_shift)
              rwa [hsub, norm_neg] at this
          _ ≤ CF * s' := mul_le_mul_of_nonneg_left (hdist_cube y₂ hy₂_cube) (by linarith)
      exact ⟨by dsimp [R_out, h_th]; linarith, by dsimp [R_out]; linarith⟩
    have hcard := card_radialShell_le hd1 P v_shift hR_out_nn hh_th_ge1 _ hshell
    have h2R_le : 2 * R_out + h_th ≤ (2 + 8 * CF * C_box) * (L : ℝ) := by
      dsimp only [R_out, h_th]
      have : 4 * CF * s' ≤ 8 * CF * C_box * (L : ℝ) := by nlinarith
      linarith
    calc (((P_inA.biUnion (dyadicCube o (l + 1))).card : ℕ) : ℝ)
        ≤ 2 * (d : ℝ) * (2 * CF + 2) ^ d * (2 * R_out + h_th) ^ (d - 1) * h_th := hcard
      _ ≤ 2 * (d : ℝ) * (2 * CF + 2) ^ d *
            (((2 + 8 * CF * C_box) * (L : ℝ)) ^ (d - 1)) * (2 * CF * s') := by gcongr
      _ = (2 * (d : ℝ) * (2 * CF + 2) ^ d *
            ((2 + 8 * CF * C_box) ^ (d - 1)) * (2 * CF)) * (L : ℝ) ^ (d - 1) * s' := by
          rw [mul_pow]; ring
  have hP_outBox_bound :
      (((P_outBox.biUnion (dyadicCube o (l + 1))).card : ℕ) : ℝ) ≤
        (2 * (d : ℝ) * (2 * (d : ℝ) + 2) * ((2 * C_box + 1) ^ (d - 1))) *
          (L : ℝ) ^ (d - 1) * s' := by
    let ambBox : Finset (Fin d → ℤ) :=
      Fintype.piFinset fun _ : Fin d => Finset.Icc (-o) o
    let coordVec : Fin d → (Fin d → ℝ) := fun j₀ j => if j = j₀ then 1 else 0
    have hcoord_unit : ∀ j₀ : Fin d, euclidNorm (coordVec j₀) = 1 := by
      intro j₀
      simp only [euclidNorm, coordVec]
      have : (∑ i : Fin d, (if i = j₀ then (1 : ℝ) else 0) ^ 2) = 1 := by
        rw [Finset.sum_eq_single j₀]
        · simp
        · intro i _ hi; simp [hi]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [this, Real.sqrt_one]
    have hcoord_dot : ∀ (j₀ : Fin d) (z : Fin d → ℤ),
        euclidDot (coordVec j₀) (siteToReal z) = (z j₀ : ℝ) := by
      intro j₀ z
      simp only [euclidDot, coordVec, siteToReal]
      rw [Finset.sum_eq_single j₀]
      · simp
      · intro i _ hi; simp [hi]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    let faceSlab : Fin d → Bool → Finset (Fin d → ℤ) := fun j₀ side_b =>
      ambBox.filter (fun z =>
        |euclidDot (coordVec j₀) (siteToReal z) - (if side_b then (0 : ℝ) else (m' : ℝ))| ≤ s')
    have hout_sub : P_outBox.biUnion (dyadicCube o (l + 1)) ⊆
        Finset.univ.biUnion (fun j₀ : Fin d => Finset.univ.biUnion (fun side_b : Bool =>
          faceSlab j₀ side_b)) := by
      intro z hz
      rw [Finset.mem_biUnion] at hz
      obtain ⟨pIdx, hp_out, hzp⟩ := hz
      obtain ⟨hpIdx, hnot_box⟩ := Finset.mem_filter.mp hp_out
      obtain ⟨hp_idx_lt, ⟨x₁, hx₁_inter⟩, _⟩ := hP_set pIdx hpIdx
      have hx₁_cube := (Finset.mem_inter.mp hx₁_inter).1
      have hx₁_ext := (Finset.mem_inter.mp hx₁_inter).2
      rw [hext_eq] at hx₁_ext
      have hx₁_box := (Finset.mem_sdiff.mp hx₁_ext).1
      obtain ⟨y₂, hy₂_cube, hy₂_not_box⟩ := Finset.not_subset.mp hnot_box
      have hz_amb : z ∈ ambBox := by
        simp only [ambBox, Fintype.mem_piFinset, Finset.mem_Icc]
        intro j
        simp only [dyadicCube, Fintype.mem_piFinset, Finset.mem_Ico] at hzp
        obtain ⟨hzlo, hzhi⟩ := hzp j
        have hlo' : -o ≤ z j := by
          have : (0 : ℤ) ≤ ((pIdx j * 2 ^ (l + 1) : ℕ) : ℤ) := Int.natCast_nonneg _
          linarith
        have hhi_nat : (pIdx j + 1) * 2 ^ (l + 1) ≤ 2 ^ (K + 1) := by
          have h1 : pIdx j + 1 ≤ 2 ^ (K - l) := Nat.succ_le_of_lt (hp_idx_lt j)
          have h2 : 2 ^ (K + 1) = 2 ^ (K - l) * 2 ^ (l + 1) := by
            rw [← pow_add]; congr 1; omega
          rw [h2]; exact Nat.mul_le_mul_right _ h1
        have hhi_z : -o + ((pIdx j * 2 ^ (l + 1) : ℕ) : ℤ) + ((2 ^ (l + 1) : ℕ) : ℤ) ≤ o := by
          have hhi_nat' : pIdx j * 2 ^ (l + 1) + 2 ^ (l + 1) ≤ 2 ^ K + 2 ^ K := by
            rw [add_mul, one_mul, pow_succ 2 K] at hhi_nat
            linarith
          have h1 := Int.ofNat_le.mpr hhi_nat'
          rw [Nat.cast_add, Nat.cast_add] at h1
          dsimp only [o]
          linarith
        exact ⟨hlo', le_of_lt (lt_of_lt_of_le hzhi hhi_z)⟩
      have hex_j₀ : ∃ j₀ : Fin d, y₂ j₀ < 0 ∨ (m' : ℤ) ≤ y₂ j₀ := by
        by_contra hall
        push Not at hall
        apply hy₂_not_box
        simp only [boxCells, Fintype.mem_piFinset, Finset.mem_Ico]
        exact fun j => hall j
      obtain ⟨j₀, hj₀_out⟩ := hex_j₀
      simp only [boxCells, Fintype.mem_piFinset, Finset.mem_Ico] at hx₁_box
      obtain ⟨hx₁_lo, hx₁_hi⟩ := hx₁_box j₀
      simp only [dyadicCube, Fintype.mem_piFinset, Finset.mem_Ico] at hzp hx₁_cube hy₂_cube
      obtain ⟨hz1, hz2⟩ := hzp j₀
      obtain ⟨hx1_1, hx1_2⟩ := hx₁_cube j₀
      obtain ⟨hy2_1, hy2_2⟩ := hy₂_cube j₀
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      rcases hj₀_out with hy_neg | hy_ge
      · refine ⟨j₀, true, Finset.mem_filter.mpr ⟨hz_amb, ?_⟩⟩
        rw [hcoord_dot j₀ z]
        simp only [↓reduceIte, sub_zero]
        simpa [s'] using real_sub_abs_le_nat (a := z j₀) (b := 0) (n := 2 ^ (l + 1))
          (by linarith) (by linarith)
      · refine ⟨j₀, false, Finset.mem_filter.mpr ⟨hz_amb, ?_⟩⟩
        rw [hcoord_dot j₀ z]
        simp only [Bool.false_eq_true, ↓reduceIte]
        simpa [s'] using real_sub_abs_le_nat (a := z j₀) (b := (m' : ℤ)) (n := 2 ^ (l + 1))
          (by linarith) (by linarith)
    have hcard_out : (P_outBox.biUnion (dyadicCube o (l + 1))).card ≤
        ∑ j₀ : Fin d, ∑ side_b : Bool, (faceSlab j₀ side_b).card := by
      refine le_trans (Finset.card_le_card hout_sub) ?_
      refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun j₀ _ => ?_)
      exact Finset.card_biUnion_le
    have hcast_out : (((P_outBox.biUnion (dyadicCube o (l + 1))).card : ℕ) : ℝ) ≤
        ∑ j₀ : Fin d, ∑ side_b : Bool, ((faceSlab j₀ side_b).card : ℝ) := by
      have := Nat.cast_le (α := ℝ).mpr hcard_out
      simpa using this
    have hbox1 : 2 * (o : ℝ) + 1 ≤ (2 * C_box + 1) * (L : ℝ) := by
      have ho_eq : (o : ℝ) = ((2 ^ K : ℕ) : ℝ) := by simp [o]
      rw [ho_eq]; nlinarith
    calc (((P_outBox.biUnion (dyadicCube o (l + 1))).card : ℕ) : ℝ)
        ≤ ∑ j₀ : Fin d, ∑ side_b : Bool, ((faceSlab j₀ side_b).card : ℝ) := hcast_out
      _ ≤ ∑ _j₀ : Fin d, ∑ _side_b : Bool,
            (2 * (d : ℝ) + 2) * (2 * (o : ℝ) + 1) ^ (d - 1) * s' := by
          refine Finset.sum_le_sum fun j₀ _ => Finset.sum_le_sum fun side_b _ => ?_
          refine card_hyperplaneSlab_le hd1 (coordVec j₀) (hcoord_unit j₀)
            (if side_b then (0 : ℝ) else (m' : ℝ)) (Int.natCast_nonneg _) hs'_ge1
            (faceSlab j₀ side_b) ?_ ?_
          · intro z hz j
            have hz_amb := (Finset.mem_filter.mp hz).1
            simp only [ambBox, Fintype.mem_piFinset, Finset.mem_Icc] at hz_amb
            exact hz_amb j
          · intro z hz
            exact (Finset.mem_filter.mp hz).2
      _ ≤ ∑ _j₀ : Fin d, ∑ _side_b : Bool,
            (2 * (d : ℝ) + 2) * (((2 * C_box + 1) * (L : ℝ)) ^ (d - 1)) * s' := by
          refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => ?_
          have ho_nn : 0 ≤ 2 * (o : ℝ) + 1 := by dsimp [o]; positivity
          gcongr
      _ = (2 * (d : ℝ) * (2 * (d : ℝ) + 2) * ((2 * C_box + 1) ^ (d - 1))) *
            (L : ℝ) ^ (d - 1) * s' := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, mul_pow]
          ring
  have hunion_nat : (P_set.biUnion (dyadicCube o (l + 1))).card ≤
      (P_inA.biUnion (dyadicCube o (l + 1))).card +
      (P_outBox.biUnion (dyadicCube o (l + 1))).card :=
    le_trans (Finset.card_le_card hU_sub) (Finset.card_union_le _ _)
  have hunion_r : (((P_set.biUnion (dyadicCube o (l + 1))).card : ℕ) : ℝ) ≤
      (((P_inA.biUnion (dyadicCube o (l + 1))).card : ℕ) : ℝ) +
      (((P_outBox.biUnion (dyadicCube o (l + 1))).card : ℕ) : ℝ) := by
    have := Nat.cast_le (α := ℝ).mpr hunion_nat
    simpa using this
  calc (((P_set.biUnion (dyadicCube o (l + 1))).card : ℕ) : ℝ)
      ≤ (2 * (d : ℝ) * (2 * CF + 2) ^ d *
          ((2 + 8 * CF * C_box) ^ (d - 1)) * (2 * CF)) * (L : ℝ) ^ (d - 1) * s' +
        (2 * (d : ℝ) * (2 * (d : ℝ) + 2) * ((2 * C_box + 1) ^ (d - 1))) *
          (L : ℝ) ^ (d - 1) * s' :=
        le_trans hunion_r (add_le_add hP_inA_bound hP_outBox_bound)
    _ = (((2 * (d : ℝ) * (2 * CF + 2) ^ d *
            ((2 + 8 * CF * C_box) ^ (d - 1)) * (2 * CF)) +
          (2 * (d : ℝ) * (2 * (d : ℝ) + 2) * ((2 * C_box + 1) ^ (d - 1)))) *
          (L : ℝ) ^ (d - 1)) * s' := by ring

private lemma exterior_periodicMatrix_op_and_interior {d b : ℕ}
    (H : Symbol d b) (E : ℂ) {m' : ℕ} (hm'_pos : 0 < m')
    {U : ℝ} (hU : 1 ≤ U) (u α : Fin d → ℝ) (hu : euclidNorm u ≤ U)
    (extCells : Finset (Fin d → ℤ))
    (hext_box : ∀ z ∈ extCells, ∀ j : Fin d, 0 ≤ z j ∧ z j < (m' : ℤ))
    (fEmb : Orbital extCells b → (Fin d → Fin m') × Fin b)
    (hfEmb_inj : Function.Injective fEmb)
    (hfEmb_coord : ∀ (p : Orbital extCells b) (j : Fin d), (((fEmb p).1 j : ℕ) : ℤ) = p.1.1 j)
    (hfEmb_orb : ∀ p : Orbital extCells b, (fEmb p).2 = p.2)
    {M_cubes : ℕ} (base : Fin M_cubes → (Fin d → ℤ))
    (side : Fin M_cubes → ℕ) (gradVal : Fin M_cubes → (Fin d → ℝ))
    (hside : ∀ r : Fin M_cubes, 1 ≤ side r)
    (hpart : (Finset.univ.biUnion fun r : Fin M_cubes =>
      Fintype.piFinset fun j : Fin d => Finset.Ico (base r j) (base r j + ((side r : ℕ) : ℤ))) =
      extCells)
    (hgrad_zero : ∀ r : Fin M_cubes, gradVal r = 0) :
    let M_big : Matrix (Orbital extCells b) (Orbital extCells b) ℂ :=
      (periodicCubeMatrix H E m' u α).submatrix fEmb fEmb
    (∀ p : Orbital extCells b,
      ∑ q : Orbital extCells b, ‖M_big p q‖ ≤ symbolOpBound H E (U + 2)) ∧
    (∀ q : Orbital extCells b,
      ∑ p : Orbital extCells b, ‖M_big p q‖ ≤ symbolOpBound H E (U + 2)) ∧
    (∀ (r : Fin M_cubes) (p : Orbital extCells b),
      p.1.1 ∈ (Fintype.piFinset fun j : Fin d =>
        Finset.Ico (base r j) (base r j + ((side r : ℕ) : ℤ))) →
      (∀ j : Fin d, base r j + (symbolRange H : ℤ) ≤ p.1.1 j ∧
        p.1.1 j + (symbolRange H : ℤ) ≤ base r j + ((side r : ℕ) : ℤ)) →
      ∀ q : Orbital extCells b,
        M_big p q =
          if maxDistInt p.1.1 q.1.1 < symbolRange H then
            Complex.exp (∑ j : Fin d,
              (((p.1.1 j - q.1.1 j : ℤ) : ℂ) * ((u j + gradVal r j : ℝ) : ℂ))) *
              H (p.1.1 - q.1.1) p.2 q.2 - (if p = q then E else 0)
          else 0) := by
  dsimp only
  let T_big := periodicCubeMatrix H E m' u α
  have hu_coord : ∀ j : Fin d, |u j| ≤ U + 2 := fun j =>
    le_trans (pi_norm_le_euclidNorm u j) (by linarith)
  have hT_rc := periodicCubeMatrix_row_col_sum_le H E hm'_pos u α (by linarith) hu_coord
  refine ⟨?_, ?_, ?_⟩
  · intro p
    calc ∑ q : Orbital extCells b, ‖T_big (fEmb p) (fEmb q)‖
        = ∑ q' ∈ Finset.univ.image fEmb, ‖T_big (fEmb p) q'‖ :=
          (Finset.sum_image (f := fun q' => ‖T_big (fEmb p) q'‖) (s := Finset.univ)
            fun _ _ _ _ h => hfEmb_inj h).symm
      _ ≤ ∑ q' : (Fin d → Fin m') × Fin b, ‖T_big (fEmb p) q'‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => norm_nonneg _)
      _ ≤ symbolOpBound H E (U + 2) := hT_rc.1 _
  · intro q
    calc ∑ p : Orbital extCells b, ‖T_big (fEmb p) (fEmb q)‖
        = ∑ p' ∈ Finset.univ.image fEmb, ‖T_big p' (fEmb q)‖ :=
          (Finset.sum_image (f := fun p' => ‖T_big p' (fEmb q)‖) (s := Finset.univ)
            fun _ _ _ _ h => hfEmb_inj h).symm
      _ ≤ ∑ p' : (Fin d → Fin m') × Fin b, ‖T_big p' (fEmb q)‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => norm_nonneg _)
      _ ≤ symbolOpBound H E (U + 2) := hT_rc.2 _
  · intro r p hp_cube hp_int q
    rw [hgrad_zero r]
    have hbase_bounds : ∀ j : Fin d, 0 ≤ base r j ∧
        base r j + ((side r : ℕ) : ℤ) ≤ (m' : ℤ) := by
      intro j
      have hbase_in : base r ∈ extCells := by
        rw [← hpart, Finset.mem_biUnion]
        refine ⟨r, Finset.mem_univ r, ?_⟩
        simp only [Fintype.mem_piFinset, Finset.mem_Ico]
        intro i; have := hside r; exact ⟨le_rfl, by omega⟩
      have htop_in : (fun i => base r i + ((side r : ℕ) : ℤ) - 1) ∈ extCells := by
        rw [← hpart, Finset.mem_biUnion]
        refine ⟨r, Finset.mem_univ r, ?_⟩
        simp only [Fintype.mem_piFinset, Finset.mem_Ico]
        intro i; have := hside r; exact ⟨by omega, by omega⟩
      obtain ⟨h1, _⟩ := hext_box _ hbase_in j
      obtain ⟨_, h2⟩ := hext_box _ htop_in j
      exact ⟨h1, by omega⟩
    have hk_mod_iff : ∀ k ∈ H.support,
        ((∀ j : Fin d,
          ((((fEmb p).1 j : ℤ) - ((fEmb q).1 j : ℤ) - k j) : ℤ) % (m' : ℤ) = 0) ↔
          k = p.1.1 - q.1.1) := by
      intro k hk
      constructor
      · intro hmod
        ext j
        have hj := hmod j
        rw [hfEmb_coord p j, hfEmb_coord q j] at hj
        have hkj_lt : (k j).natAbs < symbolRange H := support_coord_lt_symbolRange H hk j
        have hkj_bd : -(symbolRange H : ℤ) < k j ∧ k j < (symbolRange H : ℤ) := by omega
        obtain ⟨hplo, hphi⟩ := hp_int j
        obtain ⟨hblo, hbhi⟩ := hbase_bounds j
        obtain ⟨hqlo, hqhi⟩ := hext_box q.1.1 q.1.2 j
        have hsmall : -((m' : ℤ) - 1) ≤ p.1.1 j - q.1.1 j - k j ∧
            p.1.1 j - q.1.1 j - k j ≤ (m' : ℤ) - 1 := ⟨by linarith, by linarith⟩
        obtain ⟨m_div, hm_div⟩ := Int.dvd_of_emod_eq_zero hj
        have hm0 : m_div = 0 := by nlinarith
        rw [hm0, mul_zero] at hm_div
        simp only [Pi.sub_apply]; linarith
      · rintro rfl j
        rw [hfEmb_coord p j, hfEmb_coord q j, Pi.sub_apply]
        have : p.1.1 j - q.1.1 j - (p.1.1 j - q.1.1 j) = 0 := by ring
        rw [this, Int.zero_emod]
    simp only [Matrix.submatrix_apply, periodicCubeMatrix, Matrix.of_apply,
      hfEmb_inj.eq_iff, hfEmb_orb p, hfEmb_orb q, Pi.zero_apply, add_zero]
    by_cases hdist : maxDistInt p.1.1 q.1.1 < symbolRange H
    · simp only [hdist, ↓reduceIte]
      congr 1
      by_cases hsupp : p.1.1 - q.1.1 ∈ H.support
      · rw [Finset.sum_eq_single (p.1.1 - q.1.1)]
        · rw [ite_eq_left_iff.mpr fun hnot =>
            absurd ((hk_mod_iff _ hsupp).mpr rfl) hnot]
          have hwrap0 : ∀ i : Fin d,
              (((fEmb p).1 i : ℤ) - ((fEmb q).1 i : ℤ) - (p.1.1 - q.1.1) i) /
                (m' : ℤ) = 0 := by
            intro i
            rw [hfEmb_coord p i, hfEmb_coord q i, Pi.sub_apply]
            have : p.1.1 i - q.1.1 i - (p.1.1 i - q.1.1 i) = 0 := by ring
            rw [this, Int.zero_ediv]
          congr 1
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hwrap0 j]
          simp [Pi.sub_apply]
        · intro k hk hne
          exact ite_eq_right_iff.mpr fun hmod => absurd ((hk_mod_iff k hk).mp hmod) hne
        · intro hnot; exact absurd hsupp hnot
      · have hH0 : H (p.1.1 - q.1.1) = 0 := Finsupp.notMem_support_iff.mp hsupp
        rw [hH0, Matrix.zero_apply, mul_zero]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hne : k ≠ p.1.1 - q.1.1 := fun heq => hsupp (heq ▸ hk)
        exact ite_eq_right_iff.mpr fun hmod => absurd ((hk_mod_iff k hk).mp hmod) hne
    · simp only [hdist, ↓reduceIte]
      have hne_pq : p ≠ q := by
        intro hpq; subst hpq
        have : maxDistInt p.1.1 p.1.1 = 0 := by simp [maxDistInt]
        have := symbolRange_pos H
        omega
      simp only [hne_pq, ↓reduceIte, sub_zero]
      refine Finset.sum_eq_zero fun k hk => ?_
      refine ite_eq_right_iff.mpr fun hmod => ?_
      have hk_eq := (hk_mod_iff k hk).mp hmod
      exact False.elim (hdist (support_maxDistInt_lt_symbolRange H (hk_eq ▸ hk)))

private lemma exterior_nonempty_minor_log_det_le {d b : ℕ} (hd : 2 ≤ d) (hb : 1 ≤ b)
    (H : Symbol d b) (E : ℂ)
    {C_tail β_exp : ℝ} (hC_tail : 0 < C_tail) (hβ_exp : 0 < β_exp)
    (htail : ∀ (u : Fin d → ℝ) (s : ℝ), 0 < s → s ≤ 1 →
      torusProbMeasure d {θ : Fin d → ℝ | ‖charPolySymbol H E u θ‖ < s} ≤
        ENNReal.ofReal (C_tail * s ^ β_exp))
    (hint : ∀ u : Fin d → ℝ,
      Integrable (fun θ => Real.log ‖charPolySymbol H E u θ‖) (torusProbMeasure d))
    (P : RadialProfile d) (w : ℕ → ℝ)
    (hw : w = defaultCollarWidth d ∨ (d = 2 ∧ w = planarCollarWidth))
    (C1 C_side C1' C_box C_bdry C_K C_surf C_rank C_vol : ℝ)
    (hC_side_ge1 : 1 ≤ C_side)
    (hC1'_def : C1' = max 1 C1)
    (hC_box_def : C_box = 4 * (C_side + 1)) (hC_box_ge4 : 4 ≤ C_box)
    (hC_bdry_def : C_bdry =
      (2 * (d : ℝ) * (2 * profileLipConst P + 2) ^ d *
        ((2 + 8 * profileLipConst P * C_box) ^ (d - 1)) * (2 * profileLipConst P)) +
      (2 * (d : ℝ) * (2 * (d : ℝ) + 2) * ((2 * C_box + 1) ^ (d - 1))))
    (hC_bdry_nn : 0 ≤ C_bdry)
    (hC_K_def : C_K = (Real.log (2 * C_box) + 2) / Real.log 2 + 2)
    (hC_surf_def : C_surf = (2 * C_box) ^ (d - 1) + C_K * ((2 : ℝ) ^ d) * C_bdry)
    (hC_rank_def : C_rank =
      (1 + (((2 * symbolRange H + 1) ^ d * b : ℕ) : ℝ)) * C1' +
        (((2 * d * symbolRange H * b : ℕ) : ℝ)) * C_surf)
    (hC_vol_def : C_vol =
      C_rank *
        (((b : ℝ) + 1) * (Real.log (symbolBaseConst H E) + 3 * (d : ℝ) * (symbolRange H : ℝ) + 1) +
          1 + (d : ℝ) / β_exp) +
      (C_side ^ d) * (C_tail * (2 : ℝ) ^ β_exp / (1 - ((2 : ℝ) ^ β_exp)⁻¹)) + 1)
    {L m' : ℕ} (hL : 2 ≤ L) (hm'_pos : 0 < m') (hm'_le_side : (m' : ℝ) ≤ C_side * (L : ℝ))
    (shift : Fin d → ℤ)
    {U : ℝ} (hU : 1 ≤ U) (u α : Fin d → ℝ) (hu : euclidNorm u ≤ U)
    (extCells : Finset (Fin d → ℤ))
    (hextCells_def : extCells =
      (Fintype.piFinset fun _ : Fin d => Finset.Ico (0 : ℤ) (m' : ℤ)) \
        (coreCells P w L).image (fun x => x + shift))
    (hextCells_card : extCells.card = m' ^ d - (coreCells P w L).card)
    (extBox : Finset ((Fin d → Fin m') × Fin b))
    (eExt : Orbital extCells b ≃ {q // q ∈ extBox})
    (heExt_coord : ∀ (p : Orbital extCells b) (j : Fin d),
      ((((eExt p).1).1 j : ℕ) : ℤ) = p.1.1 j)
    (heExt_orb : ∀ p : Orbital extCells b, ((eExt p).1).2 = p.2)
    (HR HC : Finset ((Fin d → Fin m') × Fin b))
    (hHR_sub : HR ⊆ extBox) (hHC_sub : HC ⊆ extBox) (hcard_H : HR.card = HC.card)
    (hHR_le : (HR.card : ℝ) ≤ C1 * (L : ℝ) ^ (d - 1))
    {k : ℕ} (eR : Fin k ≃ {x // x ∈ extBox \ HR}) (eC : Fin k ≃ {x // x ∈ extBox \ HC})
    (hD_ext : (((twistedPeriodicMatrix H E m' u α).submatrix
      (fun i => (eR i).1) (fun j => (eC j).1)).det) ≠ 0) :
    Real.log ‖((twistedPeriodicMatrix H E m' u α).submatrix
        (fun i => (eR i).1) (fun j => (eC j).1)).det‖ ≤
      (((m' ^ d - (coreCells P w L).card : ℕ) : ℝ)) * ronkinReal H E u +
        C_vol * (L : ℝ) ^ (d - 1) * (U + Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ)) := by
  let r0 : ℕ := symbolRange H
  let C_op : ℝ := Real.log (symbolBaseConst H E) + 3 * (d : ℝ) * (r0 : ℝ) + 1
  let C_Q : ℝ := ((b : ℝ) + 1) * C_op + 1 + (d : ℝ) / β_exp
  let C_exc : ℝ := C_tail * (2 : ℝ) ^ β_exp / (1 - ((2 : ℝ) ^ β_exp)⁻¹)
  have hC_exc_nn : 0 ≤ C_exc := by
    have h2β_gt1 : (1 : ℝ) < (2 : ℝ) ^ β_exp := Real.one_lt_rpow one_lt_two hβ_exp
    have hr_lt1 : ((2 : ℝ) ^ β_exp)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2β_gt1
    dsimp only [C_exc]
    exact div_nonneg (by positivity) (by linarith)
  have hC_Q_nn : 0 ≤ C_Q := by
    have : 0 ≤ Real.log (symbolBaseConst H E) :=
      Real.log_nonneg (one_le_symbolBaseConst H E)
    dsimp only [C_Q, C_op]; positivity
  have hL_ge2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by linarith
  have hlog2L_ge1 : (1 : ℝ) ≤ Real.log (2 * (L : ℝ)) :=
    le_trans exp_neg_one_and_log_four_bounds.2 (Real.log_le_log (by norm_num) (by linarith))
  let G0 : PiecewiseAffineCut d :=
    { numPlanes := 0
      normals := Fin.elim0
      offsets := Fin.elim0
      g := fun _ => 0
      grad := fun _ => 0
      hnormal_unit := fun i => Fin.elim0 i
      hlip := fun x y => by simp [euclidNorm, Real.sqrt_nonneg]
      hgrad_bound := fun _ => by simp [euclidNorm]
      hpiecewise := fun _ _ _ => by simp [euclidDot] }
  have hm'_le_Cbox : 4 * (m' : ℝ) ≤ C_box * (L : ℝ) := by
    rw [hC_box_def]
    calc 4 * (m' : ℝ)
        ≤ 4 * (C_side * (L : ℝ)) := by linarith [hm'_le_side]
      _ ≤ 4 * (C_side + 1) * (L : ℝ) := by linarith [hL_ge1]
  obtain ⟨K, hm'_lt_2K, h2K_real_le, hK1_le_raw⟩ :=
    dyadic_scale_log_bound hm'_pos hL hC_box_ge4 hm'_le_Cbox
  have hK1_le : ((K + 1 : ℕ) : ℝ) ≤ C_K * Real.log (2 * (L : ℝ)) := by
    rwa [← hC_K_def] at hK1_le_raw
  have hext_in_m : ∀ z ∈ extCells, ∀ j : Fin d, 0 ≤ z j ∧ z j < (m' : ℤ) := by
    intro z hz j
    rw [hextCells_def] at hz
    have hz_box := (Finset.mem_sdiff.mp hz).1
    simp only [Fintype.mem_piFinset, Finset.mem_Ico] at hz_box
    exact hz_box j
  have hext_in_box : ∀ z ∈ extCells, ∀ j : Fin d,
      -((2 ^ K : ℕ) : ℤ) ≤ z j ∧ z j < ((2 ^ K : ℕ) : ℤ) := by
    intro z hz j
    obtain ⟨h0, hlt⟩ := hext_in_m z hz j
    have hm'_lt_z : (m' : ℤ) < ((2 ^ K : ℕ) : ℤ) := Int.ofNat_lt.mpr hm'_lt_2K
    omega
  obtain ⟨M_cubes, base, side, gradVal, hside, hdisj, hpart, hpiece, hsurf⟩ :=
    exists_dyadic_cube_partition hd extCells G0 K hext_in_box
      (mul_nonneg hC_bdry_nn (by positivity) : 0 ≤ C_bdry * (L : ℝ) ^ (d - 1))
      (fun l hl P_set hP => by
        rw [hC_bdry_def]
        exact extCells_dyadic_bdry_tube_le hd P w hw hL shift (by linarith) h2K_real_le
          extCells hextCells_def hl P_set hP)
  have hgrad_zero : ∀ r : Fin M_cubes, gradVal r = 0 := by
    intro r
    have hne_r : (Fintype.piFinset fun j : Fin d =>
        Finset.Ico (base r j) (base r j + ((side r : ℕ) : ℤ))).Nonempty := by
      refine ⟨base r, ?_⟩
      simp only [Fintype.mem_piFinset, Finset.mem_Ico]
      intro j
      have := hside r
      exact ⟨le_rfl, by omega⟩
    obtain ⟨x₀, hx₀⟩ := hne_r
    have h1 := ((hpiece r).2 x₀ hx₀).1
    dsimp only [G0] at h1
    exact h1.symm
  have hsurf_bound : (∑ r : Fin M_cubes, ((side r : ℝ) ^ (d - 1))) ≤
      C_surf * (L : ℝ) ^ (d - 1) * Real.log (2 * (L : ℝ)) := by
    have hG0_planes : (G0.numPlanes : ℝ) = 0 := Nat.cast_zero
    rw [hG0_planes, zero_mul, zero_mul, zero_mul, add_zero] at hsurf
    have htop1 : ((2 * ((2 ^ K : ℕ) : ℝ)) ^ (d - 1)) ≤
        ((2 * C_box) ^ (d - 1)) * (L : ℝ) ^ (d - 1) * Real.log (2 * (L : ℝ)) := by
      have h1 : ((2 * ((2 ^ K : ℕ) : ℝ)) ^ (d - 1)) ≤ ((2 * C_box * (L : ℝ)) ^ (d - 1)) :=
        pow_le_pow_left₀ (by positivity) (by linarith [h2K_real_le]) (d - 1)
      rw [mul_pow (2 * C_box) (L : ℝ) (d - 1)] at h1
      exact le_trans h1 (le_mul_of_one_le_right (by positivity) hlog2L_ge1)
    calc (∑ r : Fin M_cubes, ((side r : ℝ) ^ (d - 1)))
        ≤ ((2 * ((2 ^ K : ℕ) : ℝ)) ^ (d - 1)) +
            ((K + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ d) * (C_bdry * (L : ℝ) ^ (d - 1)) := hsurf
      _ ≤ ((2 * C_box) ^ (d - 1)) * (L : ℝ) ^ (d - 1) * Real.log (2 * (L : ℝ)) +
            (C_K * Real.log (2 * (L : ℝ))) * ((2 : ℝ) ^ d) *
              (C_bdry * (L : ℝ) ^ (d - 1)) := by
          refine add_le_add htop1 ?_
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hK1_le (by positivity))
            (mul_nonneg hC_bdry_nn (by positivity))
      _ = C_surf * (L : ℝ) ^ (d - 1) * Real.log (2 * (L : ℝ)) := by
          rw [hC_surf_def]; ring
  obtain ⟨fEmb, hfEmb_def⟩ :
      ∃ f : Orbital extCells b → (Fin d → Fin m') × Fin b,
      f = fun p => (eExt p).1 := ⟨_, rfl⟩
  have hfEmb_inj : Function.Injective fEmb :=
    fun p₁ p₂ h => eExt.injective (Subtype.ext (by simpa [hfEmb_def] using h))
  have hfEmb_coord : ∀ (p : Orbital extCells b) (j : Fin d),
      (((fEmb p).1 j : ℕ) : ℤ) = p.1.1 j := fun p j => by
    rw [hfEmb_def]
    exact heExt_coord p j
  have hfEmb_orb : ∀ p : Orbital extCells b, (fEmb p).2 = p.2 := fun p => by
    rw [hfEmb_def]
    exact heExt_orb p
  obtain ⟨M_big, hM_big_def⟩ :
      ∃ M : Matrix (Orbital extCells b) (Orbital extCells b) ℂ,
      M = (periodicCubeMatrix H E m' u α).submatrix fEmb fEmb := ⟨_, rfl⟩
  obtain ⟨hM_row', hM_col', hM_int'⟩ :=
    exterior_periodicMatrix_op_and_interior H E hm'_pos hU u α hu extCells hext_in_m
      fEmb hfEmb_inj hfEmb_coord hfEmb_orb base side gradVal hside hpart hgrad_zero
  have hM_row : ∀ p : Orbital extCells b,
      ∑ q : Orbital extCells b, ‖M_big p q‖ ≤ symbolOpBound H E (U + 2) := by
    rw [hM_big_def]; exact hM_row'
  have hM_col : ∀ q : Orbital extCells b,
      ∑ p : Orbital extCells b, ‖M_big p q‖ ≤ symbolOpBound H E (U + 2) := by
    rw [hM_big_def]; exact hM_col'
  have hM_int : ∀ (r : Fin M_cubes) (p : Orbital extCells b),
      p.1.1 ∈ (Fintype.piFinset fun j : Fin d =>
        Finset.Ico (base r j) (base r j + ((side r : ℕ) : ℤ))) →
      (∀ j : Fin d, base r j + (symbolRange H : ℤ) ≤ p.1.1 j ∧
        p.1.1 j + (symbolRange H : ℤ) ≤ base r j + ((side r : ℕ) : ℤ)) →
      ∀ q : Orbital extCells b,
        M_big p q =
          if maxDistInt p.1.1 q.1.1 < symbolRange H then
            Complex.exp (∑ j : Fin d,
              (((p.1.1 j - q.1.1 j : ℤ) : ℂ) * ((u j + gradVal r j : ℝ) : ℂ))) *
              H (p.1.1 - q.1.1) p.2 q.2 - (if p = q then E else 0)
          else 0 := by
    rw [hM_big_def]; exact hM_int'
  obtain ⟨HR_pull, hHR_pull_def⟩ :
      ∃ S_HR : Finset (Orbital extCells b),
      S_HR = Finset.univ.filter (fun p => fEmb p ∈ HR) := ⟨_, rfl⟩
  obtain ⟨HC_pull, hHC_pull_def⟩ :
      ∃ S_HC : Finset (Orbital extCells b),
      S_HC = Finset.univ.filter (fun p => fEmb p ∈ HC) := ⟨_, rfl⟩
  have hHR_pull_card : HR_pull.card = HR.card := by
    have himg : HR_pull.image fEmb = HR := by
      ext q
      simp only [hHR_pull_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨p, hp, hqp⟩ => by rw [← hqp]; exact hp, fun hq => ?_⟩
      let p := eExt.symm ⟨q, hHR_sub hq⟩
      have hfp : fEmb p = q := by simp [hfEmb_def, p]
      exact ⟨p, by rw [hfp]; exact hq, hfp⟩
    rw [← himg, Finset.card_image_of_injective _ hfEmb_inj]
  have hHC_pull_card : HC_pull.card = HC.card := by
    have himg : HC_pull.image fEmb = HC := by
      ext q
      simp only [hHC_pull_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨p, hp, hqp⟩ => by rw [← hqp]; exact hp, fun hq => ?_⟩
      let p := eExt.symm ⟨q, hHC_sub hq⟩
      have hfp : fEmb p = q := by simp [hfEmb_def, p]
      exact ⟨p, by rw [hfp]; exact hq, hfp⟩
    rw [← himg, Finset.card_image_of_injective _ hfEmb_inj]
  have hcard_H_pull : HR_pull.card = HC_pull.card := by
    rw [hHR_pull_card, hHC_pull_card, hcard_H]
  let eR_pull : Fin k ≃ {p // p ∈ (Finset.univ \ HR_pull : Finset (Orbital extCells b))} :=
    { toFun := fun i =>
        let q := eR i
        let p := eExt.symm ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩
        ⟨p, by
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, hHR_pull_def,
            Finset.mem_filter, hfEmb_def]
          have hval : (eExt p).1 = q.1 := by simp [p]
          rw [hval]
          exact (Finset.mem_sdiff.mp q.2).2⟩
      invFun := fun p =>
        eR.symm ⟨fEmb p.1, Finset.mem_sdiff.mpr ⟨by rw [hfEmb_def]; exact (eExt p.1).2, by
          have hnot := (Finset.mem_sdiff.mp p.2).2
          simpa [hHR_pull_def] using hnot⟩⟩
      left_inv := fun i => by
        apply eR.injective; apply Subtype.ext; simp [hfEmb_def]
      right_inv := fun p => by
        apply Subtype.ext; apply eExt.injective; apply Subtype.ext; simp [hfEmb_def] }
  let eC_pull : Fin k ≃ {p // p ∈ (Finset.univ \ HC_pull : Finset (Orbital extCells b))} :=
    { toFun := fun j =>
        let q := eC j
        let p := eExt.symm ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩
        ⟨p, by
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, hHC_pull_def,
            Finset.mem_filter, hfEmb_def]
          have hval : (eExt p).1 = q.1 := by simp [p]
          rw [hval]
          exact (Finset.mem_sdiff.mp q.2).2⟩
      invFun := fun p =>
        eC.symm ⟨fEmb p.1, Finset.mem_sdiff.mpr ⟨by rw [hfEmb_def]; exact (eExt p.1).2, by
          have hnot := (Finset.mem_sdiff.mp p.2).2
          simpa [hHC_pull_def] using hnot⟩⟩
      left_inv := fun j => by
        apply eC.injective; apply Subtype.ext; simp [hfEmb_def]
      right_inv := fun p => by
        apply Subtype.ext; apply eExt.injective; apply Subtype.ext; simp [hfEmb_def] }
  have heR_pull_val : ∀ i : Fin k, fEmb (eR_pull i).1 = (eR i).1 := fun i => by
    rw [hfEmb_def]
    exact congrArg Subtype.val
      (eExt.apply_symm_apply ⟨(eR i).1, (Finset.mem_sdiff.mp (eR i).2).1⟩)
  have heC_pull_val : ∀ j : Fin k, fEmb (eC_pull j).1 = (eC j).1 := fun j => by
    rw [hfEmb_def]
    exact congrArg Subtype.val
      (eExt.apply_symm_apply ⟨(eC j).1, (Finset.mem_sdiff.mp (eC j).2).1⟩)
  have hsubmat_eq :
      M_big.submatrix (fun i => (eR_pull i).1) (fun j => (eC_pull j).1) =
      (twistedPeriodicMatrix H E m' u α).submatrix
        (fun i => (eR i).1) (fun j => (eC j).1) := by
    ext i j
    have hT_eq_tw : twistedPeriodicMatrix H E m' u α = periodicCubeMatrix H E m' u α := rfl
    rw [hM_big_def, hT_eq_tw]
    simp only [Matrix.submatrix_apply, heR_pull_val, heC_pull_val]
  have hD_pull : (M_big.submatrix (fun i => (eR_pull i).1) (fun j => (eC_pull j).1)).det ≠ 0 := by
    rw [hsubmat_eq]; exact hD_ext
  have hmain := local_volume_from_dyadic_partition hd hb H E hC_tail hβ_exp htail hint
    hL hU u hu extCells base side gradVal hside hdisj hpart
    (fun r => (hpiece r).1) M_big hM_row hM_col hM_int HR_pull HC_pull hcard_H_pull
    eR_pull eC_pull hD_pull
  have hronkin_sum :
      (∑ r : Fin M_cubes, ((side r : ℝ) ^ d) * ronkinReal H E (u + gradVal r)) =
      (((m' ^ d - (coreCells P w L).card : ℕ) : ℝ)) * ronkinReal H E u := by
    have h1 : ∀ r : Fin M_cubes,
        ((side r : ℝ) ^ d) * ronkinReal H E (u + gradVal r) =
        ((side r : ℝ) ^ d) * ronkinReal H E u := by
      intro r; rw [hgrad_zero r, add_zero]
    rw [Finset.sum_congr rfl fun r _ => h1 r, ← Finset.sum_mul, ← hextCells_card]
    congr 1
    have hnat : (∑ r : Fin M_cubes, (side r) ^ d) = extCells.card := by
      rw [← hpart, Finset.card_biUnion fun r₁ _ r₂ _ hne => hdisj r₁ r₂ hne]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [Fintype.card_piFinset, Int.card_Ico]
    have hr := congrArg (fun n : ℕ => (n : ℝ)) hnat
    simpa using hr
  have hcard_ext_le : (extCells.card : ℝ) ≤ (C_side ^ d) * (L : ℝ) ^ d := by
    have hle_m : extCells.card ≤ m' ^ d := by
      rw [hextCells_card]; exact Nat.sub_le _ _
    calc (extCells.card : ℝ)
        ≤ ((m' : ℝ) ^ d) := by exact_mod_cast hle_m
      _ ≤ ((C_side * (L : ℝ)) ^ d) := pow_le_pow_left₀ (Nat.cast_nonneg _) hm'_le_side d
      _ = (C_side ^ d) * (L : ℝ) ^ d := mul_pow _ _ _
  have hHR_le' : (HR_pull.card : ℝ) ≤ C1' * (L : ℝ) ^ (d - 1) * Real.log (2 * (L : ℝ)) := by
    rw [hHR_pull_card]
    have hC1'_ge1 : 1 ≤ C1' := by rw [hC1'_def]; exact le_max_left 1 C1
    have hC1_le : C1 ≤ C1' := by rw [hC1'_def]; exact le_max_right 1 C1
    have h1 : (HR.card : ℝ) ≤ C1' * (L : ℝ) ^ (d - 1) :=
      le_trans hHR_le (mul_le_mul_of_nonneg_right hC1_le (by positivity))
    exact le_trans h1 (le_mul_of_one_le_right (by positivity) hlog2L_ge1)
  have herr1 :
      (((1 + (((2 * r0 + 1) ^ d * b : ℕ) : ℝ)) * (HR_pull.card : ℝ)) +
        (((2 * d * r0 * b : ℕ) : ℝ) * ∑ r : Fin M_cubes, ((side r : ℝ) ^ (d - 1)))) *
        (C_Q * (U + Real.log (2 * (L : ℝ)))) ≤
      (C_rank * C_Q) * (L : ℝ) ^ (d - 1) *
        (U + Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ)) := by
    have hk_le :
        ((1 + (((2 * r0 + 1) ^ d * b : ℕ) : ℝ)) * (HR_pull.card : ℝ)) +
          (((2 * d * r0 * b : ℕ) : ℝ) * ∑ r : Fin M_cubes, ((side r : ℝ) ^ (d - 1))) ≤
        C_rank * (L : ℝ) ^ (d - 1) * Real.log (2 * (L : ℝ)) := by
      calc _ ≤ (1 + (((2 * r0 + 1) ^ d * b : ℕ) : ℝ)) *
                (C1' * (L : ℝ) ^ (d - 1) * Real.log (2 * (L : ℝ))) +
              (((2 * d * r0 * b : ℕ) : ℝ)) *
                (C_surf * (L : ℝ) ^ (d - 1) * Real.log (2 * (L : ℝ))) :=
            add_le_add (mul_le_mul_of_nonneg_left hHR_le' (by positivity))
              (mul_le_mul_of_nonneg_left hsurf_bound (by positivity))
        _ = C_rank * (L : ℝ) ^ (d - 1) * Real.log (2 * (L : ℝ)) := by
            rw [hC_rank_def]; ring
    have hCQ_term_nn : 0 ≤ C_Q * (U + Real.log (2 * (L : ℝ))) :=
      mul_nonneg hC_Q_nn (by linarith)
    calc _ ≤ (C_rank * (L : ℝ) ^ (d - 1) * Real.log (2 * (L : ℝ))) *
              (C_Q * (U + Real.log (2 * (L : ℝ)))) :=
            mul_le_mul_of_nonneg_right hk_le hCQ_term_nn
      _ = (C_rank * C_Q) * (L : ℝ) ^ (d - 1) *
            (U + Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ)) := by ring
  have herr2 : (extCells.card : ℝ) * C_exc * (((2 * (L : ℝ)) ^ d)⁻¹) ≤
      ((C_side ^ d) * C_exc + 1) * (L : ℝ) ^ (d - 1) *
        (U + Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ)) := by
    have h1 : (extCells.card : ℝ) * C_exc * (((2 * (L : ℝ)) ^ d)⁻¹) ≤
        (C_side ^ d) * C_exc := by
      have hLd_le : (L : ℝ) ^ d ≤ (2 * (L : ℝ)) ^ d :=
        pow_le_pow_left₀ (by linarith) (by linarith) d
      have hprod1 : (L : ℝ) ^ d * (((2 * (L : ℝ)) ^ d)⁻¹) ≤ 1 := by
        rw [← div_eq_mul_inv]
        exact div_le_one_of_le₀ hLd_le (by positivity)
      calc (extCells.card : ℝ) * C_exc * (((2 * (L : ℝ)) ^ d)⁻¹)
          ≤ ((C_side ^ d) * (L : ℝ) ^ d) * C_exc * (((2 * (L : ℝ)) ^ d)⁻¹) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcard_ext_le hC_exc_nn) (by positivity)
        _ = ((C_side ^ d) * C_exc) * ((L : ℝ) ^ d * (((2 * (L : ℝ)) ^ d)⁻¹)) := by ring
        _ ≤ ((C_side ^ d) * C_exc) * 1 :=
            mul_le_mul_of_nonneg_left hprod1 (by positivity)
        _ = (C_side ^ d) * C_exc := mul_one _
    have hbig_ge1 : (1 : ℝ) ≤
        (L : ℝ) ^ (d - 1) * (U + Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ)) := by
      have hpow_ge1 : (1 : ℝ) ≤ (L : ℝ) ^ (d - 1) := one_le_pow₀ hL_ge1
      have hUlog_ge1 : (1 : ℝ) ≤ U + Real.log (2 * (L : ℝ)) := by linarith
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hpow_ge1 hUlog_ge1) hlog2L_ge1
    calc (extCells.card : ℝ) * C_exc * (((2 * (L : ℝ)) ^ d)⁻¹)
        ≤ (C_side ^ d) * C_exc + 1 := by linarith
      _ ≤ ((C_side ^ d) * C_exc + 1) *
            ((L : ℝ) ^ (d - 1) * (U + Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ))) :=
          le_mul_of_one_le_right (by positivity) hbig_ge1
      _ = ((C_side ^ d) * C_exc + 1) * (L : ℝ) ^ (d - 1) *
            (U + Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ)) := by ring
  rw [← hsubmat_eq]
  rw [hronkin_sum] at hmain
  have hsum_err :
      (C_rank * C_Q) * (L : ℝ) ^ (d - 1) *
        (U + Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ)) +
      ((C_side ^ d) * C_exc + 1) * (L : ℝ) ^ (d - 1) *
        (U + Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ)) =
      C_vol * (L : ℝ) ^ (d - 1) *
        (U + Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ)) := by
    rw [hC_vol_def]; dsimp only [C_Q, C_op, C_exc, r0]; ring
  linarith

/-- **Twisted periodic box existence & exterior volume bound** (Lemma 2.2 final sentence & §3):
For every large `L`, there is an enclosing periodic cube of side `m' ≍ L` containing `coreCells P w L`
at distance `≥ 2 r_0` from the seams via an injective shift `emb : coreCells → (Fin d → Fin m')`,
such that at every tilt `‖u‖_2 ≤ U`:
1. Some frequency twist `α` gives `log ‖(twistedPeriodicMatrix H E m' u α).det‖ ≥ (m')^d R_E(u)`.
2. Every exterior minor on `(Box \ emb(A_L))` omitting `≤ C1 L^{d-1}` rows and cols satisfies
   `log ‖D_ext‖ ≤ ((m')^d - |A_L|) R_E(u) + C_vol L^{d-1} (U + log(2L)) log(2L)`. -/
theorem lemma_2_2_twisted_torus_and_exterior {d b : ℕ} (hd : 2 ≤ d) (hb : 1 ≤ b)
    (H : Symbol d b) (E : ℂ)
    (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (hS : S.Nonempty) (hc_ne : ∀ k ∈ S, c k ≠ 0)
    (hexp : ∀ u θ : Fin d → ℝ,
      charPolySymbol H E u θ =
        ∑ k ∈ S, c k * Complex.exp (∑ j : Fin d, ((k j : ℤ) : ℂ) * ((u j : ℂ) + Complex.I * (θ j : ℂ))))
    (hzero : (0 : Fin d → ℝ) ∈ convexHull ℝ ((S.image siteToReal : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)))
    (P : RadialProfile d) (w : ℕ → ℝ)
    (hw : w = defaultCollarWidth d ∨ (d = 2 ∧ w = planarCollarWidth))
    (C1 : ℝ) :
    ∃ (C_side C_vol : ℝ), 1 ≤ C_side ∧ 0 < C_vol ∧
      ∀ᶠ L : ℕ in atTop,
        ∃ (m' : ℕ) (shift : Fin d → ℤ) (hm'_pos : 0 < m'),
          2 * symbolRange H + 4 ≤ m' ∧ (m' : ℝ) ≤ C_side * (L : ℝ) ∧
          (∀ x ∈ coreCells P w L, ∀ j : Fin d,
            (2 * symbolRange H : ℤ) ≤ x j + shift j ∧
            x j + shift j + (2 * symbolRange H : ℤ) < (m' : ℤ)) ∧
          ∀ (U : ℝ), 1 ≤ U →
          ∀ (u : Fin d → ℝ), euclidNorm u ≤ U →
            (∃ α : Fin d → ℝ,
              (twistedPeriodicMatrix H E m' u α).det ≠ 0 ∧
              ((m' : ℝ) ^ d) * ronkinReal H E u ≤
                Real.log ‖(twistedPeriodicMatrix H E m' u α).det‖) ∧
            (∀ (α : Fin d → ℝ),
              let emb : (Fin d → ℤ) → (Fin d → Fin m') := fun x j =>
                ⟨((x j + shift j).toNat) % m', Nat.mod_lt _ hm'_pos⟩
              let inBox : Finset ((Fin d → Fin m') × Fin b) :=
                ((coreCells P w L).image emb) ×ˢ Finset.univ
              let extBox : Finset ((Fin d → Fin m') × Fin b) := Finset.univ \ inBox
              ∀ (HR HC : Finset ((Fin d → Fin m') × Fin b)),
                HR ⊆ extBox → HC ⊆ extBox → HR.card = HC.card →
                (HR.card : ℝ) ≤ C1 * (L : ℝ) ^ (d - 1) →
                let retR := extBox \ HR
                let retC := extBox \ HC
                let k := retR.card
                ∀ (eR : Fin k ≃ {x // x ∈ retR}) (eC : Fin k ≃ {x // x ∈ retC}),
                  let D_ext := ((twistedPeriodicMatrix H E m' u α).submatrix
                    (fun i => (eR i).1) (fun j => (eC j).1)).det
                  D_ext ≠ 0 →
                  Real.log ‖D_ext‖ ≤
                    (((m' ^ d - (coreCells P w L).card : ℕ) : ℝ)) * ronkinReal H E u +
                      C_vol * (L : ℝ) ^ (d - 1) * (U + Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ))) := by
  obtain ⟨⟨C_tail, β_exp, hC_tail, hβ_exp, htail⟩, hint, _, _, _⟩ :=
    AmoebaRonkin.Pipeline.WP1_Ronkin.lemma_2_1_ronkin_properties H E S c hS hc_ne hexp hzero
  obtain ⟨hCF1, _, _, _, _⟩ := profileLipConst_props P
  let r0 : ℕ := symbolRange H
  have hM_pos : 0 < P.M := lt_of_lt_of_le P.hm P.hM
  obtain ⟨C_side, hC_side_def⟩ : ∃ x : ℝ,
      x = max 1 (2 * P.M + ((4 * r0 + 9 : ℕ) : ℝ)) := ⟨_, rfl⟩
  have hC_side_ge1 : 1 ≤ C_side := by rw [hC_side_def]; exact le_max_left _ _
  obtain ⟨C1', hC1'_def⟩ : ∃ x : ℝ, x = max 1 C1 := ⟨_, rfl⟩
  have hC1'_ge1 : 1 ≤ C1' := by rw [hC1'_def]; exact le_max_left 1 C1
  obtain ⟨C_box, hC_box_def⟩ : ∃ x : ℝ, x = 4 * (C_side + 1) := ⟨_, rfl⟩
  have hC_box_ge4 : 4 ≤ C_box := by rw [hC_box_def]; linarith
  obtain ⟨C_bdry, hC_bdry_def⟩ : ∃ x : ℝ,
      x = (2 * (d : ℝ) * (2 * profileLipConst P + 2) ^ d *
            ((2 + 8 * profileLipConst P * C_box) ^ (d - 1)) * (2 * profileLipConst P)) +
          (2 * (d : ℝ) * (2 * (d : ℝ) + 2) * ((2 * C_box + 1) ^ (d - 1))) := ⟨_, rfl⟩
  have hC_bdry_nn : 0 ≤ C_bdry := by rw [hC_bdry_def]; positivity
  obtain ⟨C_K, hC_K_def⟩ : ∃ x : ℝ,
      x = (Real.log (2 * C_box) + 2) / Real.log 2 + 2 := ⟨_, rfl⟩
  have hC_K_pos : 0 < C_K := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog_nn : 0 ≤ Real.log (2 * C_box) := Real.log_nonneg (by linarith)
    rw [hC_K_def]; positivity
  obtain ⟨C_surf, hC_surf_def⟩ : ∃ x : ℝ,
      x = (2 * C_box) ^ (d - 1) + C_K * ((2 : ℝ) ^ d) * C_bdry := ⟨_, rfl⟩
  have hC_surf_nn : 0 ≤ C_surf := by rw [hC_surf_def]; positivity
  let C_op : ℝ := Real.log (symbolBaseConst H E) + 3 * (d : ℝ) * (r0 : ℝ) + 1
  let C_Q : ℝ := ((b : ℝ) + 1) * C_op + 1 + (d : ℝ) / β_exp
  let C_exc : ℝ := C_tail * (2 : ℝ) ^ β_exp / (1 - ((2 : ℝ) ^ β_exp)⁻¹)
  have hC_exc_nn : 0 ≤ C_exc := by
    have h2β_gt1 : (1 : ℝ) < (2 : ℝ) ^ β_exp := Real.one_lt_rpow one_lt_two hβ_exp
    have hr_lt1 : ((2 : ℝ) ^ β_exp)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2β_gt1
    dsimp only [C_exc]
    exact div_nonneg (by positivity) (by linarith)
  have hC_Q_nn : 0 ≤ C_Q := by
    have : 0 ≤ Real.log (symbolBaseConst H E) :=
      Real.log_nonneg (one_le_symbolBaseConst H E)
    dsimp only [C_Q, C_op]; positivity
  obtain ⟨C_rank, hC_rank_def⟩ : ∃ x : ℝ,
      x = (1 + (((2 * r0 + 1) ^ d * b : ℕ) : ℝ)) * C1' +
        (((2 * d * r0 * b : ℕ) : ℝ)) * C_surf := ⟨_, rfl⟩
  have hC_rank_nn : 0 ≤ C_rank := by rw [hC_rank_def]; positivity
  obtain ⟨C_vol, hC_vol_def⟩ : ∃ x : ℝ,
      x = C_rank * C_Q + (C_side ^ d) * C_exc + 1 := ⟨_, rfl⟩
  have hC_vol_pos : 0 < C_vol := by rw [hC_vol_def]; positivity
  refine ⟨C_side, C_vol, hC_side_ge1, hC_vol_pos, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨2, fun L hL => ?_⟩
  have hL_ge2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by linarith
  have hlog2L_ge1 : (1 : ℝ) ≤ Real.log (2 * (L : ℝ)) :=
    le_trans exp_neg_one_and_log_four_bounds.2 (Real.log_le_log (by norm_num) (by linarith))
  let R_half : ℕ := Nat.ceil (P.M * (L : ℝ)) + 1
  let c_int : Fin d → ℤ := fun j => Int.floor ((L : ℝ) * P.c j)
  let shift : Fin d → ℤ := fun j => -(c_int j) + (R_half : ℤ) + ((2 * r0 : ℕ) : ℤ)
  let m' : ℕ := 2 * R_half + 4 * r0 + 5
  have hm'_pos : 0 < m' := by omega
  have hm'_ge_r0 : 2 * symbolRange H + 4 ≤ m' := by dsimp only [m', r0]; omega
  have hm'_le_side : (m' : ℝ) ≤ C_side * (L : ℝ) := by
    have hRh : (R_half : ℝ) ≤ P.M * (L : ℝ) + 2 := by
      have := Nat.ceil_lt_add_one (by positivity : 0 ≤ P.M * (L : ℝ))
      simp only [R_half, Nat.cast_add, Nat.cast_one]
      linarith
    have hm'_r : (m' : ℝ) ≤ (2 * P.M + ((4 * r0 + 9 : ℕ) : ℝ)) * (L : ℝ) := by
      have h1 : (m' : ℝ) = 2 * (R_half : ℝ) + ((4 * r0 + 5 : ℕ) : ℝ) := by
        dsimp only [m']; push_cast; ring
      have h2 : ((4 * r0 + 9 : ℕ) : ℝ) ≤ ((4 * r0 + 9 : ℕ) : ℝ) * (L : ℝ) :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) hL_ge1
      rw [h1]
      push_cast at h2 ⊢
      linarith
    have hside_ge : 2 * P.M + ((4 * r0 + 9 : ℕ) : ℝ) ≤ C_side := by
      rw [hC_side_def]; exact le_max_right _ _
    exact le_trans hm'_r (mul_le_mul_of_nonneg_right hside_ge (by linarith))
  have hshift_margin : ∀ x ∈ coreCells P w L, ∀ j : Fin d,
      (2 * symbolRange H : ℤ) ≤ x j + shift j ∧
      x j + shift j + (2 * symbolRange H : ℤ) < (m' : ℤ) := by
    intro x hx j
    have hxΛ : x ∈ latticeCells P L := (Finset.mem_filter.mp hx).1
    have hlt := (mem_latticeCells_iff P L x).mp hxΛ
    have hnorm : ‖siteToReal x - (L : ℝ) • P.c‖ < P.M * (L : ℝ) := by
      have hb := (norm_radialMapInv_bounds P (siteToReal x - (L : ℝ) • P.c)).1
      linarith [(div_lt_iff₀ hM_pos).mp (lt_of_le_of_lt hb hlt)]
    have hj_abs : |(x j : ℝ) - (L : ℝ) * P.c j| < P.M * (L : ℝ) := by
      have h1 : ‖(siteToReal x - (L : ℝ) • P.c) j‖ ≤ ‖siteToReal x - (L : ℝ) • P.c‖ :=
        norm_le_pi_norm _ j
      simpa [siteToReal, Real.norm_eq_abs] using lt_of_le_of_lt h1 hnorm
    rw [abs_lt] at hj_abs
    have hfl_le : (c_int j : ℝ) ≤ (L : ℝ) * P.c j := Int.floor_le _
    have hfl_gt : (L : ℝ) * P.c j - 1 < (c_int j : ℝ) := by
      have := Int.lt_floor_add_one ((L : ℝ) * P.c j)
      linarith
    have hceil_ge : P.M * (L : ℝ) ≤ (Nat.ceil (P.M * (L : ℝ)) : ℝ) := Nat.le_ceil _
    have hdiff_lo : -(R_half : ℤ) ≤ x j - c_int j :=
      int_le_of_real_le (by dsimp only [R_half]; push_cast; linarith)
    have hdiff_hi : x j - c_int j ≤ (R_half : ℤ) :=
      int_le_of_real_le (by dsimp only [R_half]; push_cast; linarith)
    dsimp only [shift, m', r0] at hdiff_lo hdiff_hi ⊢
    constructor <;> omega
  refine ⟨m', shift, hm'_pos, hm'_ge_r0, hm'_le_side, hshift_margin, ?_⟩
  intro U hU u hu
  refine ⟨?_, ?_⟩
  · exact exists_twist_det_ge_ronkin H E hm'_pos hC_tail hβ_exp htail hint u
  · intro α emb inBox extBox HR HC hHR_sub hHC_sub hcard_H hHR_le retR retC k eR eC D_ext hD_ext
    let boxCells : Finset (Fin d → ℤ) :=
      Fintype.piFinset fun _ : Fin d => Finset.Ico (0 : ℤ) (m' : ℤ)
    let shiftFn : (Fin d → ℤ) → (Fin d → ℤ) := fun x => x + shift
    have hshift_inj : Function.Injective shiftFn := fun x₁ x₂ h => by
      ext j; have := congrFun h j; simp only [shiftFn, Pi.add_apply] at this; linarith
    let A_shifted : Finset (Fin d → ℤ) := (coreCells P w L).image shiftFn
    have hA_sub_box : A_shifted ⊆ boxCells := by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      simp only [boxCells, Fintype.mem_piFinset, Finset.mem_Ico, shiftFn, Pi.add_apply]
      intro j
      obtain ⟨hlo, hhi⟩ := hshift_margin x hx j
      exact ⟨by omega, by omega⟩
    obtain ⟨extCells, hextCells_def⟩ :
        ∃ S_ext : Finset (Fin d → ℤ), S_ext = boxCells \ A_shifted := ⟨_, rfl⟩
    have hmem_ext : ∀ z : Fin d → ℤ, z ∈ extCells ↔ z ∈ boxCells \ A_shifted :=
      fun z => by rw [hextCells_def]
    have hextCells_card : extCells.card = m' ^ d - (coreCells P w L).card := by
      rw [hextCells_def, Finset.card_sdiff_of_subset hA_sub_box]
      have hbox_c : boxCells.card = m' ^ d := by
        simp [boxCells, Fintype.card_piFinset, Int.card_Ico]
      have hA_c : A_shifted.card = (coreCells P w L).card :=
        Finset.card_image_of_injective _ hshift_inj
      rw [hbox_c, hA_c]
    let zToFin : {z : Fin d → ℤ // z ∈ boxCells} ≃ (Fin d → Fin m') :=
      { toFun := fun z j =>
          ⟨(z.1 j).toNat, by
            have hz := z.2
            simp only [boxCells, Fintype.mem_piFinset, Finset.mem_Ico] at hz
            obtain ⟨h0, hlt⟩ := hz j
            apply Int.ofNat_lt.mp
            rw [Int.toNat_of_nonneg h0]
            exact hlt⟩
        invFun := fun y =>
          ⟨fun j => ((y j : ℕ) : ℤ), by
            simp only [boxCells, Fintype.mem_piFinset, Finset.mem_Ico]
            intro j
            exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (y j).2⟩⟩
        left_inv := fun z => by
          apply Subtype.ext
          ext j
          dsimp only
          have hz := z.2
          simp only [boxCells, Fintype.mem_piFinset, Finset.mem_Ico] at hz
          exact Int.toNat_of_nonneg (hz j).1
        right_inv := fun y => by ext j; simp }
    have hemb_eq_zToFin : ∀ (x : Fin d → ℤ) (hx : x ∈ coreCells P w L),
        emb x = zToFin ⟨shiftFn x, hA_sub_box (Finset.mem_image_of_mem shiftFn hx)⟩ := by
      intro x hx
      ext j
      dsimp only [emb, zToFin, shiftFn, Pi.add_apply]
      obtain ⟨hlo, hhi⟩ := hshift_margin x hx j
      have hlt_nat : (x j + shift j).toNat < m' := by
        apply Int.ofNat_lt.mp
        rw [Int.toNat_of_nonneg (by omega)]
        omega
      exact Nat.mod_eq_of_lt hlt_nat
    have hp_in_boxCells : ∀ p : Orbital extCells b, p.1.1 ∈ boxCells :=
      fun p => (Finset.mem_sdiff.mp ((hmem_ext p.1.1).mp p.1.2)).1
    have hzToFin_mem_extBox : ∀ p : Orbital extCells b,
        (zToFin ⟨p.1.1, hp_in_boxCells p⟩, p.2) ∈ extBox := by
      intro p
      obtain ⟨_, hp_notA⟩ := Finset.mem_sdiff.mp ((hmem_ext p.1.1).mp p.1.2)
      simp only [extBox, inBox, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_product, and_true, Finset.mem_image]
      rintro ⟨x, hx, heq⟩
      rw [hemb_eq_zToFin x hx] at heq
      have hsub_eq := zToFin.injective heq
      have hz_eq : shiftFn x = p.1.1 := congrArg Subtype.val hsub_eq
      exact hp_notA (by rw [← hz_eq]; exact Finset.mem_image_of_mem shiftFn hx)
    let eExt : Orbital extCells b ≃ {q // q ∈ extBox} :=
      { toFun := fun p => ⟨(zToFin ⟨p.1.1, hp_in_boxCells p⟩, p.2),
          hzToFin_mem_extBox p⟩
        invFun := fun q =>
          let z := (zToFin.symm q.1.1)
          have hz_notA : z.1 ∉ A_shifted := by
            intro hzA
            rw [Finset.mem_image] at hzA
            obtain ⟨x, hx, hxz⟩ := hzA
            have hq_not_in : q.1 ∉ inBox := (Finset.mem_sdiff.mp q.2).2
            apply hq_not_in
            simp only [inBox, Finset.mem_product, Finset.mem_univ, and_true, Finset.mem_image]
            refine ⟨x, hx, ?_⟩
            rw [hemb_eq_zToFin x hx]
            have hsub :
                (⟨shiftFn x, hA_sub_box (Finset.mem_image_of_mem shiftFn hx)⟩ :
                  {z // z ∈ boxCells}) = z :=
              Subtype.ext hxz
            rw [hsub]
            exact zToFin.apply_symm_apply q.1.1
          (⟨z.1, (hmem_ext z.1).mpr (Finset.mem_sdiff.mpr ⟨z.2, hz_notA⟩)⟩, q.1.2)
        left_inv := fun p => by
          rcases p with ⟨⟨x, hx⟩, γ⟩
          ext <;> simp
        right_inv := fun q => by
          rcases q with ⟨⟨y, γ⟩, hq⟩
          ext <;> simp }
    by_cases hext_empty : extCells = ∅
    · have hk0 : k = 0 := by
        have hnot_mem : ∀ z : Fin d → ℤ, z ∉ extCells := fun z hz => by
          rw [hext_empty] at hz
          exact Finset.notMem_empty z hz
        have hempty_orb : IsEmpty (Orbital extCells b) :=
          ⟨fun p => hnot_mem p.1.1 p.1.2⟩
        have hempty_ext : IsEmpty {q // q ∈ extBox} := eExt.symm.isEmpty
        have hextBox_eq : extBox = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          exact fun q hq => hempty_ext.false ⟨q, hq⟩
        dsimp only [k, retR]
        simp [hextBox_eq]
      have hD1 : D_ext = 1 :=
        Matrix.det_eq_one_of_card_eq_zero (by rw [Fintype.card_fin]; exact hk0)
      have hcard0 : m' ^ d - (coreCells P w L).card = 0 := by
        rw [← hextCells_card, hext_empty, Finset.card_empty]
      rw [hD1, norm_one, Real.log_one, hcard0, Nat.cast_zero, zero_mul, zero_add]
      have hUlog_nn : 0 ≤ U + Real.log (2 * (L : ℝ)) := by linarith
      positivity
    · have heExt_coord : ∀ (p : Orbital extCells b) (j : Fin d),
          ((((eExt p).1).1 j : ℕ) : ℤ) = p.1.1 j := fun p j => by
        have hp_box := hp_in_boxCells p
        simp only [boxCells, Fintype.mem_piFinset, Finset.mem_Ico] at hp_box
        exact Int.toNat_of_nonneg (hp_box j).1
      have heExt_orb : ∀ p : Orbital extCells b, ((eExt p).1).2 = p.2 := fun _ => rfl
      exact exterior_nonempty_minor_log_det_le hd hb H E hC_tail hβ_exp htail hint
        P w hw C1 C_side C1' C_box C_bdry C_K C_surf C_rank C_vol
        hC_side_ge1 hC1'_def hC_box_def hC_box_ge4 hC_bdry_def hC_bdry_nn
        hC_K_def hC_surf_def hC_rank_def hC_vol_def
        hL hm'_pos hm'_le_side shift hU u α hu
        extCells hextCells_def hextCells_card extBox eExt heExt_coord heExt_orb
        HR HC hHR_sub hHC_sub hcard_H hHR_le eR eC hD_ext

end AmoebaRonkin.Pipeline.WP3_LocalVolume
end
