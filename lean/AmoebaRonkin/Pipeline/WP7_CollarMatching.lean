/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import AmoebaRonkin.Defs.Model
public import AmoebaRonkin.Paper.Statements
public import AmoebaRonkin.Pipeline.WP3_LocalVolume
public import AmoebaRonkin.Pipeline.WP4_TorusCutting

/-! # WP7: Lemma 6.1 & Remark 6.2 (Bounded-Range Collar Matching)

Proves Lemma 6.1 (general `d ≥ 2`, `w = L^{1 - 1/(2(d+10))}`) and Remark 6.2 (`d = 2`,
`w = L^{7/8}`): defines the explicit hopping-range threshold `collarRangeThreshold d b r0 m M D`
depending ONLY on `(d, b, r0, m, M, D)`, defines the congruent macro-box angular partition of
`Σ = ∂[-1, 1]^d` (and fine-grid perimeter intervals in `d = 2`), and constructs a range-`K_*`
bipartite perfect matching inside `collarCells P r0 w L` connecting the row and column shells
whenever all angular patch imbalances are small. -/

@[expose] public section
noncomputable section

namespace AmoebaRonkin.Pipeline.WP7_CollarMatching

open Matrix Finset Filter BigOperators
open AmoebaRonkin.Pipeline.WP3_LocalVolume
open AmoebaRonkin.Pipeline.WP4_TorusCutting

/-- Bi-Lipschitz constant `C_F = max 1 (max (3M + 2D) (3/m + 2D/m^2)) + 1` (Section 2). -/
def biLipConst (m M D : ℝ) : ℝ :=
  max 1 (max (3 * M + 2 * D) (3 / m + 2 * D / m ^ 2)) + 1

/-- Explicit fixed collar range threshold `K_* = K_*(d, b, r0, m, M, D)` from Section 6:
`C_H = b (20 C_F)^d (1 + C_F r_0)^d`, `c_S = (16 C_F)^{-d}`, `k = ⌈100 (d + 1) (C_H + 1) / c_S⌉`,
`K_* = ⌈20 C_F (k + C_F r0 + 1)⌉`. -/
def collarRangeThreshold (d b r0 : ℕ) (m M D : ℝ) : ℕ :=
  let CF := biLipConst m M D
  let CH := collarPortConst d b CF (r0 : ℝ)
  let cS := collarCellConst d CF
  let k : ℕ := Nat.ceil (100 * ((d : ℝ) + 1) * (CH + 1) / cS)
  Nat.ceil (20 * CF * ((k : ℝ) + CF * (r0 : ℝ) + 1))

/-- Number of macro divisions per face coordinate `J = max 1 ⌈L^a⌉` where `a = 1 / (d + 10)`
(Sections 4 and 6). -/
def macroDivisions (d L : ℕ) : ℕ :=
  max 1 (Nat.ceil ((L : ℝ) ^ (1 / ((d : ℝ) + 10))))

/-- Canonical face index `(axis, sign)` in `Fin d × Bool` of a vector `y ∈ ℝ^d` (`d ≥ 1`),
breaking ties by the smallest coordinate index attaining `|y j| = ‖y‖_∞` and `0 ≤ y j` first. -/
def faceIndexOf {d : ℕ} (hd : 0 < d) (y : Fin d → ℝ) : Fin d × Bool :=
  let S := Finset.univ.filter fun j : Fin d => |y j| = ‖y‖
  if hS : S.Nonempty then
    let j0 := S.min' hS
    (j0, decide (0 ≤ y j0))
  else (⟨0, hd⟩, true)

/-- Angular macro-box index `(face, coords)` in `(Fin d × Bool) × (Fin d → Fin J)` for a
lattice site `x ∈ ℤ^d` with respect to center `L c` and `J` divisions per coordinate on `[-1, 1]`
(Sections 4 and 6; coordinate along `face.1` is fixed to `0`). -/
def macroBoxOfSite {d : ℕ} (hd : 0 < d) (P : RadialProfile d) (L J : ℕ) (hJ : 0 < J)
    (x : Fin d → ℤ) : (Fin d × Bool) × (Fin d → Fin J) :=
  let y : Fin d → ℝ := siteToReal x - (L : ℝ) • P.c
  let face := faceIndexOf hd y
  let ny : ℝ := ‖y‖
  let coords : Fin d → Fin J := fun i =>
    if i = face.1 then ⟨0, hJ⟩
    else
      let u : ℝ := if ny = 0 then 0 else y i / ny
      let idx : ℕ := Int.toNat (Int.floor (((u + 1) / 2) * (J : ℝ)))
      ⟨min (J - 1) idx, Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hJ Nat.one_pos)⟩
  (face, coords)

/-- Charge of an allowed core minor summed over a single macro box `W`. -/
def macroBoxCharge {d b : ℕ} (hd : 0 < d) {P : RadialProfile d} {r0 : ℕ} {w : ℕ → ℝ} {L : ℕ}
    (J : ℕ) (hJ : 0 < J) (W : (Fin d × Bool) × (Fin d → Fin J))
    (I : AllowedCoreMinor P r0 w L b) : ℝ :=
  ∑ x ∈ (holeStrip P r0 w L).filter (fun x => macroBoxOfSite hd P L J hJ x = W),
    minorCharge I x

/-- Fine-grid division count `P_fine(L)` per face coordinate in `d = 2` for Remark 6.2. -/
def fineDivisions2D (b r0 : ℕ) (m M D : ℝ) (L : ℕ) : ℕ :=
  let CF := biLipConst m M D
  let CH := collarPortConst 2 b CF (r0 : ℝ)
  let cS := collarCellConst 2 CF
  let k : ℕ := max 1 (Nat.ceil (100 * (3 : ℝ) * (CH + 1) / cS))
  max 1 (Nat.floor (2 * (L : ℝ) / (k : ℝ)))

/-- Charge of an allowed core minor in `d = 2` summed over a single face interval `[a_idx, b_idx]`
on face `face : Fin 2 × Bool` with fine resolution `P_fine` (Remark 6.2). -/
def faceIntervalCharge2D {b : ℕ} {P : RadialProfile 2} {r0 : ℕ} {w : ℕ → ℝ} {L : ℕ}
    (Pfine : ℕ) (hP : 0 < Pfine) (face : Fin 2 × Bool) (aIdx bIdx : Fin Pfine)
    (I : AllowedCoreMinor P r0 w L b) : ℝ :=
  ∑ x ∈ (holeStrip P r0 w L).filter (fun x =>
      let box := macroBoxOfSite (by omega) P L Pfine hP x
      let other : Fin 2 := if face.1 = 0 then 1 else 0
      box.1 = face ∧ aIdx ≤ box.2 other ∧ box.2 other ≤ bIdx),
    minorCharge I x

/-! ## Section A: Radial Bi-Lipschitz & Cube-Coordinate Geometry -/

private lemma ite_pos {α : Type*} {P : Prop} [Decidable P] (h : P) {a b : α} :
    (if P then a else b) = a := by simp [h]

private lemma ite_neg {α : Type*} {P : Prop} [Decidable P] (h : ¬ P) {a b : α} :
    (if P then a else b) = b := by simp [h]

private def collarStepK (d b r0 : ℕ) (m M D : ℝ) : ℕ :=
  let CF := biLipConst m M D
  let CH := collarPortConst d b CF (r0 : ℝ)
  let cS := collarCellConst d CF
  Nat.ceil (100 * ((d : ℝ) + 1) * (CH + 1) / cS)

private lemma biLipConst_ge_two (m M D : ℝ) : 2 ≤ biLipConst m M D := by
  unfold biLipConst
  linarith [le_max_left (1 : ℝ) (max (3 * M + 2 * D) (3 / m + 2 * D / m ^ 2))]

private lemma radial_props {d : ℕ} (P : RadialProfile d) :
    let CF := biLipConst P.m P.M P.D
    (∀ x : Fin d → ℝ, radialMapInv P.ρ (radialMap P.ρ x) = x) ∧
    (∀ y : Fin d → ℝ, radialMap P.ρ (radialMapInv P.ρ y) = y) ∧
    (∀ x y : Fin d → ℝ, ‖radialMap P.ρ x - radialMap P.ρ y‖ ≤ CF * ‖x - y‖) ∧
    (∀ x y : Fin d → ℝ, ‖radialMapInv P.ρ x - radialMapInv P.ρ y‖ ≤ CF * ‖x - y‖) := by
  intro CF
  have h := AmoebaRonkin.radial_bijection_bilipschitz P.ρ P.m P.M P.D P.hm P.hD P.hlo P.hhi P.hlip
  have hCF1 : 3 * P.M + 2 * P.D ≤ CF := by
    unfold CF biLipConst
    linarith [le_max_left (3 * P.M + 2 * P.D) (3 / P.m + 2 * P.D / P.m ^ 2),
      le_max_right (1 : ℝ) (max (3 * P.M + 2 * P.D) (3 / P.m + 2 * P.D / P.m ^ 2))]
  have hCF2 : 3 / P.m + 2 * P.D / P.m ^ 2 ≤ CF := by
    unfold CF biLipConst
    linarith [le_max_right (3 * P.M + 2 * P.D) (3 / P.m + 2 * P.D / P.m ^ 2),
      le_max_right (1 : ℝ) (max (3 * P.M + 2 * P.D) (3 / P.m + 2 * P.D / P.m ^ 2))]
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  · intro x y
    exact le_trans (h.2.2.2.1 x y) (mul_le_mul_of_nonneg_right hCF1 (norm_nonneg _))
  · intro x y
    exact le_trans (h.2.2.2.2 x y) (mul_le_mul_of_nonneg_right hCF2 (norm_nonneg _))

private lemma collarStepK_props {d b r0 : ℕ} (hd : 2 ≤ d) (hb : 1 ≤ b) (hr0 : 1 ≤ r0)
    (P : RadialProfile d) :
    let CF := biLipConst P.m P.M P.D
    let CH := collarPortConst d b CF (r0 : ℝ)
    let cS := collarCellConst d CF
    let k := collarStepK d b r0 P.m P.M P.D
    300 ≤ k ∧
    300 ≤ (k : ℝ) / (16 * CF) ∧
    3 * CH * (k : ℝ) ^ (d - 1) + 2 * (d : ℝ) < cS * (k : ℝ) ^ d ∧
    20 * CF * ((k : ℝ) + CF * (r0 : ℝ) + 1) ≤ (collarRangeThreshold d b r0 P.m P.M P.D : ℝ) := by
  intro CF CH cS k
  have hCF2 : 2 ≤ CF := biLipConst_ge_two P.m P.M P.D
  have hCF1 : 1 ≤ CF := by linarith
  have hr0R : (1 : ℝ) ≤ (r0 : ℝ) := by exact_mod_cast hr0
  have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hCH_pos : 0 < CH := by unfold CH collarPortConst; positivity
  have hcS_pos : 0 < cS := by unfold cS collarCellConst; positivity
  have hk_le : 100 * ((d : ℝ) + 1) * (CH + 1) / cS ≤ (k : ℝ) := Nat.le_ceil _
  have hpow : 16 * CF ≤ (16 * CF) ^ d := by
    have h1 : (1 : ℝ) ≤ (16 * CF) ^ (d - 1) := one_le_pow₀ (by linarith)
    conv_rhs => rw [show d = 1 + (d - 1) by omega, pow_add, pow_one]
    nlinarith
  have hk_div : 300 ≤ (k : ℝ) / (16 * CF) := by
    have h1 : 300 * (16 * CF) ≤ 100 * ((d : ℝ) + 1) * (CH + 1) / cS := by
      unfold cS collarCellConst
      rw [div_inv_eq_mul]
      have h300 : (300 : ℝ) ≤ 100 * ((d : ℝ) + 1) * (CH + 1) := by nlinarith
      exact mul_le_mul h300 hpow (by linarith) (by linarith)
    have h2 : 300 * (16 * CF) ≤ (k : ℝ) := le_trans h1 hk_le
    rw [le_div_iff₀ (by linarith)]
    exact h2
  have hk300R : (300 : ℝ) ≤ (k : ℝ) := by
    rw [le_div_iff₀ (by linarith)] at hk_div
    nlinarith
  refine ⟨by exact_mod_cast hk300R, hk_div, ?_, ?_⟩
  · exact AmoebaRonkin.collar_capacity_and_radial_flow_conservation.1
      d b k CF (r0 : ℝ) hd hb hCF1 hr0R hk_le
  · unfold collarRangeThreshold
    exact Nat.le_ceil _

private lemma exists_abs_eq_norm {d : ℕ} (hd : 0 < d) (y : Fin d → ℝ) :
    (Finset.univ.filter fun j : Fin d => |y j| = ‖y‖).Nonempty := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  rcases Finset.exists_mem_eq_sup Finset.univ hne (fun j : Fin d => ‖y j‖₊) with ⟨j0, _, hj0⟩
  refine ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ j0, ?_⟩⟩
  rw [Pi.norm_def, hj0]
  simp [Real.norm_eq_abs]

private def cubeBoxOfVec {d : ℕ} (hd : 0 < d) (J : ℕ) (hJ : 0 < J)
    (z : Fin d → ℝ) : (Fin d × Bool) × (Fin d → Fin J) :=
  let face := faceIndexOf hd z
  let nz : ℝ := ‖z‖
  let coords : Fin d → Fin J := fun i =>
    if i = face.1 then ⟨0, hJ⟩
    else
      let u : ℝ := if nz = 0 then 0 else z i / nz
      let idx : ℕ := Int.toNat (Int.floor (((u + 1) / 2) * (J : ℝ)))
      ⟨min (J - 1) idx, Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hJ Nat.one_pos)⟩
  (face, coords)

private lemma faceIndexOf_smul_pos {d : ℕ} (hd : 0 < d) {c : ℝ} (hc : 0 < c) (y : Fin d → ℝ) :
    faceIndexOf hd (c • y) = faceIndexOf hd y := by
  have hnorm : ‖c • y‖ = c * ‖y‖ := by
    rw [norm_smul, Real.norm_of_nonneg hc.le]
  have hS : Finset.univ.filter (fun j : Fin d => |(c • y) j| = ‖c • y‖) =
      Finset.univ.filter (fun j : Fin d => |y j| = ‖y‖) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.smul_apply, smul_eq_mul,
      abs_mul, abs_of_pos hc, hnorm, mul_right_inj' hc.ne']
  unfold faceIndexOf
  dsimp only
  split_ifs with h1 h2 h2
  · have hmin : (Finset.univ.filter (fun j : Fin d => |(c • y) j| = ‖c • y‖)).min' h1 =
        (Finset.univ.filter (fun j : Fin d => |y j| = ‖y‖)).min' h2 := by
      congr 1
    refine Prod.ext hmin ?_
    rw [hmin]
    simp only [Pi.smul_apply, smul_eq_mul, decide_eq_decide]
    exact mul_nonneg_iff_of_pos_left hc
  · exfalso; exact h2 (hS ▸ h1)
  · exfalso; exact h1 (hS.symm ▸ h2)
  · rfl

private lemma cubeBoxOfVec_smul_pos {d : ℕ} (hd : 0 < d) (J : ℕ) (hJ : 0 < J)
    {c : ℝ} (hc : 0 < c) (y : Fin d → ℝ) :
    cubeBoxOfVec hd J hJ (c • y) = cubeBoxOfVec hd J hJ y := by
  have hf : faceIndexOf hd (c • y) = faceIndexOf hd y := faceIndexOf_smul_pos hd hc y
  have hnorm : ‖c • y‖ = c * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hc.le]
  unfold cubeBoxOfVec
  ext1
  · exact hf
  · funext i
    dsimp only
    rw [hf]
    by_cases hi : i = (faceIndexOf hd y).1
    · simp [hi]
    · have hu : (if ‖c • y‖ = 0 then (0 : ℝ) else (c • y) i / ‖c • y‖) =
          (if ‖y‖ = 0 then 0 else y i / ‖y‖) := by
        rw [hnorm]
        by_cases hy : ‖y‖ = 0
        · simp [hy]
        · have hcy : c * ‖y‖ ≠ 0 := mul_ne_zero hc.ne' hy
          simp only [hy, hcy, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
          exact mul_div_mul_left (y i) ‖y‖ hc.ne'
      simp only [hi, ↓reduceIte, hu]

private lemma macroBoxOfSite_eq_cubeBoxOfVec {d : ℕ} (hd : 0 < d) (P : RadialProfile d)
    (L J : ℕ) (hJ : 0 < J) (x : Fin d → ℤ) :
    macroBoxOfSite hd P L J hJ x =
      cubeBoxOfVec hd J hJ (radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)) := by
  set y : Fin d → ℝ := siteToReal x - (L : ℝ) • P.c
  change cubeBoxOfVec hd J hJ y = cubeBoxOfVec hd J hJ (radialMapInv P.ρ y)
  by_cases hy : y = 0
  · simp [radialMapInv, hy]
  · have hunit : ‖‖y‖⁻¹ • y‖ = 1 := by
      have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hρ : 0 < P.ρ (‖y‖⁻¹ • y) := lt_of_lt_of_le P.hm (P.hlo _ hunit)
    have hc : 0 < (P.ρ (‖y‖⁻¹ • y))⁻¹ := inv_pos.mpr hρ
    have hz : radialMapInv P.ρ y = (P.ρ (‖y‖⁻¹ • y))⁻¹ • y := by simp [radialMapInv, hy]
    rw [hz, cubeBoxOfVec_smul_pos hd J hJ hc y]

private lemma mem_latticeCells_iff {d : ℕ} (P : RadialProfile d) (L : ℕ) (x : Fin d → ℤ) :
    x ∈ latticeCells P L ↔
      ‖radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)‖ < (L : ℝ) := by
  unfold latticeCells
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun h => h.2, fun hz => ⟨fun i => ?_, hz⟩⟩
  set R : ℤ := Int.ceil ((P.M + ‖P.c‖) * (L : ℝ)) + 2
  set y : Fin d → ℝ := siteToReal x - (L : ℝ) • P.c
  have hM_pos : 0 < P.M := lt_of_lt_of_le P.hm P.hM
  have hy_bound : ‖y‖ ≤ P.M * (L : ℝ) := by
    by_cases hy : y = 0
    · simp [hy]; positivity
    · have hunit : ‖‖y‖⁻¹ • y‖ = 1 := by
        have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
      have hρ_pos : 0 < P.ρ (‖y‖⁻¹ • y) := lt_of_lt_of_le P.hm (P.hlo _ hunit)
      have hρ_hi : P.ρ (‖y‖⁻¹ • y) ≤ P.M := P.hhi _ hunit
      have hzn : ‖radialMapInv P.ρ y‖ = (P.ρ (‖y‖⁻¹ • y))⁻¹ * ‖y‖ := by
        simp only [radialMapInv, hy, ↓reduceIte, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le)]
      have h1 : ‖y‖ = P.ρ (‖y‖⁻¹ • y) * ‖radialMapInv P.ρ y‖ := by
        rw [hzn, ← mul_assoc, mul_inv_cancel₀ hρ_pos.ne', one_mul]
      calc ‖y‖ = P.ρ (‖y‖⁻¹ • y) * ‖radialMapInv P.ρ y‖ := h1
        _ ≤ P.M * (L : ℝ) := mul_le_mul hρ_hi hz.le (norm_nonneg _) hM_pos.le
  have hx_eq : siteToReal x = y + (L : ℝ) • P.c := (sub_add_cancel _ _).symm
  have hx_norm : ‖siteToReal x‖ ≤ (R : ℝ) := by
    calc ‖siteToReal x‖ = ‖y + (L : ℝ) • P.c‖ := by rw [hx_eq]
      _ ≤ ‖y‖ + ‖(L : ℝ) • P.c‖ := norm_add_le _ _
      _ = ‖y‖ + (L : ℝ) * ‖P.c‖ := by
          rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg L)]
      _ ≤ P.M * (L : ℝ) + (L : ℝ) * ‖P.c‖ := by linarith
      _ = (P.M + ‖P.c‖) * (L : ℝ) := by ring
      _ ≤ (Int.ceil ((P.M + ‖P.c‖) * (L : ℝ)) : ℝ) := Int.le_ceil _
      _ ≤ (R : ℝ) := by push_cast [R]; linarith
  have hxi : |(x i : ℝ)| ≤ (R : ℝ) := by
    have h1 : ‖siteToReal x i‖ ≤ ‖siteToReal x‖ := norm_le_pi_norm (siteToReal x) i
    simpa [siteToReal, Real.norm_eq_abs] using le_trans h1 hx_norm
  have hlo : (-(R : ℤ) : ℝ) ≤ (x i : ℝ) := by
    have h1 : -(R : ℝ) ≤ (x i : ℝ) := by linarith [(abs_le.mp hxi).1]
    simpa using h1
  have hhi : (x i : ℝ) ≤ (R : ℝ) := (abs_le.mp hxi).2
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

private lemma mem_coreCells_iff {d : ℕ} (P : RadialProfile d) (w : ℕ → ℝ) (L : ℕ)
    (hw : 0 ≤ w L) (x : Fin d → ℤ) :
    x ∈ coreCells P w L ↔
      ‖radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)‖ < (L : ℝ) - w L := by
  unfold coreCells
  rw [Finset.mem_filter, mem_latticeCells_iff]
  exact ⟨fun h => h.2, fun h => ⟨by linarith, h⟩⟩

private lemma holeStrip_subset_collarCells {d : ℕ} (P : RadialProfile d) (r0 : ℕ)
    (w : ℕ → ℝ) (L : ℕ) :
    holeStrip P r0 w L ⊆ collarCells P r0 w L := by
  intro x hx
  unfold holeStrip at hx
  unfold collarCells
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
  have hxΛ : x ∈ latticeCells P L := (Finset.mem_filter.mp hx.1).1
  rcases hx.2 with ⟨δ, hδ, hnot⟩
  refine ⟨hxΛ, Or.inr ⟨δ, fun i => ?_, hnot⟩⟩
  have hi := hδ i
  omega

private lemma shell_subset_collarCells {d : ℕ} (P : RadialProfile d) (r0 : ℕ)
    (w : ℕ → ℝ) (L : ℕ) {x : Fin d → ℤ} (hxΛ : x ∈ latticeCells P L)
    (hxA : x ∉ coreCells P w L) :
    x ∈ collarCells P r0 w L := by
  unfold collarCells
  simp only [Finset.mem_filter]
  exact ⟨hxΛ, Or.inl hxA⟩

private lemma holeStrip_radius_bounds {d : ℕ} (P : RadialProfile d) (r0 : ℕ)
    (w : ℕ → ℝ) (L : ℕ) (hw : 0 ≤ w L) {x : Fin d → ℤ} (hx : x ∈ holeStrip P r0 w L) :
    let CF := biLipConst P.m P.M P.D
    let z := radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)
    (L : ℝ) - w L - CF * (r0 : ℝ) ≤ ‖z‖ ∧ ‖z‖ < (L : ℝ) - w L := by
  intro CF z
  unfold holeStrip at hx
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hx
  have hlt : ‖z‖ < (L : ℝ) - w L := (mem_coreCells_iff P w L hw x).mp hx.1
  rcases hx.2 with ⟨δ, hδ, hnot⟩
  have hge : (L : ℝ) - w L ≤ ‖radialMapInv P.ρ (siteToReal (x + δ) - (L : ℝ) • P.c)‖ := by
    by_contra h
    push Not at h
    exact hnot ((mem_coreCells_iff P w L hw (x + δ)).mpr h)
  have hδ_norm : ‖(siteToReal (x + δ) - (L : ℝ) • P.c) - (siteToReal x - (L : ℝ) • P.c)‖ ≤
      (r0 : ℝ) := by
    refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg r0)).mpr fun i => ?_
    have hi := hδ i
    have hsub : ((siteToReal (x + δ) - (L : ℝ) • P.c) - (siteToReal x - (L : ℝ) • P.c)) i =
        (δ i : ℝ) := by
      simp [siteToReal]
    rw [hsub, Real.norm_eq_abs, abs_le]
    exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩
  have hlip := (radial_props P).2.2.2 (siteToReal (x + δ) - (L : ℝ) • P.c)
    (siteToReal x - (L : ℝ) • P.c)
  have hCF0 : 0 ≤ CF := by linarith [biLipConst_ge_two P.m P.M P.D]
  have hdiff : ‖radialMapInv P.ρ (siteToReal (x + δ) - (L : ℝ) • P.c)‖ - ‖z‖ ≤ CF * (r0 : ℝ) := by
    calc ‖radialMapInv P.ρ (siteToReal (x + δ) - (L : ℝ) • P.c)‖ - ‖z‖
        ≤ ‖radialMapInv P.ρ (siteToReal (x + δ) - (L : ℝ) • P.c) - z‖ := norm_sub_norm_le _ _
      _ ≤ CF * ‖(siteToReal (x + δ) - (L : ℝ) • P.c) - (siteToReal x - (L : ℝ) • P.c)‖ := hlip
      _ ≤ CF * (r0 : ℝ) := mul_le_mul_of_nonneg_left hδ_norm hCF0
  exact ⟨by linarith, hlt⟩

private lemma maxDistInt_le_of_norm_le {d : ℕ} {x1 x2 : Fin d → ℤ} {K : ℕ}
    (h : ‖siteToReal x1 - siteToReal x2‖ ≤ (K : ℝ)) :
    maxDistInt x1 x2 ≤ K := by
  unfold maxDistInt
  refine Finset.sup_le fun i _ => ?_
  have hi : ‖(siteToReal x1 - siteToReal x2) i‖ ≤ (K : ℝ) :=
    le_trans (norm_le_pi_norm (siteToReal x1 - siteToReal x2) i) h
  have habs : (((x1 i - x2 i).natAbs : ℕ) : ℝ) ≤ (K : ℝ) := by
    have h1 : (((x1 i - x2 i).natAbs : ℕ) : ℝ) = |(x1 i : ℝ) - (x2 i : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub]
    rw [h1]
    simpa [siteToReal, Real.norm_eq_abs] using hi
  exact_mod_cast habs

/-! ## Section B: Valid Columns, Column Adjacency, Grid Cells, Occupancy, Range & Port Bounds -/

private abbrev ColType (d Pfine : ℕ) := (Fin d × Bool) × (Fin d → Fin Pfine)

private def validCols (d Pfine : ℕ) (hPf : 0 < Pfine) : Finset (ColType d Pfine) :=
  Finset.univ.filter fun col => col.2 col.1.1 = ⟨0, hPf⟩

private lemma cubeBoxOfVec_mem_validCols {d : ℕ} (hd : 0 < d) (Pfine : ℕ) (hPf : 0 < Pfine)
    (z : Fin d → ℝ) :
    cubeBoxOfVec hd Pfine hPf z ∈ validCols d Pfine hPf := by
  unfold validCols cubeBoxOfVec
  simp

private lemma macroBoxOfSite_mem_validCols {d : ℕ} (hd : 0 < d) (P : RadialProfile d)
    (L Pfine : ℕ) (hPf : 0 < Pfine) (x : Fin d → ℤ) :
    macroBoxOfSite hd P L Pfine hPf x ∈ validCols d Pfine hPf := by
  rw [macroBoxOfSite_eq_cubeBoxOfVec]
  exact cubeBoxOfVec_mem_validCols hd Pfine hPf _

private def colAdj {d Pfine : ℕ} (c1 c2 : ColType d Pfine) : Prop :=
  (c1.1 = c2.1 ∧ ∃ i0 : Fin d, i0 ≠ c1.1.1 ∧
    ((c1.2 i0 : ℤ) - (c2.2 i0 : ℤ)).natAbs = 1 ∧
    ∀ i : Fin d, i ≠ i0 → c1.2 i = c2.2 i) ∨
  (c1.1.1 ≠ c2.1.1 ∧
    (c1.2 c2.1.1).val = (if c2.1.2 then Pfine - 1 else 0) ∧
    (c2.2 c1.1.1).val = (if c1.1.2 then Pfine - 1 else 0) ∧
    ∀ i : Fin d, i ≠ c1.1.1 → i ≠ c2.1.1 → c1.2 i = c2.2 i)

private instance {d Pfine : ℕ} : DecidableRel (@colAdj d Pfine) := by
  intro c1 c2
  unfold colAdj
  infer_instance

private lemma colAdj_symm {d Pfine : ℕ} {c1 c2 : ColType d Pfine} (h : colAdj c1 c2) :
    colAdj c2 c1 := by
  rcases h with ⟨hface, i0, hi0, hdiff, hrest⟩ | ⟨hax, hc1, hc2, hrest⟩
  · refine Or.inl ⟨hface.symm, i0, ?_, ?_, fun i hi => (hrest i hi).symm⟩
    · rwa [← hface]
    · rw [show ((c2.2 i0 : ℤ) - (c1.2 i0 : ℤ)) = -((c1.2 i0 : ℤ) - (c2.2 i0 : ℤ)) by ring,
        Int.natAbs_neg]
      exact hdiff
  · refine Or.inr ⟨hax.symm, hc2, hc1, fun i hi1 hi2 => (hrest i hi2 hi1).symm⟩

private lemma colAdj_ne {d Pfine : ℕ} {c1 c2 : ColType d Pfine} (h : colAdj c1 c2) :
    c1 ≠ c2 := by
  intro heq
  subst heq
  rcases h with ⟨_, i0, _, hdiff, _⟩ | ⟨hax, _⟩
  · simp at hdiff
  · exact hax rfl

private lemma validCols_colAdj_degree_le {d Pfine : ℕ} (hPf : 0 < Pfine)
    {c1 : ColType d Pfine} (_hc1_val : c1 ∈ validCols d Pfine hPf) :
    ((validCols d Pfine hPf).filter (fun c2 => colAdj c1 c2)).card ≤ 2 * d := by
  let neighborOf : {i : Fin d // i ≠ c1.1.1} × Bool → ColType d Pfine := fun p =>
    let i0 := p.1.1
    if p.2 then
      if hlt : (c1.2 i0).val + 1 < Pfine then
        (c1.1, Function.update c1.2 i0 ⟨(c1.2 i0).val + 1, hlt⟩)
      else
        ((i0, true), fun i =>
          if i = i0 then ⟨0, hPf⟩
          else if i = c1.1.1 then ⟨if c1.1.2 then Pfine - 1 else 0, by cases c1.1.2 <;> simp <;> omega⟩
          else c1.2 i)
    else
      if hgt : 0 < (c1.2 i0).val then
        (c1.1, Function.update c1.2 i0 ⟨(c1.2 i0).val - 1, by omega⟩)
      else
        ((i0, false), fun i =>
          if i = i0 then ⟨0, hPf⟩
          else if i = c1.1.1 then ⟨if c1.1.2 then Pfine - 1 else 0, by cases c1.1.2 <;> simp <;> omega⟩
          else c1.2 i)
  have hsub : (validCols d Pfine hPf).filter (fun c2 => colAdj c1 c2) ⊆
      Finset.univ.image neighborOf := by
    intro c2 hc2
    simp only [Finset.mem_filter, validCols] at hc2
    have hc2_zero : c2.2 c2.1.1 = ⟨0, hPf⟩ := hc2.1.2
    rcases hc2.2 with ⟨hface, i0, hi0, hdiff, hrest⟩ | ⟨hax, hb1, hb2, hrest⟩
    · simp only [Finset.mem_image, Finset.mem_univ, true_and]
      have hor : (c2.2 i0).val = (c1.2 i0).val + 1 ∨ (c1.2 i0).val = (c2.2 i0).val + 1 := by
        omega
      rcases hor with hplus | hminus
      · refine ⟨(⟨i0, hi0⟩, true), ?_⟩
        have hlt : (c1.2 i0).val + 1 < Pfine := by rw [← hplus]; exact (c2.2 i0).isLt
        simp only [neighborOf, ↓reduceIte, hlt]
        ext1
        · exact hface
        · funext i
          by_cases hi : i = i0
          · subst hi; simp [Function.update, Fin.ext_iff, hplus]
          · simp [Function.update, hi, hrest i hi]
      · refine ⟨(⟨i0, hi0⟩, false), ?_⟩
        have hgt : 0 < (c1.2 i0).val := by omega
        simp only [neighborOf, Bool.false_eq_true, ↓reduceIte, hgt]
        ext1
        · exact hface
        · funext i
          by_cases hi : i = i0
          · subst hi; simp [Function.update, Fin.ext_iff]; omega
          · simp [Function.update, hi, hrest i hi]
    · simp only [Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨(⟨c2.1.1, hax.symm⟩, c2.1.2), ?_⟩
      cases hsgn : c2.1.2
      · rw [hsgn] at hb1
        simp only [Bool.false_eq_true, ↓reduceIte] at hb1
        have hng : ¬ (0 < (c1.2 c2.1.1).val) := by omega
        simp only [neighborOf, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, hng]
        ext1
        · ext <;> simp [hsgn]
        · funext i
          by_cases hi1 : i = c2.1.1
          · subst hi1; simp [hc2_zero]
          · by_cases hi2 : i = c1.1.1
            · subst hi2; simp only [hi1, ↓reduceIte]; exact Fin.ext hb2.symm
            · simp [hi1, hi2, hrest i hi2 hi1]
      · rw [hsgn] at hb1
        simp only [↓reduceIte] at hb1
        have hnl : ¬ ((c1.2 c2.1.1).val + 1 < Pfine) := by omega
        simp only [neighborOf, ↓reduceIte, ↓reduceDIte, hnl]
        ext1
        · ext <;> simp [hsgn]
        · funext i
          by_cases hi1 : i = c2.1.1
          · subst hi1; simp [hc2_zero]
          · by_cases hi2 : i = c1.1.1
            · subst hi2; simp only [hi1, ↓reduceIte]; exact Fin.ext hb2.symm
            · simp [hi1, hi2, hrest i hi2 hi1]
  calc ((validCols d Pfine hPf).filter (fun c2 => colAdj c1 c2)).card
      ≤ (Finset.univ.image neighborOf).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset ({i : Fin d // i ≠ c1.1.1} × Bool)).card := Finset.card_image_le
    _ = Fintype.card {i : Fin d // i ≠ c1.1.1} * 2 := by
        simp [Fintype.card_prod]
    _ ≤ d * 2 := Nat.mul_le_mul_right 2 (by simp)
    _ = 2 * d := mul_comm d 2

private def layOfSite {d : ℕ} (P : RadialProfile d) (w : ℕ → ℝ) (L Hlay : ℕ) (hH : 0 < Hlay)
    (x : Fin d → ℤ) : Fin Hlay :=
  let s : ℝ := ‖radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)‖
  let idx : ℕ := Int.toNat (Int.floor (((s - ((L : ℝ) - w L)) / w L) * (Hlay : ℝ)))
  ⟨min (Hlay - 1) idx, Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hH Nat.one_pos)⟩

private def zRef {d : ℕ} (wL : ℝ) (L Pfine Hlay : ℕ) (col : ColType d Pfine) (lay : ℕ) :
    Fin d → ℝ :=
  let s0 : ℝ := (L : ℝ) - wL + (lay : ℝ) * (wL / (Hlay : ℝ))
  let Δu : ℝ := 2 / (Pfine : ℝ)
  fun i =>
    if i = col.1.1 then (if col.1.2 then s0 else -s0)
    else s0 * (-1 + ((col.2 i).val : ℝ) * Δu)

private lemma cubeBoxOfVec_closed_bounds {d : ℕ} (hd : 0 < d) (Pfine : ℕ) (hPf : 0 < Pfine)
    {z : Fin d → ℝ} (hz : z ≠ 0) {col : ColType d Pfine}
    (hcol : cubeBoxOfVec hd Pfine hPf z = col) :
    let s := ‖z‖
    let Δu := 2 / (Pfine : ℝ)
    z col.1.1 = (if col.1.2 then s else -s) ∧
    ∀ i : Fin d, i ≠ col.1.1 →
      -1 + ((col.2 i).val : ℝ) * Δu ≤ z i / s ∧
      z i / s ≤ -1 + (((col.2 i).val : ℝ) + 1) * Δu := by
  intro s Δu
  have hs_pos : 0 < s := norm_pos_iff.mpr hz
  have hPf_pos : (0 : ℝ) < (Pfine : ℝ) := Nat.cast_pos.mpr hPf
  have hΔu_pos : 0 < Δu := by unfold Δu; positivity
  have hface : faceIndexOf hd z = col.1 := by rw [← hcol]; rfl
  have hS : (Finset.univ.filter fun j : Fin d => |z j| = ‖z‖).Nonempty := exists_abs_eq_norm hd z
  have hface_def : ( (Finset.univ.filter fun j : Fin d => |z j| = ‖z‖).min' hS,
      decide (0 ≤ z ((Finset.univ.filter fun j : Fin d => |z j| = ‖z‖).min' hS)) ) = col.1 := by
    simpa [faceIndexOf, hS] using hface
  have hax_eq : (Finset.univ.filter fun j : Fin d => |z j| = ‖z‖).min' hS = col.1.1 :=
    congrArg Prod.fst hface_def
  have hax_mem : col.1.1 ∈ Finset.univ.filter (fun j : Fin d => |z j| = ‖z‖) := by
    rw [← hax_eq]
    exact Finset.min'_mem _ hS
  have hax_abs : |z col.1.1| = s := (Finset.mem_filter.mp hax_mem).2
  have hsgn_eq : decide (0 ≤ z col.1.1) = col.1.2 := by
    rw [← hax_eq]
    exact congrArg Prod.snd hface_def
  refine ⟨?_, ?_⟩
  · cases hsgn : col.1.2
    · rw [hsgn] at hsgn_eq
      have hneg : z col.1.1 < 0 := by simpa using hsgn_eq
      rw [abs_of_neg hneg] at hax_abs
      simp; linarith
    · rw [hsgn] at hsgn_eq
      have hnonneg : 0 ≤ z col.1.1 := of_decide_eq_true hsgn_eq
      rw [abs_of_nonneg hnonneg] at hax_abs
      simp [hax_abs]
  · intro i hi
    have hci : col.2 i = (cubeBoxOfVec hd Pfine hPf z).2 i := by rw [hcol]
    have hci_val : (col.2 i).val =
        min (Pfine - 1) (Int.toNat (Int.floor (((z i / s + 1) / 2) * (Pfine : ℝ)))) := by
      rw [hci]
      unfold cubeBoxOfVec
      simp [hface, hi, s, hs_pos.ne']
    have hu_abs : |z i| ≤ s := by
      simpa [Real.norm_eq_abs, s] using norm_le_pi_norm z i
    have hu_lo : -1 ≤ z i / s := by
      rw [le_div_iff₀ hs_pos]; linarith [(abs_le.mp hu_abs).1]
    have hu_hi : z i / s ≤ 1 := by
      rw [div_le_iff₀ hs_pos]; linarith [(abs_le.mp hu_abs).2]
    set t : ℝ := ((z i / s + 1) / 2) * (Pfine : ℝ)
    have ht0 : 0 ≤ t := mul_nonneg (by linarith [hu_lo]) (Nat.cast_nonneg Pfine)
    have ht_hi : t ≤ (Pfine : ℝ) := by
      unfold t
      calc ((z i / s + 1) / 2) * (Pfine : ℝ)
          ≤ ((1 + 1) / 2) * (Pfine : ℝ) := by gcongr
        _ = (Pfine : ℝ) := by ring
    set n : ℤ := Int.floor t
    have hn0 : 0 ≤ n := Int.floor_nonneg.mpr ht0
    have hn_le : (n : ℝ) ≤ t := Int.floor_le t
    have ht_lt : t < (n : ℝ) + 1 := Int.lt_floor_add_one t
    have hnat : ((Int.toNat n : ℕ) : ℝ) = (n : ℝ) := by
      have : ((Int.toNat n : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn0
      exact_mod_cast this
    have ht_bounds : ((col.2 i).val : ℝ) ≤ t ∧ t ≤ ((col.2 i).val : ℝ) + 1 := by
      rw [hci_val]
      by_cases hm : Int.toNat n ≤ Pfine - 1
      · rw [Nat.min_eq_right hm, hnat]
        exact ⟨hn_le, ht_lt.le⟩
      · push Not at hm
        rw [Nat.min_eq_left hm.le]
        have hPf_le : Pfine ≤ Int.toNat n := by omega
        have hPf_leR : (Pfine : ℝ) ≤ (n : ℝ) := by
          rw [← hnat]; exact_mod_cast hPf_le
        have hteq : t = (Pfine : ℝ) := le_antisymm ht_hi (le_trans hPf_leR hn_le)
        have hsub : ((Pfine - 1 : ℕ) : ℝ) + 1 = (Pfine : ℝ) := by
          rw [Nat.cast_sub hPf, Nat.cast_one]; ring
        rw [hteq, hsub]
        exact ⟨by linarith, le_rfl⟩
    have hrel : z i / s = -1 + t * Δu := by
      unfold t Δu
      field_simp [hPf_pos.ne']
      ring
    rw [hrel]
    exact ⟨by nlinarith [ht_bounds.1], by nlinarith [ht_bounds.2]⟩

private lemma layOfSite_closed_bounds {d : ℕ} (P : RadialProfile d) (w : ℕ → ℝ)
    (L Hlay : ℕ) (hH : 0 < Hlay) (hw : 0 < w L) {x : Fin d → ℤ}
    (hlo : (L : ℝ) - w L ≤ ‖radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)‖)
    (hhi : ‖radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)‖ < (L : ℝ)) :
    let s := ‖radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)‖
    let lay := (layOfSite P w L Hlay hH x).val
    let Δr := w L / (Hlay : ℝ)
    (L : ℝ) - w L + (lay : ℝ) * Δr ≤ s ∧ s ≤ (L : ℝ) - w L + ((lay : ℝ) + 1) * Δr := by
  intro s lay Δr
  have hHR : (0 : ℝ) < (Hlay : ℝ) := Nat.cast_pos.mpr hH
  set τ : ℝ := ((s - ((L : ℝ) - w L)) / w L) * (Hlay : ℝ)
  have hτ0 : 0 ≤ τ := by
    unfold τ
    have : 0 ≤ s - ((L : ℝ) - w L) := by linarith
    positivity
  have hτ_lt : τ < (Hlay : ℝ) := by
    unfold τ
    have h1 : (s - ((L : ℝ) - w L)) / w L < 1 := by
      rw [div_lt_one hw]; linarith
    calc ((s - ((L : ℝ) - w L)) / w L) * (Hlay : ℝ)
        < 1 * (Hlay : ℝ) := mul_lt_mul_of_pos_right h1 hHR
      _ = (Hlay : ℝ) := one_mul _
  set n : ℤ := Int.floor τ
  have hn0 : 0 ≤ n := Int.floor_nonneg.mpr hτ0
  have hn_lt : n < (Hlay : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hτ_lt)
  have htoNat : Int.toNat n ≤ Hlay - 1 := by omega
  have hlay_eq : lay = Int.toNat n := by
    unfold lay layOfSite
    dsimp only
    exact Nat.min_eq_right htoNat
  have hlayR : (lay : ℝ) = (n : ℝ) := by
    rw [hlay_eq]
    have : ((Int.toNat n : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn0
    exact_mod_cast this
  have hn_le : (lay : ℝ) ≤ τ := by rw [hlayR]; exact Int.floor_le τ
  have hτ_le : τ ≤ (lay : ℝ) + 1 := by rw [hlayR]; exact (Int.lt_floor_add_one τ).le
  have hs_eq : s = (L : ℝ) - w L + τ * Δr := by
    unfold τ Δr
    field_simp [hw.ne', hHR.ne']
    ring
  have hΔr_pos : 0 < Δr := by unfold Δr; positivity
  rw [hs_eq]
  exact ⟨by nlinarith, by nlinarith⟩

private lemma shellSite_z_dist_zRef {d : ℕ} (hd : 0 < d) (P : RadialProfile d) (w : ℕ → ℝ)
    (L Pfine Hlay : ℕ) (hPf : 0 < Pfine) (hH : 0 < Hlay) {B : ℝ}
    (hw_pos : 0 < w L) (hLw_pos : 0 < (L : ℝ) - w L)
    (hPf_step : 2 * (L : ℝ) / (Pfine : ℝ) ≤ 2 * B)
    (hH_step : w L / (Hlay : ℝ) ≤ 2 * B)
    {x : Fin d → ℤ} (hxΛ : x ∈ latticeCells P L) (hxA : x ∉ coreCells P w L) :
    let col := macroBoxOfSite hd P L Pfine hPf x
    let lay := (layOfSite P w L Hlay hH x).val
    ‖radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c) - zRef (w L) L Pfine Hlay col lay‖ ≤
      4 * B := by
  intro col lay
  have hB0 : 0 ≤ B := by
    have : 0 < w L / (Hlay : ℝ) := div_pos hw_pos (Nat.cast_pos.mpr hH)
    linarith
  set z := radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)
  have hs_hi : ‖z‖ < (L : ℝ) := (mem_latticeCells_iff P L x).mp hxΛ
  have hs_lo : (L : ℝ) - w L ≤ ‖z‖ := by
    by_contra h
    push Not at h
    exact hxA ((mem_coreCells_iff P w L hw_pos.le x).mpr h)
  have hs_pos : 0 < ‖z‖ := lt_of_lt_of_le hLw_pos hs_lo
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hs_pos.ne'
  have hcol_z : cubeBoxOfVec hd Pfine hPf z = col :=
    (macroBoxOfSite_eq_cubeBoxOfVec hd P L Pfine hPf x).symm
  have hcb := cubeBoxOfVec_closed_bounds hd Pfine hPf hz_ne hcol_z
  have hlb := layOfSite_closed_bounds P w L Hlay hH hw_pos hs_lo hs_hi
  set s0 : ℝ := (L : ℝ) - w L + (lay : ℝ) * (w L / (Hlay : ℝ))
  set Δu : ℝ := 2 / (Pfine : ℝ)
  have hs_diff : |‖z‖ - s0| ≤ 2 * B := by
    rw [abs_le]
    exact ⟨by linarith [hlb.1], by linarith [hlb.2, hH_step]⟩
  refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun i => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  unfold zRef
  by_cases hi : i = col.1.1
  · subst hi
    simp only [↓reduceIte, hcb.1]
    cases col.1.2 <;> simp only [↓reduceIte, Bool.false_eq_true]
    · rw [show -‖z‖ - -s0 = -(‖z‖ - s0) by ring, abs_neg]
      exact le_trans hs_diff (by linarith)
    · exact le_trans hs_diff (by linarith)
  · simp only [hi, ↓reduceIte]
    set u0 : ℝ := -1 + ((col.2 i).val : ℝ) * Δu
    have hu := hcb.2 i hi
    have hu0_abs : |u0| ≤ 1 := by
      have hPf_pos : (0 : ℝ) < (Pfine : ℝ) := Nat.cast_pos.mpr hPf
      have h1 : 0 ≤ ((col.2 i).val : ℝ) * Δu := by unfold Δu; positivity
      have h2 : ((col.2 i).val : ℝ) * Δu ≤ 2 := by
        unfold Δu
        rw [mul_div_assoc', div_le_iff₀ hPf_pos]
        have hlt : ((col.2 i).val : ℝ) ≤ (Pfine : ℝ) := by exact_mod_cast (col.2 i).isLt.le
        linarith
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hsplit : z i - s0 * u0 = ‖z‖ * (z i / ‖z‖ - u0) + (‖z‖ - s0) * u0 := by
      rw [mul_sub, mul_div_cancel₀ (z i) hs_pos.ne']; ring
    have hu_diff : |z i / ‖z‖ - u0| ≤ Δu := by
      have hΔu0 : 0 ≤ Δu := by unfold Δu; positivity
      rw [abs_le]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hLΔu : ‖z‖ * Δu ≤ 2 * B := by
      have hΔu0 : 0 ≤ Δu := by unfold Δu; positivity
      calc ‖z‖ * Δu ≤ (L : ℝ) * Δu := mul_le_mul_of_nonneg_right hs_hi.le hΔu0
        _ = 2 * (L : ℝ) / (Pfine : ℝ) := by unfold Δu; ring
        _ ≤ 2 * B := hPf_step
    rw [hsplit]
    calc |‖z‖ * (z i / ‖z‖ - u0) + (‖z‖ - s0) * u0|
        ≤ |‖z‖ * (z i / ‖z‖ - u0)| + |(‖z‖ - s0) * u0| := abs_add_le _ _
      _ = ‖z‖ * |z i / ‖z‖ - u0| + |‖z‖ - s0| * |u0| := by
          rw [abs_mul, abs_mul, abs_of_pos hs_pos]
      _ ≤ ‖z‖ * Δu + (2 * B) * 1 := by
          gcongr
      _ ≤ 2 * B + 2 * B := by linarith
      _ = 4 * B := by ring

private lemma holeStrip_z_dist_zRef0 {d : ℕ} (hd : 0 < d) (P : RadialProfile d)
    (r0 : ℕ) (w : ℕ → ℝ) (L Pfine Hlay : ℕ) (hPf : 0 < Pfine) {B : ℝ}
    (hw_nonneg : 0 ≤ w L)
    (hLw_rad : biLipConst P.m P.M P.D * (r0 : ℝ) < (L : ℝ) - w L)
    (hPf_step : 2 * (L : ℝ) / (Pfine : ℝ) ≤ 2 * B)
    {x : Fin d → ℤ} (hx : x ∈ holeStrip P r0 w L) :
    let CF := biLipConst P.m P.M P.D
    let col := macroBoxOfSite hd P L Pfine hPf x
    let z := radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)
    let z0 := zRef (w L) L Pfine Hlay col 0
    |z col.1.1 - z0 col.1.1| ≤ CF * (r0 : ℝ) ∧
    ∀ i : Fin d, |z i - z0 i| ≤ 2 * B + CF * (r0 : ℝ) := by
  intro CF col z z0
  have hrad := holeStrip_radius_bounds P r0 w L hw_nonneg hx
  have hs_pos : 0 < ‖z‖ := by linarith [hrad.1]
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hs_pos.ne'
  have hs_lt_L : ‖z‖ ≤ (L : ℝ) := by linarith [hrad.2]
  have hcol_z : cubeBoxOfVec hd Pfine hPf z = col :=
    (macroBoxOfSite_eq_cubeBoxOfVec hd P L Pfine hPf x).symm
  have hcb := cubeBoxOfVec_closed_bounds hd Pfine hPf hz_ne hcol_z
  set s0 : ℝ := (L : ℝ) - w L
  have hs0_eq : (L : ℝ) - w L + ((0 : ℕ) : ℝ) * (w L / (Hlay : ℝ)) = s0 := by simp [s0]
  have hs_diff : |‖z‖ - s0| ≤ CF * (r0 : ℝ) := by
    rw [abs_le]
    exact ⟨by linarith [hrad.1], by
      have : 0 ≤ CF * (r0 : ℝ) := mul_nonneg (by linarith [biLipConst_ge_two P.m P.M P.D]) (Nat.cast_nonneg r0)
      linarith [hrad.2]⟩
  have hax_diff : |z col.1.1 - z0 col.1.1| ≤ CF * (r0 : ℝ) := by
    unfold z0 zRef
    simp only [↓reduceIte, hs0_eq, hcb.1]
    cases col.1.2 <;> simp only [↓reduceIte, Bool.false_eq_true]
    · rw [show -‖z‖ - -s0 = -(‖z‖ - s0) by ring, abs_neg]; exact hs_diff
    · exact hs_diff
  refine ⟨hax_diff, fun i => ?_⟩
  by_cases hi : i = col.1.1
  · subst hi
    have hB0 : 0 ≤ 2 * B := by
      have : 0 ≤ 2 * (L : ℝ) / (Pfine : ℝ) := by positivity
      linarith
    linarith [hax_diff]
  · unfold z0 zRef
    simp only [hi, ↓reduceIte, hs0_eq]
    set Δu : ℝ := 2 / (Pfine : ℝ)
    set u0 : ℝ := -1 + ((col.2 i).val : ℝ) * Δu
    have hu := hcb.2 i hi
    have hu0_abs : |u0| ≤ 1 := by
      have hPf_pos : (0 : ℝ) < (Pfine : ℝ) := Nat.cast_pos.mpr hPf
      have h1 : 0 ≤ ((col.2 i).val : ℝ) * Δu := by unfold Δu; positivity
      have h2 : ((col.2 i).val : ℝ) * Δu ≤ 2 := by
        unfold Δu
        rw [mul_div_assoc', div_le_iff₀ hPf_pos]
        have hlt : ((col.2 i).val : ℝ) ≤ (Pfine : ℝ) := by exact_mod_cast (col.2 i).isLt.le
        linarith
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    have hsplit : z i - s0 * u0 = ‖z‖ * (z i / ‖z‖ - u0) + (‖z‖ - s0) * u0 := by
      rw [mul_sub, mul_div_cancel₀ (z i) hs_pos.ne']; ring
    have hu_diff : |z i / ‖z‖ - u0| ≤ Δu := by
      rw [abs_le]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hLΔu : ‖z‖ * Δu ≤ 2 * B := by
      have hΔu0 : 0 ≤ Δu := by unfold Δu; positivity
      calc ‖z‖ * Δu ≤ (L : ℝ) * Δu := mul_le_mul_of_nonneg_right hs_lt_L hΔu0
        _ = 2 * (L : ℝ) / (Pfine : ℝ) := by unfold Δu; ring
        _ ≤ 2 * B := hPf_step
    have hCFr0_nn : 0 ≤ CF * (r0 : ℝ) :=
      mul_nonneg (by linarith [biLipConst_ge_two P.m P.M P.D]) (Nat.cast_nonneg r0)
    rw [hsplit]
    calc |‖z‖ * (z i / ‖z‖ - u0) + (‖z‖ - s0) * u0|
        ≤ |‖z‖ * (z i / ‖z‖ - u0)| + |(‖z‖ - s0) * u0| := abs_add_le _ _
      _ = ‖z‖ * |z i / ‖z‖ - u0| + |‖z‖ - s0| * |u0| := by
          rw [abs_mul, abs_mul, abs_of_pos hs_pos]
      _ ≤ ‖z‖ * Δu + (CF * (r0 : ℝ)) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hu_diff hs_pos.le)
            (mul_le_mul hs_diff hu0_abs (abs_nonneg _) hCFr0_nn)
      _ ≤ 2 * B + CF * (r0 : ℝ) := by linarith

private lemma zRef_vert_dist {d : ℕ} (wL : ℝ) (L Pfine Hlay : ℕ) (hPf : 0 < Pfine)
    (col : ColType d Pfine) (lay : ℕ) {B : ℝ}
    (hH_step : wL / (Hlay : ℝ) ≤ 2 * B) (hH_pos : 0 ≤ wL / (Hlay : ℝ)) :
    ‖zRef wL L Pfine Hlay col (lay + 1) - zRef wL L Pfine Hlay col lay‖ ≤ 2 * B := by
  have hB0 : 0 ≤ 2 * B := le_trans hH_pos hH_step
  refine (pi_norm_le_iff_of_nonneg hB0).mpr fun i => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  unfold zRef
  set Δr : ℝ := wL / (Hlay : ℝ)
  have hs_diff : ((L : ℝ) - wL + ((lay + 1 : ℕ) : ℝ) * Δr) -
      ((L : ℝ) - wL + (lay : ℝ) * Δr) = Δr := by push_cast; ring
  by_cases hi : i = col.1.1
  · subst hi
    simp only [↓reduceIte]
    cases col.1.2 <;> simp only [↓reduceIte, Bool.false_eq_true]
    · rw [show -((L : ℝ) - wL + ((lay + 1 : ℕ) : ℝ) * Δr) - -((L : ℝ) - wL + (lay : ℝ) * Δr) =
          -Δr by linarith [hs_diff], abs_neg, abs_of_nonneg hH_pos]
      exact hH_step
    · rw [hs_diff, abs_of_nonneg hH_pos]
      exact hH_step
  · simp only [hi, ↓reduceIte]
    set Δu : ℝ := 2 / (Pfine : ℝ)
    set u0 : ℝ := -1 + ((col.2 i).val : ℝ) * Δu
    have hu0_abs : |u0| ≤ 1 := by
      have hPf_pos : (0 : ℝ) < (Pfine : ℝ) := Nat.cast_pos.mpr hPf
      have h1 : 0 ≤ ((col.2 i).val : ℝ) * Δu := by unfold Δu; positivity
      have h2 : ((col.2 i).val : ℝ) * Δu ≤ 2 := by
        unfold Δu; rw [mul_div_assoc', div_le_iff₀ hPf_pos]
        have hlt : ((col.2 i).val : ℝ) ≤ (Pfine : ℝ) := by exact_mod_cast (col.2 i).isLt.le
        linarith
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    rw [show ((L : ℝ) - wL + ((lay + 1 : ℕ) : ℝ) * Δr) * u0 -
          ((L : ℝ) - wL + (lay : ℝ) * Δr) * u0 = Δr * u0 by linarith [congrArg (· * u0) hs_diff],
        abs_mul, abs_of_nonneg hH_pos]
    calc Δr * |u0| ≤ Δr * 1 := mul_le_mul_of_nonneg_left hu0_abs hH_pos
      _ = Δr := mul_one _
      _ ≤ 2 * B := hH_step

private lemma zRef_horiz_dist {d : ℕ} (wL : ℝ) (L Pfine Hlay : ℕ) (hPf : 0 < Pfine)
    {c1 c2 : ColType d Pfine} (hadj : colAdj c1 c2) {lay : ℕ} (hlay : lay < Hlay)
    {B : ℝ} (hw_pos : 0 < wL) (hLw_pos : 0 < (L : ℝ) - wL)
    (hPf_step : 2 * (L : ℝ) / (Pfine : ℝ) ≤ 2 * B) :
    ‖zRef wL L Pfine Hlay c1 lay - zRef wL L Pfine Hlay c2 lay‖ ≤ 2 * B := by
  have hPf_pos : (0 : ℝ) < (Pfine : ℝ) := Nat.cast_pos.mpr hPf
  have hH_pos : (0 : ℝ) < (Hlay : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hlay)
  set s0 : ℝ := (L : ℝ) - wL + (lay : ℝ) * (wL / (Hlay : ℝ))
  set Δu : ℝ := 2 / (Pfine : ℝ)
  have hs0_pos : 0 < s0 := by
    unfold s0
    have : 0 ≤ (lay : ℝ) * (wL / (Hlay : ℝ)) := by positivity
    linarith
  have hs0_le : s0 ≤ (L : ℝ) := by
    unfold s0
    have h1 : (lay : ℝ) ≤ (Hlay : ℝ) := by exact_mod_cast hlay.le
    have h2 : (lay : ℝ) * (wL / (Hlay : ℝ)) ≤ (Hlay : ℝ) * (wL / (Hlay : ℝ)) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    rw [mul_div_cancel₀ _ hH_pos.ne'] at h2
    linarith
  have hs0Δu : s0 * Δu ≤ 2 * B := by
    calc s0 * Δu ≤ (L : ℝ) * Δu := mul_le_mul_of_nonneg_right hs0_le (by unfold Δu; positivity)
      _ = 2 * (L : ℝ) / (Pfine : ℝ) := by unfold Δu; ring
      _ ≤ 2 * B := hPf_step
  have hB0 : 0 ≤ 2 * B := le_trans (by unfold Δu; positivity) hs0Δu
  refine (pi_norm_le_iff_of_nonneg hB0).mpr fun i => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  unfold zRef
  rcases hadj with ⟨hface, i0, hi0, hdiff, hrest⟩ | ⟨hax, hb1, hb2, hrest⟩
  · rw [← hface]
    by_cases hi : i = c1.1.1
    · subst hi; simp [hB0]
    · simp only [hi, ↓reduceIte]
      by_cases hii0 : i = i0
      · subst hii0
        have h1 : |(((c1.2 i).val : ℝ) - ((c2.2 i).val : ℝ))| = 1 := by
          have : (((c1.2 i : ℤ) - (c2.2 i : ℤ)).natAbs : ℝ) = 1 := by exact_mod_cast hdiff
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub] at this
          simpa using this
        change |s0 * (-1 + ((c1.2 i).val : ℝ) * Δu) - s0 * (-1 + ((c2.2 i).val : ℝ) * Δu)| ≤ 2 * B
        rw [show s0 * (-1 + ((c1.2 i).val : ℝ) * Δu) - s0 * (-1 + ((c2.2 i).val : ℝ) * Δu) =
              s0 * Δu * (((c1.2 i).val : ℝ) - ((c2.2 i).val : ℝ)) by ring,
            abs_mul, h1, mul_one, abs_of_nonneg (by unfold Δu; positivity)]
        exact hs0Δu
      · rw [hrest i hii0]; simp [hB0]
  · by_cases hi1 : i = c1.1.1
    · subst hi1
      have hi2 : c1.1.1 ≠ c2.1.1 := hax
      simp only [↓reduceIte, hi2, hb2]
      cases c1.1.2
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero, mul_neg,
          mul_one, sub_self, abs_zero]
        exact hB0
      · simp only [↓reduceIte]
        change |s0 - s0 * (-1 + ((Pfine - 1 : ℕ) : ℝ) * Δu)| ≤ 2 * B
        have hsub : -1 + ((Pfine - 1 : ℕ) : ℝ) * Δu = 1 - Δu := by
          unfold Δu
          rw [Nat.cast_sub hPf, Nat.cast_one]
          field_simp [hPf_pos.ne']; ring
        rw [hsub, show s0 - s0 * (1 - Δu) = s0 * Δu by ring,
          abs_of_nonneg (by unfold Δu; positivity)]
        exact hs0Δu
    · by_cases hi2 : i = c2.1.1
      · subst hi2
        simp only [hi1, ↓reduceIte, hb1]
        cases c2.1.2
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero, mul_neg,
            mul_one, sub_self, abs_zero]
          exact hB0
        · simp only [↓reduceIte]
          change |s0 * (-1 + ((Pfine - 1 : ℕ) : ℝ) * Δu) - s0| ≤ 2 * B
          have hsub : -1 + ((Pfine - 1 : ℕ) : ℝ) * Δu = 1 - Δu := by
            unfold Δu
            rw [Nat.cast_sub hPf, Nat.cast_one]
            field_simp [hPf_pos.ne']; ring
          rw [hsub, show s0 * (1 - Δu) - s0 = -(s0 * Δu) by ring, abs_neg,
            abs_of_nonneg (by unfold Δu; positivity)]
          exact hs0Δu
      · simp only [hi1, hi2, ↓reduceIte, hrest i hi1 hi2, sub_self, abs_zero]
        exact hB0

private lemma cubeBoxOfVec_of_strict_interior {d : ℕ} (hd : 0 < d) (Pfine : ℕ) (hPf : 0 < Pfine)
    {col : ColType d Pfine} (hcol : col ∈ validCols d Pfine hPf)
    {z : Fin d → ℝ} {s : ℝ} (hs : 0 < s)
    (hax : z col.1.1 = if col.1.2 then s else -s)
    (htan : ∀ i : Fin d, i ≠ col.1.1 →
      -1 + ((col.2 i).val : ℝ) * (2 / (Pfine : ℝ)) < z i / s ∧
      z i / s < -1 + (((col.2 i).val : ℝ) + 1) * (2 / (Pfine : ℝ))) :
    ‖z‖ = s ∧ cubeBoxOfVec hd Pfine hPf z = col := by
  have hPf_pos : (0 : ℝ) < (Pfine : ℝ) := Nat.cast_pos.mpr hPf
  have hax_abs : |z col.1.1| = s := by
    rw [hax]
    cases col.1.2 <;> simp [abs_of_pos hs]
  have htan_abs : ∀ i : Fin d, i ≠ col.1.1 → |z i| < s := by
    intro i hi
    have h := htan i hi
    have hlo : -1 < z i / s := by
      have : 0 ≤ ((col.2 i).val : ℝ) * (2 / (Pfine : ℝ)) := by positivity
      linarith [h.1]
    have hhi : z i / s < 1 := by
      have hle : (((col.2 i).val : ℝ) + 1) * (2 / (Pfine : ℝ)) ≤ 2 := by
        rw [mul_div_assoc', div_le_iff₀ hPf_pos]
        have : (col.2 i).val + 1 ≤ Pfine := (col.2 i).isLt
        have : ((col.2 i).val : ℝ) + 1 ≤ (Pfine : ℝ) := by exact_mod_cast this
        linarith
      linarith [h.2]
    rw [lt_div_iff₀ hs] at hlo
    rw [div_lt_iff₀ hs] at hhi
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hnorm : ‖z‖ = s := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg hs.le).mpr fun i => ?_
      rw [Real.norm_eq_abs]
      by_cases hi : i = col.1.1
      · subst hi; exact hax_abs.le
      · exact (htan_abs i hi).le
    · have := norm_le_pi_norm z col.1.1
      rwa [Real.norm_eq_abs, hax_abs] at this
  refine ⟨hnorm, ?_⟩
  have hS_eq : Finset.univ.filter (fun j : Fin d => |z j| = ‖z‖) = {col.1.1} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hnorm]
    refine ⟨fun hj => ?_, fun hj => by subst hj; exact hax_abs⟩
    by_contra hne
    exact (htan_abs j hne).ne hj
  have hface : faceIndexOf hd z = col.1 := by
    unfold faceIndexOf
    dsimp only
    have hSne : (Finset.univ.filter fun j : Fin d => |z j| = ‖z‖).Nonempty := by
      rw [hS_eq]; exact Finset.singleton_nonempty _
    simp only [hSne, ↓reduceDIte]
    have hmin : (Finset.univ.filter fun j : Fin d => |z j| = ‖z‖).min' hSne = col.1.1 := by
      have hm : (Finset.univ.filter fun j : Fin d => |z j| = ‖z‖).min' hSne ∈
          ({col.1.1} : Finset (Fin d)) := hS_eq ▸ Finset.min'_mem _ hSne
      exact Finset.mem_singleton.mp hm
    refine Prod.ext hmin ?_
    rw [hmin, hax]
    cases col.1.2 <;> simp [hs.le, hs]
  unfold cubeBoxOfVec
  ext1
  · exact hface
  · funext i
    dsimp only
    rw [hface]
    by_cases hi : i = col.1.1
    · subst hi
      simp only [↓reduceIte]
      exact ((Finset.mem_filter.mp hcol).2).symm
    · simp only [hi, ↓reduceIte, hnorm, hs.ne']
      have h := htan i hi
      have hlo : ((col.2 i).val : ℝ) < ((z i / s + 1) / 2) * (Pfine : ℝ) := by
        have h1 := mul_lt_mul_of_pos_right (show (col.2 i).val * (2 / (Pfine : ℝ)) < z i / s + 1 by linarith [h.1]) hPf_pos
        have h2 : ((col.2 i).val : ℝ) * (2 / (Pfine : ℝ)) * (Pfine : ℝ) = 2 * ((col.2 i).val : ℝ) := by
          field_simp [hPf_pos.ne']
        rw [h2] at h1
        linarith
      have hhi : ((z i / s + 1) / 2) * (Pfine : ℝ) < ((col.2 i).val : ℝ) + 1 := by
        have h1 := mul_lt_mul_of_pos_right (show z i / s + 1 < (((col.2 i).val : ℝ) + 1) * (2 / (Pfine : ℝ)) by linarith [h.2]) hPf_pos
        have h2 : (((col.2 i).val : ℝ) + 1) * (2 / (Pfine : ℝ)) * (Pfine : ℝ) = 2 * (((col.2 i).val : ℝ) + 1) := by
          field_simp [hPf_pos.ne']
        rw [h2] at h1
        linarith
      have hfl : Int.floor (((z i / s + 1) / 2) * (Pfine : ℝ)) = ((col.2 i).val : ℤ) :=
        Int.floor_eq_iff.mpr ⟨by exact_mod_cast hlo.le, by exact_mod_cast hhi⟩
      have hle : (col.2 i).val ≤ Pfine - 1 := by omega
      ext
      dsimp only
      rw [hfl, Int.toNat_natCast]
      exact Nat.min_eq_right hle

private lemma cell_occupancy_lower_bound {d b r0 : ℕ} (hd : 2 ≤ d) (hb : 1 ≤ b) (hr0 : 1 ≤ r0)
    (P : RadialProfile d) (w : ℕ → ℝ) (L Pfine Hlay : ℕ) (hPf : 0 < Pfine) (hH : 0 < Hlay)
    (hw_pos : 0 < w L) (hw_le : w L ≤ (L : ℝ) / 5)
    (hPf_lb : (collarStepK d b r0 P.m P.M P.D : ℝ) ≤ 2 * (L : ℝ) / (Pfine : ℝ))
    (hH_lb : (collarStepK d b r0 P.m P.M P.D : ℝ) ≤ w L / (Hlay : ℝ))
    {col : ColType d Pfine} (hcol : col ∈ validCols d Pfine hPf) (lay : Fin Hlay) :
    let CF := biLipConst P.m P.M P.D
    let k := collarStepK d b r0 P.m P.M P.D
    let shellSites := ((latticeCells P L) \ (coreCells P w L)).filter (fun x =>
      macroBoxOfSite (by omega) P L Pfine hPf x = col ∧ layOfSite P w L Hlay hH x = lay)
    collarCellConst d CF * (k : ℝ) ^ d ≤ (shellSites.card : ℝ) := by
  intro CF k shellSites
  have hd0 : 0 < d := by omega
  have hCF2 : 2 ≤ CF := biLipConst_ge_two P.m P.M P.D
  have hk_props := collarStepK_props hd hb hr0 P
  have hk_div : 300 ≤ (k : ℝ) / (16 * CF) := hk_props.2.1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by linarith [hk_props.1])
  have hPf_pos : (0 : ℝ) < (Pfine : ℝ) := Nat.cast_pos.mpr hPf
  have hH_pos : (0 : ℝ) < (Hlay : ℝ) := Nat.cast_pos.mpr hH
  set Δr : ℝ := w L / (Hlay : ℝ)
  set Δu : ℝ := 2 / (Pfine : ℝ)
  have hLw : (4 / 5 : ℝ) * (L : ℝ) ≤ (L : ℝ) - w L := by linarith
  have hL_pos : 0 < (L : ℝ) := by linarith
  have hLw_pos : 0 < (L : ℝ) - w L := by linarith
  set s_lo : ℝ := (L : ℝ) - w L + (lay.val : ℝ) * Δr
  set s_mid : ℝ := s_lo + Δr / 2
  have hs_lo_ge : (L : ℝ) - w L ≤ s_lo := by
    unfold s_lo; have : 0 ≤ (lay.val : ℝ) * Δr := by positivity
    linarith
  have hs_hi_le : s_lo + Δr ≤ (L : ℝ) := by
    unfold s_lo Δr
    have h1 : ((lay.val : ℝ) + 1) ≤ (Hlay : ℝ) := by exact_mod_cast lay.isLt
    have h2 : ((lay.val : ℝ) + 1) * (w L / (Hlay : ℝ)) ≤ (Hlay : ℝ) * (w L / (Hlay : ℝ)) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    rw [mul_div_cancel₀ _ hH_pos.ne'] at h2
    linarith
  set z_mid : Fin d → ℝ := fun i =>
    if i = col.1.1 then (if col.1.2 then s_mid else -s_mid)
    else s_mid * (-1 + (((col.2 i).val : ℝ) + 1 / 2) * Δu)
  set x_mid : Fin d → ℝ := (L : ℝ) • P.c + radialMap P.ρ z_mid
  set rx : ℝ := (k : ℝ) / (8 * CF)
  have hrx_pos : 0 < rx := by unfold rx; positivity
  set m_nat : ℕ := Nat.ceil ((k : ℝ) / (16 * CF))
  have hm_pos : 1 ≤ m_nat := by
    have : (1 : ℝ) ≤ (k : ℝ) / (16 * CF) := by linarith
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hm_le : (m_nat : ℝ) ≤ (3 / 2 : ℝ) * rx := by
    have h1 : (m_nat : ℝ) < (k : ℝ) / (16 * CF) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (3 / 2 : ℝ) * rx = 3 * ((k : ℝ) / (16 * CF)) := by unfold rx; ring
    linarith
  let box : Finset (Fin d → ℤ) := Fintype.piFinset fun j : Fin d =>
    Finset.Ico (Int.ceil (x_mid j - (3 / 4 : ℝ) * rx))
      (Int.ceil (x_mid j - (3 / 4 : ℝ) * rx) + (m_nat : ℤ))
  have hbox_sub : box ⊆ shellSites := by
    intro x hx
    have hxm : ‖siteToReal x - x_mid‖ < rx := by
      refine (pi_norm_lt_iff hrx_pos).mpr fun j => ?_
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt]
      have hxj := (Fintype.mem_piFinset.mp hx) j
      rw [Finset.mem_Ico] at hxj
      set z0 : ℤ := Int.ceil (x_mid j - (3 / 4 : ℝ) * rx)
      have hlo1 : x_mid j - (3 / 4 : ℝ) * rx ≤ (z0 : ℝ) := Int.le_ceil _
      have hlo2 : (z0 : ℝ) ≤ (x j : ℝ) := by exact_mod_cast hxj.1
      have hhi1 : (x j : ℝ) ≤ (z0 : ℝ) + (m_nat : ℝ) - 1 := by
        have : x j ≤ z0 + (m_nat : ℤ) - 1 := by omega
        exact_mod_cast this
      have hhi2 : (z0 : ℝ) < x_mid j - (3 / 4 : ℝ) * rx + 1 := Int.ceil_lt_add_one _
      dsimp only [siteToReal]
      exact ⟨by linarith, by linarith⟩
    set z : Fin d → ℝ := radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)
    have hz_mid_inv : radialMapInv P.ρ (x_mid - (L : ℝ) • P.c) = z_mid := by
      have h1 : x_mid - (L : ℝ) • P.c = radialMap P.ρ z_mid := add_sub_cancel_left _ _
      rw [h1, (radial_props P).1 z_mid]
    have hzm : ‖z - z_mid‖ < (k : ℝ) / 8 := by
      rw [← hz_mid_inv]
      have hlip := (radial_props P).2.2.2 (siteToReal x - (L : ℝ) • P.c) (x_mid - (L : ℝ) • P.c)
      have hsub : (siteToReal x - (L : ℝ) • P.c) - (x_mid - (L : ℝ) • P.c) = siteToReal x - x_mid := by
        abel
      rw [hsub] at hlip
      calc ‖z - radialMapInv P.ρ (x_mid - (L : ℝ) • P.c)‖
          ≤ CF * ‖siteToReal x - x_mid‖ := hlip
        _ < CF * rx := mul_lt_mul_of_pos_left hxm (by linarith)
        _ = (k : ℝ) / 8 := by unfold rx; field_simp [show CF ≠ 0 by linarith]
    set s : ℝ := if col.1.2 then z col.1.1 else -z col.1.1
    have hs_diff : |s - s_mid| < (k : ℝ) / 8 := by
      have h1 : |z col.1.1 - z_mid col.1.1| < (k : ℝ) / 8 := by
        have := lt_of_le_of_lt (norm_le_pi_norm (z - z_mid) col.1.1) hzm
        simpa [Real.norm_eq_abs] using this
      dsimp only [s, z_mid] at h1 ⊢
      simp only [↓reduceIte] at h1
      cases hsgn : col.1.2
      · rw [hsgn] at h1
        simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        rwa [show -z col.1.1 - s_mid = -(z col.1.1 - -s_mid) by ring, abs_neg]
      · rw [hsgn] at h1
        simpa only [↓reduceIte] using h1
    have hs_bounds : s_lo < s ∧ s < s_lo + Δr := by
      rw [abs_lt] at hs_diff
      dsimp only [s_mid] at hs_diff
      exact ⟨by linarith [hH_lb, hs_diff.1], by linarith [hH_lb, hs_diff.2]⟩
    have hs_pos : 0 < s := by linarith
    have hz_ax : z col.1.1 = if col.1.2 then s else -s := by
      dsimp only [s]
      cases col.1.2 <;> simp
    have htan : ∀ i : Fin d, i ≠ col.1.1 →
        -1 + ((col.2 i).val : ℝ) * Δu < z i / s ∧
        z i / s < -1 + (((col.2 i).val : ℝ) + 1) * Δu := by
      intro i hi
      set um : ℝ := -1 + (((col.2 i).val : ℝ) + 1 / 2) * Δu
      have hum_abs : |um| ≤ 1 := by
        have h1 : 0 ≤ (((col.2 i).val : ℝ) + 1 / 2) * Δu := by unfold Δu; positivity
        have h2 : (((col.2 i).val : ℝ) + 1 / 2) * Δu ≤ 2 := by
          unfold Δu; rw [mul_div_assoc', div_le_iff₀ hPf_pos]
          have : (col.2 i).val + 1 ≤ Pfine := (col.2 i).isLt
          have : ((col.2 i).val : ℝ) + 1 ≤ (Pfine : ℝ) := by exact_mod_cast this
          linarith
        rw [abs_le]
        dsimp only [um]
        exact ⟨by linarith, by linarith⟩
      have hzi_diff : |z i - z_mid i| < (k : ℝ) / 8 := by
        have := lt_of_le_of_lt (norm_le_pi_norm (z - z_mid) i) hzm
        simpa [Real.norm_eq_abs] using this
      have hzm_i : z_mid i = s_mid * um := by dsimp only [z_mid, um]; simp [hi]
      have hnum : |z i - s * um| < (k : ℝ) / 4 := by
        have hsplit : z i - s * um = (z i - z_mid i) + (s_mid - s) * um := by rw [hzm_i]; ring
        rw [hsplit]
        calc |(z i - z_mid i) + (s_mid - s) * um|
            ≤ |z i - z_mid i| + |(s_mid - s) * um| := abs_add_le _ _
          _ = |z i - z_mid i| + |s - s_mid| * |um| := by rw [abs_mul, abs_sub_comm s_mid s]
          _ < (k : ℝ) / 8 + ((k : ℝ) / 8) * 1 := by
              have hprod : |s - s_mid| * |um| ≤ ((k : ℝ) / 8) * 1 :=
                mul_le_mul hs_diff.le hum_abs (abs_nonneg _) (by positivity)
              linarith
          _ = (k : ℝ) / 4 := by ring
      have hLw_Δu : (k : ℝ) / 4 ≤ s * (Δu / 2) := by
        have h1 : (k : ℝ) ≤ (L : ℝ) * Δu := by
          simpa [Δu, mul_div_assoc', mul_comm] using hPf_lb
        have h2 : (4 / 5 : ℝ) * (k : ℝ) ≤ ((L : ℝ) - w L) * Δu := by
          calc (4 / 5 : ℝ) * (k : ℝ)
              ≤ (4 / 5 : ℝ) * ((L : ℝ) * Δu) := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = ((4 / 5 : ℝ) * (L : ℝ)) * Δu := by ring
            _ ≤ ((L : ℝ) - w L) * Δu := mul_le_mul_of_nonneg_right hLw (by unfold Δu; positivity)
        have h3 : ((L : ℝ) - w L) * Δu ≤ s * Δu :=
          mul_le_mul_of_nonneg_right (le_trans hs_lo_ge hs_bounds.1.le) (by unfold Δu; positivity)
        linarith
      have hdiv : |z i / s - um| < Δu / 2 := by
        rw [show z i / s - um = (z i - s * um) / s by field_simp [hs_pos.ne'],
          abs_div, abs_of_pos hs_pos, div_lt_iff₀ hs_pos]
        linarith
      rw [abs_lt] at hdiv
      unfold um at hdiv
      exact ⟨by linarith [hdiv.1], by linarith [hdiv.2]⟩
    have hstrict := cubeBoxOfVec_of_strict_interior hd0 Pfine hPf hcol hs_pos hz_ax htan
    have hnorm : ‖z‖ = s := hstrict.1
    have hxΛ : x ∈ latticeCells P L := (mem_latticeCells_iff P L x).mpr (by linarith [hs_bounds.2, hs_hi_le])
    have hxA : x ∉ coreCells P w L := by
      rw [mem_coreCells_iff P w L hw_pos.le x]
      linarith [hs_lo_ge, hs_bounds.1]
    have hlay_eq : layOfSite P w L Hlay hH x = lay := by
      have hτ_lo : (lay.val : ℝ) < ((s - ((L : ℝ) - w L)) / w L) * (Hlay : ℝ) := by
        have h1 : (lay.val : ℝ) * Δr < s - ((L : ℝ) - w L) := by dsimp only [s_lo] at hs_bounds; linarith [hs_bounds.1]
        have this := (div_lt_div_iff_of_pos_right hw_pos).mpr h1
        calc (lay.val : ℝ) = (lay.val : ℝ) * Δr / w L * (Hlay : ℝ) := by
              dsimp only [Δr]; field_simp [hw_pos.ne', hH_pos.ne']
          _ < (s - ((L : ℝ) - w L)) / w L * (Hlay : ℝ) :=
              mul_lt_mul_of_pos_right this hH_pos
      have hτ_hi : ((s - ((L : ℝ) - w L)) / w L) * (Hlay : ℝ) < (lay.val : ℝ) + 1 := by
        have h1 : s - ((L : ℝ) - w L) < ((lay.val : ℝ) + 1) * (w L / (Hlay : ℝ)) := by
          dsimp only [s_lo, Δr] at hs_bounds; linarith [hs_bounds.2]
        have this := (div_lt_div_iff_of_pos_right hw_pos).mpr h1
        calc (s - ((L : ℝ) - w L)) / w L * (Hlay : ℝ)
            < (((lay.val : ℝ) + 1) * (w L / (Hlay : ℝ))) / w L * (Hlay : ℝ) :=
              mul_lt_mul_of_pos_right this hH_pos
          _ = (lay.val : ℝ) + 1 := by field_simp [hw_pos.ne', hH_pos.ne']
      have hfl : Int.floor (((s - ((L : ℝ) - w L)) / w L) * (Hlay : ℝ)) = (lay.val : ℤ) :=
        Int.floor_eq_iff.mpr ⟨by exact_mod_cast hτ_lo.le, by exact_mod_cast hτ_hi⟩
      ext
      unfold layOfSite
      dsimp only
      change min (Hlay - 1) (Int.toNat (Int.floor (((‖z‖ - ((L : ℝ) - w L)) / w L) * (Hlay : ℝ)))) = lay.val
      rw [hnorm, hfl, Int.toNat_natCast]
      exact Nat.min_eq_right (by omega)
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxΛ, hxA⟩, ?_, hlay_eq⟩
    rw [macroBoxOfSite_eq_cubeBoxOfVec]
    exact hstrict.2
  have hbox_card : box.card = m_nat ^ d := by
    unfold box
    rw [Fintype.card_piFinset]
    have h1 : ∀ j : Fin d, (Finset.Ico (Int.ceil (x_mid j - (3 / 4 : ℝ) * rx))
        (Int.ceil (x_mid j - (3 / 4 : ℝ) * rx) + (m_nat : ℤ))).card = m_nat := by
      intro j
      rw [Int.card_Ico]
      simp
    simp [h1]
  have hm_ge : (k : ℝ) / (16 * CF) ≤ (m_nat : ℝ) := Nat.le_ceil _
  calc collarCellConst d CF * (k : ℝ) ^ d
      = ((k : ℝ) / (16 * CF)) ^ d := by
        unfold collarCellConst
        rw [div_pow, inv_mul_eq_div]
    _ ≤ (m_nat : ℝ) ^ d := pow_le_pow_left₀ (by positivity) hm_ge d
    _ = (box.card : ℝ) := by exact_mod_cast hbox_card.symm
    _ ≤ (shellSites.card : ℝ) := by exact_mod_cast Finset.card_le_card hbox_sub

private lemma prod_fin_split {d : ℕ} (ax : Fin d) (t : Fin d → ℝ) (A B : ℝ)
    (h0 : ∀ i, 0 ≤ t i)
    (hax : t ax ≤ A) (hother : ∀ i, i ≠ ax → t i ≤ B) :
    ∏ i : Fin d, t i ≤ A * B ^ (d - 1) := by
  rw [← Finset.mul_prod_erase Finset.univ t (Finset.mem_univ ax)]
  have hcard : (Finset.univ.erase ax).card = d - 1 := by
    simp [Finset.card_erase_of_mem]
  have hp : ∏ i ∈ Finset.univ.erase ax, t i ≤ ∏ _i ∈ Finset.univ.erase ax, B := by
    refine Finset.prod_le_prod₀ (fun i _ => h0 i) (fun i hi => ?_)
    exact hother i (Finset.ne_of_mem_erase hi)
  rw [Finset.prod_const, hcard] at hp
  have hA : 0 ≤ A := le_trans (h0 ax) hax
  have hp0 : 0 ≤ ∏ i ∈ Finset.univ.erase ax, t i := Finset.prod_nonneg (fun i _ => h0 i)
  exact mul_le_mul hax hp hp0 hA

private lemma portSites_card_upper_bound {d b r0 : ℕ} (hd : 2 ≤ d) (hb : 1 ≤ b) (hr0 : 1 ≤ r0)
    (P : RadialProfile d) (w : ℕ → ℝ) (L Pfine Hlay : ℕ) (hPf : 0 < Pfine)
    (hw_nonneg : 0 ≤ w L)
    (hLw_rad : biLipConst P.m P.M P.D * (r0 : ℝ) < (L : ℝ) - w L)
    (hPf_ub : 2 * (L : ℝ) / (Pfine : ℝ) ≤ 2 * (collarStepK d b r0 P.m P.M P.D : ℝ))
    (col : ColType d Pfine) :
    let CF := biLipConst P.m P.M P.D
    let k := collarStepK d b r0 P.m P.M P.D
    let portSites := (holeStrip P r0 w L).filter (fun x =>
      macroBoxOfSite (by omega) P L Pfine hPf x = col)
    (portSites.card : ℝ) ≤ (20 * CF) ^ d * (1 + CF * (r0 : ℝ)) ^ d * (k : ℝ) ^ (d - 1) := by
  intro CF k portSites
  have hd0 : 0 < d := by omega
  have hCF2 : 2 ≤ CF := biLipConst_ge_two P.m P.M P.D
  have hr0R : (1 : ℝ) ≤ (r0 : ℝ) := by exact_mod_cast hr0
  have hk_props := collarStepK_props hd hb hr0 P
  have hk300 : (300 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_props.1
  let z0 : Fin d → ℝ := zRef (w L) L Pfine Hlay col 0
  let boxIdx : (Fin d → ℤ) → (Fin d → ℤ) := fun x i =>
    Int.floor (radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c) i - z0 i)
  let R_rad : ℤ := Nat.ceil (CF * (r0 : ℝ))
  let R_tan : ℤ := Nat.ceil (2 * (k : ℝ) + CF * (r0 : ℝ))
  let zBoxes : Finset (Fin d → ℤ) := Fintype.piFinset fun i : Fin d =>
    if i = col.1.1 then Finset.Icc (-R_rad) R_rad else Finset.Icc (-R_tan) R_tan
  have himg_sub : portSites.image boxIdx ⊆ zBoxes := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
    have hxf := Finset.mem_filter.mp hx
    have hdist := holeStrip_z_dist_zRef0 hd0 P r0 w L Pfine Hlay hPf hw_nonneg hLw_rad hPf_ub hxf.1
    rw [hxf.2] at hdist
    refine Fintype.mem_piFinset.mpr fun i => ?_
    by_cases hi : i = col.1.1
    · subst hi
      simp only [↓reduceIte, Finset.mem_Icc]
      have h1 : |radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c) col.1.1 - z0 col.1.1| ≤ (R_rad : ℝ) := by
        calc |radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c) col.1.1 - z0 col.1.1|
            ≤ CF * (r0 : ℝ) := hdist.1
          _ ≤ (Nat.ceil (CF * (r0 : ℝ)) : ℝ) := Nat.le_ceil _
          _ = (R_rad : ℝ) := by simp [R_rad]
      rw [abs_le] at h1
      exact ⟨Int.le_floor.mpr (by exact_mod_cast h1.1),
        le_trans (Int.floor_le_ceil _) (Int.ceil_le.mpr (by exact_mod_cast h1.2))⟩
    · simp only [hi, ↓reduceIte, Finset.mem_Icc]
      have h1 : |radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c) i - z0 i| ≤ (R_tan : ℝ) := by
        calc |radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c) i - z0 i|
            ≤ 2 * (k : ℝ) + CF * (r0 : ℝ) := hdist.2 i
          _ ≤ (Nat.ceil (2 * (k : ℝ) + CF * (r0 : ℝ)) : ℝ) := Nat.le_ceil _
          _ = (R_tan : ℝ) := by simp [R_tan]
      rw [abs_le] at h1
      exact ⟨Int.le_floor.mpr (by exact_mod_cast h1.1),
        le_trans (Int.floor_le_ceil _) (Int.ceil_le.mpr (by exact_mod_cast h1.2))⟩
  let R_fib : ℤ := Nat.floor CF
  have hfib_le : ∀ m ∈ portSites.image boxIdx,
      (portSites.filter (fun x => boxIdx x = m)).card ≤ (2 * Nat.floor CF + 1) ^ d := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨x0, hx0, rfl⟩
    let fibBox : Finset (Fin d → ℤ) := Fintype.piFinset fun j : Fin d =>
      Finset.Icc (x0 j - R_fib) (x0 j + R_fib)
    have hsub : portSites.filter (fun x => boxIdx x = boxIdx x0) ⊆ fibBox := by
      intro x hx
      have hbm : boxIdx x = boxIdx x0 := (Finset.mem_filter.mp hx).2
      have hznorm : ‖radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c) -
          radialMapInv P.ρ (siteToReal x0 - (L : ℝ) • P.c)‖ ≤ 1 := by
        refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
        rw [Pi.sub_apply, Real.norm_eq_abs]
        have hj : Int.floor (radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c) j - z0 j) =
            Int.floor (radialMapInv P.ρ (siteToReal x0 - (L : ℝ) • P.c) j - z0 j) :=
          congrFun hbm j
        set a := radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c) j - z0 j
        set b0 := radialMapInv P.ρ (siteToReal x0 - (L : ℝ) • P.c) j - z0 j
        have ha1 := Int.floor_le a
        have ha2 := Int.lt_floor_add_one a
        have hb1 := Int.floor_le b0
        have hb2 := Int.lt_floor_add_one b0
        rw [hj] at ha1 ha2
        rw [show radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c) j -
            radialMapInv P.ρ (siteToReal x0 - (L : ℝ) • P.c) j = a - b0 by unfold a b0; ring,
          abs_le]
        exact ⟨by linarith, by linarith⟩
      have hxdiff : ‖siteToReal x - siteToReal x0‖ ≤ CF := by
        have hF := (radial_props P).2.1
        have hlip := (radial_props P).2.2.1
          (radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c))
          (radialMapInv P.ρ (siteToReal x0 - (L : ℝ) • P.c))
        rw [hF, hF] at hlip
        have hsubx : (siteToReal x - (L : ℝ) • P.c) - (siteToReal x0 - (L : ℝ) • P.c) =
            siteToReal x - siteToReal x0 := by abel
        rw [hsubx] at hlip
        calc ‖siteToReal x - siteToReal x0‖
            ≤ CF * ‖radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c) -
                radialMapInv P.ρ (siteToReal x0 - (L : ℝ) • P.c)‖ := hlip
          _ ≤ CF * 1 := mul_le_mul_of_nonneg_left hznorm (by linarith)
          _ = CF := mul_one _
      refine Fintype.mem_piFinset.mpr fun j => ?_
      rw [Finset.mem_Icc]
      have hj : |(x j : ℝ) - (x0 j : ℝ)| ≤ CF := by
        simpa [siteToReal, Real.norm_eq_abs] using le_trans (norm_le_pi_norm _ j) hxdiff
      have hdiff_int : |(x j - x0 j : ℤ)| ≤ R_fib := by
        have h1 : (((x j - x0 j).natAbs : ℕ) : ℝ) ≤ CF := by
          have : (((x j - x0 j).natAbs : ℕ) : ℝ) = |(x j : ℝ) - (x0 j : ℝ)| := by
            rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub]
          rwa [this]
        have h2 : (x j - x0 j).natAbs ≤ Nat.floor CF := Nat.le_floor h1
        have h3 : (((x j - x0 j).natAbs : ℕ) : ℤ) ≤ R_fib := Int.ofNat_le.mpr h2
        rw [Int.natCast_natAbs] at h3
        exact h3
      have habs := abs_le.mp hdiff_int
      omega
    have hcard_fib : fibBox.card = (2 * Nat.floor CF + 1) ^ d := by
      unfold fibBox
      rw [Fintype.card_piFinset]
      have h1 : ∀ j : Fin d, (Finset.Icc (x0 j - R_fib) (x0 j + R_fib)).card =
          2 * Nat.floor CF + 1 := by
        intro j
        rw [Int.card_Icc]
        have : (x0 j + R_fib) + 1 - (x0 j - R_fib) = ((2 * Nat.floor CF + 1 : ℕ) : ℤ) := by
          unfold R_fib; push_cast; ring
        rw [this, Int.toNat_natCast]
      simp [h1]
    rw [← hcard_fib]
    exact Finset.card_le_card hsub
  have hbi : (portSites.image boxIdx).biUnion (fun m => portSites.filter (fun x => boxIdx x = m)) =
      portSites := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨_, _, hx, _⟩ => hx, fun hx => ⟨boxIdx x, ⟨x, hx, rfl⟩, hx, rfl⟩⟩
  have htotal_nat : portSites.card ≤ zBoxes.card * (2 * Nat.floor CF + 1) ^ d := by
    rw [← hbi]
    calc ((portSites.image boxIdx).biUnion (fun m => portSites.filter (fun x => boxIdx x = m))).card
        ≤ ∑ m ∈ portSites.image boxIdx, (portSites.filter (fun x => boxIdx x = m)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _m ∈ portSites.image boxIdx, (2 * Nat.floor CF + 1) ^ d :=
          Finset.sum_le_sum hfib_le
      _ = (portSites.image boxIdx).card * (2 * Nat.floor CF + 1) ^ d := by simp [Finset.sum_const]
      _ ≤ zBoxes.card * (2 * Nat.floor CF + 1) ^ d :=
          Nat.mul_le_mul_right _ (Finset.card_le_card himg_sub)
  have hzBoxes_R : (zBoxes.card : ℝ) ≤
      (3 * (1 + CF * (r0 : ℝ))) * (3 * (k : ℝ) * (1 + CF * (r0 : ℝ))) ^ (d - 1) := by
    unfold zBoxes
    rw [Fintype.card_piFinset, Nat.cast_prod]
    refine prod_fin_split col.1.1 _ _ _ (fun i => Nat.cast_nonneg _) ?_ ?_
    · simp only [↓reduceIte, Int.card_Icc]
      have h1 : R_rad + 1 - (-R_rad) = ((2 * Nat.ceil (CF * (r0 : ℝ)) + 1 : ℕ) : ℤ) := by
        unfold R_rad; push_cast; ring
      rw [h1, Int.toNat_natCast]
      push_cast
      have hceil : (Nat.ceil (CF * (r0 : ℝ)) : ℝ) < CF * (r0 : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hCFr0 : 2 ≤ CF * (r0 : ℝ) := by nlinarith
      linarith
    · intro i hi
      simp only [hi, ↓reduceIte, Int.card_Icc]
      have h1 : R_tan + 1 - (-R_tan) = ((2 * Nat.ceil (2 * (k : ℝ) + CF * (r0 : ℝ)) + 1 : ℕ) : ℤ) := by
        unfold R_tan; push_cast; ring
      rw [h1, Int.toNat_natCast]
      push_cast
      have hceil : (Nat.ceil (2 * (k : ℝ) + CF * (r0 : ℝ)) : ℝ) < 2 * (k : ℝ) + CF * (r0 : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hCFr0 : 2 ≤ CF * (r0 : ℝ) := by nlinarith
      nlinarith
  have hfib_R : (((2 * Nat.floor CF + 1) ^ d : ℕ) : ℝ) ≤ (3 * CF) ^ d := by
    push_cast
    refine pow_le_pow_left₀ (by positivity) ?_ d
    have : (Nat.floor CF : ℝ) ≤ CF := Nat.floor_le (by linarith)
    linarith
  calc (portSites.card : ℝ)
      ≤ (zBoxes.card : ℝ) * (((2 * Nat.floor CF + 1) ^ d : ℕ) : ℝ) := by exact_mod_cast htotal_nat
    _ ≤ ((3 * (1 + CF * (r0 : ℝ))) * (3 * (k : ℝ) * (1 + CF * (r0 : ℝ))) ^ (d - 1)) * (3 * CF) ^ d :=
        mul_le_mul hzBoxes_R hfib_R (by positivity) (by positivity)
    _ = (9 * CF) ^ d * (1 + CF * (r0 : ℝ)) ^ d * (k : ℝ) ^ (d - 1) := by
        have hd_split : ∀ a : ℝ, a * a ^ (d - 1) = a ^ d := fun a => by
          conv_rhs => rw [show d = 1 + (d - 1) by omega, pow_add, pow_one]
        rw [mul_pow, mul_pow, mul_pow]
        have h3 : (3 : ℝ) * 3 ^ (d - 1) = 3 ^ d := hd_split 3
        have h1C : (1 + CF * (r0 : ℝ)) * (1 + CF * (r0 : ℝ)) ^ (d - 1) = (1 + CF * (r0 : ℝ)) ^ d :=
          hd_split _
        calc (3 * (1 + CF * (r0 : ℝ)) * (3 ^ (d - 1) * (k : ℝ) ^ (d - 1) * (1 + CF * (r0 : ℝ)) ^ (d - 1))) *
              (3 ^ d * CF ^ d)
            = (3 * 3 ^ (d - 1)) * 3 ^ d * CF ^ d * ((1 + CF * (r0 : ℝ)) * (1 + CF * (r0 : ℝ)) ^ (d - 1)) *
                (k : ℝ) ^ (d - 1) := by ring
          _ = 3 ^ d * 3 ^ d * CF ^ d * (1 + CF * (r0 : ℝ)) ^ d * (k : ℝ) ^ (d - 1) := by rw [h3, h1C]
          _ = (9 * CF) ^ d * (1 + CF * (r0 : ℝ)) ^ d * (k : ℝ) ^ (d - 1) := by
              rw [show (9 * CF : ℝ) = 3 * 3 * CF by ring, mul_pow, mul_pow]
    _ ≤ (20 * CF) ^ d * (1 + CF * (r0 : ℝ)) ^ d * (k : ℝ) ^ (d - 1) := by
        gcongr
        norm_num

private lemma maxDistInt_le_threshold_of_z_dist {d b r0 : ℕ} (hd : 2 ≤ d) (hb : 1 ≤ b) (hr0 : 1 ≤ r0)
    (P : RadialProfile d) (L : ℕ) {x1 x2 : Fin d → ℤ}
    (hz : ‖radialMapInv P.ρ (siteToReal x1 - (L : ℝ) • P.c) -
        radialMapInv P.ρ (siteToReal x2 - (L : ℝ) • P.c)‖ ≤
      20 * ((collarStepK d b r0 P.m P.M P.D : ℝ) + biLipConst P.m P.M P.D * (r0 : ℝ) + 1)) :
    maxDistInt x1 x2 ≤ collarRangeThreshold d b r0 P.m P.M P.D := by
  set CF := biLipConst P.m P.M P.D
  have hCF0 : 0 ≤ CF := by linarith [biLipConst_ge_two P.m P.M P.D]
  have hk_props := collarStepK_props hd hb hr0 P
  have hF := (radial_props P).2.1
  have hlip := (radial_props P).2.2.1
    (radialMapInv P.ρ (siteToReal x1 - (L : ℝ) • P.c))
    (radialMapInv P.ρ (siteToReal x2 - (L : ℝ) • P.c))
  rw [hF, hF] at hlip
  have hsub : (siteToReal x1 - (L : ℝ) • P.c) - (siteToReal x2 - (L : ℝ) • P.c) =
      siteToReal x1 - siteToReal x2 := by abel
  rw [hsub] at hlip
  refine maxDistInt_le_of_norm_le ?_
  calc ‖siteToReal x1 - siteToReal x2‖
      ≤ CF * ‖radialMapInv P.ρ (siteToReal x1 - (L : ℝ) • P.c) -
          radialMapInv P.ρ (siteToReal x2 - (L : ℝ) • P.c)‖ := hlip
    _ ≤ CF * (20 * ((collarStepK d b r0 P.m P.M P.D : ℝ) + CF * (r0 : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hz hCF0
    _ = 20 * CF * ((collarStepK d b r0 P.m P.M P.D : ℝ) + CF * (r0 : ℝ) + 1) := by ring
    _ ≤ (collarRangeThreshold d b r0 P.m P.M P.D : ℝ) := hk_props.2.2.2

/-! ## Section C: Unified Doubly Stochastic Matrix & Hall Matching Engine -/

private lemma sum_partition_by {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (B : Finset β) (f : α → β) (hf : ∀ a ∈ S, f a ∈ B) (g : α → ℝ) :
    ∑ a ∈ S, g a = ∑ b ∈ B, ∑ a ∈ S.filter (fun a => f a = b), g a := by
  rw [← Finset.sum_biUnion]
  · congr 1
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun ha => ⟨f a, hf a ha, ha, rfl⟩, fun ⟨_, _, ha, _⟩ => ha⟩
  · intro b1 _ b2 _ hne
    refine Finset.disjoint_left.mpr fun a ha1 ha2 => hne ?_
    rw [← (Finset.mem_filter.mp ha1).2, (Finset.mem_filter.mp ha2).2]

private lemma holeStrip_orb_sum_filter {d b r0 : ℕ} {P : RadialProfile d} {w : ℕ → ℝ} {L : ℕ}
    (S : Finset (Orbital (coreCells P w L) b))
    (hS : ∀ o ∈ S, o.1.1 ∈ holeStrip P r0 w L)
    (p : (Fin d → ℤ) → Prop) [DecidablePred p] :
    ∑ x ∈ (holeStrip P r0 w L).filter p,
      ∑ α : Fin b,
        (if h : x ∈ coreCells P w L then if (⟨x, h⟩, α) ∈ S then (1 : ℝ) else 0 else 0) =
      ((S.filter (fun o => p o.1.1)).card : ℝ) := by
  let toRaw : Orbital (coreCells P w L) b → (Fin d → ℤ) × Fin b := fun o => (o.1.1, o.2)
  have h_inj : Function.Injective toRaw := by
    rintro ⟨⟨x1, hx1⟩, α1⟩ ⟨⟨x2, hx2⟩, α2⟩ h
    simp only [toRaw, Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) h.2
  let rawSet : Finset ((Fin d → ℤ) × Fin b) :=
    (((holeStrip P r0 w L).filter p) ×ˢ (Finset.univ : Finset (Fin b))).filter fun q =>
      ∃ h : q.1 ∈ coreCells P w L, (⟨q.1, h⟩, q.2) ∈ S
  have himg : (S.filter (fun o => p o.1.1)).image toRaw = rawSet := by
    ext q
    simp only [rawSet, toRaw, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, and_true]
    constructor
    · rintro ⟨o, ⟨hoS, hp⟩, rfl⟩
      exact ⟨⟨hS o hoS, hp⟩, o.1.2, hoS⟩
    · rintro ⟨⟨hq_strip, hp⟩, hcore, hoS⟩
      exact ⟨(⟨q.1, hcore⟩, q.2), ⟨hoS, hp⟩, rfl⟩
  have hcard : (S.filter (fun o => p o.1.1)).card = rawSet.card := by
    rw [← himg, Finset.card_image_of_injective _ h_inj]
  rw [hcard]
  have hsum : (rawSet.card : ℝ) =
      ∑ q ∈ ((holeStrip P r0 w L).filter p) ×ˢ (Finset.univ : Finset (Fin b)),
        (if ∃ h : q.1 ∈ coreCells P w L, (⟨q.1, h⟩, q.2) ∈ S then (1 : ℝ) else 0) := by
    simp [rawSet, Finset.sum_boole]
  rw [hsum, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun α _ => ?_
  by_cases h : x ∈ coreCells P w L
  · simp [h]
  · simp [h]

private lemma minorCharge_sum_filter {d b r0 : ℕ} {P : RadialProfile d} {w : ℕ → ℝ} {L : ℕ}
    (I : AllowedCoreMinor P r0 w L b) (p : (Fin d → ℤ) → Prop) [DecidablePred p] :
    ∑ x ∈ (holeStrip P r0 w L).filter p, minorCharge I x =
      ((I.HC.filter (fun o => p o.1.1)).card : ℝ) -
        ((I.HR.filter (fun o => p o.1.1)).card : ℝ) := by
  have hsplit : ∑ x ∈ (holeStrip P r0 w L).filter p, minorCharge I x =
      (∑ x ∈ (holeStrip P r0 w L).filter p,
        ∑ α : Fin b,
          (if h : x ∈ coreCells P w L then if (⟨x, h⟩, α) ∈ I.HC then (1 : ℝ) else 0 else 0)) -
      (∑ x ∈ (holeStrip P r0 w L).filter p,
        ∑ α : Fin b,
          (if h : x ∈ coreCells P w L then if (⟨x, h⟩, α) ∈ I.HR then (1 : ℝ) else 0 else 0)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold minorCharge
    exact Finset.sum_sub_distrib _ _
  rw [hsplit, holeStrip_orb_sum_filter I.HC I.hHC_strip p,
    holeStrip_orb_sum_filter I.HR I.hHR_strip p]

private lemma minorCharge_sum_holeStrip_eq_zero {d b r0 : ℕ} {P : RadialProfile d}
    {w : ℕ → ℝ} {L : ℕ} (I : AllowedCoreMinor P r0 w L b) :
    ∑ x ∈ holeStrip P r0 w L, minorCharge I x = 0 := by
  have h := minorCharge_sum_filter I (fun _ => True)
  have hf1 : (holeStrip P r0 w L).filter (fun _ => True) = holeStrip P r0 w L := by ext; simp
  have hf2 : I.HC.filter (fun _ => True) = I.HC := by ext; simp
  have hf3 : I.HR.filter (fun _ => True) = I.HR := by ext; simp
  rw [hf1, hf2, hf3] at h
  rw [h, I.hcard, sub_self]

private lemma max_sub_max_neg (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_right (by linarith), sub_zero]
  · rw [max_eq_right hx, max_eq_left (by linarith), zero_sub, neg_neg]

private def cellSignedFlow {d Pfine Hlay : ℕ} (hPf : 0 < Pfine)
    (Φ : ColType d Pfine → ColType d Pfine → ℝ) (sCol : ColType d Pfine → ℝ)
    (C1 C2 : ColType d Pfine × Fin Hlay) : ℝ :=
  let validCells := (validCols d Pfine hPf) ×ˢ (Finset.univ : Finset (Fin Hlay))
  if C1 ∈ validCells ∧ C2 ∈ validCells then
    if C1.2 = C2.2 then
      Φ C1.1 C2.1 / (Hlay : ℝ)
    else if C1.1 = C2.1 ∧ C2.2.val = C1.2.val + 1 then
      radialLayerFlow Hlay (sCol C1.1) (C1.2.val + 1)
    else if C1.1 = C2.1 ∧ C1.2.val = C2.2.val + 1 then
      - radialLayerFlow Hlay (sCol C1.1) (C2.2.val + 1)
    else 0
  else 0

private lemma cellSignedFlow_conservation_and_load {d Pfine Hlay : ℕ}
    (hPf : 0 < Pfine) (hH : 0 < Hlay)
    (Φ : ColType d Pfine → ColType d Pfine → ℝ)
    (sCol : ColType d Pfine → ℝ) (M_port : ℝ) (hM_nn : 0 ≤ M_port)
    (hΦ_skew : ∀ c1 c2, Φ c1 c2 = - Φ c2 c1)
    (hΦ_supp : ∀ c1 c2, Φ c1 c2 ≠ 0 →
      c1 ∈ validCols d Pfine hPf ∧ c2 ∈ validCols d Pfine hPf ∧ colAdj c1 c2)
    (hΦ_div : ∀ c1 ∈ validCols d Pfine hPf,
      ∑ c2 ∈ validCols d Pfine hPf, Φ c1 c2 = sCol c1)
    (hΦ_load : ∀ c1 c2, |Φ c1 c2| ≤ (Hlay : ℝ))
    (hsCol_abs : ∀ col, |sCol col| ≤ M_port) :
    let validCells := (validCols d Pfine hPf) ×ˢ (Finset.univ : Finset (Fin Hlay))
    let lay0 : Fin Hlay := ⟨0, hH⟩
    let ψ := cellSignedFlow hPf Φ sCol
    let ψPos := fun C1 C2 => max (ψ C1 C2) 0
    (∀ C, ψPos C C = 0) ∧
    (∀ C1 ∈ validCells,
      (∑ C2 ∈ validCells, ψPos C1 C2) - (∑ C2 ∈ validCells, ψPos C2 C1) =
        if C1.2 = lay0 then sCol C1.1 else 0) ∧
    (∀ C1 ∈ validCells,
      ∑ C2 ∈ validCells, ψPos C1 C2 ≤ 2 * M_port + 2 * (d : ℝ)) := by
  intro validCells lay0 ψ ψPos
  have hHR_pos : (0 : ℝ) < (Hlay : ℝ) := Nat.cast_pos.mpr hH
  have hΦ_diag : ∀ c, Φ c c = 0 := fun c => by linarith [hΦ_skew c c]
  have hψ_diag : ∀ C, ψ C C = 0 := fun C => by unfold ψ cellSignedFlow; simp [hΦ_diag]
  have hψPos_diag : ∀ C, ψPos C C = 0 := fun C => by simp [ψPos, hψ_diag]
  have hψ_skew : ∀ C1 C2, ψ C1 C2 = - ψ C2 C1 := by
    intro C1 C2
    unfold ψ cellSignedFlow
    dsimp only
    by_cases hv : C1 ∈ (validCols d Pfine hPf) ×ˢ Finset.univ ∧
        C2 ∈ (validCols d Pfine hPf) ×ˢ Finset.univ
    · have hv' : C2 ∈ (validCols d Pfine hPf) ×ˢ Finset.univ ∧
          C1 ∈ (validCols d Pfine hPf) ×ˢ Finset.univ := ⟨hv.2, hv.1⟩
      rw [ite_pos hv, ite_pos hv']
      by_cases hlay : C1.2 = C2.2
      · rw [ite_pos hlay, ite_pos hlay.symm, hΦ_skew C1.1 C2.1, neg_div]
      · rw [ite_neg hlay, ite_neg (Ne.symm hlay)]
        by_cases hup : C1.1 = C2.1 ∧ C2.2.val = C1.2.val + 1
        · have hnot : ¬ (C2.1 = C1.1 ∧ C1.2.val = C2.2.val + 1) := by omega
          rw [ite_pos hup, ite_neg hnot, ite_pos ⟨hup.1.symm, hup.2⟩, hup.1, neg_neg]
        · rw [ite_neg hup]
          by_cases hdn : C1.1 = C2.1 ∧ C1.2.val = C2.2.val + 1
          · rw [ite_pos hdn, ite_pos ⟨hdn.1.symm, hdn.2⟩, hdn.1]
          · have hnot1 : ¬ (C2.1 = C1.1 ∧ C1.2.val = C2.2.val + 1) :=
              fun h => hdn ⟨h.1.symm, h.2⟩
            have hnot2 : ¬ (C2.1 = C1.1 ∧ C2.2.val = C1.2.val + 1) :=
              fun h => hup ⟨h.1.symm, h.2⟩
            rw [ite_neg hdn, ite_neg hnot1, ite_neg hnot2, neg_zero]
    · have hv' : ¬ (C2 ∈ (validCols d Pfine hPf) ×ˢ Finset.univ ∧
          C1 ∈ (validCols d Pfine hPf) ×ˢ Finset.univ) := fun h => hv ⟨h.2, h.1⟩
      rw [ite_neg hv, ite_neg hv', neg_zero]
  have hψ_div : ∀ C1 ∈ validCells,
      ∑ C2 ∈ validCells, ψ C1 C2 = if C1.2 = lay0 then sCol C1.1 else 0 := by
    intro C1 hC1
    have hcol1 : C1.1 ∈ validCols d Pfine hPf := (Finset.mem_product.mp hC1).1
    have hrad_cons := AmoebaRonkin.collar_capacity_and_radial_flow_conservation.2
      Hlay (sCol C1.1) hH
    rw [show validCells = (validCols d Pfine hPf) ×ˢ (Finset.univ : Finset (Fin Hlay)) from rfl,
      Finset.sum_product]
    have hsum_col : ∀ col2 ∈ validCols d Pfine hPf,
        ∑ lay2 : Fin Hlay, ψ C1 (col2, lay2) =
          Φ C1.1 col2 / (Hlay : ℝ) +
            if col2 = C1.1 then
              radialLayerFlow Hlay (sCol C1.1) (C1.2.val + 1) -
                (if C1.2 = lay0 then 0 else radialLayerFlow Hlay (sCol C1.1) C1.2.val)
            else 0 := by
      intro col2 hcol2
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ C1.2)]
      have hsame : ψ C1 (col2, C1.2) = Φ C1.1 col2 / (Hlay : ℝ) := by
        have hmem2 : (col2, C1.2) ∈ validCells := Finset.mem_product.mpr ⟨hcol2, Finset.mem_univ _⟩
        unfold ψ cellSignedFlow; dsimp only; simp [validCells] at hC1 hmem2; simp [hC1, hmem2]
      rw [hsame]
      congr 1
      by_cases hc : col2 = C1.1
      · subst hc
        simp only [↓reduceIte]
        have hterm : ∀ lay2 ∈ Finset.univ.erase C1.2,
            ψ C1 (C1.1, lay2) =
              (if lay2.val = C1.2.val + 1 then radialLayerFlow Hlay (sCol C1.1) (C1.2.val + 1) else 0) -
              (if C1.2.val = lay2.val + 1 then radialLayerFlow Hlay (sCol C1.1) C1.2.val else 0) := by
          intro lay2 hlay2
          have hne : C1.2 ≠ lay2 := (Finset.ne_of_mem_erase hlay2).symm
          have hmem2 : (C1.1, lay2) ∈ validCells := Finset.mem_product.mpr ⟨hcol1, Finset.mem_univ _⟩
          unfold ψ cellSignedFlow
          dsimp only
          have hcond : C1 ∈ (validCols d Pfine hPf) ×ˢ Finset.univ ∧
              (C1.1, lay2) ∈ (validCols d Pfine hPf) ×ˢ Finset.univ := ⟨hC1, hmem2⟩
          rw [ite_pos hcond, ite_neg hne]
          by_cases h1 : lay2.val = C1.2.val + 1
          · have h2 : ¬ (C1.2.val = lay2.val + 1) := by omega
            rw [ite_pos ⟨rfl, h1⟩, ite_pos h1, ite_neg h2, sub_zero]
          · rw [ite_neg (fun h => h1 h.2), ite_neg h1, zero_sub]
            by_cases h2 : C1.2.val = lay2.val + 1
            · rw [ite_pos ⟨rfl, h2⟩, ite_pos h2, h2]
            · rw [ite_neg (fun h => h2 h.2), ite_neg h2, neg_zero]
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
        congr 1
        · by_cases hup : C1.2.val + 1 < Hlay
          · let lUp : Fin Hlay := ⟨C1.2.val + 1, hup⟩
            have hlUp_mem : lUp ∈ Finset.univ.erase C1.2 :=
              Finset.mem_erase.mpr ⟨by simp [lUp, Fin.ext_iff], Finset.mem_univ _⟩
            rw [Finset.sum_eq_single lUp]
            · simp [lUp]
            · intro b _ hne
              have hb : b.val ≠ C1.2.val + 1 := fun hv => hne (Fin.ext hv)
              exact ite_neg hb
            · intro hnot; exact (hnot hlUp_mem).elim
          · have htop : C1.2.val + 1 = Hlay := by omega
            rw [htop, hrad_cons.2.1]
            refine Finset.sum_eq_zero fun b _ => ?_
            exact ite_neg (by omega)
        · by_cases h0 : C1.2 = lay0
          · rw [ite_pos h0]
            refine Finset.sum_eq_zero fun b _ => ?_
            rw [h0]; exact ite_neg (by simp [lay0])
          · rw [ite_neg h0]
            have hpos : 0 < C1.2.val := by
              by_contra hle; exact h0 (Fin.ext (by simp [lay0]; omega))
            let lDn : Fin Hlay := ⟨C1.2.val - 1, by omega⟩
            have hlDn_mem : lDn ∈ Finset.univ.erase C1.2 :=
              Finset.mem_erase.mpr ⟨by simp [lDn, Fin.ext_iff]; omega, Finset.mem_univ _⟩
            rw [Finset.sum_eq_single lDn]
            · exact ite_pos (by simp [lDn]; omega)
            · intro b _ hne
              refine ite_neg fun hv => hne (Fin.ext (by simp [lDn]; omega))
            · intro hnot; exact (hnot hlDn_mem).elim
      · rw [ite_neg hc]
        refine Finset.sum_eq_zero fun lay2 hlay2 => ?_
        have hne : C1.2 ≠ lay2 := (Finset.ne_of_mem_erase hlay2).symm
        have hne_c : C1.1 ≠ col2 := Ne.symm hc
        have hmem2 : (col2, lay2) ∈ validCells := Finset.mem_product.mpr ⟨hcol2, Finset.mem_univ _⟩
        unfold ψ cellSignedFlow
        dsimp only
        have hcond : C1 ∈ (validCols d Pfine hPf) ×ˢ Finset.univ ∧
            (col2, lay2) ∈ (validCols d Pfine hPf) ×ˢ Finset.univ := ⟨hC1, hmem2⟩
        rw [ite_pos hcond, ite_neg hne]
        simp [hne_c]
    rw [Finset.sum_congr rfl hsum_col, Finset.sum_add_distrib, ← Finset.sum_div,
      hΦ_div C1.1 hcol1, Finset.sum_ite_eq' (validCols d Pfine hPf) C1.1, ite_pos hcol1]
    have hstep := hrad_cons.2.2 (C1.2.val + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hstep
    by_cases h0 : C1.2 = lay0
    · rw [ite_pos h0, ite_pos h0]
      have h0_val : lay0.val = 0 := rfl
      rw [h0, h0_val, hrad_cons.1] at hstep
      rw [h0, h0_val]
      linarith
    · rw [ite_neg h0, ite_neg h0]
      linarith
  refine ⟨hψPos_diag, ?_, ?_⟩
  · intro C1 hC1
    rw [← Finset.sum_sub_distrib]
    have hdiff : ∀ C2 ∈ validCells, ψPos C1 C2 - ψPos C2 C1 = ψ C1 C2 := fun C2 _ => by
      dsimp only [ψPos]
      rw [hψ_skew C2 C1]
      exact max_sub_max_neg (ψ C1 C2)
    rw [Finset.sum_congr rfl hdiff]
    exact hψ_div C1 hC1
  · intro C1 hC1
    have hcol1 : C1.1 ∈ validCols d Pfine hPf := (Finset.mem_product.mp hC1).1
    have hrad_abs : ∀ j : ℕ, j ≤ Hlay →
        |radialLayerFlow Hlay (sCol C1.1) j| ≤ M_port := by
      intro j hj
      unfold radialLayerFlow
      rw [abs_mul]
      have hj0 : 0 ≤ (j : ℝ) / (Hlay : ℝ) := by positivity
      have hj1 : (j : ℝ) / (Hlay : ℝ) ≤ 1 := (div_le_one hHR_pos).mpr (by exact_mod_cast hj)
      have hcoef : |1 - (j : ℝ) / (Hlay : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      calc |1 - (j : ℝ) / (Hlay : ℝ)| * |sCol C1.1|
          ≤ 1 * M_port := mul_le_mul hcoef (hsCol_abs C1.1) (abs_nonneg _) zero_le_one
        _ = M_port := one_mul _
    rw [show validCells = (validCols d Pfine hPf) ×ˢ (Finset.univ : Finset (Fin Hlay)) from rfl,
      Finset.sum_product]
    have hcol_bound : ∀ col2 ∈ validCols d Pfine hPf,
        ∑ lay2 : Fin Hlay, ψPos C1 (col2, lay2) ≤
          (if colAdj C1.1 col2 then (1 : ℝ) else 0) +
            (if col2 = C1.1 then 2 * M_port else 0) := by
      intro col2 hcol2
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ C1.2)]
      have hhoriz : ψPos C1 (col2, C1.2) ≤ if colAdj C1.1 col2 then (1 : ℝ) else 0 := by
        have hmem2 : (col2, C1.2) ∈ validCells := Finset.mem_product.mpr ⟨hcol2, Finset.mem_univ _⟩
        have hval : ψ C1 (col2, C1.2) = Φ C1.1 col2 / (Hlay : ℝ) := by
          unfold ψ cellSignedFlow; dsimp only; simp [validCells] at hC1 hmem2; simp [hC1, hmem2]
        dsimp only [ψPos]
        rw [hval]
        by_cases hadj : colAdj C1.1 col2
        · rw [ite_pos hadj]
          refine max_le ?_ zero_le_one
          rw [div_le_one hHR_pos]
          exact le_trans (le_abs_self _) (hΦ_load C1.1 col2)
        · rw [ite_neg hadj]
          have hzero : Φ C1.1 col2 = 0 := by
            by_contra hne; exact hadj (hΦ_supp C1.1 col2 hne).2.2
          simp [hzero]
      have hvert : ∑ lay2 ∈ Finset.univ.erase C1.2, ψPos C1 (col2, lay2) ≤
          if col2 = C1.1 then 2 * M_port else 0 := by
        by_cases hc : col2 = C1.1
        · subst hc
          rw [ite_pos rfl]
          have hle_each : ∀ lay2 ∈ Finset.univ.erase C1.2,
              ψPos C1 (C1.1, lay2) ≤
                (if lay2.val = C1.2.val + 1 then M_port else 0) +
                (if C1.2.val = lay2.val + 1 then M_port else 0) := by
            intro lay2 hlay2
            have hne : C1.2 ≠ lay2 := (Finset.ne_of_mem_erase hlay2).symm
            have hmem2 : (C1.1, lay2) ∈ validCells :=
              Finset.mem_product.mpr ⟨hcol1, Finset.mem_univ _⟩
            dsimp only [ψPos]
            unfold ψ cellSignedFlow
            dsimp only
            have hcond : C1 ∈ (validCols d Pfine hPf) ×ˢ Finset.univ ∧
                (C1.1, lay2) ∈ (validCols d Pfine hPf) ×ˢ Finset.univ := ⟨hC1, hmem2⟩
            rw [ite_pos hcond, ite_neg hne]
            by_cases h1 : lay2.val = C1.2.val + 1
            · have h2 : ¬ (C1.2.val = lay2.val + 1) := by omega
              rw [ite_pos ⟨rfl, h1⟩, ite_pos h1, ite_neg h2, add_zero]
              exact max_le (le_trans (le_abs_self _) (hrad_abs (C1.2.val + 1) (by omega))) hM_nn
            · rw [ite_neg (fun h => h1 h.2), ite_neg h1, zero_add]
              by_cases h2 : C1.2.val = lay2.val + 1
              · rw [ite_pos ⟨rfl, h2⟩, ite_pos h2]
                refine max_le ?_ hM_nn
                exact le_trans (neg_le_abs _) (hrad_abs (lay2.val + 1) (by omega))
              · rw [ite_neg (fun h => h2 h.2), ite_neg h2, max_self]
          calc ∑ lay2 ∈ Finset.univ.erase C1.2, ψPos C1 (C1.1, lay2)
              ≤ ∑ lay2 ∈ Finset.univ.erase C1.2,
                  ((if lay2.val = C1.2.val + 1 then M_port else 0) +
                   (if C1.2.val = lay2.val + 1 then M_port else 0)) := Finset.sum_le_sum hle_each
            _ = (∑ lay2 ∈ Finset.univ.erase C1.2, if lay2.val = C1.2.val + 1 then M_port else 0) +
                (∑ lay2 ∈ Finset.univ.erase C1.2, if C1.2.val = lay2.val + 1 then M_port else 0) :=
                Finset.sum_add_distrib
            _ ≤ M_port + M_port := by
                refine add_le_add ?_ ?_
                · refine le_trans (Finset.sum_le_univ_sum_of_nonneg fun b => ?_) ?_
                  · by_cases h : b.val = C1.2.val + 1 <;> simp [h, hM_nn]
                  · by_cases hup : C1.2.val + 1 < Hlay
                    · rw [Finset.sum_eq_single (⟨C1.2.val + 1, hup⟩ : Fin Hlay)]
                      · simp
                      · intro b _ hne; exact ite_neg (fun hv => hne (Fin.ext hv))
                      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
                    · rw [Finset.sum_eq_zero (fun b _ => ite_neg (by omega))]; exact hM_nn
                · refine le_trans (Finset.sum_le_univ_sum_of_nonneg fun b => ?_) ?_
                  · by_cases h : C1.2.val = b.val + 1 <;> simp [h, hM_nn]
                  · by_cases hdn : 0 < C1.2.val
                    · rw [Finset.sum_eq_single (⟨C1.2.val - 1, by omega⟩ : Fin Hlay)]
                      · rw [ite_pos (by dsimp; omega)]
                      · intro b _ hne
                        exact ite_neg (fun hv => hne (Fin.ext (by dsimp; omega)))
                      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
                    · rw [Finset.sum_eq_zero (fun b _ => ite_neg (by omega))]; exact hM_nn
            _ = 2 * M_port := by ring
        · rw [ite_neg hc]
          refine le_of_eq (Finset.sum_eq_zero fun lay2 hlay2 => ?_)
          have hne : C1.2 ≠ lay2 := (Finset.ne_of_mem_erase hlay2).symm
          have hne_c : C1.1 ≠ col2 := Ne.symm hc
          have hmem2 : (col2, lay2) ∈ validCells := Finset.mem_product.mpr ⟨hcol2, Finset.mem_univ _⟩
          dsimp only [ψPos]
          unfold ψ cellSignedFlow; dsimp only
          have hcond : C1 ∈ (validCols d Pfine hPf) ×ˢ Finset.univ ∧
              (col2, lay2) ∈ (validCols d Pfine hPf) ×ˢ Finset.univ := ⟨hC1, hmem2⟩
          rw [ite_pos hcond, ite_neg hne]
          simp [hne_c]
      exact add_le_add hhoriz hvert
    calc ∑ col2 ∈ validCols d Pfine hPf, ∑ lay2 : Fin Hlay, ψPos C1 (col2, lay2)
        ≤ ∑ col2 ∈ validCols d Pfine hPf,
            ((if colAdj C1.1 col2 then (1 : ℝ) else 0) +
             (if col2 = C1.1 then 2 * M_port else 0)) := Finset.sum_le_sum hcol_bound
      _ = (∑ col2 ∈ validCols d Pfine hPf, if colAdj C1.1 col2 then (1 : ℝ) else 0) +
          (∑ col2 ∈ validCols d Pfine hPf, if col2 = C1.1 then 2 * M_port else 0) :=
          Finset.sum_add_distrib
      _ ≤ 2 * (d : ℝ) + 2 * M_port := by
          refine add_le_add ?_ ?_
          · rw [Finset.sum_boole]
            exact_mod_cast validCols_colAdj_degree_le hPf hcol1
          · rw [Finset.sum_ite_eq' (validCols d Pfine hPf) C1.1, ite_pos hcol1]
      _ = 2 * M_port + 2 * (d : ℝ) := add_comm _ _

private lemma abstract_cell_flow_matching {α β : Type*} [DecidableEq α] [DecidableEq β]
    (shellOrbs portR portC : Finset α) (validCells : Finset β)
    (cellOf portCellOf : α → β)
    (ψPos : β → β → ℝ)
    (hdisjR : Disjoint shellOrbs portR)
    (hdisjC : Disjoint shellOrbs portC)
    (hcard_ports : portR.card = portC.card)
    (hcell_mem : ∀ u ∈ shellOrbs, cellOf u ∈ validCells)
    (hportR_mem : ∀ u ∈ portR, portCellOf u ∈ validCells)
    (hportC_mem : ∀ v ∈ portC, portCellOf v ∈ validCells)
    (hψPos_nn : ∀ C1 C2, 0 ≤ ψPos C1 C2)
    (hψPos_diag : ∀ C, ψPos C C = 0)
    (hflow_cons : ∀ C ∈ validCells,
      (((portC.filter (fun v => portCellOf v = C)).card : ℝ) + ∑ C2 ∈ validCells, ψPos C C2) =
      (((portR.filter (fun u => portCellOf u = C)).card : ℝ) + ∑ C1 ∈ validCells, ψPos C1 C))
    (hcap : ∀ C ∈ validCells,
      (((portC.filter (fun v => portCellOf v = C)).card : ℝ) + ∑ C2 ∈ validCells, ψPos C C2) <
      (((shellOrbs.filter (fun u => cellOf u = C)).card : ℝ)))
    (UR UC : Finset α) (hUR : UR = shellOrbs ∪ portR) (hUC : UC = shellOrbs ∪ portC) :
    ∃ eMatch : {u // u ∈ UR} ≃ {v // v ∈ UC},
      ∀ u : {u // u ∈ UR},
        let v := (eMatch u).1
        (u.1 ∈ portR ∧ v ∈ shellOrbs ∧ cellOf v = portCellOf u.1) ∨
        (u.1 ∈ shellOrbs ∧ v ∈ portC ∧ cellOf u.1 = portCellOf v) ∨
        (u.1 ∈ shellOrbs ∧ v = u.1) ∨
        (u.1 ∈ shellOrbs ∧ v ∈ shellOrbs ∧ cellOf u.1 ≠ cellOf v ∧ 0 < ψPos (cellOf u.1) (cellOf v)) := by
  let cellOrbs : β → Finset α := fun C => shellOrbs.filter (fun u => cellOf u = C)
  let sz : β → ℝ := fun C => ((cellOrbs C).card : ℝ)
  let outF : β → ℝ := fun C =>
    ((portC.filter (fun v => portCellOf v = C)).card : ℝ) + ∑ C2 ∈ validCells, ψPos C C2
  have hout_nn : ∀ C, 0 ≤ outF C := fun C =>
    add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun C2 _ => hψPos_nn C C2)
  have hsz_pos : ∀ C ∈ validCells, 0 < sz C := fun C hC =>
    lt_of_le_of_lt (hout_nn C) (hcap C hC)
  let W_mat : α → α → ℝ := fun u v =>
    if u ∈ portR then
      if v ∈ shellOrbs ∧ cellOf v = portCellOf u then 1 / sz (portCellOf u) else 0
    else if u ∈ shellOrbs then
      if v ∈ portC then
        if cellOf u = portCellOf v then 1 / sz (portCellOf v) else 0
      else if v ∈ shellOrbs then
        if cellOf u = cellOf v then
          if u = v then 1 - outF (cellOf u) / sz (cellOf u) else 0
        else
          ψPos (cellOf u) (cellOf v) / (sz (cellOf u) * sz (cellOf v))
      else 0
    else 0
  have hW_nn : ∀ u ∈ UR, ∀ v ∈ UC, 0 ≤ W_mat u v := by
    intro u _ v _
    dsimp only [W_mat]
    split_ifs with huR hv1 huS hvC hv2 hvS hcell huv
    · exact div_nonneg zero_le_one (hsz_pos _ (hportR_mem u huR)).le
    · exact le_rfl
    · exact div_nonneg zero_le_one (hsz_pos _ (hportC_mem v hvC)).le
    · exact le_rfl
    · have hpos := hsz_pos _ (hcell_mem u huS)
      have hdiv : outF (cellOf u) / sz (cellOf u) ≤ 1 :=
        (div_le_one hpos).mpr (hcap _ (hcell_mem u huS)).le
      linarith
    · exact le_rfl
    · exact div_nonneg (hψPos_nn _ _)
        (mul_nonneg (hsz_pos _ (hcell_mem u huS)).le (hsz_pos _ (hcell_mem v hvS)).le)
    · exact le_rfl
    · exact le_rfl
  have hW_row : ∀ u ∈ UR, ∑ v ∈ UC, W_mat u v = 1 := by
    intro u hu
    rw [hUC, Finset.sum_union hdisjC]
    rw [hUR, Finset.mem_union] at hu
    rcases hu with huS | huR
    · have hu_notR : u ∉ portR := Finset.disjoint_left.mp hdisjR huS
      have hC_mem : cellOf u ∈ validCells := hcell_mem u huS
      have hsz_ne : sz (cellOf u) ≠ 0 := (hsz_pos _ hC_mem).ne'
      have hsum_portC : ∑ v ∈ portC, W_mat u v =
          ((portC.filter (fun v => portCellOf v = cellOf u)).card : ℝ) / sz (cellOf u) := by
        have h1 : ∀ v ∈ portC, W_mat u v =
            if portCellOf v = cellOf u then 1 / sz (cellOf u) else 0 := by
          intro v hvC
          dsimp only [W_mat]
          rw [ite_neg hu_notR, ite_pos huS, ite_pos hvC]
          by_cases heq : cellOf u = portCellOf v
          · rw [ite_pos heq, ite_pos heq.symm, heq]
          · rw [ite_neg heq, ite_neg (Ne.symm heq)]
        rw [Finset.sum_congr rfl h1, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul, mul_one_div]
      have hsum_shell : ∑ v ∈ shellOrbs, W_mat u v =
          (1 - outF (cellOf u) / sz (cellOf u)) +
            (∑ C2 ∈ validCells, ψPos (cellOf u) C2) / sz (cellOf u) := by
        rw [sum_partition_by shellOrbs validCells cellOf hcell_mem,
          ← Finset.add_sum_erase validCells _ hC_mem]
        congr 1
        · have hu_in : u ∈ cellOrbs (cellOf u) := Finset.mem_filter.mpr ⟨huS, rfl⟩
          have hdiag : ∀ v ∈ cellOrbs (cellOf u),
              W_mat u v = if v = u then 1 - outF (cellOf u) / sz (cellOf u) else 0 := by
            intro v hv
            rcases Finset.mem_filter.mp hv with ⟨hvS, hcv⟩
            have hv_notC : v ∉ portC := Finset.disjoint_left.mp hdisjC hvS
            dsimp only [W_mat]
            rw [ite_neg hu_notR, ite_pos huS, ite_neg hv_notC, ite_pos hvS, ite_pos hcv.symm]
            by_cases huv : u = v
            · rw [ite_pos huv, ite_pos huv.symm]
            · rw [ite_neg huv, ite_neg (Ne.symm huv)]
          rw [show shellOrbs.filter (fun a => cellOf a = cellOf u) = cellOrbs (cellOf u) from rfl,
            Finset.sum_congr rfl hdiag, Finset.sum_ite_eq' (cellOrbs (cellOf u)) u, ite_pos hu_in]
        · have hoff : ∀ C2 ∈ validCells.erase (cellOf u),
              ∑ v ∈ shellOrbs.filter (fun a => cellOf a = C2), W_mat u v =
                ψPos (cellOf u) C2 / sz (cellOf u) := by
            intro C2 hC2
            have hne : cellOf u ≠ C2 := (Finset.ne_of_mem_erase hC2).symm
            have hsz2_ne : sz C2 ≠ 0 := (hsz_pos C2 (Finset.mem_of_mem_erase hC2)).ne'
            have hval : ∀ v ∈ shellOrbs.filter (fun a => cellOf a = C2),
                W_mat u v = ψPos (cellOf u) C2 / (sz (cellOf u) * sz C2) := by
              intro v hv
              rcases Finset.mem_filter.mp hv with ⟨hvS, hcv⟩
              have hv_notC : v ∉ portC := Finset.disjoint_left.mp hdisjC hvS
              dsimp only [W_mat]
              rw [ite_neg hu_notR, ite_pos huS, ite_neg hv_notC, ite_pos hvS, hcv, ite_neg hne]
            rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
            change sz C2 * (ψPos (cellOf u) C2 / (sz (cellOf u) * sz C2)) =
              ψPos (cellOf u) C2 / sz (cellOf u)
            field_simp [hsz2_ne]
          rw [Finset.sum_congr rfl hoff, ← Finset.sum_div]
          congr 1
          rw [← Finset.add_sum_erase validCells _ hC_mem, hψPos_diag, zero_add]
      rw [hsum_shell, hsum_portC]
      dsimp only [outF]
      field_simp [hsz_ne]; ring
    · have hsum_portC : ∑ v ∈ portC, W_mat u v = 0 := by
        refine Finset.sum_eq_zero fun v hvC => ?_
        have hv_notS : v ∉ shellOrbs := Finset.disjoint_right.mp hdisjC hvC
        dsimp only [W_mat]
        rw [ite_pos huR, ite_neg (fun h => hv_notS h.1)]
      have hsum_shell : ∑ v ∈ shellOrbs, W_mat u v = 1 := by
        have h1 : ∀ v ∈ shellOrbs, W_mat u v =
            if cellOf v = portCellOf u then 1 / sz (portCellOf u) else 0 := by
          intro v hvS
          dsimp only [W_mat]
          rw [ite_pos huR]
          by_cases hc : cellOf v = portCellOf u
          · rw [ite_pos ⟨hvS, hc⟩, ite_pos hc]
          · rw [ite_neg (fun h => hc h.2), ite_neg hc]
        rw [Finset.sum_congr rfl h1, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul]
        have hsz_ne : sz (portCellOf u) ≠ 0 := (hsz_pos _ (hportR_mem u huR)).ne'
        change sz (portCellOf u) * (1 / sz (portCellOf u)) = 1
        exact mul_one_div_cancel hsz_ne
      rw [hsum_shell, hsum_portC, add_zero]
  have hW_col : ∀ v ∈ UC, ∑ u ∈ UR, W_mat u v = 1 := by
    intro v hv
    rw [hUR, Finset.sum_union hdisjR]
    rw [hUC, Finset.mem_union] at hv
    rcases hv with hvS | hvC
    · have hv_notC : v ∉ portC := Finset.disjoint_left.mp hdisjC hvS
      have hC_mem : cellOf v ∈ validCells := hcell_mem v hvS
      have hsz_ne : sz (cellOf v) ≠ 0 := (hsz_pos _ hC_mem).ne'
      have hsum_portR : ∑ u ∈ portR, W_mat u v =
          ((portR.filter (fun u => portCellOf u = cellOf v)).card : ℝ) / sz (cellOf v) := by
        have h1 : ∀ u ∈ portR, W_mat u v =
            if portCellOf u = cellOf v then 1 / sz (cellOf v) else 0 := by
          intro u huR
          dsimp only [W_mat]
          rw [ite_pos huR]
          by_cases heq : cellOf v = portCellOf u
          · rw [ite_pos ⟨hvS, heq⟩, ite_pos heq.symm, heq]
          · rw [ite_neg (fun h => heq h.2), ite_neg (Ne.symm heq)]
        rw [Finset.sum_congr rfl h1, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul, mul_one_div]
      have hsum_shell : ∑ u ∈ shellOrbs, W_mat u v =
          (1 - outF (cellOf v) / sz (cellOf v)) +
            (∑ C1 ∈ validCells, ψPos C1 (cellOf v)) / sz (cellOf v) := by
        rw [sum_partition_by shellOrbs validCells cellOf hcell_mem,
          ← Finset.add_sum_erase validCells _ hC_mem]
        congr 1
        · have hv_in : v ∈ cellOrbs (cellOf v) := Finset.mem_filter.mpr ⟨hvS, rfl⟩
          have hdiag : ∀ u ∈ cellOrbs (cellOf v),
              W_mat u v = if u = v then 1 - outF (cellOf v) / sz (cellOf v) else 0 := by
            intro u hu
            rcases Finset.mem_filter.mp hu with ⟨huS, hcu⟩
            have hu_notR : u ∉ portR := Finset.disjoint_left.mp hdisjR huS
            dsimp only [W_mat]
            rw [ite_neg hu_notR, ite_pos huS, ite_neg hv_notC, ite_pos hvS, ite_pos hcu, hcu]
          rw [show shellOrbs.filter (fun a => cellOf a = cellOf v) = cellOrbs (cellOf v) from rfl,
            Finset.sum_congr rfl hdiag, Finset.sum_ite_eq' (cellOrbs (cellOf v)) v, ite_pos hv_in]
        · have hoff : ∀ C1 ∈ validCells.erase (cellOf v),
              ∑ u ∈ shellOrbs.filter (fun a => cellOf a = C1), W_mat u v =
                ψPos C1 (cellOf v) / sz (cellOf v) := by
            intro C1 hC1
            have hne : C1 ≠ cellOf v := Finset.ne_of_mem_erase hC1
            have hsz1_ne : sz C1 ≠ 0 := (hsz_pos C1 (Finset.mem_of_mem_erase hC1)).ne'
            have hval : ∀ u ∈ shellOrbs.filter (fun a => cellOf a = C1),
                W_mat u v = ψPos C1 (cellOf v) / (sz C1 * sz (cellOf v)) := by
              intro u hu
              rcases Finset.mem_filter.mp hu with ⟨huS, hcu⟩
              have hu_notR : u ∉ portR := Finset.disjoint_left.mp hdisjR huS
              dsimp only [W_mat]
              rw [ite_neg hu_notR, ite_pos huS, ite_neg hv_notC, ite_pos hvS, hcu, ite_neg hne]
            rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
            change sz C1 * (ψPos C1 (cellOf v) / (sz C1 * sz (cellOf v))) =
              ψPos C1 (cellOf v) / sz (cellOf v)
            field_simp [hsz1_ne]
          rw [Finset.sum_congr rfl hoff, ← Finset.sum_div]
          congr 1
          rw [← Finset.add_sum_erase validCells _ hC_mem, hψPos_diag, zero_add]
      rw [hsum_shell, hsum_portR]
      have hcons : outF (cellOf v) =
          ((portR.filter (fun u => portCellOf u = cellOf v)).card : ℝ) +
            ∑ C1 ∈ validCells, ψPos C1 (cellOf v) := hflow_cons (cellOf v) hC_mem
      field_simp [hsz_ne]
      linarith
    · have hsum_portR : ∑ u ∈ portR, W_mat u v = 0 := by
        refine Finset.sum_eq_zero fun u huR => ?_
        have hv_notS : v ∉ shellOrbs := Finset.disjoint_right.mp hdisjC hvC
        dsimp only [W_mat]
        rw [ite_pos huR, ite_neg (fun h => hv_notS h.1)]
      have hsum_shell : ∑ u ∈ shellOrbs, W_mat u v = 1 := by
        have h1 : ∀ u ∈ shellOrbs, W_mat u v =
            if cellOf u = portCellOf v then 1 / sz (portCellOf v) else 0 := by
          intro u huS
          have hu_notR : u ∉ portR := Finset.disjoint_left.mp hdisjR huS
          dsimp only [W_mat]
          rw [ite_neg hu_notR, ite_pos huS, ite_pos hvC]
        rw [Finset.sum_congr rfl h1, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul]
        have hsz_ne : sz (portCellOf v) ≠ 0 := (hsz_pos _ (hportC_mem v hvC)).ne'
        change sz (portCellOf v) * (1 / sz (portCellOf v)) = 1
        exact mul_one_div_cancel hsz_ne
      rw [hsum_shell, hsum_portR, add_zero]
  have hUR_UC_card : UR.card = UC.card := by
    rw [hUR, hUC, Finset.card_union_of_disjoint hdisjR,
      Finset.card_union_of_disjoint hdisjC, hcard_ports]
  let N_match : ℕ := UR.card
  let eR : Fin N_match ≃ {u // u ∈ UR} :=
    (Fintype.equivFinOfCardEq (by simp [N_match])).symm
  let eC : Fin N_match ≃ {v // v ∈ UC} :=
    (Fintype.equivFinOfCardEq (by simp [N_match, hUR_UC_card])).symm
  let P_ds : Matrix (Fin N_match) (Fin N_match) ℝ :=
    Matrix.of fun i j => W_mat (eR i).1 (eC j).1
  have hP_ds : IsDoublyStochastic P_ds := by
    refine ⟨fun i j => hW_nn (eR i).1 (eR i).2 (eC j).1 (eC j).2, ?_, ?_⟩
    · intro i
      change ∑ j : Fin N_match, W_mat (eR i).1 (eC j).1 = 1
      have heq1 := Fintype.sum_equiv eC (fun j => W_mat (eR i).1 (eC j).1)
        (fun v => W_mat (eR i).1 v.1) (fun _ => rfl)
      rw [heq1, Finset.sum_coe_sort UC]
      exact hW_row (eR i).1 (eR i).2
    · intro j
      change ∑ i : Fin N_match, W_mat (eR i).1 (eC j).1 = 1
      have heq1 := Fintype.sum_equiv eR (fun i => W_mat (eR i).1 (eC j).1)
        (fun u => W_mat u.1 (eC j).1) (fun _ => rfl)
      rw [heq1, Finset.sum_coe_sort UR (fun x => W_mat x (eC j).1)]
      exact hW_col (eC j).1 (eC j).2
  rcases (AmoebaRonkin.doubly_stochastic_hall_perfect_matching P_ds hP_ds).2 with ⟨σ, hσ⟩
  let eMatch : {u // u ∈ UR} ≃ {v // v ∈ UC} := eR.symm.trans (σ.trans eC)
  refine ⟨eMatch, fun u => ?_⟩
  have hpos : 0 < W_mat u.1 (eMatch u).1 := by
    have hi : 0 < W_mat (eR (eR.symm u)).1 (eC (σ (eR.symm u))).1 := hσ (eR.symm u)
    simpa [eMatch] using hi
  dsimp only [W_mat] at hpos
  split_ifs at hpos with huR hv1 huS hvC hv2 hvS hcell huv
  · exact Or.inl ⟨huR, hv1.1, hv1.2⟩
  · exact (lt_irrefl 0 hpos).elim
  · exact Or.inr (Or.inl ⟨huS, hvC, hv2⟩)
  · exact (lt_irrefl 0 hpos).elim
  · exact Or.inr (Or.inr (Or.inl ⟨huS, huv.symm⟩))
  · exact (lt_irrefl 0 hpos).elim
  · refine Or.inr (Or.inr (Or.inr ⟨huS, hvS, hcell, ?_⟩))
    by_contra hle; push Not at hle
    have h0 : ψPos (cellOf u.1) (cellOf (eMatch u).1) = 0 := le_antisymm hle (hψPos_nn _ _)
    rw [h0, zero_div] at hpos
    exact lt_irrefl 0 hpos
  · exact (lt_irrefl 0 hpos).elim
  · exact (lt_irrefl 0 hpos).elim

private lemma collar_matching_from_surface_flow {d b r0 : ℕ}
    (hd : 2 ≤ d) (hb : 1 ≤ b) (hr0 : 1 ≤ r0)
    (P : RadialProfile d) (w : ℕ → ℝ) (L Pfine Hlay : ℕ)
    (hPf : 0 < Pfine) (hH : 0 < Hlay)
    (hw_pos : 0 < w L) (hw_le : w L ≤ (L : ℝ) / 5)
    (hLw_rad : biLipConst P.m P.M P.D * (r0 : ℝ) < (L : ℝ) - w L)
    (hPf_lb : (collarStepK d b r0 P.m P.M P.D : ℝ) ≤ 2 * (L : ℝ) / (Pfine : ℝ))
    (hPf_ub : 2 * (L : ℝ) / (Pfine : ℝ) ≤ 2 * (collarStepK d b r0 P.m P.M P.D : ℝ))
    (hH_lb : (collarStepK d b r0 P.m P.M P.D : ℝ) ≤ w L / (Hlay : ℝ))
    (hH_ub : w L / (Hlay : ℝ) ≤ 2 * (collarStepK d b r0 P.m P.M P.D : ℝ))
    (I : AllowedCoreMinor P r0 w L b)
    (Φ : ColType d Pfine → ColType d Pfine → ℝ)
    (hΦ_skew : ∀ c1 c2, Φ c1 c2 = - Φ c2 c1)
    (hΦ_supp : ∀ c1 c2, Φ c1 c2 ≠ 0 →
      c1 ∈ validCols d Pfine hPf ∧ c2 ∈ validCols d Pfine hPf ∧ colAdj c1 c2)
    (hΦ_div : ∀ c1 ∈ validCols d Pfine hPf,
      ∑ c2 ∈ validCols d Pfine hPf, Φ c1 c2 =
        - ∑ x ∈ (holeStrip P r0 w L).filter (fun x => macroBoxOfSite (by omega) P L Pfine hPf x = c1),
            minorCharge I x)
    (hΦ_load : ∀ c1 c2, |Φ c1 c2| ≤ (Hlay : ℝ)) :
    let UR : Finset (Orbital (latticeCells P L) b) :=
      Finset.univ.filter fun u =>
        u.1.1 ∉ coreCells P w L ∨ ∃ h : u.1.1 ∈ coreCells P w L, (⟨u.1.1, h⟩, u.2) ∈ I.HR
    let UC : Finset (Orbital (latticeCells P L) b) :=
      Finset.univ.filter fun v =>
        v.1.1 ∉ coreCells P w L ∨ ∃ h : v.1.1 ∈ coreCells P w L, (⟨v.1.1, h⟩, v.2) ∈ I.HC
    ∃ eMatch : {u // u ∈ UR} ≃ {v // v ∈ UC},
      ∀ u : {u // u ∈ UR},
        u.1.1.1 ∈ collarCells P r0 w L ∧
        (eMatch u).1.1.1 ∈ collarCells P r0 w L ∧
        maxDistInt u.1.1.1 (eMatch u).1.1.1 ≤ collarRangeThreshold d b r0 P.m P.M P.D := by
  intro UR UC
  have hd0 : 0 < d := by omega
  set CF := biLipConst P.m P.M P.D
  set CH := collarPortConst d b CF (r0 : ℝ)
  set cS := collarCellConst d CF
  set k := collarStepK d b r0 P.m P.M P.D
  have hCF2 : 2 ≤ CF := biLipConst_ge_two P.m P.M P.D
  have hr0R : (1 : ℝ) ≤ (r0 : ℝ) := by exact_mod_cast hr0
  have hLw_pos : 0 < (L : ℝ) - w L := by nlinarith
  have hk_props := collarStepK_props hd hb hr0 P
  let shellOrbs : Finset (Orbital (latticeCells P L) b) :=
    Finset.univ.filter fun u => u.1.1 ∉ coreCells P w L
  let portR : Finset (Orbital (latticeCells P L) b) :=
    Finset.univ.filter fun u => ∃ h : u.1.1 ∈ coreCells P w L, (⟨u.1.1, h⟩, u.2) ∈ I.HR
  let portC : Finset (Orbital (latticeCells P L) b) :=
    Finset.univ.filter fun v => ∃ h : v.1.1 ∈ coreCells P w L, (⟨v.1.1, h⟩, v.2) ∈ I.HC
  have hUR_eq : UR = shellOrbs ∪ portR := by ext u; simp [UR, shellOrbs, portR]
  have hUC_eq : UC = shellOrbs ∪ portC := by ext v; simp [UC, shellOrbs, portC]
  have hdisjR : Disjoint shellOrbs portR := Finset.disjoint_left.mpr fun _ hu1 hu2 => by
    rcases (Finset.mem_filter.mp hu2).2 with ⟨hc, _⟩; exact (Finset.mem_filter.mp hu1).2 hc
  have hdisjC : Disjoint shellOrbs portC := Finset.disjoint_left.mpr fun _ hv1 hv2 => by
    rcases (Finset.mem_filter.mp hv2).2 with ⟨hc, _⟩; exact (Finset.mem_filter.mp hv1).2 hc
  let embCore : Orbital (coreCells P w L) b → Orbital (latticeCells P L) b :=
    fun o => (⟨o.1.1, (Finset.mem_filter.mp o.1.2).1⟩, o.2)
  have hemb_inj : Function.Injective embCore := by
    rintro ⟨⟨x1, hx1⟩, α1⟩ ⟨⟨x2, hx2⟩, α2⟩ h
    simp only [embCore, Prod.mk.injEq, Subtype.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) h.2
  have hportR_img : ∀ (S : Finset (Orbital (coreCells P w L) b)) (p : (Fin d → ℤ) → Prop)
      [DecidablePred p],
      (S.filter (fun o => p o.1.1)).card =
        ((Finset.univ.filter fun u : Orbital (latticeCells P L) b =>
          (∃ h : u.1.1 ∈ coreCells P w L, (⟨u.1.1, h⟩, u.2) ∈ S) ∧ p u.1.1)).card := by
    intro S p _
    rw [← Finset.card_image_of_injective _ hemb_inj]
    congr 1
    ext u
    simp only [embCore, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨o, ⟨ho, hp⟩, h_eq⟩ => by rw [← h_eq]; exact ⟨⟨o.1.2, ho⟩, hp⟩,
      fun ⟨⟨hc, ho⟩, hp⟩ => ⟨(⟨u.1.1, hc⟩, u.2), ⟨ho, hp⟩, rfl⟩⟩
  have hcard_ports : portR.card = portC.card := by
    have h1 := hportR_img I.HR (fun _ => True)
    have h2 := hportR_img I.HC (fun _ => True)
    have hf1 : I.HR.filter (fun _ => True) = I.HR := by ext; simp
    have hf2 : I.HC.filter (fun _ => True) = I.HC := by ext; simp
    have hf3 : (Finset.univ.filter fun u : Orbital (latticeCells P L) b =>
        (∃ h : u.1.1 ∈ coreCells P w L, (⟨u.1.1, h⟩, u.2) ∈ I.HR) ∧ True) = portR := by
      ext; simp [portR]
    have hf4 : (Finset.univ.filter fun v : Orbital (latticeCells P L) b =>
        (∃ h : v.1.1 ∈ coreCells P w L, (⟨v.1.1, h⟩, v.2) ∈ I.HC) ∧ True) = portC := by
      ext; simp [portC]
    rw [hf1, hf3] at h1
    rw [hf2, hf4] at h2
    rw [← h1, ← h2, I.hcard]
  let lay0 : Fin Hlay := ⟨0, hH⟩
  let colOf : Orbital (latticeCells P L) b → ColType d Pfine :=
    fun u => macroBoxOfSite hd0 P L Pfine hPf u.1.1
  let cellOf : Orbital (latticeCells P L) b → ColType d Pfine × Fin Hlay :=
    fun u => (colOf u, layOfSite P w L Hlay hH u.1.1)
  let portCellOf : Orbital (latticeCells P L) b → ColType d Pfine × Fin Hlay :=
    fun u => (colOf u, lay0)
  let validCells : Finset (ColType d Pfine × Fin Hlay) :=
    (validCols d Pfine hPf) ×ˢ Finset.univ
  have hcolOf_mem : ∀ u, colOf u ∈ validCols d Pfine hPf :=
    fun u => macroBoxOfSite_mem_validCols hd0 P L Pfine hPf u.1.1
  have hcell_mem : ∀ u ∈ shellOrbs, cellOf u ∈ validCells :=
    fun u _ => Finset.mem_product.mpr ⟨hcolOf_mem u, Finset.mem_univ _⟩
  have hport_mem : ∀ u, portCellOf u ∈ validCells :=
    fun u => Finset.mem_product.mpr ⟨hcolOf_mem u, Finset.mem_univ _⟩
  let portROrbs : ColType d Pfine → Finset (Orbital (latticeCells P L) b) :=
    fun col => portR.filter (fun u => colOf u = col)
  let portCOrbs : ColType d Pfine → Finset (Orbital (latticeCells P L) b) :=
    fun col => portC.filter (fun v => colOf v = col)
  have hport_ub : ∀ (S : Finset (Orbital (coreCells P w L) b))
      (hS : ∀ o ∈ S, o.1.1 ∈ holeStrip P r0 w L) (col : ColType d Pfine),
      (((Finset.univ.filter fun u : Orbital (latticeCells P L) b =>
          (∃ h : u.1.1 ∈ coreCells P w L, (⟨u.1.1, h⟩, u.2) ∈ S) ∧ colOf u = col)).card : ℝ) ≤
        CH * (k : ℝ) ^ (d - 1) := by
    intro S hS col
    let portSites := (holeStrip P r0 w L).filter (fun x =>
      macroBoxOfSite hd0 P L Pfine hPf x = col)
    let toRaw : Orbital (latticeCells P L) b → (Fin d → ℤ) × Fin b := fun u => (u.1.1, u.2)
    have hinj : Function.Injective toRaw := by
      rintro ⟨⟨x1, hx1⟩, α1⟩ ⟨⟨x2, hx2⟩, α2⟩ h
      simp only [toRaw, Prod.mk.injEq] at h
      exact Prod.ext (Subtype.ext h.1) h.2
    have hsub : ((Finset.univ.filter fun u : Orbital (latticeCells P L) b =>
        (∃ h : u.1.1 ∈ coreCells P w L, (⟨u.1.1, h⟩, u.2) ∈ S) ∧ colOf u = col)).image toRaw ⊆
        portSites ×ˢ (Finset.univ : Finset (Fin b)) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨u, hu, rfl⟩
      rcases (Finset.mem_filter.mp hu).2 with ⟨⟨_, ho⟩, hcol⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hS _ ho, hcol⟩, Finset.mem_univ _⟩
    have hcard_le : ((Finset.univ.filter fun u : Orbital (latticeCells P L) b =>
        (∃ h : u.1.1 ∈ coreCells P w L, (⟨u.1.1, h⟩, u.2) ∈ S) ∧ colOf u = col)).card ≤
        portSites.card * b := by
      rw [← Finset.card_image_of_injective _ hinj]
      simpa [Finset.card_product] using Finset.card_le_card hsub
    have hps := portSites_card_upper_bound hd hb hr0 P w L Pfine Hlay hPf hw_pos.le hLw_rad hPf_ub col
    calc (((Finset.univ.filter fun u : Orbital (latticeCells P L) b =>
            (∃ h : u.1.1 ∈ coreCells P w L, (⟨u.1.1, h⟩, u.2) ∈ S) ∧ colOf u = col)).card : ℝ)
        ≤ (b : ℝ) * (portSites.card : ℝ) := by rw [mul_comm]; exact_mod_cast hcard_le
      _ ≤ (b : ℝ) * ((20 * CF) ^ d * (1 + CF * (r0 : ℝ)) ^ d * (k : ℝ) ^ (d - 1)) :=
          mul_le_mul_of_nonneg_left hps (Nat.cast_nonneg b)
      _ = CH * (k : ℝ) ^ (d - 1) := by unfold CH collarPortConst; ring
  have hportR_ub : ∀ col, ((portROrbs col).card : ℝ) ≤ CH * (k : ℝ) ^ (d - 1) := by
    intro col
    have h := hport_ub I.HR I.hHR_strip col
    have hfilt : (Finset.univ.filter fun u : Orbital (latticeCells P L) b =>
        (∃ h : u.1.1 ∈ coreCells P w L, (⟨u.1.1, h⟩, u.2) ∈ I.HR) ∧ colOf u = col) =
        portROrbs col := by ext; simp [portROrbs, portR]
    rwa [hfilt] at h
  have hportC_ub : ∀ col, ((portCOrbs col).card : ℝ) ≤ CH * (k : ℝ) ^ (d - 1) := by
    intro col
    have h := hport_ub I.HC I.hHC_strip col
    have hfilt : (Finset.univ.filter fun v : Orbital (latticeCells P L) b =>
        (∃ h : v.1.1 ∈ coreCells P w L, (⟨v.1.1, h⟩, v.2) ∈ I.HC) ∧ colOf v = col) =
        portCOrbs col := by ext; simp [portCOrbs, portC]
    rwa [hfilt] at h
  let sCol : ColType d Pfine → ℝ :=
    fun col => ((portROrbs col).card : ℝ) - ((portCOrbs col).card : ℝ)
  have hsCol_eq : ∀ col ∈ validCols d Pfine hPf,
      ∑ c2 ∈ validCols d Pfine hPf, Φ col c2 = sCol col := by
    intro col hcol
    rw [hΦ_div col hcol, minorCharge_sum_filter]
    have hR := hportR_img I.HR (fun x => macroBoxOfSite hd0 P L Pfine hPf x = col)
    have hC := hportR_img I.HC (fun x => macroBoxOfSite hd0 P L Pfine hPf x = col)
    have hfR : (Finset.univ.filter fun u : Orbital (latticeCells P L) b =>
        (∃ h : u.1.1 ∈ coreCells P w L, (⟨u.1.1, h⟩, u.2) ∈ I.HR) ∧
          macroBoxOfSite hd0 P L Pfine hPf u.1.1 = col) = portROrbs col := by
      ext; simp [portROrbs, portR, colOf]
    have hfC : (Finset.univ.filter fun v : Orbital (latticeCells P L) b =>
        (∃ h : v.1.1 ∈ coreCells P w L, (⟨v.1.1, h⟩, v.2) ∈ I.HC) ∧
          macroBoxOfSite hd0 P L Pfine hPf v.1.1 = col) = portCOrbs col := by
      ext; simp [portCOrbs, portC, colOf]
    rw [hfR] at hR
    rw [hfC] at hC
    dsimp only [sCol]
    rw [hR, hC]; ring
  have hsCol_abs : ∀ col, |sCol col| ≤ CH * (k : ℝ) ^ (d - 1) := by
    intro col
    dsimp only [sCol]
    have h1 : 0 ≤ ((portROrbs col).card : ℝ) := Nat.cast_nonneg _
    have h2 : 0 ≤ ((portCOrbs col).card : ℝ) := Nat.cast_nonneg _
    exact abs_le.mpr ⟨by linarith [hportC_ub col], by linarith [hportR_ub col]⟩
  have hCH_nn : 0 ≤ CH * (k : ℝ) ^ (d - 1) := by unfold CH collarPortConst; positivity
  have hcell_props := cellSignedFlow_conservation_and_load hPf hH Φ sCol
    (CH * (k : ℝ) ^ (d - 1)) hCH_nn hΦ_skew hΦ_supp hsCol_eq hΦ_load hsCol_abs
  let ψ : (ColType d Pfine × Fin Hlay) → (ColType d Pfine × Fin Hlay) → ℝ :=
    cellSignedFlow hPf Φ sCol
  let ψPos : (ColType d Pfine × Fin Hlay) → (ColType d Pfine × Fin Hlay) → ℝ :=
    fun C1 C2 => max (ψ C1 C2) 0
  have hportC_cell_eq : ∀ C : ColType d Pfine × Fin Hlay,
      (portC.filter (fun v => portCellOf v = C)).card =
        if C.2 = lay0 then (portCOrbs C.1).card else 0 := by
    intro C
    by_cases hl : C.2 = lay0
    · rw [ite_pos hl]
      congr 1; ext v
      simp only [Finset.mem_filter, portCOrbs, portCellOf, Prod.ext_iff, hl, and_true]
    · rw [ite_neg hl]
      refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun v _ h => hl ?_)
      exact (congrArg Prod.snd h).symm
  have hportR_cell_eq : ∀ C : ColType d Pfine × Fin Hlay,
      (portR.filter (fun u => portCellOf u = C)).card =
        if C.2 = lay0 then (portROrbs C.1).card else 0 := by
    intro C
    by_cases hl : C.2 = lay0
    · rw [ite_pos hl]
      congr 1; ext u
      simp only [Finset.mem_filter, portROrbs, portCellOf, Prod.ext_iff, hl, and_true]
    · rw [ite_neg hl]
      refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun u _ h => hl ?_)
      exact (congrArg Prod.snd h).symm
  have hflow_cons : ∀ C ∈ validCells,
      (((portC.filter (fun v => portCellOf v = C)).card : ℝ) + ∑ C2 ∈ validCells, ψPos C C2) =
      (((portR.filter (fun u => portCellOf u = C)).card : ℝ) + ∑ C1 ∈ validCells, ψPos C1 C) := by
    intro C hC
    rw [hportC_cell_eq C, hportR_cell_eq C]
    have hdiff : (∑ C2 ∈ validCells, ψPos C C2) - (∑ C2 ∈ validCells, ψPos C2 C) =
        if C.2 = lay0 then sCol C.1 else 0 := hcell_props.2.1 C hC
    by_cases hl : C.2 = lay0
    · rw [ite_pos hl, ite_pos hl]; rw [ite_pos hl] at hdiff
      dsimp only [sCol] at hdiff; linarith
    · rw [ite_neg hl, ite_neg hl]; rw [ite_neg hl] at hdiff
      simp only [Nat.cast_zero] at *; linarith
  have hcap : ∀ C ∈ validCells,
      (((portC.filter (fun v => portCellOf v = C)).card : ℝ) + ∑ C2 ∈ validCells, ψPos C C2) <
      (((shellOrbs.filter (fun u => cellOf u = C)).card : ℝ)) := by
    intro C hC
    have hcol : C.1 ∈ validCols d Pfine hPf := (Finset.mem_product.mp hC).1
    have hsite_lb : cS * (k : ℝ) ^ d ≤
        ((((latticeCells P L) \ (coreCells P w L)).filter (fun x =>
          macroBoxOfSite hd0 P L Pfine hPf x = C.1 ∧ layOfSite P w L Hlay hH x = C.2)).card : ℝ) :=
      cell_occupancy_lower_bound hd hb hr0 P w L Pfine Hlay hPf hH
        hw_pos hw_le hPf_lb hH_lb hcol C.2
    let shellSites := ((latticeCells P L) \ (coreCells P w L)).filter (fun x =>
      macroBoxOfSite hd0 P L Pfine hPf x = C.1 ∧ layOfSite P w L Hlay hH x = C.2)
    let toRaw : Orbital (latticeCells P L) b → (Fin d → ℤ) × Fin b := fun u => (u.1.1, u.2)
    have hinj : Function.Injective toRaw := by
      rintro ⟨⟨x1, hx1⟩, α1⟩ ⟨⟨x2, hx2⟩, α2⟩ h
      simp only [toRaw, Prod.mk.injEq] at h
      exact Prod.ext (Subtype.ext h.1) h.2
    have himg : (shellOrbs.filter (fun u => cellOf u = C)).image toRaw =
        shellSites ×ˢ (Finset.univ : Finset (Fin b)) := by
      ext q
      simp only [shellOrbs, cellOf, colOf, shellSites, toRaw, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_product,
        Finset.mem_sdiff]
      constructor
      · rintro ⟨u, ⟨huA, hcell⟩, rfl⟩
        exact ⟨⟨u.1.2, huA⟩, congrArg Prod.fst hcell, congrArg Prod.snd hcell⟩
      · rintro ⟨⟨hqΛ, hqA⟩, hc1, hc2⟩
        exact ⟨(⟨q.1, hqΛ⟩, q.2), ⟨hqA, Prod.ext hc1 hc2⟩, rfl⟩
    have hcard_mul : (shellOrbs.filter (fun u => cellOf u = C)).card = shellSites.card * b := by
      rw [← Finset.card_image_of_injective _ hinj, himg, Finset.card_product,
        Finset.card_univ, Fintype.card_fin]
    have hsz_lb : cS * (k : ℝ) ^ d ≤ ((shellOrbs.filter (fun u => cellOf u = C)).card : ℝ) := by
      have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      calc cS * (k : ℝ) ^ d ≤ (shellSites.card : ℝ) := hsite_lb
        _ = (shellSites.card : ℝ) * 1 := (mul_one _).symm
        _ ≤ (shellSites.card : ℝ) * (b : ℝ) := mul_le_mul_of_nonneg_left hbR (Nat.cast_nonneg _)
        _ = ((shellOrbs.filter (fun u => cellOf u = C)).card : ℝ) := by
            exact_mod_cast hcard_mul.symm
    have hport_le : ((portC.filter (fun v => portCellOf v = C)).card : ℝ) ≤
        CH * (k : ℝ) ^ (d - 1) := by
      rw [hportC_cell_eq C]
      by_cases hl : C.2 = lay0
      · rw [ite_pos hl]; exact hportC_ub C.1
      · rw [ite_neg hl]; simpa using hCH_nn
    calc (((portC.filter (fun v => portCellOf v = C)).card : ℝ) + ∑ C2 ∈ validCells, ψPos C C2)
        ≤ CH * (k : ℝ) ^ (d - 1) + (2 * (CH * (k : ℝ) ^ (d - 1)) + 2 * (d : ℝ)) :=
          add_le_add hport_le (hcell_props.2.2 C hC)
      _ = 3 * CH * (k : ℝ) ^ (d - 1) + 2 * (d : ℝ) := by ring
      _ < cS * (k : ℝ) ^ d := hk_props.2.2.1
      _ ≤ ((shellOrbs.filter (fun u => cellOf u = C)).card : ℝ) := hsz_lb
  rcases abstract_cell_flow_matching shellOrbs portR portC validCells cellOf portCellOf ψPos
      hdisjR hdisjC hcard_ports hcell_mem (fun u _ => hport_mem u) (fun v _ => hport_mem v)
      (fun _ _ => le_max_right _ _) hcell_props.1 hflow_cons hcap UR UC hUR_eq hUC_eq with
    ⟨eMatch, heMatch⟩
  refine ⟨eMatch, fun u => ?_⟩
  have hu_union : u.1 ∈ shellOrbs ∪ portR := hUR_eq ▸ u.2
  have hv_union : (eMatch u).1 ∈ shellOrbs ∪ portC := hUC_eq ▸ (eMatch u).2
  have hu_col : u.1.1.1 ∈ collarCells P r0 w L := by
    rcases Finset.mem_union.mp hu_union with huS | huR
    · exact shell_subset_collarCells P r0 w L u.1.1.2 (Finset.mem_filter.mp huS).2
    · rcases (Finset.mem_filter.mp huR).2 with ⟨_, ho⟩
      exact holeStrip_subset_collarCells P r0 w L (I.hHR_strip _ ho)
  have hv_col : (eMatch u).1.1.1 ∈ collarCells P r0 w L := by
    rcases Finset.mem_union.mp hv_union with hvS | hvC
    · exact shell_subset_collarCells P r0 w L (eMatch u).1.1.2 (Finset.mem_filter.mp hvS).2
    · rcases (Finset.mem_filter.mp hvC).2 with ⟨_, ho⟩
      exact holeStrip_subset_collarCells P r0 w L (I.hHC_strip _ ho)
  refine ⟨hu_col, hv_col, ?_⟩
  have hk_nn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hCFr0_nn : 0 ≤ CF * (r0 : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg r0)
  refine maxDistInt_le_threshold_of_z_dist hd hb hr0 P L ?_
  have heu := heMatch u
  dsimp only at heu
  set v := (eMatch u).1
  set z_u := radialMapInv P.ρ (siteToReal u.1.1.1 - (L : ℝ) • P.c)
  set z_v := radialMapInv P.ρ (siteToReal v.1.1 - (L : ℝ) • P.c)
  rcases heu with ⟨huR, hvS, hcv⟩ | ⟨huS, hvC, hcu⟩ | ⟨_, hveq⟩ | ⟨huS, hvS, _, hψPos_pos⟩
  · rcases (Finset.mem_filter.mp huR).2 with ⟨_, ho⟩
    have hdu := (holeStrip_z_dist_zRef0 hd0 P r0 w L Pfine Hlay hPf hw_pos.le hLw_rad hPf_ub
      (I.hHR_strip _ ho)).2
    have hdv := shellSite_z_dist_zRef hd0 P w L Pfine Hlay hPf hH hw_pos hLw_pos hPf_ub hH_ub
      v.1.2 (Finset.mem_filter.mp hvS).2
    dsimp only at hdv
    have hcv_col : macroBoxOfSite hd0 P L Pfine hPf v.1.1 = colOf u.1 := congrArg Prod.fst hcv
    have hcv_lay : (layOfSite P w L Hlay hH v.1.1).val = 0 := by
      simpa [lay0] using congrArg Fin.val (congrArg Prod.snd hcv)
    rw [hcv_col, hcv_lay] at hdv
    have hu_norm : ‖z_u - zRef (w L) L Pfine Hlay (colOf u.1) 0‖ ≤ 2 * (k : ℝ) + CF * (r0 : ℝ) :=
      (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun i => by simpa [Real.norm_eq_abs] using hdu i
    calc ‖z_u - z_v‖
        ≤ ‖z_u - zRef (w L) L Pfine Hlay (colOf u.1) 0‖ +
            ‖z_v - zRef (w L) L Pfine Hlay (colOf u.1) 0‖ := by
          rw [norm_sub_rev z_v]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (2 * (k : ℝ) + CF * (r0 : ℝ)) + 4 * (k : ℝ) := add_le_add hu_norm hdv
      _ ≤ 20 * ((k : ℝ) + CF * (r0 : ℝ) + 1) := by linarith
  · rcases (Finset.mem_filter.mp hvC).2 with ⟨_, ho⟩
    have hdv := (holeStrip_z_dist_zRef0 hd0 P r0 w L Pfine Hlay hPf hw_pos.le hLw_rad hPf_ub
      (I.hHC_strip _ ho)).2
    have hdu := shellSite_z_dist_zRef hd0 P w L Pfine Hlay hPf hH hw_pos hLw_pos hPf_ub hH_ub
      u.1.1.2 (Finset.mem_filter.mp huS).2
    dsimp only at hdu
    have hcu_col : macroBoxOfSite hd0 P L Pfine hPf u.1.1.1 = colOf v := congrArg Prod.fst hcu
    have hcu_lay : (layOfSite P w L Hlay hH u.1.1.1).val = 0 := by
      simpa [lay0] using congrArg Fin.val (congrArg Prod.snd hcu)
    rw [hcu_col, hcu_lay] at hdu
    have hv_norm : ‖z_v - zRef (w L) L Pfine Hlay (colOf v) 0‖ ≤ 2 * (k : ℝ) + CF * (r0 : ℝ) :=
      (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun i => by simpa [Real.norm_eq_abs] using hdv i
    calc ‖z_u - z_v‖
        ≤ ‖z_u - zRef (w L) L Pfine Hlay (colOf v) 0‖ +
            ‖z_v - zRef (w L) L Pfine Hlay (colOf v) 0‖ := by
          rw [norm_sub_rev z_v]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 4 * (k : ℝ) + (2 * (k : ℝ) + CF * (r0 : ℝ)) := add_le_add hdu hv_norm
      _ ≤ 20 * ((k : ℝ) + CF * (r0 : ℝ) + 1) := by linarith
  · have hzv : z_v = z_u := by dsimp only [z_v, z_u]; rw [hveq]
    rw [hzv, sub_self, norm_zero]
    positivity
  · have hψ_pos : 0 < ψ (cellOf u.1) (cellOf v) := by
      by_contra hle; push Not at hle
      dsimp only [ψPos] at hψPos_pos
      rw [max_eq_right hle] at hψPos_pos
      exact lt_irrefl 0 hψPos_pos
    have hdu := shellSite_z_dist_zRef hd0 P w L Pfine Hlay hPf hH hw_pos hLw_pos hPf_ub hH_ub
      u.1.1.2 (Finset.mem_filter.mp huS).2
    have hdv := shellSite_z_dist_zRef hd0 P w L Pfine Hlay hPf hH hw_pos hLw_pos hPf_ub hH_ub
      v.1.2 (Finset.mem_filter.mp hvS).2
    have href_dist : ‖zRef (w L) L Pfine Hlay (cellOf u.1).1 (cellOf u.1).2.val -
        zRef (w L) L Pfine Hlay (cellOf v).1 (cellOf v).2.val‖ ≤ 2 * (k : ℝ) := by
      unfold ψ cellSignedFlow at hψ_pos
      dsimp only at hψ_pos
      rw [ite_pos ⟨hcell_mem u.1 huS, hcell_mem v hvS⟩] at hψ_pos
      split_ifs at hψ_pos with hlay hup hdn
      · have hΦ_ne : Φ (cellOf u.1).1 (cellOf v).1 ≠ 0 := by
          intro h0; rw [h0, zero_div] at hψ_pos; exact lt_irrefl 0 hψ_pos
        rw [hlay]
        exact zRef_horiz_dist (w L) L Pfine Hlay hPf (hΦ_supp _ _ hΦ_ne).2.2
          (cellOf v).2.isLt hw_pos hLw_pos hPf_ub
      · rw [← hup.1, hup.2, norm_sub_rev]
        exact zRef_vert_dist (w L) L Pfine Hlay hPf (cellOf u.1).1 (cellOf u.1).2.val
          hH_ub (by positivity)
      · rw [hdn.1, hdn.2]
        exact zRef_vert_dist (w L) L Pfine Hlay hPf (cellOf v).1 (cellOf v).2.val
          hH_ub (by positivity)
      · exact (lt_irrefl 0 hψ_pos).elim
    calc ‖z_u - z_v‖
        ≤ ‖z_u - zRef (w L) L Pfine Hlay (cellOf u.1).1 (cellOf u.1).2.val‖ +
          (‖zRef (w L) L Pfine Hlay (cellOf u.1).1 (cellOf u.1).2.val -
              zRef (w L) L Pfine Hlay (cellOf v).1 (cellOf v).2.val‖ +
           ‖zRef (w L) L Pfine Hlay (cellOf v).1 (cellOf v).2.val - z_v‖) := by
          have h1 := norm_sub_le_norm_sub_add_norm_sub z_u
            (zRef (w L) L Pfine Hlay (cellOf u.1).1 (cellOf u.1).2.val) z_v
          have h2 := norm_sub_le_norm_sub_add_norm_sub
            (zRef (w L) L Pfine Hlay (cellOf u.1).1 (cellOf u.1).2.val)
            (zRef (w L) L Pfine Hlay (cellOf v).1 (cellOf v).2.val) z_v
          linarith
      _ ≤ 4 * (k : ℝ) + (2 * (k : ℝ) + 4 * (k : ℝ)) := by
          rw [norm_sub_rev _ z_v]
          exact add_le_add hdu (add_le_add href_dist hdv)
      _ ≤ 20 * ((k : ℝ) + CF * (r0 : ℝ) + 1) := by linarith

/-! ## Section D: Disjoint-Paths Surface Flow Primitive & Asymptotics -/

private lemma eventually_natCast_rpow_ge {p : ℝ} (hp : 0 < p) (M : ℝ) :
    ∀ᶠ L : ℕ in atTop, M ≤ (L : ℝ) ^ p := by
  set B : ℝ := max 1 M
  have hB1 : 1 ≤ B := le_max_left 1 M
  have hBM : M ≤ B := le_max_right 1 M
  refine Filter.eventually_atTop.mpr ⟨Nat.ceil (B ^ (1 / p)) + 1, fun L hL => ?_⟩
  have hLR : B ^ (1 / p) ≤ (L : ℝ) := by
    calc B ^ (1 / p) ≤ (Nat.ceil (B ^ (1 / p)) : ℝ) := Nat.le_ceil _
      _ ≤ ((Nat.ceil (B ^ (1 / p)) + 1 : ℕ) : ℝ) := by push_cast; linarith
      _ ≤ (L : ℝ) := by exact_mod_cast hL
  calc M ≤ B := hBM
    _ = (B ^ (1 / p)) ^ p := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one]
    _ ≤ (L : ℝ) ^ p := Real.rpow_le_rpow (by positivity) hLR hp.le

private def singleEdgeFlow {α : Type*} [DecidableEq α] (u v : α) (w : ℝ) (c1 c2 : α) : ℝ :=
  if c1 = u ∧ c2 = v then w else if c1 = v ∧ c2 = u then -w else 0

private lemma singleEdgeFlow_skew {α : Type*} [DecidableEq α] {u v : α} (hne : u ≠ v)
    (w : ℝ) (c1 c2 : α) :
    singleEdgeFlow u v w c1 c2 = - singleEdgeFlow u v w c2 c1 := by
  unfold singleEdgeFlow
  by_cases h1 : c1 = u ∧ c2 = v
  · have h2 : ¬ (c2 = u ∧ c1 = v) := fun h => hne (h1.1.symm.trans h.2)
    have h3 : c2 = v ∧ c1 = u := ⟨h1.2, h1.1⟩
    rw [ite_pos h1, ite_neg h2, ite_pos h3, neg_neg]
  · rw [ite_neg h1]
    by_cases h2 : c1 = v ∧ c2 = u
    · have h3 : c2 = u ∧ c1 = v := ⟨h2.2, h2.1⟩
      rw [ite_pos h2, ite_pos h3]
    · have h3 : ¬ (c2 = u ∧ c1 = v) := fun h => h2 ⟨h.2, h.1⟩
      have h4 : ¬ (c2 = v ∧ c1 = u) := fun h => h1 ⟨h.2, h.1⟩
      rw [ite_neg h2, ite_neg h3, ite_neg h4, neg_zero]

private lemma sum_singleEdgeFlow {α : Type*} [DecidableEq α] {V : Finset α}
    {u v : α} (hu : u ∈ V) (hv : v ∈ V) (hne : u ≠ v) (w : ℝ) (c1 : α) :
    ∑ c2 ∈ V, singleEdgeFlow u v w c1 c2 =
      (if c1 = u then w else 0) - (if c1 = v then w else 0) := by
  by_cases hcu : c1 = u
  · subst hcu
    rw [ite_pos rfl, ite_neg hne, sub_zero]
    have h1 : ∀ c2 ∈ V, singleEdgeFlow c1 v w c1 c2 = if c2 = v then w else 0 := by
      intro c2 _
      unfold singleEdgeFlow
      by_cases h2 : c2 = v
      · rw [ite_pos ⟨rfl, h2⟩, ite_pos h2]
      · rw [ite_neg (fun h => h2 h.2), ite_neg (fun h => hne h.1), ite_neg h2]
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' V v, ite_pos hv]
  · rw [ite_neg hcu, zero_sub]
    by_cases hcv : c1 = v
    · subst hcv
      rw [ite_pos rfl]
      have h1 : ∀ c2 ∈ V, singleEdgeFlow u c1 w c1 c2 = if c2 = u then -w else 0 := by
        intro c2 _
        unfold singleEdgeFlow
        rw [ite_neg (fun h => hcu h.1)]
        by_cases h2 : c2 = u
        · rw [ite_pos ⟨rfl, h2⟩, ite_pos h2]
        · rw [ite_neg (fun h => h2 h.2), ite_neg h2]
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' V u, ite_pos hu]
    · rw [ite_neg hcv, neg_zero]
      refine Finset.sum_eq_zero fun c2 _ => ?_
      unfold singleEdgeFlow
      rw [ite_neg (fun h => hcu h.1), ite_neg (fun h => hcv h.1)]

private def finSubLo {n : ℕ} (j : Fin (n - 1)) : Fin n :=
  ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le n 1)⟩

private def finSubHi {n : ℕ} (j : Fin (n - 1)) : Fin n :=
  ⟨j.val + 1, by have := j.isLt; omega⟩

@[simp] private lemma finSubLo_val {n : ℕ} (j : Fin (n - 1)) : (finSubLo j).val = j.val := rfl

@[simp] private lemma finSubHi_val {n : ℕ} (j : Fin (n - 1)) : (finSubHi j).val = j.val + 1 := rfl

private def disjointPathsFlow {d Pfine n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : ι → Fin n → ColType d Pfine) (f : ColType d Pfine → ℝ)
    (c1 c2 : ColType d Pfine) : ℝ :=
  ∑ a : ι, ∑ j : Fin (n - 1),
    singleEdgeFlow (γ a (finSubLo j)) (γ a (finSubHi j))
      (prefixLineFlow (fun t : Fin n => f (γ a t)) (finSubLo j)) c1 c2

private lemma disjointPathsFlow_props {d Pfine n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hPf : 0 < Pfine) (hn : 1 ≤ n)
    (γ : ι → Fin n → ColType d Pfine)
    (S : Finset (ColType d Pfine)) (hS_sub : S ⊆ validCols d Pfine hPf)
    (hγ_S : ∀ (a : ι) (t : Fin n), γ a t ∈ S)
    (hγ_adj : ∀ (a : ι) (j : ℕ) (hj : j + 1 < n),
      colAdj (γ a ⟨j, by omega⟩) (γ a ⟨j + 1, hj⟩))
    (hγ_inj : Function.Injective (fun p : ι × Fin n => γ p.1 p.2))
    (f : ColType d Pfine → ℝ) :
    let Φ := disjointPathsFlow γ f
    (∀ c1 c2, Φ c1 c2 = - Φ c2 c1) ∧
    (∀ c1 c2, Φ c1 c2 ≠ 0 → c1 ∈ S ∧ c2 ∈ S ∧ colAdj c1 c2) ∧
    (∀ (a : ι) (t : Fin n),
      ∑ c2 ∈ validCols d Pfine hPf, Φ (γ a t) c2 =
        f (γ a t) - (∑ s : Fin n, f (γ a s)) / (n : ℝ)) ∧
    (∀ c1 ∈ validCols d Pfine hPf, (∀ a t, γ a t ≠ c1) →
      ∑ c2 ∈ validCols d Pfine hPf, Φ c1 c2 = 0) ∧
    (∀ B : ℝ, 0 ≤ B →
      (∀ (a : ι) (k : Fin n), |prefixLineFlow (fun t => f (γ a t)) k| ≤ B) →
      ∀ c1 c2, |Φ c1 c2| ≤ B) := by
  intro Φ
  have hγ_val : ∀ a t, γ a t ∈ validCols d Pfine hPf := fun a t => hS_sub (hγ_S a t)
  have hadj_j : ∀ (a : ι) (j : Fin (n - 1)), colAdj (γ a (finSubLo j)) (γ a (finSubHi j)) :=
    fun a j => hγ_adj a j.val (finSubHi j).isLt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c1 c2
    dsimp only [Φ, disjointPathsFlow]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact singleEdgeFlow_skew (colAdj_ne (hadj_j a j)) _ c1 c2
  · intro c1 c2 hne
    dsimp only [Φ, disjointPathsFlow] at hne
    rcases Finset.exists_ne_zero_of_sum_ne_zero hne with ⟨a, _, ha⟩
    rcases Finset.exists_ne_zero_of_sum_ne_zero ha with ⟨j, _, hj⟩
    unfold singleEdgeFlow at hj
    split_ifs at hj with h1 h2
    · rw [h1.1, h1.2]
      exact ⟨hγ_S a _, hγ_S a _, hadj_j a j⟩
    · rw [h2.1, h2.2]
      exact ⟨hγ_S a _, hγ_S a _, colAdj_symm (hadj_j a j)⟩
    · exact (hj rfl).elim
  · intro a0 t0
    dsimp only [Φ, disjointPathsFlow]
    have hcomm3 : (∑ c2 ∈ validCols d Pfine hPf, ∑ a : ι, ∑ j : Fin (n - 1),
        singleEdgeFlow (γ a (finSubLo j)) (γ a (finSubHi j))
          (prefixLineFlow (fun t => f (γ a t)) (finSubLo j)) (γ a0 t0) c2) =
        ∑ a : ι, ∑ j : Fin (n - 1), ∑ c2 ∈ validCols d Pfine hPf,
          singleEdgeFlow (γ a (finSubLo j)) (γ a (finSubHi j))
            (prefixLineFlow (fun t => f (γ a t)) (finSubLo j)) (γ a0 t0) c2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    rw [hcomm3]
    rw [Finset.sum_eq_single a0]
    · have hinner : ∀ j : Fin (n - 1),
          ∑ c2 ∈ validCols d Pfine hPf,
            singleEdgeFlow (γ a0 (finSubLo j)) (γ a0 (finSubHi j))
              (prefixLineFlow (fun t => f (γ a0 t)) (finSubLo j)) (γ a0 t0) c2 =
          (if t0.val = j.val then prefixLineFlow (fun t => f (γ a0 t)) (finSubLo j) else 0) -
          (if t0.val = j.val + 1 then prefixLineFlow (fun t => f (γ a0 t)) (finSubLo j) else 0) := by
        intro j
        rw [sum_singleEdgeFlow (hγ_val a0 _) (hγ_val a0 _) (colAdj_ne (hadj_j a0 j))]
        have heq1 : (γ a0 t0 = γ a0 (finSubLo j)) ↔ t0.val = j.val := by
          refine ⟨fun h => ?_, fun h => by congr 1; exact Fin.ext h⟩
          have hp := @hγ_inj (a0, t0) (a0, finSubLo j) h
          exact congrArg Fin.val (congrArg Prod.snd hp)
        have heq2 : (γ a0 t0 = γ a0 (finSubHi j)) ↔ t0.val = j.val + 1 := by
          refine ⟨fun h => ?_, fun h => by congr 1; exact Fin.ext h⟩
          have hp := @hγ_inj (a0, t0) (a0, finSubHi j) h
          exact congrArg Fin.val (congrArg Prod.snd hp)
        by_cases h1 : t0.val = j.val
        · rw [ite_pos (heq1.mpr h1), ite_pos h1]
          have h2 : t0.val ≠ j.val + 1 := by omega
          rw [ite_neg (mt heq2.mp h2), ite_neg h2]
        · rw [ite_neg (mt heq1.mp h1), ite_neg h1]
          by_cases h2 : t0.val = j.val + 1
          · rw [ite_pos (heq2.mpr h2), ite_pos h2]
          · rw [ite_neg (mt heq2.mp h2), ite_neg h2]
      rw [Finset.sum_congr rfl (fun j _ => hinner j), Finset.sum_sub_distrib]
      have hp_cons := AmoebaRonkin.surface_prefix_flow_conservation_and_load hn
        (fun t : Fin n => f (γ a0 t))
      have hfirst : (∑ j : Fin (n - 1),
          if t0.val = j.val then prefixLineFlow (fun t => f (γ a0 t)) (finSubLo j) else 0) =
          prefixLineFlow (fun t => f (γ a0 t)) t0 := by
        by_cases hlt : t0.val < n - 1
        · rw [Finset.sum_eq_single (⟨t0.val, hlt⟩ : Fin (n - 1))]
          · rw [ite_pos rfl]; congr 1
          · intro j _ hne; exact ite_neg (fun hv => hne (Fin.ext hv.symm))
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        · have htop : t0 = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ :=
            Fin.ext (by have := t0.isLt; dsimp only; omega)
          rw [Finset.sum_eq_zero (fun j _ => ite_neg (by have := j.isLt; omega)), htop, hp_cons.1]
      have hsecond : (∑ j : Fin (n - 1),
          if t0.val = j.val + 1 then prefixLineFlow (fun t => f (γ a0 t)) (finSubLo j) else 0) =
          if 0 < t0.val then
            prefixLineFlow (fun t => f (γ a0 t))
              ⟨t0.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) t0.isLt⟩
          else 0 := by
        by_cases hpos : 0 < t0.val
        · rw [ite_pos hpos]
          let jPrev : Fin (n - 1) := ⟨t0.val - 1, by omega⟩
          rw [Finset.sum_eq_single jPrev]
          · exact ite_pos (by simp [jPrev]; omega)
          · intro j _ hne
            refine ite_neg fun hv => hne (Fin.ext (by simp [jPrev]; omega))
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        · rw [ite_neg hpos]
          refine Finset.sum_eq_zero fun j _ => ite_neg (by omega)
      rw [hfirst, hsecond]
      simpa using hp_cons.2.1 t0.val t0.isLt
    · intro a _ hne
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [sum_singleEdgeFlow (hγ_val a _) (hγ_val a _) (colAdj_ne (hadj_j a j))]
      have h1 : γ a0 t0 ≠ γ a (finSubLo j) := fun h =>
        hne (congrArg Prod.fst (@hγ_inj (a0, t0) (a, finSubLo j) h)).symm
      have h2 : γ a0 t0 ≠ γ a (finSubHi j) := fun h =>
        hne (congrArg Prod.fst (@hγ_inj (a0, t0) (a, finSubHi j) h)).symm
      rw [ite_neg h1, ite_neg h2, sub_zero]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  · intro c1 _ hnot_hit
    dsimp only [Φ, disjointPathsFlow]
    refine Finset.sum_eq_zero fun c2 _ => Finset.sum_eq_zero fun a _ =>
      Finset.sum_eq_zero fun j _ => ?_
    unfold singleEdgeFlow
    rw [ite_neg (fun h => hnot_hit a _ h.1.symm), ite_neg (fun h => hnot_hit a _ h.1.symm)]
  · intro B hB0 hB c1 c2
    dsimp only [Φ, disjointPathsFlow]
    let edgeTerm : ι × Fin (n - 1) → ℝ := fun p =>
      singleEdgeFlow (γ p.1 (finSubLo p.2)) (γ p.1 (finSubHi p.2))
        (prefixLineFlow (fun t => f (γ p.1 t)) (finSubLo p.2)) c1 c2
    have hprod_sum : (∑ a : ι, ∑ j : Fin (n - 1), edgeTerm (a, j)) =
        ∑ p : ι × Fin (n - 1), edgeTerm p := (Fintype.sum_prod_type edgeTerm).symm
    change |∑ a : ι, ∑ j : Fin (n - 1), edgeTerm (a, j)| ≤ B
    rw [hprod_sum]
    rcases Classical.em (∃ p : ι × Fin (n - 1), edgeTerm p ≠ 0) with ⟨p0, hp0_ne⟩ | hnone
    · rw [Finset.sum_eq_single p0]
      · dsimp only [edgeTerm]
        unfold singleEdgeFlow
        split_ifs
        · exact hB p0.1 (finSubLo p0.2)
        · rw [abs_neg]; exact hB p0.1 (finSubLo p0.2)
        · rwa [abs_zero]
      · intro p _ hp_ne
        by_contra hne_p
        dsimp only [edgeTerm] at hp0_ne hne_p
        unfold singleEdgeFlow at hp0_ne hne_p
        have hcases0 : (c1 = γ p0.1 (finSubLo p0.2) ∧ c2 = γ p0.1 (finSubHi p0.2)) ∨
            (c1 = γ p0.1 (finSubHi p0.2) ∧ c2 = γ p0.1 (finSubLo p0.2)) := by
          split_ifs at hp0_ne with h1 h2
          · exact Or.inl h1
          · exact Or.inr h2
          · exact (hp0_ne rfl).elim
        have hcases1 : (c1 = γ p.1 (finSubLo p.2) ∧ c2 = γ p.1 (finSubHi p.2)) ∨
            (c1 = γ p.1 (finSubHi p.2) ∧ c2 = γ p.1 (finSubLo p.2)) := by
          split_ifs at hne_p with h1 h2
          · exact Or.inl h1
          · exact Or.inr h2
          · exact (hne_p rfl).elim
        rcases hcases0 with ⟨hc10, hc20⟩ | ⟨hc10, hc20⟩ <;>
          rcases hcases1 with ⟨hc11, hc21⟩ | ⟨hc11, hc21⟩
        · have h := @hγ_inj (p.1, finSubLo p.2) (p0.1, finSubLo p0.2) (hc11.symm.trans hc10)
          rcases Prod.mk.inj h with ⟨h1, h2⟩
          have hv : (finSubLo p.2).val = (finSubLo p0.2).val := congrArg Fin.val h2
          exact hp_ne (Prod.ext h1 (Fin.ext hv))
        · have h_1 := @hγ_inj (p.1, finSubHi p.2) (p0.1, finSubLo p0.2) (hc11.symm.trans hc10)
          have h_2 := @hγ_inj (p.1, finSubLo p.2) (p0.1, finSubHi p0.2) (hc21.symm.trans hc20)
          have hv1 : p.2.val + 1 = p0.2.val := congrArg Fin.val (Prod.mk.inj h_1).2
          have hv2 : p.2.val = p0.2.val + 1 := congrArg Fin.val (Prod.mk.inj h_2).2
          omega
        · have h_1 := @hγ_inj (p.1, finSubLo p.2) (p0.1, finSubHi p0.2) (hc11.symm.trans hc10)
          have h_2 := @hγ_inj (p.1, finSubHi p.2) (p0.1, finSubLo p0.2) (hc21.symm.trans hc20)
          have hv1 : p.2.val = p0.2.val + 1 := congrArg Fin.val (Prod.mk.inj h_1).2
          have hv2 : p.2.val + 1 = p0.2.val := congrArg Fin.val (Prod.mk.inj h_2).2
          omega
        · have h := @hγ_inj (p.1, finSubHi p.2) (p0.1, finSubHi p0.2) (hc11.symm.trans hc10)
          rcases Prod.mk.inj h with ⟨h1, h2⟩
          have hv : p.2.val + 1 = p0.2.val + 1 := congrArg Fin.val h2
          exact hp_ne (Prod.ext h1 (Fin.ext (by omega)))
      · intro hnot; exact (hnot (Finset.mem_univ p0)).elim
    · push Not at hnone
      rw [Finset.sum_eq_zero (fun p _ => hnone p), abs_zero]
      exact hB0

/-! ## Section E: Planar `d = 2` Cycle Flow & Proof of `lemma_6_1_planar_matching` -/

private def γ2D (Pfine : ℕ) (hPf : 0 < Pfine) (_ : Unit) (j : Fin (4 * Pfine)) :
    ColType 2 Pfine :=
  if h0 : j.val < Pfine then
    ((0, true), fun i => if i = 0 then ⟨0, hPf⟩ else ⟨j.val, h0⟩)
  else if h1 : j.val < 2 * Pfine then
    ((1, true), fun i => if i = 1 then ⟨0, hPf⟩ else ⟨Pfine - 1 - (j.val - Pfine), by omega⟩)
  else if h2 : j.val < 3 * Pfine then
    ((0, false), fun i => if i = 0 then ⟨0, hPf⟩ else ⟨Pfine - 1 - (j.val - 2 * Pfine), by omega⟩)
  else
    ((1, false), fun i => if i = 1 then ⟨0, hPf⟩ else ⟨j.val - 3 * Pfine, by omega⟩)

private def inv2D (Pfine : ℕ) (c : ColType 2 Pfine) : Fin (4 * Pfine) :=
  if c.1.1 = 0 then
    if c.1.2 then
      ⟨(c.2 1).val, by have := (c.2 1).isLt; omega⟩
    else
      ⟨2 * Pfine + (Pfine - 1 - (c.2 1).val), by have := (c.2 1).isLt; omega⟩
  else
    if c.1.2 then
      ⟨Pfine + (Pfine - 1 - (c.2 0).val), by have := (c.2 0).isLt; omega⟩
    else
      ⟨3 * Pfine + (c.2 0).val, by have := (c.2 0).isLt; omega⟩

private lemma γ2D_props (Pfine : ℕ) (hPf : 0 < Pfine) :
    (∀ j : Fin (4 * Pfine), γ2D Pfine hPf () j ∈ validCols 2 Pfine hPf) ∧
    (∀ j : Fin (4 * Pfine), inv2D Pfine (γ2D Pfine hPf () j) = j) ∧
    (∀ c ∈ validCols 2 Pfine hPf, γ2D Pfine hPf () (inv2D Pfine c) = c) ∧
    (∀ (j : ℕ) (hj : j + 1 < 4 * Pfine),
      colAdj (γ2D Pfine hPf () ⟨j, by omega⟩) (γ2D Pfine hPf () ⟨j + 1, hj⟩)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    unfold validCols γ2D
    split_ifs <;> simp
  · intro j
    have hj := j.isLt
    by_cases h0 : j.val < Pfine
    · have : γ2D Pfine hPf () j = ((0, true), fun i => if i = 0 then ⟨0, hPf⟩ else ⟨j.val, h0⟩) := by
        unfold γ2D; simp [h0]
      rw [this]; unfold inv2D; ext; simp
    · by_cases h1 : j.val < 2 * Pfine
      · have : γ2D Pfine hPf () j =
            ((1, true), fun i => if i = 1 then ⟨0, hPf⟩ else ⟨Pfine - 1 - (j.val - Pfine), by omega⟩) := by
          unfold γ2D; simp [h0, h1]
        rw [this]; unfold inv2D
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [h10, ↓reduceIte]; ext; dsimp; omega
      · by_cases h2 : j.val < 3 * Pfine
        · have : γ2D Pfine hPf () j =
              ((0, false), fun i => if i = 0 then ⟨0, hPf⟩ else ⟨Pfine - 1 - (j.val - 2 * Pfine), by omega⟩) := by
            unfold γ2D; simp [h0, h1, h2]
          rw [this]; unfold inv2D
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          simp only [↓reduceIte, Bool.false_eq_true, h10]; ext; dsimp; omega
        · have : γ2D Pfine hPf () j =
              ((1, false), fun i => if i = 1 then ⟨0, hPf⟩ else ⟨j.val - 3 * Pfine, by omega⟩) := by
            unfold γ2D; simp [h0, h1, h2]
          rw [this]; unfold inv2D
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          simp only [h10, ↓reduceIte, Bool.false_eq_true]; ext; dsimp; omega
  · intro c hc
    have hc_zero : c.2 c.1.1 = ⟨0, hPf⟩ := (Finset.mem_filter.mp hc).2
    have h0_lt := (c.2 0).isLt
    have h1_lt := (c.2 1).isLt
    have hax : c.1.1 = 0 ∨ c.1.1 = 1 := by
      rcases c.1.1 with ⟨v, hv⟩
      have : v = 0 ∨ v = 1 := by omega
      rcases this with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hax with hax0 | hax1 <;> cases hsgn : c.1.2
    · -- (0, false)
      have h_idx : inv2D Pfine c = ⟨2 * Pfine + (Pfine - 1 - (c.2 1).val), by omega⟩ := by
        unfold inv2D; simp [hax0, hsgn]
      rw [h_idx]; unfold γ2D
      have hn0 : ¬ (2 * Pfine + (Pfine - 1 - (c.2 1).val) < Pfine) := by omega
      have hn1 : ¬ (2 * Pfine + (Pfine - 1 - (c.2 1).val) < 2 * Pfine) := by omega
      have hy2 : 2 * Pfine + (Pfine - 1 - (c.2 1).val) < 3 * Pfine := by omega
      simp only [hn0, hn1, hy2, ↓reduceDIte]
      ext1
      · exact Prod.ext hax0.symm hsgn.symm
      · funext i
        rcases i with ⟨iv, hiv⟩
        have : iv = 0 ∨ iv = 1 := by omega
        rcases this with rfl | rfl
        · change (⟨0, hPf⟩ : Fin Pfine) = c.2 0
          rw [← hax0, hc_zero]
        · change (⟨Pfine - 1 - (2 * Pfine + (Pfine - 1 - (c.2 1).val) - 2 * Pfine), _⟩ : Fin Pfine) = c.2 1
          ext; dsimp; omega
    · -- (0, true)
      have h_idx : inv2D Pfine c = ⟨(c.2 1).val, by omega⟩ := by
        unfold inv2D; simp [hax0, hsgn]
      rw [h_idx]; unfold γ2D
      simp only [h1_lt, ↓reduceDIte]
      ext1
      · exact Prod.ext hax0.symm hsgn.symm
      · funext i
        rcases i with ⟨iv, hiv⟩
        have : iv = 0 ∨ iv = 1 := by omega
        rcases this with rfl | rfl
        · change (⟨0, hPf⟩ : Fin Pfine) = c.2 0
          rw [← hax0, hc_zero]
        · rfl
    · -- (1, false)
      have h_idx : inv2D Pfine c = ⟨3 * Pfine + (c.2 0).val, by omega⟩ := by
        unfold inv2D; simp [hax1, hsgn]
      rw [h_idx]; unfold γ2D
      have hn0 : ¬ (3 * Pfine + (c.2 0).val < Pfine) := by omega
      have hn1 : ¬ (3 * Pfine + (c.2 0).val < 2 * Pfine) := by omega
      have hn2 : ¬ (3 * Pfine + (c.2 0).val < 3 * Pfine) := by omega
      simp only [hn0, hn1, hn2, ↓reduceDIte]
      ext1
      · exact Prod.ext hax1.symm hsgn.symm
      · funext i
        rcases i with ⟨iv, hiv⟩
        have : iv = 0 ∨ iv = 1 := by omega
        rcases this with rfl | rfl
        · change (⟨3 * Pfine + (c.2 0).val - 3 * Pfine, _⟩ : Fin Pfine) = c.2 0
          ext; dsimp; omega
        · change (⟨0, hPf⟩ : Fin Pfine) = c.2 1
          rw [← hax1, hc_zero]
    · -- (1, true)
      have h_idx : inv2D Pfine c = ⟨Pfine + (Pfine - 1 - (c.2 0).val), by omega⟩ := by
        unfold inv2D; simp [hax1, hsgn]
      rw [h_idx]; unfold γ2D
      have hn0 : ¬ (Pfine + (Pfine - 1 - (c.2 0).val) < Pfine) := by omega
      have hy1 : Pfine + (Pfine - 1 - (c.2 0).val) < 2 * Pfine := by omega
      simp only [hn0, hy1, ↓reduceDIte]
      ext1
      · exact Prod.ext hax1.symm hsgn.symm
      · funext i
        rcases i with ⟨iv, hiv⟩
        have : iv = 0 ∨ iv = 1 := by omega
        rcases this with rfl | rfl
        · change (⟨Pfine - 1 - (Pfine + (Pfine - 1 - (c.2 0).val) - Pfine), _⟩ : Fin Pfine) = c.2 0
          ext; dsimp; omega
        · change (⟨0, hPf⟩ : Fin Pfine) = c.2 1
          rw [← hax1, hc_zero]
  · intro j hj
    unfold colAdj
    by_cases h0 : j + 1 < Pfine
    · have h0' : j < Pfine := by omega
      have ha : γ2D Pfine hPf () ⟨j, by omega⟩ =
          ((0, true), fun i => if i = 0 then ⟨0, hPf⟩ else ⟨j, h0'⟩) := by
        unfold γ2D; simp [h0']
      have hb : γ2D Pfine hPf () ⟨j + 1, hj⟩ =
          ((0, true), fun i => if i = 0 then ⟨0, hPf⟩ else ⟨j + 1, h0⟩) := by
        unfold γ2D; simp [h0]
      rw [ha, hb]
      refine Or.inl ⟨rfl, 1, by dsimp; decide, ?_, fun i hi => ?_⟩
      · have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [h10, ↓reduceIte]; omega
      · rcases i with ⟨iv, hiv⟩
        have : iv ≠ 1 := fun h => hi (Fin.ext h)
        have : iv = 0 := by omega
        subst this; rfl
    · by_cases he0 : j + 1 = Pfine
      · have h0' : j < Pfine := by omega
        have hn0 : ¬ (j + 1 < Pfine) := by omega
        have hy1 : j + 1 < 2 * Pfine := by omega
        have ha : γ2D Pfine hPf () ⟨j, by omega⟩ =
            ((0, true), fun i => if i = 0 then ⟨0, hPf⟩ else ⟨j, h0'⟩) := by
          unfold γ2D; simp [h0']
        have hb : γ2D Pfine hPf () ⟨j + 1, hj⟩ =
            ((1, true), fun i => if i = 1 then ⟨0, hPf⟩ else ⟨Pfine - 1 - (j + 1 - Pfine), by omega⟩) := by
          unfold γ2D; simp [hn0, hy1]
        rw [ha, hb]
        refine Or.inr ⟨by dsimp; decide, ?_, ?_, fun i hi0 hi1 => ?_⟩
        · have h10 : (1 : Fin 2) ≠ 0 := by decide
          simp only [h10, ↓reduceIte]; omega
        · have h01 : (0 : Fin 2) ≠ 1 := by decide
          simp only [h01, ↓reduceIte]; omega
        · exfalso; rcases i with ⟨iv, hiv⟩
          have : iv ≠ 0 := fun h => hi0 (Fin.ext h)
          have : iv ≠ 1 := fun h => hi1 (Fin.ext h)
          omega
      · by_cases h1 : j + 1 < 2 * Pfine
        · have hn0 : ¬ (j < Pfine) := by omega
          have hn0' : ¬ (j + 1 < Pfine) := by omega
          have h1' : j < 2 * Pfine := by omega
          have ha : γ2D Pfine hPf () ⟨j, by omega⟩ =
              ((1, true), fun i => if i = 1 then ⟨0, hPf⟩ else ⟨Pfine - 1 - (j - Pfine), by omega⟩) := by
            unfold γ2D; simp [hn0, h1']
          have hb : γ2D Pfine hPf () ⟨j + 1, hj⟩ =
              ((1, true), fun i => if i = 1 then ⟨0, hPf⟩ else ⟨Pfine - 1 - (j + 1 - Pfine), by omega⟩) := by
            unfold γ2D; simp [hn0', h1]
          rw [ha, hb]
          refine Or.inl ⟨rfl, 0, by dsimp; decide, ?_, fun i hi => ?_⟩
          · have h01 : (0 : Fin 2) ≠ 1 := by decide
            simp only [h01, ↓reduceIte]; omega
          · rcases i with ⟨iv, hiv⟩
            have : iv ≠ 0 := fun h => hi (Fin.ext h)
            have : iv = 1 := by omega
            subst this; rfl
        · by_cases he1 : j + 1 = 2 * Pfine
          · have hn0 : ¬ (j < Pfine) := by omega
            have h1' : j < 2 * Pfine := by omega
            have hn0' : ¬ (j + 1 < Pfine) := by omega
            have hn1' : ¬ (j + 1 < 2 * Pfine) := by omega
            have hy2 : j + 1 < 3 * Pfine := by omega
            have ha : γ2D Pfine hPf () ⟨j, by omega⟩ =
                ((1, true), fun i => if i = 1 then ⟨0, hPf⟩ else ⟨Pfine - 1 - (j - Pfine), by omega⟩) := by
              unfold γ2D; simp [hn0, h1']
            have hb : γ2D Pfine hPf () ⟨j + 1, hj⟩ =
                ((0, false), fun i => if i = 0 then ⟨0, hPf⟩ else ⟨Pfine - 1 - (j + 1 - 2 * Pfine), by omega⟩) := by
              unfold γ2D; simp [hn0', hn1', hy2]
            rw [ha, hb]
            refine Or.inr ⟨by dsimp; decide, ?_, ?_, fun i hi1 hi0 => ?_⟩
            · have h01 : (0 : Fin 2) ≠ 1 := by decide
              simp only [h01, ↓reduceIte, Bool.false_eq_true]; omega
            · have h10 : (1 : Fin 2) ≠ 0 := by decide
              simp only [h10, ↓reduceIte]; omega
            · exfalso; rcases i with ⟨iv, hiv⟩
              have : iv ≠ 1 := fun h => hi1 (Fin.ext h)
              have : iv ≠ 0 := fun h => hi0 (Fin.ext h)
              omega
          · by_cases h2 : j + 1 < 3 * Pfine
            · have hn0 : ¬ (j < Pfine) := by omega
              have hn1 : ¬ (j < 2 * Pfine) := by omega
              have h2' : j < 3 * Pfine := by omega
              have hn0' : ¬ (j + 1 < Pfine) := by omega
              have hn1' : ¬ (j + 1 < 2 * Pfine) := by omega
              have ha : γ2D Pfine hPf () ⟨j, by omega⟩ =
                  ((0, false), fun i => if i = 0 then ⟨0, hPf⟩ else ⟨Pfine - 1 - (j - 2 * Pfine), by omega⟩) := by
                unfold γ2D; simp [hn0, hn1, h2']
              have hb : γ2D Pfine hPf () ⟨j + 1, hj⟩ =
                  ((0, false), fun i => if i = 0 then ⟨0, hPf⟩ else ⟨Pfine - 1 - (j + 1 - 2 * Pfine), by omega⟩) := by
                unfold γ2D; simp [hn0', hn1', h2]
              rw [ha, hb]
              refine Or.inl ⟨rfl, 1, by dsimp; decide, ?_, fun i hi => ?_⟩
              · have h10 : (1 : Fin 2) ≠ 0 := by decide
                simp only [h10, ↓reduceIte]; omega
              · rcases i with ⟨iv, hiv⟩
                have : iv ≠ 1 := fun h => hi (Fin.ext h)
                have : iv = 0 := by omega
                subst this; rfl
            · by_cases he2 : j + 1 = 3 * Pfine
              · have hn0 : ¬ (j < Pfine) := by omega
                have hn1 : ¬ (j < 2 * Pfine) := by omega
                have h2' : j < 3 * Pfine := by omega
                have hn0' : ¬ (j + 1 < Pfine) := by omega
                have hn1' : ¬ (j + 1 < 2 * Pfine) := by omega
                have hn2' : ¬ (j + 1 < 3 * Pfine) := by omega
                have ha : γ2D Pfine hPf () ⟨j, by omega⟩ =
                    ((0, false), fun i => if i = 0 then ⟨0, hPf⟩ else ⟨Pfine - 1 - (j - 2 * Pfine), by omega⟩) := by
                  unfold γ2D; simp [hn0, hn1, h2']
                have hb : γ2D Pfine hPf () ⟨j + 1, hj⟩ =
                    ((1, false), fun i => if i = 1 then ⟨0, hPf⟩ else ⟨j + 1 - 3 * Pfine, by omega⟩) := by
                  unfold γ2D; simp [hn0', hn1', hn2']
                rw [ha, hb]
                refine Or.inr ⟨by dsimp; decide, ?_, ?_, fun i hi0 hi1 => ?_⟩
                · have h10 : (1 : Fin 2) ≠ 0 := by decide
                  simp only [h10, ↓reduceIte, Bool.false_eq_true]; omega
                · have h01 : (0 : Fin 2) ≠ 1 := by decide
                  simp only [h01, ↓reduceIte, Bool.false_eq_true]; omega
                · exfalso; rcases i with ⟨iv, hiv⟩
                  have : iv ≠ 0 := fun h => hi0 (Fin.ext h)
                  have : iv ≠ 1 := fun h => hi1 (Fin.ext h)
                  omega
              · have hn0 : ¬ (j < Pfine) := by omega
                have hn1 : ¬ (j < 2 * Pfine) := by omega
                have hn2 : ¬ (j < 3 * Pfine) := by omega
                have hn0' : ¬ (j + 1 < Pfine) := by omega
                have hn1' : ¬ (j + 1 < 2 * Pfine) := by omega
                have hn2' : ¬ (j + 1 < 3 * Pfine) := by omega
                have ha : γ2D Pfine hPf () ⟨j, by omega⟩ =
                    ((1, false), fun i => if i = 1 then ⟨0, hPf⟩ else ⟨j - 3 * Pfine, by omega⟩) := by
                  unfold γ2D; simp [hn0, hn1, hn2]
                have hb : γ2D Pfine hPf () ⟨j + 1, hj⟩ =
                    ((1, false), fun i => if i = 1 then ⟨0, hPf⟩ else ⟨j + 1 - 3 * Pfine, by omega⟩) := by
                  unfold γ2D; simp [hn0', hn1', hn2']
                rw [ha, hb]
                refine Or.inl ⟨rfl, 0, by dsimp; decide, ?_, fun i hi => ?_⟩
                · have h01 : (0 : Fin 2) ≠ 1 := by decide
                  simp only [h01, ↓reduceIte]; omega
                · rcases i with ⟨iv, hiv⟩
                  have : iv ≠ 0 := fun h => hi (Fin.ext h)
                  have : iv = 1 := by omega
                  subst this; rfl

private lemma planar_slice_sum_eq_neg_faceIntervalCharge2D {b r0 : ℕ}
    {P : RadialProfile 2} {w : ℕ → ℝ} {L Pfine : ℕ} (hPf : 0 < Pfine)
    (I : AllowedCoreMinor P r0 w L b)
    (face : Fin 2 × Bool) (aIdx bIdx : Fin Pfine)
    (Sq : Finset (Fin (4 * Pfine)))
    (hSq_img : Sq.image (γ2D Pfine hPf ()) =
      (validCols 2 Pfine hPf).filter (fun c =>
        let other : Fin 2 := if face.1 = 0 then 1 else 0
        c.1 = face ∧ aIdx ≤ c.2 other ∧ c.2 other ≤ bIdx)) :
    let f : ColType 2 Pfine → ℝ := fun c =>
      - ∑ x ∈ (holeStrip P r0 w L).filter (fun x => macroBoxOfSite (by omega) P L Pfine hPf x = c),
          minorCharge I x
    ∑ t ∈ Sq, f (γ2D Pfine hPf () t) = - faceIntervalCharge2D Pfine hPf face aIdx bIdx I := by
  intro f
  have hprops := γ2D_props Pfine hPf
  have hinj : Function.Injective (γ2D Pfine hPf ()) := fun t1 t2 h => by
    rw [← hprops.2.1 t1, ← hprops.2.1 t2, h]
  rw [← Finset.sum_image (f := f) (g := γ2D Pfine hPf ()) (fun x _ y _ h => hinj h), hSq_img]
  dsimp only [f]
  rw [Finset.sum_neg_distrib]
  congr 1
  unfold faceIntervalCharge2D
  set T := (holeStrip P r0 w L).filter (fun x =>
    let box := macroBoxOfSite (by omega) P L Pfine hPf x
    let other : Fin 2 := if face.1 = 0 then 1 else 0
    box.1 = face ∧ aIdx ≤ box.2 other ∧ box.2 other ≤ bIdx)
  set B := (validCols 2 Pfine hPf).filter (fun c =>
    let other : Fin 2 := if face.1 = 0 then 1 else 0
    c.1 = face ∧ aIdx ≤ c.2 other ∧ c.2 other ≤ bIdx)
  have hT_B : ∀ x ∈ T, macroBoxOfSite (by omega) P L Pfine hPf x ∈ B := by
    intro x hx
    have hxf := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨macroBoxOfSite_mem_validCols (by omega) P L Pfine hPf x, hxf⟩
  rw [sum_partition_by T B (fun x => macroBoxOfSite (by omega) P L Pfine hPf x) hT_B]
  refine Finset.sum_congr rfl fun c hc => ?_
  congr 1
  ext x
  simp only [T, Finset.mem_filter]
  have hc_cond := (Finset.mem_filter.mp hc).2
  exact ⟨fun ⟨hx, heq⟩ => ⟨⟨hx, heq ▸ hc_cond⟩, heq⟩, fun ⟨⟨hx, _⟩, heq⟩ => ⟨hx, heq⟩⟩

/-! ## Section F: 3-Stage General-`d` Surface Flow & Proof of `lemma_6_1_bounded_range_matching` -/

private def subboxCols {d Pfine : ℕ} (hPf : 0 < Pfine)
    (face : Fin d × Bool) (base : Fin d → ℕ) (m' : ℕ) : Finset (ColType d Pfine) :=
  (validCols d Pfine hPf).filter fun c =>
    c.1 = face ∧ ∀ i : Fin d, i ≠ face.1 → base i ≤ (c.2 i).val ∧ (c.2 i).val < base i + m'

private lemma subboxCols_card {d Pfine m' : ℕ} (_hd0 : 0 < d) (hPf : 0 < Pfine) (_hm' : 1 ≤ m')
    (face : Fin d × Bool) (base : Fin d → ℕ)
    (hbase_hi : ∀ i : Fin d, i ≠ face.1 → base i + m' ≤ Pfine) :
    (subboxCols hPf face base m').card = m' ^ (d - 1) := by
  let emb : ({i : Fin d // i ≠ face.1} → Fin m') → ColType d Pfine := fun off =>
    (face, fun i =>
      if h : i = face.1 then ⟨0, hPf⟩
      else ⟨base i + (off ⟨i, h⟩).val, by
        have := hbase_hi i h; have := (off ⟨i, h⟩).isLt; omega⟩)
  have hinj : Function.Injective emb := by
    intro f1 f2 h
    funext ⟨i, hi⟩
    have hi_eq := congrFun (congrArg Prod.snd h) i
    simp only [emb, hi, ↓reduceDIte, Fin.ext_iff] at hi_eq
    exact Fin.ext (by omega)
  have himg : Finset.univ.image emb = subboxCols hPf face base m' := by
    ext c
    simp only [subboxCols, validCols, emb, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter]
    constructor
    · rintro ⟨off, rfl⟩
      refine ⟨by simp, rfl, fun i hi => ?_⟩
      simp only [hi, ↓reduceDIte]
      have := (off ⟨i, hi⟩).isLt
      omega
    · rintro ⟨hc0, hface, hbounds⟩
      refine ⟨fun p => ⟨(c.2 p.1).val - base p.1, by
        have := hbounds p.1 p.2; omega⟩, ?_⟩
      ext1
      · exact hface.symm
      · funext i
        by_cases hi : i = face.1
        · simp only [hi, ↓reduceDIte]
          have hax : face.1 = c.1.1 := congrArg Prod.fst hface.symm
          rw [hax]
          exact hc0.symm
        · simp only [hi, ↓reduceDIte]
          have hb := hbounds i hi
          ext; dsimp; omega
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin]
  have hsub_card : Fintype.card {i : Fin d // i ≠ face.1} = d - 1 := by
    have hfilt : Finset.univ.filter (fun i : Fin d => i ≠ face.1) = Finset.univ.erase face.1 := by
      ext i; simp [and_comm]
    rw [Fintype.card_subtype, hfilt, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  rw [hsub_card]

private lemma subbox_coord_sweep_step {d Pfine m' : ℕ} (hPf : 0 < Pfine) (hm' : 1 ≤ m')
    (face : Fin d × Bool) (base : Fin d → ℕ)
    (hbase_hi : ∀ i : Fin d, i ≠ face.1 → base i + m' ≤ Pfine)
    (r : Fin d) (M : ℝ) (hM0 : 0 ≤ M) (g : ColType d Pfine → ℝ)
    (hg_bound : ∀ c ∈ subboxCols hPf face base m', |g c| ≤ M) :
    let B_box := subboxCols hPf face base m'
    ∃ Φ_r : ColType d Pfine → ColType d Pfine → ℝ,
      (∀ c1 c2, Φ_r c1 c2 = - Φ_r c2 c1) ∧
      (∀ c1 c2, Φ_r c1 c2 ≠ 0 → c1 ∈ B_box ∧ c2 ∈ B_box ∧ colAdj c1 c2) ∧
      (∀ c1 c2, |Φ_r c1 c2| ≤ 2 * (m' : ℝ) * M) ∧
      (∀ c ∈ B_box, |g c - ∑ c2 ∈ validCols d Pfine hPf, Φ_r c c2| ≤ M) ∧
      ((∀ c1 ∈ B_box, ∀ c2 ∈ B_box,
          (∀ i : Fin d, r.val ≤ i.val → c1.2 i = c2.2 i) → g c1 = g c2) →
        ∀ c1 ∈ B_box, ∀ c2 ∈ B_box,
          (∀ i : Fin d, r.val + 1 ≤ i.val → c1.2 i = c2.2 i) →
          (g c1 - ∑ c' ∈ validCols d Pfine hPf, Φ_r c1 c') =
          (g c2 - ∑ c' ∈ validCols d Pfine hPf, Φ_r c2 c')) := by
  intro B_box
  have hm'R_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hr : r = face.1
  · refine ⟨fun _ _ => 0, fun _ _ => by simp, fun _ _ h => (h rfl).elim,
      fun _ _ => by simp; positivity, fun c hc => by simpa using hg_bound c hc, ?_⟩
    intro hinv c1 hc1 c2 hc2 hagree
    simp only [Finset.sum_const_zero, sub_zero]
    refine hinv c1 hc1 c2 hc2 fun i hi => ?_
    by_cases hir : i = r
    · subst hir
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hc1).1).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hc2).1).2
      have hf1 := (Finset.mem_filter.mp hc1).2.1
      have hf2 := (Finset.mem_filter.mp hc2).2.1
      rw [hf1] at h1; rw [hf2] at h2
      rw [hr, h1, h2]
    · have : i.val ≠ r.val := fun hv => hir (Fin.ext hv)
      exact hagree i (by omega)
  · let ι_r := {c : ColType d Pfine // c ∈ B_box ∧ (c.2 r).val = base r}
    let γ_r : ι_r → Fin m' → ColType d Pfine := fun c0 t =>
      (face, Function.update c0.1.2 r ⟨base r + t.val, by
        have := hbase_hi r hr; have := t.isLt; omega⟩)
    have hγ_B : ∀ (c0 : ι_r) (t : Fin m'), γ_r c0 t ∈ B_box := by
      intro c0 t
      have hc0 := c0.2.1
      have hc0_val := (Finset.mem_filter.mp (Finset.mem_filter.mp hc0).1).2
      have hc0_face := (Finset.mem_filter.mp hc0).2.1
      have hc0_b := (Finset.mem_filter.mp hc0).2.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl, fun i hi => ?_⟩
      · dsimp only [γ_r]
        rw [Function.update_of_ne (Ne.symm hr), ← hc0_face]
        exact hc0_val
      · dsimp only [γ_r]
        by_cases hir : i = r
        · subst hir; simp only [Function.update_self]; have := t.isLt; omega
        · rw [Function.update_of_ne hir]; exact hc0_b i hi
    have hB_sub : B_box ⊆ validCols d Pfine hPf := Finset.filter_subset _ _
    let baseOf : ∀ c, c ∈ B_box → ι_r := fun c hc =>
      ⟨(face, Function.update c.2 r ⟨base r, by have := hbase_hi r hr; omega⟩), by
        have hc_val := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2
        have hc_face := (Finset.mem_filter.mp hc).2.1
        have hc_b := (Finset.mem_filter.mp hc).2.2
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl, fun i hi => ?_⟩, ?_⟩
        · dsimp; rw [Function.update_of_ne (Ne.symm hr), ← hc_face]; exact hc_val
        · dsimp
          by_cases hir : i = r
          · subst hir; simp only [Function.update_self]; omega
          · rw [Function.update_of_ne hir]; exact hc_b i hi
        · simp⟩
    let idxOf : ∀ c, c ∈ B_box → Fin m' := fun c hc =>
      ⟨(c.2 r).val - base r, by
        have hb := (Finset.mem_filter.mp hc).2.2 r hr
        omega⟩
    have hleft_base : ∀ (c0 : ι_r) (t : Fin m'), baseOf (γ_r c0 t) (hγ_B c0 t) = c0 := by
      intro c0 t
      have hc0_face := (Finset.mem_filter.mp c0.2.1).2.1
      have hc0_r := c0.2.2
      ext1; ext1
      · exact hc0_face.symm
      · funext i
        dsimp [baseOf, γ_r]
        by_cases hir : i = r
        · subst hir; simp only [Function.update_self]; exact Fin.ext hc0_r.symm
        · simp [Function.update_of_ne hir]
    have hleft_idx : ∀ (c0 : ι_r) (t : Fin m'), idxOf (γ_r c0 t) (hγ_B c0 t) = t := by
      intro c0 t
      ext; dsimp [idxOf, γ_r]; simp
    have hright : ∀ (c : ColType d Pfine) (hc : c ∈ B_box),
        γ_r (baseOf c hc) (idxOf c hc) = c := by
      intro c hc
      have hc_face := (Finset.mem_filter.mp hc).2.1
      have hrb := (Finset.mem_filter.mp hc).2.2 r hr
      ext1
      · exact hc_face.symm
      · funext i
        dsimp [γ_r, baseOf, idxOf]
        by_cases hir : i = r
        · subst hir; simp only [Function.update_self]; ext; dsimp; omega
        · simp [Function.update_of_ne hir]
    have hγ_inj : Function.Injective (fun p : ι_r × Fin m' => γ_r p.1 p.2) := by
      rintro ⟨c1, t1⟩ ⟨c2, t2⟩ h
      dsimp only at h
      have hb1 := hleft_base c1 t1
      have hb2 := hleft_base c2 t2
      have hi1 := hleft_idx c1 t1
      have hi2 := hleft_idx c2 t2
      have hboth : ∀ (x y : ColType d Pfine) (hx : x ∈ B_box) (hy : y ∈ B_box),
          x = y → baseOf x hx = baseOf y hy ∧ idxOf x hx = idxOf y hy := by
        rintro x _ hx hy rfl
        exact ⟨rfl, rfl⟩
      rcases hboth _ _ (hγ_B c1 t1) (hγ_B c2 t2) h with ⟨hsub_b, hsub_i⟩
      exact Prod.ext (hb1.symm.trans (hsub_b.trans hb2)) (hi1.symm.trans (hsub_i.trans hi2))
    have hγ_adj : ∀ (c0 : ι_r) (j : ℕ) (hj : j + 1 < m'),
        colAdj (γ_r c0 ⟨j, by omega⟩) (γ_r c0 ⟨j + 1, hj⟩) := by
      intro c0 j hj
      refine Or.inl ⟨rfl, r, hr, ?_, fun i hi => ?_⟩
      · dsimp [γ_r]; simp only [Function.update_self]; omega
      · dsimp [γ_r]; simp [Function.update_of_ne hi]
    let Φ_r := disjointPathsFlow γ_r g
    have hdp := disjointPathsFlow_props hPf hm' γ_r B_box hB_sub hγ_B hγ_adj hγ_inj g
    have hload : ∀ c1 c2, |Φ_r c1 c2| ≤ 2 * (m' : ℝ) * M := by
      refine hdp.2.2.2.2 (2 * (m' : ℝ) * M) (by positivity) fun c0 k => ?_
      exact (AmoebaRonkin.surface_prefix_flow_conservation_and_load hm'
        (fun t : Fin m' => g (γ_r c0 t))).2.2 M (fun t => hg_bound _ (hγ_B c0 t)) k
    have hg'_eq : ∀ (c : ColType d Pfine) (hc : c ∈ B_box),
        g c - ∑ c2 ∈ validCols d Pfine hPf, Φ_r c c2 =
          (∑ s : Fin m', g (γ_r (baseOf c hc) s)) / (m' : ℝ) := by
      intro c hc
      have hdiv := hdp.2.2.1 (baseOf c hc) (idxOf c hc)
      rw [hright c hc] at hdiv
      linarith
    refine ⟨Φ_r, hdp.1, hdp.2.1, hload, ?_, ?_⟩
    · intro c hc
      rw [hg'_eq c hc, abs_div, abs_of_pos hm'R_pos, div_le_iff₀ hm'R_pos]
      calc |∑ s : Fin m', g (γ_r (baseOf c hc) s)|
          ≤ ∑ s : Fin m', |g (γ_r (baseOf c hc) s)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _s : Fin m', M := Finset.sum_le_sum fun s _ => hg_bound _ (hγ_B _ s)
        _ = (m' : ℝ) * M := by simp [Finset.sum_const, nsmul_eq_mul]
        _ = M * (m' : ℝ) := mul_comm _ _
    · intro hinv c1 hc1 c2 hc2 hagree
      rw [hg'_eq c1 hc1, hg'_eq c2 hc2]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      refine hinv _ (hγ_B (baseOf c1 hc1) s) _ (hγ_B (baseOf c2 hc2) s) fun i hi => ?_
      dsimp [γ_r, baseOf]
      by_cases hir : i = r
      · subst hir; simp
      · rw [Function.update_of_ne hir, Function.update_of_ne hir,
          Function.update_of_ne hir, Function.update_of_ne hir]
        have : i.val ≠ r.val := fun hv => hir (Fin.ext hv)
        exact hagree i (by omega)

private lemma subbox_full_avg_flow {d Pfine m' : ℕ} (hd0 : 0 < d) (hPf : 0 < Pfine) (hm' : 1 ≤ m')
    (face : Fin d × Bool) (base : Fin d → ℕ)
    (hbase_hi : ∀ i : Fin d, i ≠ face.1 → base i + m' ≤ Pfine)
    (M : ℝ) (hM0 : 0 ≤ M) (g : ColType d Pfine → ℝ)
    (hg_bound : ∀ c ∈ subboxCols hPf face base m', |g c| ≤ M) :
    let B_box := subboxCols hPf face base m'
    ∃ Φ_box : ColType d Pfine → ColType d Pfine → ℝ,
      (∀ c1 c2, Φ_box c1 c2 = - Φ_box c2 c1) ∧
      (∀ c1 c2, Φ_box c1 c2 ≠ 0 → c1 ∈ B_box ∧ c2 ∈ B_box ∧ colAdj c1 c2) ∧
      (∀ c1 c2, |Φ_box c1 c2| ≤ 2 * (d : ℝ) * (m' : ℝ) * M) ∧
      (∀ c ∈ B_box,
        g c - ∑ c2 ∈ validCols d Pfine hPf, Φ_box c c2 =
          (∑ c1 ∈ B_box, g c1) / ((m' : ℝ) ^ (d - 1))) := by
  intro B_box
  have hrec : ∀ n : ℕ, n ≤ d →
      ∃ Φ_n : ColType d Pfine → ColType d Pfine → ℝ,
        (∀ c1 c2, Φ_n c1 c2 = - Φ_n c2 c1) ∧
        (∀ c1 c2, Φ_n c1 c2 ≠ 0 → c1 ∈ B_box ∧ c2 ∈ B_box ∧ colAdj c1 c2) ∧
        (∀ c1 c2, |Φ_n c1 c2| ≤ 2 * (n : ℝ) * (m' : ℝ) * M) ∧
        (∀ c ∈ B_box, |g c - ∑ c2 ∈ validCols d Pfine hPf, Φ_n c c2| ≤ M) ∧
        (∀ c1 ∈ B_box, ∀ c2 ∈ B_box,
          (∀ i : Fin d, n ≤ i.val → c1.2 i = c2.2 i) →
          (g c1 - ∑ c' ∈ validCols d Pfine hPf, Φ_n c1 c') =
          (g c2 - ∑ c' ∈ validCols d Pfine hPf, Φ_n c2 c')) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨fun _ _ => 0, fun _ _ => by simp, fun _ _ h => (h rfl).elim,
        fun _ _ => by simp, fun c hc => by simpa using hg_bound c hc, ?_⟩
      intro c1 hc1 c2 hc2 hagree
      simp only [Finset.sum_const_zero, sub_zero]
      have hf1 := (Finset.mem_filter.mp hc1).2.1
      have hf2 := (Finset.mem_filter.mp hc2).2.1
      have hceq : c1 = c2 := by
        ext1
        · exact hf1.trans hf2.symm
        · funext i; exact hagree i (Nat.zero_le _)
      rw [hceq]
    | succ n ih =>
      intro hn1
      rcases ih (by omega) with ⟨Φ_n, hskew_n, hsupp_n, hload_n, hgb_n, hinv_n⟩
      let g_n : ColType d Pfine → ℝ := fun c => g c - ∑ c2 ∈ validCols d Pfine hPf, Φ_n c c2
      rcases subbox_coord_sweep_step hPf hm' face base hbase_hi ⟨n, hn1⟩ M hM0 g_n hgb_n with
        ⟨Φ_r, hskew_r, hsupp_r, hload_r, hgb_r, hinv_r⟩
      let Φ_next : ColType d Pfine → ColType d Pfine → ℝ := fun c1 c2 => Φ_n c1 c2 + Φ_r c1 c2
      have hsum_add : ∀ c, g c - ∑ c2 ∈ validCols d Pfine hPf, Φ_next c c2 =
          g_n c - ∑ c2 ∈ validCols d Pfine hPf, Φ_r c c2 := by
        intro c
        dsimp only [Φ_next, g_n]
        rw [Finset.sum_add_distrib]; ring
      refine ⟨Φ_next, fun c1 c2 => by dsimp [Φ_next]; rw [hskew_n, hskew_r]; ring, ?_, ?_, ?_, ?_⟩
      · intro c1 c2 hne
        dsimp only [Φ_next] at hne
        by_cases hn0 : Φ_n c1 c2 ≠ 0
        · exact hsupp_n c1 c2 hn0
        · push Not at hn0
          rw [hn0, zero_add] at hne
          exact hsupp_r c1 c2 hne
      · intro c1 c2
        dsimp only [Φ_next]
        calc |Φ_n c1 c2 + Φ_r c1 c2|
            ≤ |Φ_n c1 c2| + |Φ_r c1 c2| := abs_add_le _ _
          _ ≤ 2 * (n : ℝ) * (m' : ℝ) * M + 2 * (m' : ℝ) * M :=
              add_le_add (hload_n c1 c2) (hload_r c1 c2)
          _ = 2 * ((n + 1 : ℕ) : ℝ) * (m' : ℝ) * M := by push_cast; ring
      · intro c hc
        rw [hsum_add c]
        exact hgb_r c hc
      · intro c1 hc1 c2 hc2 hagree
        rw [hsum_add c1, hsum_add c2]
        exact hinv_r hinv_n c1 hc1 c2 hc2 hagree
  rcases hrec d le_rfl with ⟨Φ_box, hskew, hsupp, hload, _, hinv_d⟩
  refine ⟨Φ_box, hskew, hsupp, hload, ?_⟩
  intro c hc
  have hconst : ∀ c1 ∈ B_box,
      (g c1 - ∑ c2 ∈ validCols d Pfine hPf, Φ_box c1 c2) =
      (g c - ∑ c2 ∈ validCols d Pfine hPf, Φ_box c c2) := fun c1 hc1 =>
    hinv_d c1 hc1 c hc (fun i hi => (Nat.not_le_of_lt i.isLt hi).elim)
  have hdiv_zero : ∑ c1 ∈ B_box, ∑ c2 ∈ validCols d Pfine hPf, Φ_box c1 c2 = 0 := by
    have hrestrict : ∀ c1 ∈ B_box,
        ∑ c2 ∈ validCols d Pfine hPf, Φ_box c1 c2 = ∑ c2 ∈ B_box, Φ_box c1 c2 := by
      intro c1 _
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun c2 _ hc2_not => ?_
      by_contra hne
      exact hc2_not (hsupp c1 c2 hne).2.1
    rw [Finset.sum_congr rfl hrestrict]
    have hanti : ∑ c1 ∈ B_box, ∑ c2 ∈ B_box, Φ_box c1 c2 =
        - ∑ c1 ∈ B_box, ∑ c2 ∈ B_box, Φ_box c1 c2 := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c1 _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun c2 _ => hskew c2 c1
    linarith
  have hsum_eq : ∑ c1 ∈ B_box, (g c1 - ∑ c2 ∈ validCols d Pfine hPf, Φ_box c1 c2) =
      ∑ c1 ∈ B_box, g c1 := by
    rw [Finset.sum_sub_distrib, hdiv_zero, sub_zero]
  have hcard : B_box.card = m' ^ (d - 1) := subboxCols_card hd0 hPf hm' face base hbase_hi
  have hm'_pow_pos : (0 : ℝ) < (m' : ℝ) ^ (d - 1) := by
    have : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow] at hsum_eq
  rw [eq_div_iff hm'_pow_pos.ne', mul_comm]
  exact hsum_eq

private lemma nat_div_eq_of_bounds {x q m : ℕ} (hm : 0 < m)
    (hlo : q * m ≤ x) (hhi : x < (q + 1) * m) : x / m = q := by
  have hdm : m * (x / m) + x % m = x := Nat.div_add_mod x m
  have hmod : x % m < m := Nat.mod_lt x hm
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : (x / m + 1) * m ≤ q * m := Nat.mul_le_mul_right m hlt
    have h2 : (x / m + 1) * m = m * (x / m) + m := by ring
    omega
  · have h1 : (q + 1) * m ≤ (x / m) * m := Nat.mul_le_mul_right m hgt
    have h2 : (x / m) * m = m * (x / m) := Nat.mul_comm _ _
    omega

private lemma min_floor_mul_div {J m' : ℕ} (hJ : 0 < J) (hm' : 0 < m')
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    min (J * m' - 1) (Int.toNat (Int.floor (α * ((J * m' : ℕ) : ℝ)))) / m' =
      min (J - 1) (Int.toNat (Int.floor (α * (J : ℝ)))) := by
  have hm'R : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr hm'
  have hJR : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  rcases lt_or_eq_of_le hα1 with hlt1 | rfl
  · have hαJ0 : 0 ≤ α * (J : ℝ) := by positivity
    have hαJ_lt : α * (J : ℝ) < (J : ℝ) := by
      calc α * (J : ℝ) < 1 * (J : ℝ) := mul_lt_mul_of_pos_right hlt1 hJR
        _ = (J : ℝ) := one_mul _
    set qz : ℤ := Int.floor (α * (J : ℝ))
    have hqz0 : 0 ≤ qz := Int.floor_nonneg.mpr hαJ0
    have hqz_lt : qz < (J : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hαJ_lt)
    set q : ℕ := Int.toNat qz
    have hq_le : q ≤ J - 1 := by omega
    have hqR : (q : ℝ) = (qz : ℝ) := by
      have : (q : ℤ) = qz := Int.toNat_of_nonneg hqz0
      exact_mod_cast this
    have hq_lo : (q : ℝ) ≤ α * (J : ℝ) := by rw [hqR]; exact Int.floor_le _
    have hq_hi : α * (J : ℝ) < (q : ℝ) + 1 := by rw [hqR]; exact Int.lt_floor_add_one _
    have hmul_lo : (((q * m' : ℕ) : ℤ) : ℝ) ≤ α * ((J * m' : ℕ) : ℝ) := by
      push_cast
      calc (q : ℝ) * (m' : ℝ) ≤ (α * (J : ℝ)) * (m' : ℝ) :=
            mul_le_mul_of_nonneg_right hq_lo hm'R.le
        _ = α * ((J : ℝ) * (m' : ℝ)) := by ring
    have hmul_hi : α * ((J * m' : ℕ) : ℝ) < ((((q + 1) * m' : ℕ) : ℤ) : ℝ) := by
      push_cast
      calc α * ((J : ℝ) * (m' : ℝ)) = (α * (J : ℝ)) * (m' : ℝ) := by ring
        _ < ((q : ℝ) + 1) * (m' : ℝ) := mul_lt_mul_of_pos_right hq_hi hm'R
    set nz : ℤ := Int.floor (α * ((J * m' : ℕ) : ℝ))
    have hnz0 : 0 ≤ nz := Int.floor_nonneg.mpr (by positivity)
    have hnz_lo : ((q * m' : ℕ) : ℤ) ≤ nz := Int.le_floor.mpr hmul_lo
    have hnz_hi : nz < (((q + 1) * m' : ℕ) : ℤ) := Int.floor_lt.mpr hmul_hi
    set n : ℕ := Int.toNat nz
    have hn_lo : q * m' ≤ n := by omega
    have hn_hi : n < (q + 1) * m' := by omega
    have hn_le : n ≤ J * m' - 1 := by
      have : (q + 1) * m' ≤ J * m' := Nat.mul_le_mul_right m' (by omega)
      omega
    rw [Nat.min_eq_right hn_le, Nat.min_eq_right hq_le]
    exact nat_div_eq_of_bounds hm' hn_lo hn_hi
  · simp only [one_mul, Int.floor_natCast, Int.toNat_natCast]
    have h1 : J * m' - 1 ≤ J * m' := Nat.sub_le _ _
    have h2 : J - 1 ≤ J := Nat.sub_le _ _
    rw [Nat.min_eq_left h1, Nat.min_eq_left h2]
    refine nat_div_eq_of_bounds hm' ?_ ?_
    · have : (J - 1) * m' + m' = J * m' := by
        calc (J - 1) * m' + m' = ((J - 1) + 1) * m' := by ring
          _ = J * m' := by rw [Nat.sub_add_cancel hJ]
      omega
    · rw [Nat.sub_add_cancel hJ]
      have : 0 < J * m' := Nat.mul_pos hJ hm'
      omega

private def fineToMacro {d J m' : ℕ} (c : ColType d (J * m')) : ColType d J :=
  (c.1, fun i => ⟨(c.2 i).val / m',
    Nat.div_lt_of_lt_mul (by have := (c.2 i).isLt; linarith)⟩)

private lemma macroBoxOfSite_quotient {d : ℕ} (hd0 : 0 < d) (P : RadialProfile d)
    (L J m' : ℕ) (hJ : 0 < J) (hm' : 0 < m') (hPf : 0 < J * m') (x : Fin d → ℤ) :
    macroBoxOfSite hd0 P L J hJ x =
      fineToMacro (macroBoxOfSite hd0 P L (J * m') hPf x) := by
  unfold fineToMacro macroBoxOfSite
  ext1
  · rfl
  · funext i
    ext
    dsimp only
    by_cases hi : i = (faceIndexOf hd0 (siteToReal x - (L : ℝ) • P.c)).1
    · rw [ite_pos hi, ite_pos hi]
      exact (Nat.zero_div m').symm
    · rw [ite_neg hi, ite_neg hi]
      dsimp only
      let y : Fin d → ℝ := siteToReal x - (L : ℝ) • P.c
      let u : ℝ := if ‖y‖ = 0 then 0 else y i / ‖y‖
      have hu_abs : |u| ≤ 1 := by
        dsimp only [u]
        by_cases hy0 : ‖y‖ = 0
        · simp [hy0]
        · rw [ite_neg hy0, abs_div]
          have hpos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy0)
          rw [abs_of_pos hpos, div_le_one hpos]
          simpa [Real.norm_eq_abs] using norm_le_pi_norm y i
      have hα0 : 0 ≤ (u + 1) / 2 := by linarith [(abs_le.mp hu_abs).1]
      have hα1 : (u + 1) / 2 ≤ 1 := by linarith [(abs_le.mp hu_abs).2]
      exact (min_floor_mul_div hJ hm' hα0 hα1).symm

private lemma perp_face_transfer_exists {d Pfine : ℕ} (hPf : 0 < Pfine)
    (face1 face2 : Fin d × Bool) (hperp : face1.1 ≠ face2.1) (δ : ℝ) :
    ∃ Φ_tr : ColType d Pfine → ColType d Pfine → ℝ,
      (∀ c1 c2, Φ_tr c1 c2 = - Φ_tr c2 c1) ∧
      (∀ c1 c2, Φ_tr c1 c2 ≠ 0 →
        c1 ∈ validCols d Pfine hPf ∧ c2 ∈ validCols d Pfine hPf ∧ colAdj c1 c2) ∧
      (∀ c ∈ validCols d Pfine hPf,
        ∑ c2 ∈ validCols d Pfine hPf, Φ_tr c c2 =
          if c.1 = face1 then δ else if c.1 = face2 then -δ else 0) ∧
      (∀ c1 c2, |Φ_tr c1 c2| ≤ 4 * (Pfine : ℝ) * |δ|) := by
  let ι_p := {r : Fin d → Fin Pfine // r face1.1 = ⟨0, hPf⟩ ∧ r face2.1 = ⟨0, hPf⟩}
  let γ_p : ι_p → Fin (2 * Pfine) → ColType d Pfine := fun r j =>
    if hj : j.val < Pfine then
      let t1 : ℕ := if face2.2 then j.val else Pfine - 1 - j.val
      (face1, Function.update r.1 face2.1 ⟨t1, by dsimp [t1]; split_ifs <;> omega⟩)
    else
      let t2 : ℕ := if face1.2 then Pfine - 1 - (j.val - Pfine) else j.val - Pfine
      (face2, Function.update r.1 face1.1 ⟨t2, by
        have := j.isLt; dsimp [t2]; split_ifs <;> omega⟩)
  have hγ_val : ∀ (r : ι_p) (j : Fin (2 * Pfine)), γ_p r j ∈ validCols d Pfine hPf := by
    intro r j
    unfold validCols γ_p
    by_cases hj : j.val < Pfine
    · simp only [hj, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Function.update_of_ne hperp]
      exact r.2.1
    · simp only [hj, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Function.update_of_ne (Ne.symm hperp)]
      exact r.2.2
  have hγ_adj : ∀ (r : ι_p) (j : ℕ) (hj : j + 1 < 2 * Pfine),
      colAdj (γ_p r ⟨j, by omega⟩) (γ_p r ⟨j + 1, hj⟩) := by
    intro r j hj
    by_cases h1 : j + 1 < Pfine
    · have h0 : j < Pfine := by omega
      dsimp only [γ_p]
      simp only [h0, h1, ↓reduceDIte]
      refine Or.inl ⟨rfl, face2.1, Ne.symm hperp, ?_, fun i hi => ?_⟩
      · simp only [Function.update_self]
        cases face2.2 <;> dsimp <;> omega
      · simp [Function.update_of_ne hi]
    · by_cases he : j + 1 = Pfine
      · have h0 : j < Pfine := by omega
        have hn1 : ¬ (j + 1 < Pfine) := by omega
        dsimp only [γ_p]
        simp only [h0, hn1, ↓reduceDIte]
        refine Or.inr ⟨hperp, ?_, ?_, fun i hi1 hi2 => ?_⟩
        · simp only [Function.update_self]
          split_ifs <;> omega
        · simp only [Function.update_self]
          split_ifs <;> omega
        · dsimp only at hi1 hi2 ⊢
          rw [Function.update_of_ne hi2, Function.update_of_ne hi1]
      · have hn0 : ¬ (j < Pfine) := by omega
        have hn1 : ¬ (j + 1 < Pfine) := by omega
        dsimp only [γ_p]
        simp only [hn0, hn1, ↓reduceDIte]
        refine Or.inl ⟨rfl, face1.1, hperp, ?_, fun i hi => ?_⟩
        · simp only [Function.update_self]
          split_ifs <;> omega
        · simp [Function.update_of_ne hi]
  have hγ_inj : Function.Injective (fun p : ι_p × Fin (2 * Pfine) => γ_p p.1 p.2) := by
    rintro ⟨r1, j1⟩ ⟨r2, j2⟩ h
    dsimp only [γ_p] at h
    have hface_ne : face1 ≠ face2 := fun hf => hperp (congrArg Prod.fst hf)
    by_cases hj1 : j1.val < Pfine <;> by_cases hj2 : j2.val < Pfine
    · simp only [hj1, hj2, ↓reduceDIte, Prod.mk.injEq] at h
      have hcoord := h.2
      have hr_eq : r1 = r2 := Subtype.ext (funext fun i => by
        by_cases hi2 : i = face2.1
        · subst hi2; rw [r1.2.2, r2.2.2]
        · have hi := congrFun hcoord i
          rwa [Function.update_of_ne hi2, Function.update_of_ne hi2] at hi)
      have hj_eq : j1 = j2 := by
        have h2 := congrFun hcoord face2.1
        simp only [Function.update_self, Fin.ext_iff] at h2
        ext
        split_ifs at h2 <;> omega
      exact Prod.ext hr_eq hj_eq
    · simp only [hj1, hj2, ↓reduceDIte, Prod.mk.injEq] at h
      exact (hface_ne h.1).elim
    · simp only [hj1, hj2, ↓reduceDIte, Prod.mk.injEq] at h
      exact (hface_ne h.1.symm).elim
    · simp only [hj1, hj2, ↓reduceDIte, Prod.mk.injEq] at h
      have hcoord := h.2
      have hr_eq : r1 = r2 := Subtype.ext (funext fun i => by
        by_cases hi1 : i = face1.1
        · subst hi1; rw [r1.2.1, r2.2.1]
        · have hi := congrFun hcoord i
          rwa [Function.update_of_ne hi1, Function.update_of_ne hi1] at hi)
      have hj_eq : j1 = j2 := by
        have h1 := congrFun hcoord face1.1
        simp only [Function.update_self, Fin.ext_iff] at h1
        have := j1.isLt; have := j2.isLt
        ext
        split_ifs at h1 <;> omega
      exact Prod.ext hr_eq hj_eq
  let f : ColType d Pfine → ℝ := fun c =>
    if c.1 = face1 then δ else if c.1 = face2 then -δ else 0
  have hface_ne : face1 ≠ face2 := fun hf => hperp (congrArg Prod.fst hf)
  have h2Pf : 1 ≤ 2 * Pfine := by omega
  let Φ_tr := disjointPathsFlow γ_p f
  have hdp := disjointPathsFlow_props hPf h2Pf γ_p (validCols d Pfine hPf)
    (Finset.Subset.refl _) hγ_val hγ_adj hγ_inj f
  have hpath_zero : ∀ r : ι_p, ∑ j : Fin (2 * Pfine), f (γ_p r j) = 0 := by
    intro r
    let Lo : Finset (Fin (2 * Pfine)) := Finset.univ.filter (fun j => j.val < Pfine)
    let Hi : Finset (Fin (2 * Pfine)) := Finset.univ.filter (fun j => Pfine ≤ j.val)
    have hdisj : Disjoint Lo Hi := Finset.disjoint_left.mpr fun j h1 h2 => by
      have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
    have hunion : Lo ∪ Hi = Finset.univ := by
      ext j
      simp only [Lo, Hi, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    have hLo_val : ∀ j ∈ Lo, f (γ_p r j) = δ := by
      intro j hj
      have hlt : j.val < Pfine := (Finset.mem_filter.mp hj).2
      dsimp only [f, γ_p]; simp [hlt]
    have hHi_val : ∀ j ∈ Hi, f (γ_p r j) = -δ := by
      intro j hj
      have hge : ¬ (j.val < Pfine) := by have := (Finset.mem_filter.mp hj).2; omega
      dsimp only [f, γ_p]; simp [hge, hface_ne.symm]
    have hLo_card : Lo.card = Pfine := by
      let embLo : Fin Pfine → Fin (2 * Pfine) := fun t => ⟨t.val, by have := t.isLt; omega⟩
      have hinj : Function.Injective embLo := fun a b h =>
        Fin.ext (by simpa [embLo] using congrArg Fin.val h)
      have himg : Finset.univ.image embLo = Lo := by
        ext j; simp only [Lo, embLo, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun ⟨t, ht⟩ => by rw [← ht]; exact t.isLt, fun hj => ⟨⟨j.val, hj⟩, rfl⟩⟩
      rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hHi_card : Hi.card = Pfine := by
      let embHi : Fin Pfine → Fin (2 * Pfine) := fun t => ⟨Pfine + t.val, by have := t.isLt; omega⟩
      have hinj : Function.Injective embHi := fun a b h => by
        have hv : Pfine + a.val = Pfine + b.val := by simpa [embHi] using congrArg Fin.val h
        exact Fin.ext (by omega)
      have himg : Finset.univ.image embHi = Hi := by
        ext j; simp only [Hi, embHi, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun ⟨t, ht⟩ => by rw [← ht]; dsimp only; omega,
          fun hj => ⟨⟨j.val - Pfine, by have := j.isLt; omega⟩, Fin.ext (by dsimp only; omega)⟩⟩
      rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_congr rfl hLo_val,
      Finset.sum_congr rfl hHi_val, Finset.sum_const, Finset.sum_const, hLo_card, hHi_card,
      nsmul_eq_mul, nsmul_eq_mul]
    ring
  refine ⟨Φ_tr, hdp.1, hdp.2.1, ?_, ?_⟩
  · intro c hc
    have hc_zero : c.2 c.1.1 = ⟨0, hPf⟩ := (Finset.mem_filter.mp hc).2
    by_cases hf1 : c.1 = face1
    · let r0 : ι_p := ⟨Function.update c.2 face2.1 ⟨0, hPf⟩, by
        refine ⟨?_, by simp⟩
        rw [Function.update_of_ne hperp, ← hf1]; exact hc_zero⟩
      let j_val : ℕ := if face2.2 then (c.2 face2.1).val else Pfine - 1 - (c.2 face2.1).val
      have hj_lt : j_val < Pfine := by
        have := (c.2 face2.1).isLt; dsimp [j_val]; split_ifs <;> omega
      let j0 : Fin (2 * Pfine) := ⟨j_val, by omega⟩
      have hhit : γ_p r0 j0 = c := by
        dsimp only [γ_p, j0]
        simp only [hj_lt, ↓reduceDIte]
        ext1
        · exact hf1.symm
        · funext i
          by_cases hi : i = face2.1
          · subst hi; simp only [Function.update_self]
            have := (c.2 face2.1).isLt
            ext; dsimp only [j_val]; split_ifs <;> omega
          · dsimp only [r0]; simp [Function.update_of_ne hi]
      have hdiv := hdp.2.2.1 r0 j0
      rw [hhit, hpath_zero r0, zero_div, sub_zero] at hdiv
      exact hdiv
    · by_cases hf2 : c.1 = face2
      · let r0 : ι_p := ⟨Function.update c.2 face1.1 ⟨0, hPf⟩, by
          refine ⟨by simp, ?_⟩
          rw [Function.update_of_ne (Ne.symm hperp), ← hf2]; exact hc_zero⟩
        let s_val : ℕ := if face1.2 then Pfine - 1 - (c.2 face1.1).val else (c.2 face1.1).val
        have hs_lt : s_val < Pfine := by
          have := (c.2 face1.1).isLt; dsimp [s_val]; split_ifs <;> omega
        let j0 : Fin (2 * Pfine) := ⟨Pfine + s_val, by omega⟩
        have hhit : γ_p r0 j0 = c := by
          have hnot_lt : ¬ ((Pfine + s_val) < Pfine) := by omega
          dsimp only [γ_p, j0]
          simp only [hnot_lt, ↓reduceDIte]
          ext1
          · exact hf2.symm
          · funext i
            by_cases hi : i = face1.1
            · subst hi; simp only [Function.update_self]
              have := (c.2 face1.1).isLt
              ext; dsimp only [s_val]; split_ifs <;> omega
            · dsimp only [r0]; simp [Function.update_of_ne hi]
        have hdiv := hdp.2.2.1 r0 j0
        rw [hhit, hpath_zero r0, zero_div, sub_zero] at hdiv
        exact hdiv
      · have hnot_hit : ∀ (r : ι_p) (j : Fin (2 * Pfine)), γ_p r j ≠ c := by
          intro r j heq
          have hfj := congrArg Prod.fst heq
          dsimp only [γ_p] at hfj
          by_cases hj : j.val < Pfine
          · simp only [hj, ↓reduceDIte] at hfj; exact hf1 hfj.symm
          · simp only [hj, ↓reduceDIte] at hfj; exact hf2 hfj.symm
        rw [hdp.2.2.2.1 c hc hnot_hit]
        rw [ite_neg hf1, ite_neg hf2]
  · have hload : ∀ c1 c2, |Φ_tr c1 c2| ≤ 2 * ((2 * Pfine : ℕ) : ℝ) * |δ| := by
      refine hdp.2.2.2.2 (2 * ((2 * Pfine : ℕ) : ℝ) * |δ|) (by positivity) fun r k => ?_
      refine (AmoebaRonkin.surface_prefix_flow_conservation_and_load h2Pf
        (fun t => f (γ_p r t))).2.2 |δ| (fun t => ?_) k
      dsimp only [f]
      split_ifs
      · exact le_rfl
      · rw [abs_neg]
      · rw [abs_zero]; exact abs_nonneg δ
    intro c1 c2
    calc |Φ_tr c1 c2| ≤ 2 * ((2 * Pfine : ℕ) : ℝ) * |δ| := hload c1 c2
      _ = 4 * (Pfine : ℝ) * |δ| := by push_cast; ring

private lemma stage1_macro_avg_flow {d b r0 : ℕ} (hd0 : 0 < d)
    (P : RadialProfile d) (w : ℕ → ℝ) (L J m' : ℕ)
    (hJ : 0 < J) (hm' : 1 ≤ m') (hPf : 0 < J * m')
    (I : AllowedCoreMinor P r0 w L b)
    (M0 M1 : ℝ) (hM0 : 0 ≤ M0)
    (s0 : ColType d (J * m') → ℝ)
    (hs0_def : ∀ c, s0 c =
      - ∑ x ∈ (holeStrip P r0 w L).filter (fun x => macroBoxOfSite hd0 P L (J * m') hPf x = c),
          minorCharge I x)
    (hs0_abs : ∀ c : ColType d (J * m'), |s0 c| ≤ M0)
    (hPatch_m : ∀ W : ColType d J,
      |macroBoxCharge hd0 J hJ W I| ≤ M1 * (m' : ℝ) ^ (d - 1)) :
    ∃ Φ1 : ColType d (J * m') → ColType d (J * m') → ℝ,
      (∀ c1 c2, Φ1 c1 c2 = - Φ1 c2 c1) ∧
      (∀ c1 c2, Φ1 c1 c2 ≠ 0 →
        c1 ∈ validCols d (J * m') hPf ∧ c2 ∈ validCols d (J * m') hPf ∧ colAdj c1 c2) ∧
      (∀ c1 c2, |Φ1 c1 c2| ≤ 2 * (d : ℝ) * (m' : ℝ) * M0) ∧
      (∀ c ∈ validCols d (J * m') hPf,
        |s0 c - ∑ c2 ∈ validCols d (J * m') hPf, Φ1 c c2| ≤ M1) := by
  have hm'_pos : 0 < m' := by omega
  let baseOfMacro : ColType d J → Fin d → ℕ := fun W i => (W.2 i).val * m'
  let boxOfMacro : ColType d J → Finset (ColType d (J * m')) := fun W =>
    subboxCols hPf W.1 (baseOfMacro W) m'
  have hbase_macro_hi : ∀ W : ColType d J, ∀ i : Fin d, i ≠ W.1.1 →
      baseOfMacro W i + m' ≤ J * m' := by
    intro W i _
    dsimp only [baseOfMacro]
    have : (W.2 i).val + 1 ≤ J := (W.2 i).isLt
    calc (W.2 i).val * m' + m' = ((W.2 i).val + 1) * m' := by ring
      _ ≤ J * m' := Nat.mul_le_mul_right m' this
  have hmacro_mem_iff : ∀ c ∈ validCols d (J * m') hPf, ∀ W ∈ validCols d J hJ,
      c ∈ boxOfMacro W ↔ fineToMacro c = W := by
    intro c hc W hW
    have hc0 : (c.2 c.1.1).val = 0 := congrArg Fin.val (Finset.mem_filter.mp hc).2
    have hW0 : (W.2 W.1.1).val = 0 := congrArg Fin.val (Finset.mem_filter.mp hW).2
    simp only [boxOfMacro, subboxCols, Finset.mem_filter, hc, true_and, fineToMacro, baseOfMacro]
    constructor
    · rintro ⟨hface, hbounds⟩
      have hax : c.1.1 = W.1.1 := congrArg Prod.fst hface
      ext1
      · exact hface
      · funext i; ext; dsimp
        by_cases hi : i = W.1.1
        · rw [hi, hW0, ← hax, hc0, Nat.zero_div]
        · have hb := hbounds i hi
          exact nat_div_eq_of_bounds hm'_pos hb.1 (by linarith [hb.2])
    · intro hMW
      have hface : c.1 = W.1 := congrArg Prod.fst hMW
      refine ⟨hface, fun i hi => ?_⟩
      have hiW : (c.2 i).val / m' = (W.2 i).val :=
        congrArg Fin.val (congrFun (congrArg Prod.snd hMW) i)
      have hdm : m' * ((c.2 i).val / m') + (c.2 i).val % m' = (c.2 i).val :=
        Nat.div_add_mod (c.2 i).val m'
      have hmod : (c.2 i).val % m' < m' := Nat.mod_lt _ hm'_pos
      rw [hiW, Nat.mul_comm] at hdm
      exact ⟨by omega, by omega⟩
  have hmacroOfFine_valid : ∀ c ∈ validCols d (J * m') hPf, fineToMacro c ∈ validCols d J hJ := by
    intro c hc
    unfold validCols fineToMacro
    have hc0 : (c.2 c.1.1).val = 0 := congrArg Fin.val (Finset.mem_filter.mp hc).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    ext; dsimp; rw [hc0, Nat.zero_div]
  have hstage1_ex : ∀ W : ColType d J,
      ∃ ΦW : ColType d (J * m') → ColType d (J * m') → ℝ,
        (∀ c1 c2, ΦW c1 c2 = - ΦW c2 c1) ∧
        (∀ c1 c2, ΦW c1 c2 ≠ 0 → c1 ∈ boxOfMacro W ∧ c2 ∈ boxOfMacro W ∧ colAdj c1 c2) ∧
        (∀ c1 c2, |ΦW c1 c2| ≤ 2 * (d : ℝ) * (m' : ℝ) * M0) ∧
        (∀ c ∈ boxOfMacro W,
          s0 c - ∑ c2 ∈ validCols d (J * m') hPf, ΦW c c2 =
            (∑ c1 ∈ boxOfMacro W, s0 c1) / ((m' : ℝ) ^ (d - 1))) := fun W =>
    subbox_full_avg_flow hd0 hPf hm' W.1 (baseOfMacro W) (hbase_macro_hi W)
      M0 hM0 s0 (fun c _ => hs0_abs c)
  choose Φ1_W hΦ1_W using hstage1_ex
  let Φ1 : ColType d (J * m') → ColType d (J * m') → ℝ := fun c1 c2 =>
    ∑ W ∈ validCols d J hJ, Φ1_W W c1 c2
  refine ⟨Φ1, ?_, ?_, ?_, ?_⟩
  · intro c1 c2; dsimp only [Φ1]; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun W _ => (hΦ1_W W).1 c1 c2
  · intro c1 c2 hne
    rcases Finset.exists_ne_zero_of_sum_ne_zero hne with ⟨W, _, hWne⟩
    have hs := (hΦ1_W W).2.1 c1 c2 hWne
    exact ⟨(Finset.mem_filter.mp hs.1).1, (Finset.mem_filter.mp hs.2.1).1, hs.2.2⟩
  · intro c1 c2
    dsimp only [Φ1]
    by_cases hc1 : c1 ∈ validCols d (J * m') hPf
    · rw [Finset.sum_eq_single (fineToMacro c1)]
      · exact (hΦ1_W (fineToMacro c1)).2.2.1 c1 c2
      · intro W hW hne
        by_contra hW_nz
        have hmem := ((hΦ1_W W).2.1 c1 c2 hW_nz).1
        exact hne ((hmacro_mem_iff c1 hc1 W hW).mp hmem).symm
      · intro hnot; exact (hnot (hmacroOfFine_valid c1 hc1)).elim
    · rw [Finset.sum_eq_zero]
      · rw [abs_zero]; positivity
      · intro W _
        by_contra hW_nz
        exact hc1 (Finset.mem_filter.mp ((hΦ1_W W).2.1 c1 c2 hW_nz).1).1
  · intro c hc
    let W := fineToMacro c
    have hW : W ∈ validCols d J hJ := hmacroOfFine_valid c hc
    have hcW : c ∈ boxOfMacro W := (hmacro_mem_iff c hc W hW).mpr rfl
    have hdiv1 : ∑ c2 ∈ validCols d (J * m') hPf, Φ1 c c2 =
        ∑ c2 ∈ validCols d (J * m') hPf, Φ1_W W c c2 := by
      dsimp only [Φ1]
      rw [Finset.sum_comm, Finset.sum_eq_single W]
      · intro W' hW' hne
        refine Finset.sum_eq_zero fun c2 _ => ?_
        by_contra hnz
        have hcW' := ((hΦ1_W W').2.1 c c2 hnz).1
        exact hne ((hmacro_mem_iff c hc W' hW').mp hcW').symm
      · intro hnot; exact (hnot hW).elim
    have hs1_eq : s0 c - ∑ c2 ∈ validCols d (J * m') hPf, Φ1 c c2 =
        (∑ c1 ∈ boxOfMacro W, s0 c1) / ((m' : ℝ) ^ (d - 1)) := by
      rw [hdiv1]; exact (hΦ1_W W).2.2.2 c hcW
    have hsum_macro : ∑ c1 ∈ boxOfMacro W, s0 c1 = - macroBoxCharge hd0 J hJ W I := by
      rw [Finset.sum_congr rfl (fun c1 _ => hs0_def c1), Finset.sum_neg_distrib]
      congr 1
      unfold macroBoxCharge
      set T := (holeStrip P r0 w L).filter (fun x => macroBoxOfSite hd0 P L J hJ x = W)
      have hT_box : ∀ x ∈ T, macroBoxOfSite hd0 P L (J * m') hPf x ∈ boxOfMacro W := by
        intro x hx
        have hxf := (Finset.mem_filter.mp hx).2
        have hcf_val := macroBoxOfSite_mem_validCols hd0 P L (J * m') hPf x
        rw [hmacro_mem_iff _ hcf_val W hW]
        rwa [macroBoxOfSite_quotient hd0 P L J m' hJ hm'_pos hPf x] at hxf
      rw [sum_partition_by T (boxOfMacro W)
        (fun x => macroBoxOfSite hd0 P L (J * m') hPf x) hT_box]
      refine Finset.sum_congr rfl fun c1 hc1 => ?_
      congr 1; ext x
      simp only [T, Finset.mem_filter]
      have hc1_W : fineToMacro c1 = W :=
        (hmacro_mem_iff c1 (Finset.mem_filter.mp hc1).1 W hW).mp hc1
      constructor
      · rintro ⟨hx, heq⟩
        refine ⟨⟨hx, ?_⟩, heq⟩
        rw [macroBoxOfSite_quotient hd0 P L J m' hJ hm'_pos hPf x, heq, hc1_W]
      · rintro ⟨⟨hx, _⟩, heq⟩; exact ⟨hx, heq⟩
    have hm'_pow_pos : (0 : ℝ) < (m' : ℝ) ^ (d - 1) := by
      have : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr hm'_pos
      positivity
    rw [hs1_eq, hsum_macro, abs_div, abs_neg, abs_of_pos hm'_pow_pos, div_le_iff₀ hm'_pow_pos]
    exact hPatch_m W

private lemma stage2_face_avg_flow {d Pfine : ℕ} (hd0 : 0 < d) (hPf : 0 < Pfine)
    (M1 : ℝ) (hM1_nn : 0 ≤ M1)
    (s1 : ColType d Pfine → ℝ)
    (hs1_bound : ∀ c ∈ validCols d Pfine hPf, |s1 c| ≤ M1) :
    ∃ (Φ2 : ColType d Pfine → ColType d Pfine → ℝ) (μFace : Fin d × Bool → ℝ),
      (∀ c1 c2, Φ2 c1 c2 = - Φ2 c2 c1) ∧
      (∀ c1 c2, Φ2 c1 c2 ≠ 0 →
        c1 ∈ validCols d Pfine hPf ∧ c2 ∈ validCols d Pfine hPf ∧ colAdj c1 c2) ∧
      (∀ c1 c2, |Φ2 c1 c2| ≤ 2 * (d : ℝ) * (Pfine : ℝ) * M1) ∧
      (∀ c ∈ validCols d Pfine hPf,
        s1 c - ∑ c2 ∈ validCols d Pfine hPf, Φ2 c c2 = μFace c.1) ∧
      (∀ face : Fin d × Bool, |μFace face| ≤ M1) := by
  have hPfR_pos : (0 : ℝ) < (Pfine : ℝ) := Nat.cast_pos.mpr hPf
  let faceBox : Fin d × Bool → Finset (ColType d Pfine) := fun face =>
    subboxCols hPf face (fun _ => 0) Pfine
  have hfaceBox_iff : ∀ c ∈ validCols d Pfine hPf, ∀ face : Fin d × Bool,
      c ∈ faceBox face ↔ c.1 = face := by
    intro c hc face
    simp only [faceBox, subboxCols, Finset.mem_filter, hc, true_and, zero_add, Nat.zero_le]
    exact ⟨fun h => h.1, fun h => ⟨h, fun i _ => (c.2 i).isLt⟩⟩
  have hstage2_ex : ∀ face : Fin d × Bool,
      ∃ ΦF : ColType d Pfine → ColType d Pfine → ℝ,
        (∀ c1 c2, ΦF c1 c2 = - ΦF c2 c1) ∧
        (∀ c1 c2, ΦF c1 c2 ≠ 0 → c1 ∈ faceBox face ∧ c2 ∈ faceBox face ∧ colAdj c1 c2) ∧
        (∀ c1 c2, |ΦF c1 c2| ≤ 2 * (d : ℝ) * (Pfine : ℝ) * M1) ∧
        (∀ c ∈ faceBox face,
          s1 c - ∑ c2 ∈ validCols d Pfine hPf, ΦF c c2 =
            (∑ c1 ∈ faceBox face, s1 c1) / ((Pfine : ℝ) ^ (d - 1))) := fun face =>
    subbox_full_avg_flow hd0 hPf hPf face (fun _ => 0) (fun _ _ => by simp) M1 hM1_nn s1
      (fun c hc => hs1_bound c (Finset.mem_filter.mp hc).1)
  choose Φ2_F hΦ2_F using hstage2_ex
  let Φ2 : ColType d Pfine → ColType d Pfine → ℝ := fun c1 c2 =>
    ∑ face : Fin d × Bool, Φ2_F face c1 c2
  let μFace : Fin d × Bool → ℝ := fun face =>
    (∑ c1 ∈ faceBox face, s1 c1) / ((Pfine : ℝ) ^ (d - 1))
  refine ⟨Φ2, μFace, ?_, ?_, ?_, ?_, ?_⟩
  · intro c1 c2; dsimp only [Φ2]; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun face _ => (hΦ2_F face).1 c1 c2
  · intro c1 c2 hne
    rcases Finset.exists_ne_zero_of_sum_ne_zero hne with ⟨face, _, hfne⟩
    have hs := (hΦ2_F face).2.1 c1 c2 hfne
    exact ⟨(Finset.mem_filter.mp hs.1).1, (Finset.mem_filter.mp hs.2.1).1, hs.2.2⟩
  · intro c1 c2
    dsimp only [Φ2]
    by_cases hc1 : c1 ∈ validCols d Pfine hPf
    · rw [Finset.sum_eq_single c1.1]
      · exact (hΦ2_F c1.1).2.2.1 c1 c2
      · intro face _ hne
        by_contra hnz
        have hmem := ((hΦ2_F face).2.1 c1 c2 hnz).1
        exact hne ((hfaceBox_iff c1 hc1 face).mp hmem).symm
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_zero]
      · rw [abs_zero]; positivity
      · intro face _
        by_contra hnz
        exact hc1 (Finset.mem_filter.mp ((hΦ2_F face).2.1 c1 c2 hnz).1).1
  · intro c hc
    have hdiv2 : ∑ c2 ∈ validCols d Pfine hPf, Φ2 c c2 =
        ∑ c2 ∈ validCols d Pfine hPf, Φ2_F c.1 c c2 := by
      dsimp only [Φ2]
      rw [Finset.sum_comm, Finset.sum_eq_single c.1]
      · intro face _ hne
        refine Finset.sum_eq_zero fun c2 _ => ?_
        by_contra hnz
        have hm := ((hΦ2_F face).2.1 c c2 hnz).1
        exact hne ((hfaceBox_iff c hc face).mp hm).symm
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    dsimp only [μFace]
    rw [hdiv2]
    exact (hΦ2_F c.1).2.2.2 c ((hfaceBox_iff c hc c.1).mpr rfl)
  · intro face
    have hcard_f : (faceBox face).card = Pfine ^ (d - 1) :=
      subboxCols_card hd0 hPf hPf face (fun _ => 0) (fun _ _ => by simp)
    have hPf_pow_pos : (0 : ℝ) < (Pfine : ℝ) ^ (d - 1) := by positivity
    dsimp only [μFace]
    rw [abs_div, abs_of_pos hPf_pow_pos, div_le_iff₀ hPf_pow_pos]
    calc |∑ c1 ∈ faceBox face, s1 c1|
        ≤ ∑ c1 ∈ faceBox face, |s1 c1| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _c1 ∈ faceBox face, M1 :=
          Finset.sum_le_sum fun c1 hc1 => hs1_bound c1 (Finset.mem_filter.mp hc1).1
      _ = ((faceBox face).card : ℝ) * M1 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = M1 * (Pfine : ℝ) ^ (d - 1) := by rw [hcard_f, Nat.cast_pow, mul_comm]

private lemma stage3_face_tree_flow {d Pfine : ℕ} (hd : 2 ≤ d) (hPf : 0 < Pfine)
    (M1 : ℝ) (hM1_nn : 0 ≤ M1)
    (s2 : ColType d Pfine → ℝ) (μFace : Fin d × Bool → ℝ)
    (hs2_eq_μ : ∀ c ∈ validCols d Pfine hPf, s2 c = μFace c.1)
    (hμFace_abs : ∀ face : Fin d × Bool, |μFace face| ≤ M1)
    (hs2_tot : ∑ c ∈ validCols d Pfine hPf, s2 c = 0) :
    ∃ Φ3 : ColType d Pfine → ColType d Pfine → ℝ,
      (∀ c1 c2, Φ3 c1 c2 = - Φ3 c2 c1) ∧
      (∀ c1 c2, Φ3 c1 c2 ≠ 0 →
        c1 ∈ validCols d Pfine hPf ∧ c2 ∈ validCols d Pfine hPf ∧ colAdj c1 c2) ∧
      (∀ c1 c2, |Φ3 c1 c2| ≤ 16 * (d : ℝ) * (Pfine : ℝ) * M1) ∧
      (∀ c ∈ validCols d Pfine hPf, ∑ c2 ∈ validCols d Pfine hPf, Φ3 c c2 = s2 c) := by
  have hd0 : 0 < d := by omega
  have hPfR_pos : (0 : ℝ) < (Pfine : ℝ) := Nat.cast_pos.mpr hPf
  let ax0 : Fin d := ⟨0, hd0⟩
  let ax1 : Fin d := ⟨1, hd⟩
  have hax01 : ax0 ≠ ax1 := by intro h; have := congrArg Fin.val h; simp [ax0, ax1] at this
  let hub : Fin d × Bool := (ax0, true)
  let mid : Fin d × Bool := (ax1, true)
  let opp : Fin d × Bool := (ax0, false)
  have hstage3_face : ∀ face : Fin d × Bool, face ≠ hub →
      ∃ Φ_f : ColType d Pfine → ColType d Pfine → ℝ,
        (∀ c1 c2, Φ_f c1 c2 = - Φ_f c2 c1) ∧
        (∀ c1 c2, Φ_f c1 c2 ≠ 0 →
          c1 ∈ validCols d Pfine hPf ∧ c2 ∈ validCols d Pfine hPf ∧ colAdj c1 c2) ∧
        (∀ c ∈ validCols d Pfine hPf,
          ∑ c2 ∈ validCols d Pfine hPf, Φ_f c c2 =
            if c.1 = face then μFace face else if c.1 = hub then - μFace face else 0) ∧
        (∀ c1 c2, |Φ_f c1 c2| ≤ 8 * (Pfine : ℝ) * M1) := by
    intro face hne_hub
    by_cases hax : face.1 ≠ ax0
    · rcases perp_face_transfer_exists hPf face hub hax (μFace face) with
        ⟨Φ_f, hskew, hsupp, hdiv, hld⟩
      refine ⟨Φ_f, hskew, hsupp, hdiv, fun c1 c2 => ?_⟩
      calc |Φ_f c1 c2| ≤ 4 * (Pfine : ℝ) * |μFace face| := hld c1 c2
        _ ≤ 4 * (Pfine : ℝ) * M1 :=
            mul_le_mul_of_nonneg_left (hμFace_abs face) (by positivity)
        _ ≤ 8 * (Pfine : ℝ) * M1 := by nlinarith
    · push Not at hax
      have hface_opp : face = opp := by
        ext1
        · exact hax
        · cases hs : face.2
          · rfl
          · exfalso; apply hne_hub; ext1; exact hax; exact hs
      subst hface_opp
      rcases perp_face_transfer_exists hPf opp mid hax01 (μFace opp) with
        ⟨Φ_a, hskew_a, hsupp_a, hdiv_a, hld_a⟩
      rcases perp_face_transfer_exists hPf mid hub hax01.symm (μFace opp) with
        ⟨Φ_b, hskew_b, hsupp_b, hdiv_b, hld_b⟩
      refine ⟨fun c1 c2 => Φ_a c1 c2 + Φ_b c1 c2,
        fun c1 c2 => by dsimp only; rw [hskew_a, hskew_b]; ring, ?_, ?_, ?_⟩
      · intro c1 c2 hnz
        dsimp only at hnz
        by_cases ha_nz : Φ_a c1 c2 ≠ 0
        · exact hsupp_a c1 c2 ha_nz
        · push Not at ha_nz
          rw [ha_nz, zero_add] at hnz
          exact hsupp_b c1 c2 hnz
      · intro c hc
        rw [Finset.sum_add_distrib, hdiv_a c hc, hdiv_b c hc]
        have hopp_mid : opp ≠ mid := fun h => hax01 (congrArg Prod.fst h)
        have hopp_hub : opp ≠ hub := fun h => Bool.false_ne_true (congrArg Prod.snd h)
        have hmid_hub : mid ≠ hub := fun h => hax01.symm (congrArg Prod.fst h)
        by_cases h1 : c.1 = opp
        · simp only [h1, hopp_mid, hopp_hub, ↓reduceIte]; ring
        · by_cases h2 : c.1 = mid
          · simp only [h2, hopp_mid.symm, hmid_hub, ↓reduceIte]; ring
          · simp only [h1, h2, ↓reduceIte]; ring
      · intro c1 c2
        calc |Φ_a c1 c2 + Φ_b c1 c2|
            ≤ |Φ_a c1 c2| + |Φ_b c1 c2| := abs_add_le _ _
          _ ≤ 4 * (Pfine : ℝ) * |μFace opp| + 4 * (Pfine : ℝ) * |μFace opp| :=
              add_le_add (hld_a c1 c2) (hld_b c1 c2)
          _ = 8 * (Pfine : ℝ) * |μFace opp| := by ring
          _ ≤ 8 * (Pfine : ℝ) * M1 :=
              mul_le_mul_of_nonneg_left (hμFace_abs opp) (by positivity)
  let otherFaces : Finset (Fin d × Bool) := Finset.univ.erase hub
  choose Φ3_F hΦ3_F using fun (f : {f : Fin d × Bool // f ∈ otherFaces}) =>
    hstage3_face f.1 (Finset.ne_of_mem_erase f.2)
  let Φ3 : ColType d Pfine → ColType d Pfine → ℝ := fun c1 c2 =>
    ∑ f : {f : Fin d × Bool // f ∈ otherFaces}, Φ3_F f c1 c2
  have hΦ3_skew : ∀ c1 c2, Φ3 c1 c2 = - Φ3 c2 c1 := by
    intro c1 c2; dsimp only [Φ3]; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun f _ => (hΦ3_F f).1 c1 c2
  have hΦ3_supp : ∀ c1 c2, Φ3 c1 c2 ≠ 0 →
      c1 ∈ validCols d Pfine hPf ∧ c2 ∈ validCols d Pfine hPf ∧ colAdj c1 c2 := by
    intro c1 c2 hne
    rcases Finset.exists_ne_zero_of_sum_ne_zero hne with ⟨f, _, hfne⟩
    exact (hΦ3_F f).2.1 c1 c2 hfne
  have hΦ3_load : ∀ c1 c2, |Φ3 c1 c2| ≤ 16 * (d : ℝ) * (Pfine : ℝ) * M1 := by
    intro c1 c2
    dsimp only [Φ3]
    have hcard_other : (Finset.univ : Finset {f : Fin d × Bool // f ∈ otherFaces}).card ≤ 2 * d := by
      calc (Finset.univ : Finset {f : Fin d × Bool // f ∈ otherFaces}).card
          = Fintype.card {f : Fin d × Bool // f ∈ otherFaces} := Finset.card_univ
        _ ≤ Fintype.card (Fin d × Bool) := Fintype.card_subtype_le _
        _ = d * 2 := by simp [Fintype.card_prod]
        _ = 2 * d := mul_comm d 2
    calc |∑ f : {f : Fin d × Bool // f ∈ otherFaces}, Φ3_F f c1 c2|
        ≤ ∑ f : {f : Fin d × Bool // f ∈ otherFaces}, |Φ3_F f c1 c2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _f : {f : Fin d × Bool // f ∈ otherFaces}, (8 * (Pfine : ℝ) * M1) :=
          Finset.sum_le_sum fun f _ => (hΦ3_F f).2.2.2 c1 c2
      _ = ((Finset.univ : Finset {f : Fin d × Bool // f ∈ otherFaces}).card : ℝ) *
            (8 * (Pfine : ℝ) * M1) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * d : ℕ) : ℝ) * (8 * (Pfine : ℝ) * M1) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_other) (by positivity)
      _ = 16 * (d : ℝ) * (Pfine : ℝ) * M1 := by push_cast; ring
  have hΦ3_div_nonhub : ∀ c ∈ validCols d Pfine hPf, c.1 ≠ hub →
      ∑ c2 ∈ validCols d Pfine hPf, Φ3 c c2 = s2 c := by
    intro c hc hne
    rw [hs2_eq_μ c hc]
    dsimp only [Φ3]
    rw [Finset.sum_comm]
    let f0 : {f : Fin d × Bool // f ∈ otherFaces} :=
      ⟨c.1, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩⟩
    rw [Finset.sum_eq_single f0]
    · have hdiv_f := (hΦ3_F f0).2.2.1 c hc
      dsimp only [f0] at hdiv_f
      rw [hdiv_f, ite_pos rfl]
    · intro f _ hf_ne
      have hdiv_f := (hΦ3_F f).2.2.1 c hc
      have hcf : c.1 ≠ f.1 := fun heq => hf_ne (Subtype.ext heq.symm)
      rw [hdiv_f, ite_neg hcf, ite_neg hne]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have hΦ3_div_hub : ∀ c ∈ validCols d Pfine hPf, c.1 = hub →
      ∑ c2 ∈ validCols d Pfine hPf, Φ3 c c2 =
        - ∑ f : {f : Fin d × Bool // f ∈ otherFaces}, μFace f.1 := by
    intro c hc hhub
    dsimp only [Φ3]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hdiv_f := (hΦ3_F f).2.2.1 c hc
    have hcf : c.1 ≠ f.1 := by
      rw [hhub]; exact (Finset.ne_of_mem_erase f.2).symm
    rw [hdiv_f, ite_neg hcf, ite_pos hhub]
  refine ⟨Φ3, hΦ3_skew, hΦ3_supp, hΦ3_load, ?_⟩
  have hΦ3_tot_zero : ∑ c1 ∈ validCols d Pfine hPf, ∑ c2 ∈ validCols d Pfine hPf, Φ3 c1 c2 = 0 := by
    have hanti : (∑ c1 ∈ validCols d Pfine hPf, ∑ c2 ∈ validCols d Pfine hPf, Φ3 c1 c2) =
        - (∑ c1 ∈ validCols d Pfine hPf, ∑ c2 ∈ validCols d Pfine hPf, Φ3 c1 c2) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c1 _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun c2 _ => hΦ3_skew c2 c1
    linarith
  have hdiff_tot : ∑ c ∈ validCols d Pfine hPf,
      ((∑ c2 ∈ validCols d Pfine hPf, Φ3 c c2) - s2 c) = 0 := by
    rw [Finset.sum_sub_distrib, hΦ3_tot_zero, hs2_tot, sub_zero]
  let faceBoxHub : Finset (ColType d Pfine) := subboxCols hPf hub (fun _ => 0) Pfine
  have hfaceBoxHub_iff : ∀ c ∈ validCols d Pfine hPf, c ∈ faceBoxHub ↔ c.1 = hub := by
    intro c hc
    simp only [faceBoxHub, subboxCols, Finset.mem_filter, hc, true_and, zero_add, Nat.zero_le]
    exact ⟨fun h => h.1, fun h => ⟨h, fun i _ => (c.2 i).isLt⟩⟩
  set Δhub : ℝ := (- ∑ f : {f : Fin d × Bool // f ∈ otherFaces}, μFace f.1) - μFace hub
  have hdiff_hub : ∑ c ∈ validCols d Pfine hPf,
      ((∑ c2 ∈ validCols d Pfine hPf, Φ3 c c2) - s2 c) =
      ((faceBoxHub).card : ℝ) * Δhub := by
    have hsub_hub : faceBoxHub ⊆ validCols d Pfine hPf := Finset.filter_subset _ _
    have hzero_outside : ∑ c ∈ validCols d Pfine hPf,
        ((∑ c2 ∈ validCols d Pfine hPf, Φ3 c c2) - s2 c) =
        ∑ c ∈ faceBoxHub, ((∑ c2 ∈ validCols d Pfine hPf, Φ3 c c2) - s2 c) := by
      symm
      refine Finset.sum_subset hsub_hub fun c hc hnot => ?_
      have hne_hub : c.1 ≠ hub := fun heq => hnot ((hfaceBoxHub_iff c hc).mpr heq)
      rw [hΦ3_div_nonhub c hc hne_hub, sub_self]
    rw [hzero_outside]
    have hconst_hub : ∀ c ∈ faceBoxHub,
        ((∑ c2 ∈ validCols d Pfine hPf, Φ3 c c2) - s2 c) = Δhub := by
      intro c hc_box
      have hc_val : c ∈ validCols d Pfine hPf := hsub_hub hc_box
      have hhub : c.1 = hub := (hfaceBoxHub_iff c hc_val).mp hc_box
      rw [hΦ3_div_hub c hc_val hhub, hs2_eq_μ c hc_val, hhub]
    rw [Finset.sum_congr rfl hconst_hub, Finset.sum_const, nsmul_eq_mul]
  rw [hdiff_hub] at hdiff_tot
  have hcard_hub : faceBoxHub.card = Pfine ^ (d - 1) :=
    subboxCols_card hd0 hPf hPf hub (fun _ => 0) (fun _ _ => by simp)
  have hcard_ne : (faceBoxHub.card : ℝ) ≠ 0 := by
    rw [hcard_hub, Nat.cast_pow]; positivity
  have hΔ0 : Δhub = 0 := (mul_eq_zero.mp hdiff_tot).resolve_left hcard_ne
  intro c hc
  by_cases hhub : c.1 = hub
  · rw [hΦ3_div_hub c hc hhub, hs2_eq_μ c hc, hhub]
    dsimp only [Δhub] at hΔ0
    linarith
  · exact hΦ3_div_nonhub c hc hhub

private lemma three_stage_surface_flow {d b r0 : ℕ} (hd : 2 ≤ d) (hb : 1 ≤ b) (hr0 : 1 ≤ r0)
    (P : RadialProfile d) (w : ℕ → ℝ) (L J m' Hlay : ℕ)
    (hJ : 0 < J) (hm' : 1 ≤ m') (hPf : 0 < J * m')
    (hw_nn : 0 ≤ w L)
    (hLw_rad : biLipConst P.m P.M P.D * (r0 : ℝ) < (L : ℝ) - w L)
    (hPf_ub : 2 * (L : ℝ) / ((J * m' : ℕ) : ℝ) ≤ 2 * (collarStepK d b r0 P.m P.M P.D : ℝ))
    (I : AllowedCoreMinor P r0 w L b)
    (M1 : ℝ) (hM1_nn : 0 ≤ M1)
    (hPatch_m : ∀ W : ColType d J,
      |macroBoxCharge (by omega) J hJ W I| ≤ M1 * (m' : ℝ) ^ (d - 1)) :
    let CF := biLipConst P.m P.M P.D
    let CH := collarPortConst d b CF (r0 : ℝ)
    let k := collarStepK d b r0 P.m P.M P.D
    ∃ Φ : ColType d (J * m') → ColType d (J * m') → ℝ,
      (∀ c1 c2, Φ c1 c2 = - Φ c2 c1) ∧
      (∀ c1 c2, Φ c1 c2 ≠ 0 →
        c1 ∈ validCols d (J * m') hPf ∧ c2 ∈ validCols d (J * m') hPf ∧ colAdj c1 c2) ∧
      (∀ c1 ∈ validCols d (J * m') hPf,
        ∑ c2 ∈ validCols d (J * m') hPf, Φ c1 c2 =
          - ∑ x ∈ (holeStrip P r0 w L).filter
              (fun x => macroBoxOfSite (by omega) P L (J * m') hPf x = c1), minorCharge I x) ∧
      (∀ c1 c2, |Φ c1 c2| ≤
        2 * (d : ℝ) * (m' : ℝ) * (CH * (k : ℝ) ^ (d - 1)) +
          18 * (d : ℝ) * ((J * m' : ℕ) : ℝ) * M1) := by
  intro CF CH k
  have hd0 : 0 < d := by omega
  have hCF2 : 2 ≤ CF := biLipConst_ge_two P.m P.M P.D
  have hCH_nn : 0 ≤ CH * (k : ℝ) ^ (d - 1) := by unfold CH collarPortConst; positivity
  let s0 : ColType d (J * m') → ℝ := fun c =>
    - ∑ x ∈ (holeStrip P r0 w L).filter (fun x => macroBoxOfSite hd0 P L (J * m') hPf x = c),
        minorCharge I x
  have hs0_abs : ∀ c : ColType d (J * m'), |s0 c| ≤ CH * (k : ℝ) ^ (d - 1) := by
    intro c
    dsimp only [s0]
    rw [abs_neg, minorCharge_sum_filter]
    have hcard_le : ∀ (S : Finset (Orbital (coreCells P w L) b))
        (hS : ∀ o ∈ S, o.1.1 ∈ holeStrip P r0 w L),
        (((S.filter (fun o => macroBoxOfSite hd0 P L (J * m') hPf o.1.1 = c)).card : ℝ)) ≤
          CH * (k : ℝ) ^ (d - 1) := by
      intro S hS
      let portSites := (holeStrip P r0 w L).filter (fun x =>
        macroBoxOfSite hd0 P L (J * m') hPf x = c)
      let toRaw : Orbital (coreCells P w L) b → (Fin d → ℤ) × Fin b := fun o => (o.1.1, o.2)
      have hinj : Function.Injective toRaw := by
        rintro ⟨⟨x1, hx1⟩, α1⟩ ⟨⟨x2, hx2⟩, α2⟩ h
        simp only [toRaw, Prod.mk.injEq] at h
        exact Prod.ext (Subtype.ext h.1) h.2
      have hsub : (S.filter (fun o => macroBoxOfSite hd0 P L (J * m') hPf o.1.1 = c)).image toRaw ⊆
          portSites ×ˢ (Finset.univ : Finset (Fin b)) := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨o, ho, rfl⟩
        rcases Finset.mem_filter.mp ho with ⟨hoS, hcol⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hS _ hoS, hcol⟩, Finset.mem_univ _⟩
      have hnat : (S.filter (fun o => macroBoxOfSite hd0 P L (J * m') hPf o.1.1 = c)).card ≤
          portSites.card * b := by
        rw [← Finset.card_image_of_injective _ hinj]
        simpa [Finset.card_product] using Finset.card_le_card hsub
      have hps := portSites_card_upper_bound hd hb hr0 P w L (J * m') Hlay hPf
        hw_nn hLw_rad hPf_ub c
      calc (((S.filter (fun o => macroBoxOfSite hd0 P L (J * m') hPf o.1.1 = c)).card : ℝ))
          ≤ (b : ℝ) * (portSites.card : ℝ) := by rw [mul_comm (b : ℝ)]; exact_mod_cast hnat
        _ ≤ (b : ℝ) * ((20 * CF) ^ d * (1 + CF * (r0 : ℝ)) ^ d * (k : ℝ) ^ (d - 1)) :=
            mul_le_mul_of_nonneg_left hps (Nat.cast_nonneg b)
        _ = CH * (k : ℝ) ^ (d - 1) := by unfold CH collarPortConst; ring
    have hC_ub := hcard_le I.HC I.hHC_strip
    have hR_ub := hcard_le I.HR I.hHR_strip
    have hC_nn : 0 ≤ ((I.HC.filter
      (fun o => macroBoxOfSite hd0 P L (J * m') hPf o.1.1 = c)).card : ℝ) := Nat.cast_nonneg _
    have hR_nn : 0 ≤ ((I.HR.filter
      (fun o => macroBoxOfSite hd0 P L (J * m') hPf o.1.1 = c)).card : ℝ) := Nat.cast_nonneg _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rcases stage1_macro_avg_flow hd0 P w L J m' hJ hm' hPf I
      (CH * (k : ℝ) ^ (d - 1)) M1 hCH_nn s0 (fun _ => rfl) hs0_abs hPatch_m with
    ⟨Φ1, hΦ1_skew, hΦ1_supp, hΦ1_load, hs1_bound⟩
  let s1 : ColType d (J * m') → ℝ := fun c => s0 c - ∑ c2 ∈ validCols d (J * m') hPf, Φ1 c c2
  rcases stage2_face_avg_flow hd0 hPf M1 hM1_nn s1 hs1_bound with
    ⟨Φ2, μFace, hΦ2_skew, hΦ2_supp, hΦ2_load, hs2_eq_μ, hμFace_abs⟩
  let s2 : ColType d (J * m') → ℝ := fun c => s1 c - ∑ c2 ∈ validCols d (J * m') hPf, Φ2 c c2
  have hskew_zero : ∀ Ψ : ColType d (J * m') → ColType d (J * m') → ℝ,
      (∀ c1 c2, Ψ c1 c2 = - Ψ c2 c1) →
      ∑ c1 ∈ validCols d (J * m') hPf, ∑ c2 ∈ validCols d (J * m') hPf, Ψ c1 c2 = 0 := by
    intro Ψ hsk
    have hanti : (∑ c1 ∈ validCols d (J * m') hPf, ∑ c2 ∈ validCols d (J * m') hPf, Ψ c1 c2) =
        - (∑ c1 ∈ validCols d (J * m') hPf, ∑ c2 ∈ validCols d (J * m') hPf, Ψ c1 c2) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c1 _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun c2 _ => hsk c2 c1
    linarith
  have hs2_tot : ∑ c ∈ validCols d (J * m') hPf, s2 c = 0 := by
    have hs0_tot : ∑ c ∈ validCols d (J * m') hPf, s0 c = 0 := by
      dsimp only [s0]
      rw [Finset.sum_neg_distrib, ← sum_partition_by (holeStrip P r0 w L)
        (validCols d (J * m') hPf) (fun x => macroBoxOfSite hd0 P L (J * m') hPf x)
        (fun x _ => macroBoxOfSite_mem_validCols hd0 P L (J * m') hPf x),
        minorCharge_sum_holeStrip_eq_zero I, neg_zero]
    dsimp only [s2, s1]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hs0_tot,
      hskew_zero Φ1 hΦ1_skew, hskew_zero Φ2 hΦ2_skew, sub_zero, sub_zero]
  rcases stage3_face_tree_flow hd hPf M1 hM1_nn s2 μFace hs2_eq_μ hμFace_abs hs2_tot with
    ⟨Φ3, hΦ3_skew, hΦ3_supp, hΦ3_load, hΦ3_div⟩
  let Φ : ColType d (J * m') → ColType d (J * m') → ℝ := fun c1 c2 =>
    Φ1 c1 c2 + Φ2 c1 c2 + Φ3 c1 c2
  refine ⟨Φ, ?_, ?_, ?_, ?_⟩
  · intro c1 c2; dsimp only [Φ]; rw [hΦ1_skew, hΦ2_skew, hΦ3_skew]; ring
  · intro c1 c2 hnz
    dsimp only [Φ] at hnz
    by_cases h1 : Φ1 c1 c2 ≠ 0
    · exact hΦ1_supp c1 c2 h1
    · push Not at h1
      by_cases h2 : Φ2 c1 c2 ≠ 0
      · exact hΦ2_supp c1 c2 h2
      · push Not at h2
        rw [h1, h2, zero_add, zero_add] at hnz
        exact hΦ3_supp c1 c2 hnz
  · intro c1 hc1
    dsimp only [Φ]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hΦ3_div c1 hc1]
    dsimp only [s2, s1, s0]
    ring
  · intro c1 c2
    dsimp only [Φ]
    have h1 := hΦ1_load c1 c2
    have h2 := hΦ2_load c1 c2
    have h3 := hΦ3_load c1 c2
    calc |Φ1 c1 c2 + Φ2 c1 c2 + Φ3 c1 c2|
        ≤ |Φ1 c1 c2 + Φ2 c1 c2| + |Φ3 c1 c2| := abs_add_le _ _
      _ ≤ (|Φ1 c1 c2| + |Φ2 c1 c2|) + |Φ3 c1 c2| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (2 * (d : ℝ) * (m' : ℝ) * (CH * (k : ℝ) ^ (d - 1)) +
            2 * (d : ℝ) * ((J * m' : ℕ) : ℝ) * M1) +
          16 * (d : ℝ) * ((J * m' : ℕ) : ℝ) * M1 :=
          add_le_add (add_le_add h1 h2) h3
      _ = 2 * (d : ℝ) * (m' : ℝ) * (CH * (k : ℝ) ^ (d - 1)) +
            18 * (d : ℝ) * ((J * m' : ℕ) : ℝ) * M1 := by ring

private lemma defaultCollar_load_le_Hlay {d k L J m' Hlay : ℕ}
    {CH_pow C_patch a0 wL ell : ℝ}
    (hk_pos : (0 : ℝ) < (k : ℝ)) (hk1 : (1 : ℝ) ≤ (k : ℝ))
    (hCH_nn : 0 ≤ CH_pow) (hCp : 0 < C_patch)
    (hLR_pos : (0 : ℝ) < (L : ℝ)) (hJR_pos : (0 : ℝ) < (J : ℝ))
    (hw_eq : wL = (L : ℝ) ^ (1 - a0 / 2))
    (hell_def : ell = 2 * (L : ℝ) / (J : ℝ))
    (hell_ub : ell ≤ 2 * (L : ℝ) ^ (1 - a0))
    (hm'_leR : (m' : ℝ) ≤ ell / (k : ℝ))
    (hH_ltR : wL / (k : ℝ) < (Hlay : ℝ) + 1)
    (hwk_ge : 8 ≤ wL / (k : ℝ))
    (hL1_load : 2 * (k : ℝ) *
      (40 * (d : ℝ) * (CH_pow + C_patch * (2 * (k : ℝ)) ^ (d - 1)) + 1) ≤
      (L : ℝ) ^ (a0 / 2)) :
    2 * (d : ℝ) * (m' : ℝ) * CH_pow +
      18 * (d : ℝ) * ((J * m' : ℕ) : ℝ) * (C_patch * (2 * (k : ℝ)) ^ (d - 1) * (L : ℝ) ^ (-a0)) ≤
      (Hlay : ℝ) := by
  have hell_nn : 0 ≤ ell := by rw [hell_def]; positivity
  have hm'_L : (m' : ℝ) ≤ 2 * (L : ℝ) ^ (1 - a0) := by
    have h1 : (m' : ℝ) ≤ ell := by
      calc (m' : ℝ) ≤ ell / (k : ℝ) := hm'_leR
        _ ≤ ell / 1 := div_le_div_of_nonneg_left hell_nn zero_lt_one hk1
        _ = ell := div_one _
    exact le_trans h1 hell_ub
  have hPf_L : ((J * m' : ℕ) : ℝ) * (L : ℝ) ^ (-a0) ≤ 2 * (L : ℝ) ^ (1 - a0) := by
    have hPf_2L : ((J * m' : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by
      have h1 : (J : ℝ) * (m' : ℝ) ≤ (J : ℝ) * (ell / (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hm'_leR hJR_pos.le
      have h2 : (J : ℝ) * (ell / (k : ℝ)) = 2 * (L : ℝ) / (k : ℝ) := by
        rw [hell_def]; field_simp [hJR_pos.ne']
      have h3 : 2 * (L : ℝ) / (k : ℝ) ≤ 2 * (L : ℝ) := by
        calc 2 * (L : ℝ) / (k : ℝ) ≤ 2 * (L : ℝ) / 1 :=
              div_le_div_of_nonneg_left (by positivity) zero_lt_one hk1
          _ = 2 * (L : ℝ) := div_one _
      have hPf_cast : ((J * m' : ℕ) : ℝ) = (J : ℝ) * (m' : ℝ) := by push_cast; rfl
      linarith
    have hL_rpow : (L : ℝ) * (L : ℝ) ^ (-a0) = (L : ℝ) ^ (1 - a0) := by
      rw [sub_eq_add_neg, Real.rpow_add hLR_pos, Real.rpow_one]
    calc ((J * m' : ℕ) : ℝ) * (L : ℝ) ^ (-a0)
        ≤ (2 * (L : ℝ)) * (L : ℝ) ^ (-a0) :=
          mul_le_mul_of_nonneg_right hPf_2L (Real.rpow_nonneg hLR_pos.le _)
      _ = 2 * ((L : ℝ) * (L : ℝ) ^ (-a0)) := by ring
      _ = 2 * (L : ℝ) ^ (1 - a0) := by rw [hL_rpow]
  set Cp_pow : ℝ := C_patch * (2 * (k : ℝ)) ^ (d - 1)
  have hCp_nn : 0 ≤ Cp_pow := by unfold Cp_pow; positivity
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hL1a_nn : 0 ≤ (L : ℝ) ^ (1 - a0) := Real.rpow_nonneg hLR_pos.le _
  have hl1 : 2 * (d : ℝ) * (m' : ℝ) * CH_pow ≤ 4 * (d : ℝ) * CH_pow * (L : ℝ) ^ (1 - a0) := by
    calc 2 * (d : ℝ) * (m' : ℝ) * CH_pow
        = (2 * (d : ℝ) * CH_pow) * (m' : ℝ) := by ring
      _ ≤ (2 * (d : ℝ) * CH_pow) * (2 * (L : ℝ) ^ (1 - a0)) :=
          mul_le_mul_of_nonneg_left hm'_L (by positivity)
      _ = 4 * (d : ℝ) * CH_pow * (L : ℝ) ^ (1 - a0) := by ring
  have hl23 : 18 * (d : ℝ) * ((J * m' : ℕ) : ℝ) * (Cp_pow * (L : ℝ) ^ (-a0)) ≤
      36 * (d : ℝ) * Cp_pow * (L : ℝ) ^ (1 - a0) := by
    calc 18 * (d : ℝ) * ((J * m' : ℕ) : ℝ) * (Cp_pow * (L : ℝ) ^ (-a0))
        = (18 * (d : ℝ) * Cp_pow) * (((J * m' : ℕ) : ℝ) * (L : ℝ) ^ (-a0)) := by ring
      _ ≤ (18 * (d : ℝ) * Cp_pow) * (2 * (L : ℝ) ^ (1 - a0)) :=
          mul_le_mul_of_nonneg_left hPf_L (by positivity)
      _ = 36 * (d : ℝ) * Cp_pow * (L : ℝ) ^ (1 - a0) := by ring
  set C_tot : ℝ := 40 * (d : ℝ) * (CH_pow + Cp_pow) + 1
  have hcoef : 4 * (d : ℝ) * CH_pow + 36 * (d : ℝ) * Cp_pow ≤ C_tot := by
    have hrem : 0 ≤ 36 * ((d : ℝ) * CH_pow) + 4 * ((d : ℝ) * Cp_pow) + 1 := by positivity
    have hid : C_tot = (4 * (d : ℝ) * CH_pow + 36 * (d : ℝ) * Cp_pow) +
        (36 * ((d : ℝ) * CH_pow) + 4 * ((d : ℝ) * Cp_pow) + 1) := by
      dsimp only [C_tot]; ring
    linarith
  have hsum_load : 2 * (d : ℝ) * (m' : ℝ) * CH_pow +
      18 * (d : ℝ) * ((J * m' : ℕ) : ℝ) * (Cp_pow * (L : ℝ) ^ (-a0)) ≤
      C_tot * (L : ℝ) ^ (1 - a0) := by
    calc 2 * (d : ℝ) * (m' : ℝ) * CH_pow +
          18 * (d : ℝ) * ((J * m' : ℕ) : ℝ) * (Cp_pow * (L : ℝ) ^ (-a0))
        ≤ 4 * (d : ℝ) * CH_pow * (L : ℝ) ^ (1 - a0) +
            36 * (d : ℝ) * Cp_pow * (L : ℝ) ^ (1 - a0) := add_le_add hl1 hl23
      _ = (4 * (d : ℝ) * CH_pow + 36 * (d : ℝ) * Cp_pow) * (L : ℝ) ^ (1 - a0) := by ring
      _ ≤ C_tot * (L : ℝ) ^ (1 - a0) := mul_le_mul_of_nonneg_right hcoef hL1a_nn
  have hw_split : wL = (L : ℝ) ^ (a0 / 2) * (L : ℝ) ^ (1 - a0) := by
    rw [hw_eq, ← Real.rpow_add hLR_pos]
    congr 1; ring
  have hC_w : 2 * (k : ℝ) * (C_tot * (L : ℝ) ^ (1 - a0)) ≤ wL := by
    rw [hw_split, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hL1_load hL1a_nn
  have hC_wk : 2 * (C_tot * (L : ℝ) ^ (1 - a0)) ≤ wL / (k : ℝ) :=
    (le_div_iff₀ hk_pos).mpr (by linarith)
  linarith

/-- **Lemma 6.1 & Remark 6.2** (Bounded-range collar matching):
For `d ≥ 2`, `b ≥ 1`, `r0 ≥ 1`, `P : RadialProfile d`, `w` (default or `d = 2` planar), and any
constant `C_patch > 0`, for all sufficiently large `L` and ANY allowed core minor `I` satisfying
the patch-imbalance bound:
- if `w = defaultCollarWidth d`: for every macro box `W`,
  `|macroBoxCharge ... W I| ≤ C_patch * ((2 * L / J)^(d - 1)) * L^{-1/(d+10)}`
- if `d = 2` and `w = planarCollarWidth`: for every face interval `[aIdx, bIdx]` at fine
  resolution `Pfine = fineDivisions2D ... L`, `|faceIntervalCharge2D ... I| ≤ C_patch * L^{6/7}`

there exists a bijection `eMatch` from the unused core rows + shell rows
`U_R := {u : Orbital (latticeCells P L) b | u.1.1 ∉ coreCells P w L ∨ ∃ h, (⟨u.1.1, h⟩, u.2) ∈ I.HR}`
to the unused core cols + shell cols
`U_C := {v : Orbital (latticeCells P L) b | v.1.1 ∉ coreCells P w L ∨ ∃ h, (⟨v.1.1, h⟩, v.2) ∈ I.HC}`
such that for every `u ∈ U_R`:
1. Both `u.1.1` and `(eMatch u).1.1` lie in `collarCells P r0 w L`, AND
2. `maxDistInt u.1.1 (eMatch u).1.1 ≤ collarRangeThreshold d b r0 P.m P.M P.D`! -/
theorem lemma_6_1_bounded_range_matching {d b r0 : ℕ} (hd : 2 ≤ d) (hb : 1 ≤ b) (hr0 : 1 ≤ r0)
    (P : RadialProfile d)
    (C_patch : ℝ) (hCp : 0 < C_patch) :
    ∀ᶠ L : ℕ in atTop,
      let w := defaultCollarWidth d
      let J := macroDivisions d L
      have hJ : 0 < J := by simp [J, macroDivisions]
      let a : ℝ := 1 / ((d : ℝ) + 10)
      let ell : ℝ := 2 * (L : ℝ) / (J : ℝ)
      ∀ I : AllowedCoreMinor P r0 w L b,
        (∀ W : (Fin d × Bool) × (Fin d → Fin J),
          |macroBoxCharge (by omega) J hJ W I| ≤ C_patch * ell ^ (d - 1) * (L : ℝ) ^ (-a)) →
        let UR : Finset (Orbital (latticeCells P L) b) :=
          Finset.univ.filter fun u =>
            u.1.1 ∉ coreCells P w L ∨ ∃ h : u.1.1 ∈ coreCells P w L, (⟨u.1.1, h⟩, u.2) ∈ I.HR
        let UC : Finset (Orbital (latticeCells P L) b) :=
          Finset.univ.filter fun v =>
            v.1.1 ∉ coreCells P w L ∨ ∃ h : v.1.1 ∈ coreCells P w L, (⟨v.1.1, h⟩, v.2) ∈ I.HC
        ∃ eMatch : {u // u ∈ UR} ≃ {v // v ∈ UC},
          ∀ u : {u // u ∈ UR},
            u.1.1.1 ∈ collarCells P r0 w L ∧
            (eMatch u).1.1.1 ∈ collarCells P r0 w L ∧
            maxDistInt u.1.1.1 (eMatch u).1.1.1 ≤ collarRangeThreshold d b r0 P.m P.M P.D := by
  have hd0 : 0 < d := by omega
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  set CF := biLipConst P.m P.M P.D
  set CH := collarPortConst d b CF (r0 : ℝ)
  set k := collarStepK d b r0 P.m P.M P.D
  have hCF2 : 2 ≤ CF := biLipConst_ge_two P.m P.M P.D
  have hk_props := collarStepK_props hd hb hr0 P
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by linarith [hk_props.1])
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by linarith [hk_props.1])
  have hCH_nn : 0 ≤ CH * (k : ℝ) ^ (d - 1) := by unfold CH collarPortConst; positivity
  set a0 : ℝ := 1 / ((d : ℝ) + 10)
  have ha0_pos : 0 < a0 := by unfold a0; positivity
  have ha0_lt : a0 ≤ 1 / 12 := by
    unfold a0; rw [one_div_le_one_div (by linarith) (by norm_num)]; linarith
  have ha_half_pos : 0 < a0 / 2 := by linarith
  have h1_sub_a_pos : 0 < 1 - a0 := by linarith
  have h1_sub_ah_pos : 0 < 1 - a0 / 2 := by linarith
  set C_tot : ℝ := 40 * (d : ℝ) * (CH * (k : ℝ) ^ (d - 1) + C_patch * (2 * (k : ℝ)) ^ (d - 1)) + 1
  have h_ev1 := eventually_natCast_rpow_ge ha_half_pos
    (max 10 (max (2 * CF * (r0 : ℝ) + 10) (2 * (k : ℝ) * C_tot)))
  have h_ev2 := eventually_natCast_rpow_ge ha0_pos 2
  have h_ev3 := eventually_natCast_rpow_ge h1_sub_a_pos (8 * (k : ℝ))
  have h_ev4 := eventually_natCast_rpow_ge h1_sub_ah_pos (8 * (k : ℝ))
  filter_upwards [h_ev1, h_ev2, h_ev3, h_ev4, Filter.eventually_ge_atTop 1] with
    L hL1 hL2 hL3 hL4 hL_pos
  intro w J hJ a ell I hPatch
  have ha_eq : a = a0 := rfl
  have hLR_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hw_eq : w L = (L : ℝ) ^ (1 - a0 / 2) := by
    dsimp only [w, defaultCollarWidth, a0]
    congr 1
    have hd10 : (d : ℝ) + 10 ≠ 0 := by positivity
    field_simp [hd10]
  have hw_pos : 0 < w L := by rw [hw_eq]; linarith
  have hL_split_w : (L : ℝ) = (L : ℝ) ^ (a0 / 2) * w L := by
    rw [hw_eq, ← Real.rpow_add hLR_pos]
    have : a0 / 2 + (1 - a0 / 2) = 1 := by ring
    rw [this, Real.rpow_one]
  have hL1_10 : 10 ≤ (L : ℝ) ^ (a0 / 2) := le_trans (le_max_left _ _) hL1
  have hL1_rad : 2 * CF * (r0 : ℝ) + 10 ≤ (L : ℝ) ^ (a0 / 2) :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL1)
  have hL1_load : 2 * (k : ℝ) * C_tot ≤ (L : ℝ) ^ (a0 / 2) :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL1)
  have hw_le : w L ≤ (L : ℝ) / 5 := by
    have : 10 * w L ≤ (L : ℝ) := by
      rw [hL_split_w]; exact mul_le_mul_of_nonneg_right hL1_10 hw_pos.le
    linarith
  have hLw_rad : CF * (r0 : ℝ) < (L : ℝ) - w L := by
    have h1 : 1 ≤ w L := by rw [hw_eq]; linarith
    have h2 : (2 * CF * (r0 : ℝ) + 9) * w L ≤ (L : ℝ) - w L := by
      have := mul_le_mul_of_nonneg_right hL1_rad hw_pos.le
      linarith
    have hCFr0_nn : 0 ≤ CF * (r0 : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg r0)
    nlinarith
  have hJR_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hJ_eq : J = Nat.ceil ((L : ℝ) ^ a0) := by
    dsimp only [J, macroDivisions, a0]
    have h1 : 1 ≤ Nat.ceil ((L : ℝ) ^ (1 / ((d : ℝ) + 10))) :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by unfold a0 at hL2; linarith)).ne'
    exact Nat.max_eq_right h1
  have hJ_lb : (L : ℝ) ^ a0 ≤ (J : ℝ) := by rw [hJ_eq]; exact Nat.le_ceil _
  have hJ_ub : (J : ℝ) ≤ 2 * (L : ℝ) ^ a0 := by
    have hlt : (J : ℝ) < (L : ℝ) ^ a0 + 1 := by
      rw [hJ_eq]; exact Nat.ceil_lt_add_one (by linarith)
    linarith
  have hL_split_a : (L : ℝ) = (L : ℝ) ^ a0 * (L : ℝ) ^ (1 - a0) := by
    rw [← Real.rpow_add hLR_pos, show a0 + (1 - a0) = 1 by ring, Real.rpow_one]
  have hell_lb : (L : ℝ) ^ (1 - a0) ≤ ell := by
    dsimp only [ell]
    rw [le_div_iff₀ hJR_pos]
    calc (L : ℝ) ^ (1 - a0) * (J : ℝ)
        ≤ (L : ℝ) ^ (1 - a0) * (2 * (L : ℝ) ^ a0) :=
          mul_le_mul_of_nonneg_left hJ_ub (by positivity)
      _ = 2 * ((L : ℝ) ^ a0 * (L : ℝ) ^ (1 - a0)) := by ring
      _ = 2 * (L : ℝ) := by rw [← hL_split_a]
  have hell_ub : ell ≤ 2 * (L : ℝ) ^ (1 - a0) := by
    dsimp only [ell]
    rw [div_le_iff₀ hJR_pos]
    calc 2 * (L : ℝ) = 2 * ((L : ℝ) ^ a0 * (L : ℝ) ^ (1 - a0)) := by rw [← hL_split_a]
      _ = (2 * (L : ℝ) ^ (1 - a0)) * (L : ℝ) ^ a0 := by ring
      _ ≤ (2 * (L : ℝ) ^ (1 - a0)) * (J : ℝ) :=
          mul_le_mul_of_nonneg_left hJ_lb (by positivity)
  have hell_k_ge : 8 ≤ ell / (k : ℝ) := (le_div_iff₀ hk_pos).mpr (le_trans hL3 hell_lb)
  let m' : ℕ := Nat.floor (ell / (k : ℝ))
  have hm'_pos : 0 < m' := Nat.floor_pos.mpr (by linarith)
  have hm'_R_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr hm'_pos
  have hm'_leR : (m' : ℝ) ≤ ell / (k : ℝ) := Nat.floor_le (by positivity)
  have hm'_ltR : ell / (k : ℝ) < (m' : ℝ) + 1 := Nat.lt_floor_add_one _
  have hPf : 0 < J * m' := Nat.mul_pos hJ hm'_pos
  have h2LPf_eq : 2 * (L : ℝ) / ((J * m' : ℕ) : ℝ) = ell / (m' : ℝ) := by
    dsimp only [ell]; push_cast; rw [div_div]
  have hPf_lb : (k : ℝ) ≤ 2 * (L : ℝ) / ((J * m' : ℕ) : ℝ) := by
    rw [h2LPf_eq, le_div_iff₀ hm'_R_pos]
    have := (le_div_iff₀ hk_pos).mp hm'_leR
    linarith
  have hPf_ub : 2 * (L : ℝ) / ((J * m' : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
    rw [h2LPf_eq, div_le_iff₀ hm'_R_pos]
    have h1 : ell / (k : ℝ) ≤ 2 * (m' : ℝ) := by linarith
    have h2 := (div_le_iff₀ hk_pos).mp h1
    linarith
  let Hlay : ℕ := Nat.floor (w L / (k : ℝ))
  have hwk_ge : 8 ≤ w L / (k : ℝ) := (le_div_iff₀ hk_pos).mpr (by rw [← hw_eq] at hL4; linarith)
  have hH : 0 < Hlay := Nat.floor_pos.mpr (by linarith)
  have hHR_pos : (0 : ℝ) < (Hlay : ℝ) := Nat.cast_pos.mpr hH
  have hH_leR : (Hlay : ℝ) ≤ w L / (k : ℝ) := Nat.floor_le (by positivity)
  have hH_ltR : w L / (k : ℝ) < (Hlay : ℝ) + 1 := Nat.lt_floor_add_one _
  have hH_lb : (k : ℝ) ≤ w L / (Hlay : ℝ) := by
    rw [le_div_iff₀ hHR_pos]
    have := (le_div_iff₀ hk_pos).mp hH_leR
    linarith
  have hH_ub : w L / (Hlay : ℝ) ≤ 2 * (k : ℝ) := by
    rw [div_le_iff₀ hHR_pos]
    have h1 : w L / (k : ℝ) ≤ 2 * (Hlay : ℝ) := by linarith
    have h2 := (div_le_iff₀ hk_pos).mp h1
    linarith
  set M1 : ℝ := C_patch * (2 * (k : ℝ)) ^ (d - 1) * (L : ℝ) ^ (-a0)
  have hM1_nn : 0 ≤ M1 :=
    mul_nonneg (mul_nonneg hCp.le (by positivity)) (Real.rpow_nonneg hLR_pos.le _)
  have hPatch_m : ∀ W : ColType d J,
      |macroBoxCharge hd0 J hJ W I| ≤ M1 * (m' : ℝ) ^ (d - 1) := by
    intro W
    have hpW := hPatch W
    rw [ha_eq] at hpW
    have hell_m' : ell ≤ 2 * (k : ℝ) * (m' : ℝ) := by
      have h1 : ell / (m' : ℝ) ≤ 2 * (k : ℝ) := h2LPf_eq ▸ hPf_ub
      exact (div_le_iff₀ hm'_R_pos).mp h1
    have hpow_le : ell ^ (d - 1) ≤ (2 * (k : ℝ)) ^ (d - 1) * (m' : ℝ) ^ (d - 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by dsimp [ell]; positivity) hell_m' (d - 1)
    calc |macroBoxCharge hd0 J hJ W I|
        ≤ C_patch * ell ^ (d - 1) * (L : ℝ) ^ (-a0) := hpW
      _ ≤ C_patch * ((2 * (k : ℝ)) ^ (d - 1) * (m' : ℝ) ^ (d - 1)) * (L : ℝ) ^ (-a0) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hCp.le)
            (Real.rpow_nonneg hLR_pos.le _)
      _ = M1 * (m' : ℝ) ^ (d - 1) := by dsimp only [M1]; ring
  rcases three_stage_surface_flow hd hb hr0 P w L J m' Hlay hJ hm'_pos hPf
      hw_pos.le hLw_rad hPf_ub I M1 hM1_nn hPatch_m with
    ⟨Φ, hΦ_skew, hΦ_supp, hΦ_div, hΦ_ld⟩
  have hbound_H : 2 * (d : ℝ) * (m' : ℝ) * (CH * (k : ℝ) ^ (d - 1)) +
      18 * (d : ℝ) * ((J * m' : ℕ) : ℝ) * M1 ≤ (Hlay : ℝ) :=
    defaultCollar_load_le_Hlay hk_pos hk1 hCH_nn hCp hLR_pos hJR_pos
      hw_eq rfl hell_ub hm'_leR hH_ltR hwk_ge hL1_load
  exact collar_matching_from_surface_flow hd hb hr0 P w L (J * m') Hlay hPf hH
    hw_pos hw_le hLw_rad hPf_lb hPf_ub hH_lb hH_ub I Φ hΦ_skew hΦ_supp hΦ_div
    (fun c1 c2 => le_trans (hΦ_ld c1 c2) hbound_H)

/-- **Remark 6.2** (Planar `d = 2`, `w = L^{7/8}` bounded-range collar matching). -/
theorem lemma_6_1_planar_matching {b r0 : ℕ} (hb : 1 ≤ b) (hr0 : 1 ≤ r0)
    (P : RadialProfile 2)
    (C_patch : ℝ) (hCp : 0 < C_patch) :
    ∀ᶠ L : ℕ in atTop,
      let w := planarCollarWidth
      let Pfine := fineDivisions2D b r0 P.m P.M P.D L
      have hPf : 0 < Pfine := by simp [Pfine, fineDivisions2D]
      ∀ I : AllowedCoreMinor P r0 w L b,
        (∀ (face : Fin 2 × Bool) (aIdx bIdx : Fin Pfine),
          aIdx ≤ bIdx →
          |faceIntervalCharge2D Pfine hPf face aIdx bIdx I| ≤ C_patch * (L : ℝ) ^ ((6 : ℝ) / 7)) →
        let UR : Finset (Orbital (latticeCells P L) b) :=
          Finset.univ.filter fun u =>
            u.1.1 ∉ coreCells P w L ∨ ∃ h : u.1.1 ∈ coreCells P w L, (⟨u.1.1, h⟩, u.2) ∈ I.HR
        let UC : Finset (Orbital (latticeCells P L) b) :=
          Finset.univ.filter fun v =>
            v.1.1 ∉ coreCells P w L ∨ ∃ h : v.1.1 ∈ coreCells P w L, (⟨v.1.1, h⟩, v.2) ∈ I.HC
        ∃ eMatch : {u // u ∈ UR} ≃ {v // v ∈ UC},
          ∀ u : {u // u ∈ UR},
            u.1.1.1 ∈ collarCells P r0 w L ∧
            (eMatch u).1.1.1 ∈ collarCells P r0 w L ∧
            maxDistInt u.1.1.1 (eMatch u).1.1.1 ≤ collarRangeThreshold 2 b r0 P.m P.M P.D := by
  set CF := biLipConst P.m P.M P.D
  set k := collarStepK 2 b r0 P.m P.M P.D
  have hCF2 : 2 ≤ CF := biLipConst_ge_two P.m P.M P.D
  have hk_props := collarStepK_props (by decide : 2 ≤ 2) hb hr0 P
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by linarith [hk_props.1])
  have h_ev1 := eventually_natCast_rpow_ge (by norm_num : (0 : ℝ) < 1 / 8)
    (max 10 (2 * CF * (r0 : ℝ) + 10))
  have h_ev2 := eventually_natCast_rpow_ge (by norm_num : (0 : ℝ) < 7 / 8) (8 * (k : ℝ))
  have h_ev3 := eventually_natCast_rpow_ge (by norm_num : (0 : ℝ) < 1 / 56)
    (8 * (k : ℝ) * C_patch + 1)
  filter_upwards [h_ev1, h_ev2, h_ev3, Filter.eventually_ge_atTop 1] with L hL1 hL2 hL3 hL_pos
  intro w Pfine hPf I hPatch
  have hLR_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hw_eq : w L = (L : ℝ) ^ ((7 : ℝ) / 8) := rfl
  have hw_pos : 0 < w L := by rw [hw_eq]; linarith
  have hL_split : (L : ℝ) = (L : ℝ) ^ ((1 : ℝ) / 8) * w L := by
    rw [hw_eq, ← Real.rpow_add hLR_pos]
    norm_num
  have hL1_10 : 10 ≤ (L : ℝ) ^ ((1 : ℝ) / 8) := le_trans (le_max_left _ _) hL1
  have hL1_rad : 2 * CF * (r0 : ℝ) + 10 ≤ (L : ℝ) ^ ((1 : ℝ) / 8) :=
    le_trans (le_max_right _ _) hL1
  have hw_le : w L ≤ (L : ℝ) / 5 := by
    have : 10 * w L ≤ (L : ℝ) := by
      rw [hL_split]; exact mul_le_mul_of_nonneg_right hL1_10 hw_pos.le
    linarith
  have hLw_rad : CF * (r0 : ℝ) < (L : ℝ) - w L := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by linarith [hk_props.1])
    have h1 : 1 ≤ w L := by rw [hw_eq]; linarith
    have h2 : (2 * CF * (r0 : ℝ) + 9) * w L ≤ (L : ℝ) - w L := by
      have := mul_le_mul_of_nonneg_right hL1_rad hw_pos.le
      linarith
    have hCFr0_nn : 0 ≤ CF * (r0 : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg r0)
    nlinarith
  have hk2D_eq : max 1 (Nat.ceil (100 * (3 : ℝ) * (collarPortConst 2 b CF (r0 : ℝ) + 1) /
      collarCellConst 2 CF)) = k := by
    have h3 : ((2 : ℕ) : ℝ) + 1 = (3 : ℝ) := by norm_num
    have hceq : Nat.ceil (100 * (3 : ℝ) * (collarPortConst 2 b CF (r0 : ℝ) + 1) /
        collarCellConst 2 CF) = k := by
      unfold k collarStepK; rw [h3]
    rw [hceq]
    exact Nat.max_eq_right (by linarith [hk_props.1])
  have h2Lk_ge : 8 ≤ 2 * (L : ℝ) / (k : ℝ) := by
    have hL_ge : 8 * (k : ℝ) ≤ (L : ℝ) := by nlinarith
    rw [le_div_iff₀ hk_pos]; linarith
  have hPf_eq : Pfine = Nat.floor (2 * (L : ℝ) / (k : ℝ)) := by
    dsimp only [Pfine]
    unfold fineDivisions2D
    dsimp only
    change max 1 (Nat.floor (2 * (L : ℝ) / ((max 1 (Nat.ceil (100 * (3 : ℝ) *
      (collarPortConst 2 b CF (r0 : ℝ) + 1) / collarCellConst 2 CF)) : ℕ) : ℝ))) = _
    rw [hk2D_eq]
    have : 1 ≤ Nat.floor (2 * (L : ℝ) / (k : ℝ)) :=
      Nat.one_le_floor_iff (2 * (L : ℝ) / (k : ℝ)) |>.mpr (by linarith)
    exact Nat.max_eq_right this
  have hPf_posR : (0 : ℝ) < (Pfine : ℝ) := Nat.cast_pos.mpr hPf
  have hPf_leR : (Pfine : ℝ) ≤ 2 * (L : ℝ) / (k : ℝ) := by
    rw [hPf_eq]; exact Nat.floor_le (by positivity)
  have hPf_ltR : 2 * (L : ℝ) / (k : ℝ) < (Pfine : ℝ) + 1 := by
    rw [hPf_eq]; exact Nat.lt_floor_add_one _
  have hPf_ge1 : (1 : ℝ) ≤ (Pfine : ℝ) := by exact_mod_cast hPf
  have hPf_lb : (k : ℝ) ≤ 2 * (L : ℝ) / (Pfine : ℝ) := by
    rw [le_div_iff₀ hPf_posR]
    have := (le_div_iff₀ hk_pos).mp hPf_leR
    linarith
  have hPf_ub : 2 * (L : ℝ) / (Pfine : ℝ) ≤ 2 * (k : ℝ) := by
    rw [div_le_iff₀ hPf_posR]
    have h1 : 2 * (L : ℝ) / (k : ℝ) ≤ 2 * (Pfine : ℝ) := by linarith
    have h2 := (div_le_iff₀ hk_pos).mp h1
    linarith
  let Hlay : ℕ := Nat.floor (w L / (k : ℝ))
  have hwk_ge : 8 ≤ w L / (k : ℝ) := (le_div_iff₀ hk_pos).mpr (by rw [← hw_eq] at hL2; linarith)
  have hH : 0 < Hlay := Nat.floor_pos.mpr (by linarith)
  have hHR_pos : (0 : ℝ) < (Hlay : ℝ) := Nat.cast_pos.mpr hH
  have hH_leR : (Hlay : ℝ) ≤ w L / (k : ℝ) := Nat.floor_le (by positivity)
  have hH_ltR : w L / (k : ℝ) < (Hlay : ℝ) + 1 := Nat.lt_floor_add_one _
  have hH_ge1 : (1 : ℝ) ≤ (Hlay : ℝ) := by exact_mod_cast hH
  have hH_lb : (k : ℝ) ≤ w L / (Hlay : ℝ) := by
    rw [le_div_iff₀ hHR_pos]
    have := (le_div_iff₀ hk_pos).mp hH_leR
    linarith
  have hH_ub : w L / (Hlay : ℝ) ≤ 2 * (k : ℝ) := by
    rw [div_le_iff₀ hHR_pos]
    have h1 : w L / (k : ℝ) ≤ 2 * (Hlay : ℝ) := by linarith
    have h2 := (div_le_iff₀ hk_pos).mp h1
    linarith
  have hload_Hlay : 4 * C_patch * (L : ℝ) ^ ((6 : ℝ) / 7) ≤ (Hlay : ℝ) := by
    have hw_split : w L = (L : ℝ) ^ ((1 : ℝ) / 56) * (L : ℝ) ^ ((6 : ℝ) / 7) := by
      rw [hw_eq, ← Real.rpow_add hLR_pos]; norm_num
    have hL67_nn : 0 ≤ (L : ℝ) ^ ((6 : ℝ) / 7) := Real.rpow_nonneg hLR_pos.le _
    have h1 : (8 * (k : ℝ) * C_patch) * (L : ℝ) ^ ((6 : ℝ) / 7) ≤ w L := by
      rw [hw_split]
      exact mul_le_mul_of_nonneg_right (by linarith [hL3]) hL67_nn
    have h2 : 8 * C_patch * (L : ℝ) ^ ((6 : ℝ) / 7) ≤ w L / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos]; linarith
    have h3 : w L / (k : ℝ) ≤ 2 * (Hlay : ℝ) := by linarith
    linarith
  -- Construct the 1-cycle surface flow Φ via `disjointPathsFlow` on `γ2D`
  let f : ColType 2 Pfine → ℝ := fun c =>
    - ∑ x ∈ (holeStrip P r0 w L).filter (fun x => macroBoxOfSite (by omega) P L Pfine hPf x = c),
        minorCharge I x
  have hγ := γ2D_props Pfine hPf
  have h4Pf : 1 ≤ 4 * Pfine := by omega
  have hγ_inj : Function.Injective (fun p : Unit × Fin (4 * Pfine) => γ2D Pfine hPf p.1 p.2) := by
    rintro ⟨⟨⟩, t1⟩ ⟨⟨⟩, t2⟩ h
    dsimp only at h
    congr 1
    rw [← hγ.2.1 t1, ← hγ.2.1 t2, h]
  let Φ := disjointPathsFlow (γ2D Pfine hPf) f
  have hdp := disjointPathsFlow_props hPf h4Pf (γ2D Pfine hPf) (validCols 2 Pfine hPf)
    (Finset.Subset.refl _) (fun _ t => hγ.1 t) (fun _ j hj => hγ.2.2.2 j hj) hγ_inj f
  have hmean_zero : ∑ t : Fin (4 * Pfine), f (γ2D Pfine hPf () t) = 0 := by
    let e2D : Fin (4 * Pfine) ≃ {c // c ∈ validCols 2 Pfine hPf} :=
      { toFun := fun t => ⟨γ2D Pfine hPf () t, hγ.1 t⟩
        invFun := fun c => inv2D Pfine c.1
        left_inv := fun t => hγ.2.1 t
        right_inv := fun c => Subtype.ext (hγ.2.2.1 c.1 c.2) }
    have h1 : ∑ t : Fin (4 * Pfine), f (γ2D Pfine hPf () t) =
        ∑ c : {c // c ∈ validCols 2 Pfine hPf}, f c.1 :=
      Fintype.sum_equiv e2D _ _ (fun _ => rfl)
    rw [h1, Finset.sum_coe_sort (validCols 2 Pfine hPf)]
    dsimp only [f]
    rw [Finset.sum_neg_distrib, ← sum_partition_by (holeStrip P r0 w L) (validCols 2 Pfine hPf)
      (fun x => macroBoxOfSite (by omega) P L Pfine hPf x)
      (fun x _ => macroBoxOfSite_mem_validCols (by omega) P L Pfine hPf x),
      minorCharge_sum_holeStrip_eq_zero I, neg_zero]
  have hΦ_div : ∀ c1 ∈ validCols 2 Pfine hPf,
      ∑ c2 ∈ validCols 2 Pfine hPf, Φ c1 c2 = f c1 := by
    intro c1 hc1
    have hhit := hdp.2.2.1 () (inv2D Pfine c1)
    rw [hγ.2.2.1 c1 hc1, hmean_zero, zero_div, sub_zero] at hhit
    exact hhit
  have hpref_bound : ∀ (_ : Unit) (kIdx : Fin (4 * Pfine)),
      |prefixLineFlow (fun t => f (γ2D Pfine hPf () t)) kIdx| ≤
        4 * C_patch * (L : ℝ) ^ ((6 : ℝ) / 7) := by
    intro _ kIdx
    unfold prefixLineFlow
    dsimp only
    rw [hmean_zero, zero_div]
    simp only [sub_zero]
    set S : Finset (Fin (4 * Pfine)) := Finset.univ.filter (fun t => t ≤ kIdx)
    let S0 := S.filter (fun t => t.val < Pfine)
    let S1 := S.filter (fun t => Pfine ≤ t.val ∧ t.val < 2 * Pfine)
    let S2 := S.filter (fun t => 2 * Pfine ≤ t.val ∧ t.val < 3 * Pfine)
    let S3 := S.filter (fun t => 3 * Pfine ≤ t.val)
    have hsplit_sum : ∑ t ∈ S, f (γ2D Pfine hPf () t) =
        (∑ t ∈ S0, f (γ2D Pfine hPf () t)) +
        (∑ t ∈ S1, f (γ2D Pfine hPf () t)) +
        (∑ t ∈ S2, f (γ2D Pfine hPf () t)) +
        (∑ t ∈ S3, f (γ2D Pfine hPf () t)) := by
      have h01 : Disjoint S0 S1 := Finset.disjoint_left.mpr fun t h0 h1 => by
        have a := (Finset.mem_filter.mp h0).2; have b := (Finset.mem_filter.mp h1).2; omega
      have h01_2 : Disjoint (S0 ∪ S1) S2 := Finset.disjoint_left.mpr fun t h01 h2 => by
        have b := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h01 with h0 | h1
        · have a := (Finset.mem_filter.mp h0).2; omega
        · have a := (Finset.mem_filter.mp h1).2; omega
      have h012_3 : Disjoint ((S0 ∪ S1) ∪ S2) S3 := Finset.disjoint_left.mpr fun t h012 h3 => by
        have b := (Finset.mem_filter.mp h3).2
        rcases Finset.mem_union.mp h012 with h01 | h2
        · rcases Finset.mem_union.mp h01 with h0 | h1
          · have a := (Finset.mem_filter.mp h0).2; omega
          · have a := (Finset.mem_filter.mp h1).2; omega
        · have a := (Finset.mem_filter.mp h2).2; omega
      have hunion : ((S0 ∪ S1) ∪ S2) ∪ S3 = S := by
        ext t
        simp only [S0, S1, S2, S3, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => by rcases h with ((⟨ht, _⟩ | ⟨ht, _⟩) | ⟨ht, _⟩) | ⟨ht, _⟩ <;> exact ht,
          fun ht => by
            by_cases a : t.val < Pfine
            · exact Or.inl (Or.inl (Or.inl ⟨ht, a⟩))
            · by_cases b : t.val < 2 * Pfine
              · exact Or.inl (Or.inl (Or.inr ⟨ht, by omega, b⟩))
              · by_cases c : t.val < 3 * Pfine
                · exact Or.inl (Or.inr ⟨ht, by omega, c⟩)
                · exact Or.inr ⟨ht, by omega⟩⟩
      rw [← hunion, Finset.sum_union h012_3, Finset.sum_union h01_2, Finset.sum_union h01]
    set B1 : ℝ := C_patch * (L : ℝ) ^ ((6 : ℝ) / 7)
    have hB1_nn : 0 ≤ B1 := mul_nonneg hCp.le (Real.rpow_nonneg hLR_pos.le _)
    have hb0 : |∑ t ∈ S0, f (γ2D Pfine hPf () t)| ≤ B1 := by
      let r := min (Pfine - 1) kIdx.val
      have hr_lt : r < Pfine := by omega
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      have himg : S0.image (γ2D Pfine hPf ()) =
          (validCols 2 Pfine hPf).filter (fun c =>
            let other : Fin 2 := if ((0 : Fin 2), true).1 = 0 then 1 else 0
            c.1 = (0, true) ∧ (⟨0, hPf⟩ : Fin Pfine) ≤ c.2 other ∧ c.2 other ≤ ⟨r, hr_lt⟩) := by
        ext c
        simp only [S0, S, ↓reduceIte, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, Fin.le_def]
        constructor
        · rintro ⟨t, ⟨htk, htP⟩, rfl⟩
          refine ⟨hγ.1 t, ?_⟩
          have hg : γ2D Pfine hPf () t =
              ((0, true), fun i => if i = 0 then ⟨0, hPf⟩ else ⟨t.val, htP⟩) := by
            unfold γ2D; simp [htP]
          rw [hg]
          refine ⟨rfl, Nat.zero_le _, ?_⟩
          simp only [h10, ↓reduceIte]; dsimp [r]; omega
        · rintro ⟨hc_val, hface, _, hhi⟩
          have ht_lt : (c.2 1).val < Pfine := (c.2 1).isLt
          refine ⟨⟨(c.2 1).val, by omega⟩, ⟨by dsimp [r] at hhi ⊢; omega, ht_lt⟩, ?_⟩
          have hinv : inv2D Pfine c = ⟨(c.2 1).val, by omega⟩ := by
            unfold inv2D; rw [hface]; simp
          rw [← hinv, hγ.2.2.1 c hc_val]
      rw [planar_slice_sum_eq_neg_faceIntervalCharge2D hPf I (0, true) ⟨0, hPf⟩ ⟨r, hr_lt⟩ S0 himg,
        abs_neg]
      exact hPatch (0, true) ⟨0, hPf⟩ ⟨r, hr_lt⟩ (Nat.zero_le _)
    have hb1 : |∑ t ∈ S1, f (γ2D Pfine hPf () t)| ≤ B1 := by
      by_cases hge : Pfine ≤ kIdx.val
      · let r := min (Pfine - 1) (kIdx.val - Pfine)
        have hr_lt : Pfine - 1 - r < Pfine := by omega
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        have h01 : (0 : Fin 2) ≠ 1 := by decide
        have himg : S1.image (γ2D Pfine hPf ()) =
            (validCols 2 Pfine hPf).filter (fun c =>
              let other : Fin 2 := if ((1 : Fin 2), true).1 = 0 then 1 else 0
              c.1 = (1, true) ∧ (⟨Pfine - 1 - r, hr_lt⟩ : Fin Pfine) ≤ c.2 other ∧
                c.2 other ≤ ⟨Pfine - 1, by omega⟩) := by
          ext c
          simp only [S1, S, h10, ↓reduceIte, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and, Fin.le_def]
          constructor
          · rintro ⟨t, ⟨htk, ht1, ht2⟩, rfl⟩
            refine ⟨hγ.1 t, ?_⟩
            have hn0 : ¬ (t.val < Pfine) := by omega
            have hg : γ2D Pfine hPf () t =
                ((1, true), fun i => if i = 1 then ⟨0, hPf⟩ else ⟨Pfine - 1 - (t.val - Pfine), by omega⟩) := by
              unfold γ2D; simp [hn0, ht2]
            rw [hg]
            refine ⟨rfl, ?_, ?_⟩
            · simp only [h01, ↓reduceIte]; dsimp [r]; omega
            · simp only [h01, ↓reduceIte]; omega
          · rintro ⟨hc_val, hface, hlo, _⟩
            have hc0_lt := (c.2 0).isLt
            refine ⟨⟨Pfine + (Pfine - 1 - (c.2 0).val), by omega⟩,
              ⟨by dsimp [r] at hlo ⊢; omega, by dsimp; omega, by dsimp; omega⟩, ?_⟩
            have hinv : inv2D Pfine c = ⟨Pfine + (Pfine - 1 - (c.2 0).val), by omega⟩ := by
              unfold inv2D; rw [hface]; simp [h10]
            rw [← hinv, hγ.2.2.1 c hc_val]
        rw [planar_slice_sum_eq_neg_faceIntervalCharge2D hPf I (1, true)
          ⟨Pfine - 1 - r, hr_lt⟩ ⟨Pfine - 1, by omega⟩ S1 himg, abs_neg]
        exact hPatch (1, true) ⟨Pfine - 1 - r, hr_lt⟩ ⟨Pfine - 1, by omega⟩
          (Fin.le_def.mpr (Nat.sub_le _ _))
      · have hemp : S1 = ∅ := Finset.filter_eq_empty_iff.mpr fun t ht h => by
          have htk : t.val ≤ kIdx.val := (Finset.mem_filter.mp ht).2; omega
        rw [hemp, Finset.sum_empty, abs_zero]; exact hB1_nn
    have hb2 : |∑ t ∈ S2, f (γ2D Pfine hPf () t)| ≤ B1 := by
      by_cases hge : 2 * Pfine ≤ kIdx.val
      · let r := min (Pfine - 1) (kIdx.val - 2 * Pfine)
        have hr_lt : Pfine - 1 - r < Pfine := by omega
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        have himg : S2.image (γ2D Pfine hPf ()) =
            (validCols 2 Pfine hPf).filter (fun c =>
              let other : Fin 2 := if ((0 : Fin 2), false).1 = 0 then 1 else 0
              c.1 = (0, false) ∧ (⟨Pfine - 1 - r, hr_lt⟩ : Fin Pfine) ≤ c.2 other ∧
                c.2 other ≤ ⟨Pfine - 1, by omega⟩) := by
          ext c
          simp only [S2, S, ↓reduceIte, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and, Fin.le_def]
          constructor
          · rintro ⟨t, ⟨htk, ht2, ht3⟩, rfl⟩
            refine ⟨hγ.1 t, ?_⟩
            have hn0 : ¬ (t.val < Pfine) := by omega
            have hn1 : ¬ (t.val < 2 * Pfine) := by omega
            have hg : γ2D Pfine hPf () t =
                ((0, false), fun i => if i = 0 then ⟨0, hPf⟩ else ⟨Pfine - 1 - (t.val - 2 * Pfine), by omega⟩) := by
              unfold γ2D; simp [hn0, hn1, ht3]
            rw [hg]
            refine ⟨rfl, ?_, ?_⟩
            · simp only [h10, ↓reduceIte]; dsimp [r]; omega
            · simp only [h10, ↓reduceIte]; omega
          · rintro ⟨hc_val, hface, hlo, _⟩
            have hc1_lt := (c.2 1).isLt
            refine ⟨⟨2 * Pfine + (Pfine - 1 - (c.2 1).val), by omega⟩,
              ⟨by dsimp [r] at hlo ⊢; omega, by dsimp; omega, by dsimp; omega⟩, ?_⟩
            have hinv : inv2D Pfine c = ⟨2 * Pfine + (Pfine - 1 - (c.2 1).val), by omega⟩ := by
              unfold inv2D; rw [hface]; simp
            rw [← hinv, hγ.2.2.1 c hc_val]
        rw [planar_slice_sum_eq_neg_faceIntervalCharge2D hPf I (0, false)
          ⟨Pfine - 1 - r, hr_lt⟩ ⟨Pfine - 1, by omega⟩ S2 himg, abs_neg]
        exact hPatch (0, false) ⟨Pfine - 1 - r, hr_lt⟩ ⟨Pfine - 1, by omega⟩
          (Fin.le_def.mpr (Nat.sub_le _ _))
      · have hemp : S2 = ∅ := Finset.filter_eq_empty_iff.mpr fun t ht h => by
          have htk : t.val ≤ kIdx.val := (Finset.mem_filter.mp ht).2; omega
        rw [hemp, Finset.sum_empty, abs_zero]; exact hB1_nn
    have hb3 : |∑ t ∈ S3, f (γ2D Pfine hPf () t)| ≤ B1 := by
      by_cases hge : 3 * Pfine ≤ kIdx.val
      · let r := kIdx.val - 3 * Pfine
        have hr_lt : r < Pfine := by have := kIdx.isLt; omega
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        have h01 : (0 : Fin 2) ≠ 1 := by decide
        have himg : S3.image (γ2D Pfine hPf ()) =
            (validCols 2 Pfine hPf).filter (fun c =>
              let other : Fin 2 := if ((1 : Fin 2), false).1 = 0 then 1 else 0
              c.1 = (1, false) ∧ (⟨0, hPf⟩ : Fin Pfine) ≤ c.2 other ∧
                c.2 other ≤ ⟨r, hr_lt⟩) := by
          ext c
          simp only [S3, S, h10, ↓reduceIte, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and, Fin.le_def]
          constructor
          · rintro ⟨t, ⟨htk, ht3⟩, rfl⟩
            refine ⟨hγ.1 t, ?_⟩
            have hn0 : ¬ (t.val < Pfine) := by omega
            have hn1 : ¬ (t.val < 2 * Pfine) := by omega
            have hn2 : ¬ (t.val < 3 * Pfine) := by omega
            have hg : γ2D Pfine hPf () t =
                ((1, false), fun i => if i = 1 then ⟨0, hPf⟩ else ⟨t.val - 3 * Pfine, by omega⟩) := by
              unfold γ2D; simp [hn0, hn1, hn2]
            rw [hg]
            refine ⟨rfl, Nat.zero_le _, ?_⟩
            simp only [h01, ↓reduceIte]; dsimp [r]; omega
          · rintro ⟨hc_val, hface, _, hhi⟩
            have hc0_lt := (c.2 0).isLt
            refine ⟨⟨3 * Pfine + (c.2 0).val, by omega⟩,
              ⟨by dsimp [r] at hhi ⊢; omega, by dsimp; omega⟩, ?_⟩
            have hinv : inv2D Pfine c = ⟨3 * Pfine + (c.2 0).val, by omega⟩ := by
              unfold inv2D; rw [hface]; simp [h10]
            rw [← hinv, hγ.2.2.1 c hc_val]
        rw [planar_slice_sum_eq_neg_faceIntervalCharge2D hPf I (1, false)
          ⟨0, hPf⟩ ⟨r, hr_lt⟩ S3 himg, abs_neg]
        exact hPatch (1, false) ⟨0, hPf⟩ ⟨r, hr_lt⟩ (Nat.zero_le _)
      · have hemp : S3 = ∅ := Finset.filter_eq_empty_iff.mpr fun t ht h => by
          have htk : t.val ≤ kIdx.val := (Finset.mem_filter.mp ht).2; omega
        rw [hemp, Finset.sum_empty, abs_zero]; exact hB1_nn
    rw [hsplit_sum]
    calc |(∑ t ∈ S0, f (γ2D Pfine hPf () t)) + (∑ t ∈ S1, f (γ2D Pfine hPf () t)) +
          (∑ t ∈ S2, f (γ2D Pfine hPf () t)) + (∑ t ∈ S3, f (γ2D Pfine hPf () t))|
        ≤ |(∑ t ∈ S0, f (γ2D Pfine hPf () t)) + (∑ t ∈ S1, f (γ2D Pfine hPf () t)) +
            (∑ t ∈ S2, f (γ2D Pfine hPf () t))| +
          |∑ t ∈ S3, f (γ2D Pfine hPf () t)| := abs_add_le _ _
      _ ≤ (|(∑ t ∈ S0, f (γ2D Pfine hPf () t)) + (∑ t ∈ S1, f (γ2D Pfine hPf () t))| +
            |∑ t ∈ S2, f (γ2D Pfine hPf () t)|) +
          |∑ t ∈ S3, f (γ2D Pfine hPf () t)| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ ((|∑ t ∈ S0, f (γ2D Pfine hPf () t)| + |∑ t ∈ S1, f (γ2D Pfine hPf () t)|) +
            |∑ t ∈ S2, f (γ2D Pfine hPf () t)|) +
          |∑ t ∈ S3, f (γ2D Pfine hPf () t)| :=
          add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
      _ ≤ ((B1 + B1) + B1) + B1 := by linarith
      _ = 4 * C_patch * (L : ℝ) ^ ((6 : ℝ) / 7) := by dsimp [B1]; ring
  have hΦ_load : ∀ c1 c2, |Φ c1 c2| ≤ (Hlay : ℝ) := fun c1 c2 =>
    le_trans (hdp.2.2.2.2 (4 * C_patch * (L : ℝ) ^ ((6 : ℝ) / 7))
      (by positivity) hpref_bound c1 c2) hload_Hlay
  exact collar_matching_from_surface_flow (by decide) hb hr0 P w L Pfine Hlay hPf hH
    hw_pos hw_le hLw_rad hPf_lb hPf_ub hH_lb hH_ub I Φ hdp.1 hdp.2.1 hΦ_div hΦ_load

end AmoebaRonkin.Pipeline.WP7_CollarMatching
end
