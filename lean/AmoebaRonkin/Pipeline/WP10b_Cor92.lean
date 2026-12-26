/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import AmoebaRonkin.Defs.Model
public import AmoebaRonkin.Paper.Statements
public import AmoebaRonkin.Foundations.FischerDet
public import AmoebaRonkin.Foundations.WeylSingularValues
public import AmoebaRonkin.Pipeline.WP1_Ronkin
public import AmoebaRonkin.Pipeline.WP6_ProjectionDPP
public import AmoebaRonkin.Pipeline.WP8a_EntrywiseAndRotation
public import AmoebaRonkin.Pipeline.WP8b_UpperBoundAndMatching
public import AmoebaRonkin.Pipeline.WP9a_DistributionalWeakConv
public import AmoebaRonkin.Pipeline.WP9b_Theorem1Assembly
public import AmoebaRonkin.Pipeline.WP10a_Cor91
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # WP10b: Corollary 9.2 (1D Multiband Sections with Fixed-Width Disordered Ends)

Proves:
1. `exists_balanced_1d_minor_and_matching`: Deterministic 1D (`p = 0`) balanced large core minor
   and direct fixed-width end bijection (`eMatch`) inside `endPairs1D`, using `≤ 2 b r_0` matched
   edges — shared by BOTH Corollary 9.2 (bounded) and Corollary 9.3(b) (Gaussian)!
2. `cor_9_2_proof`: Complete proof of Corollary 9.2 (`cor_9_2_one_dim_fixed_width_ends`). -/

@[expose] public section
noncomputable section

namespace AmoebaRonkin.Pipeline.WP10b_Cor92

open Matrix Finset Filter MeasureTheory ProbabilityTheory BigOperators
open scoped Topology ENNReal Classical
open AmoebaRonkin.Foundations.FischerDet
open AmoebaRonkin.Foundations.WeylSingularValues
open AmoebaRonkin.Pipeline.WP1_Ronkin
open AmoebaRonkin.Pipeline.WP6_ProjectionDPP
open AmoebaRonkin.Pipeline.WP8a_EntrywiseAndRotation
open AmoebaRonkin.Pipeline.WP8b_UpperBoundAndMatching
open AmoebaRonkin.Pipeline.WP9a_DistributionalWeakConv
open AmoebaRonkin.Pipeline.WP9b_Theorem1Assembly
open AmoebaRonkin.Pipeline.WP10a_Cor91

/-! ## Section 1: 1D Interval Lattice Geometry (`intervalCells_volume_and_folner`) -/

private def lo1D (a0 : ℝ) (cl : Bool) (L : ℕ) : ℤ :=
  if cl then Int.ceil ((L : ℝ) * a0) else Int.floor ((L : ℝ) * a0) + 1

private def hi1D (b0 : ℝ) (cr : Bool) (L : ℕ) : ℤ :=
  if cr then Int.floor ((L : ℝ) * b0) else Int.ceil ((L : ℝ) * b0) - 1

private lemma lo1D_real_bounds (a0 : ℝ) (cl : Bool) (L : ℕ) :
    (L : ℝ) * a0 ≤ (lo1D a0 cl L : ℝ) ∧ (lo1D a0 cl L : ℝ) ≤ (L : ℝ) * a0 + 1 := by
  unfold lo1D
  cases cl
  · simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_add, Int.cast_one]
    exact ⟨(Int.lt_floor_add_one _).le, by linarith [Int.floor_le ((L : ℝ) * a0)]⟩
  · simp only [↓reduceIte]
    exact ⟨Int.le_ceil _, (Int.ceil_lt_add_one _).le⟩

private lemma hi1D_real_bounds (b0 : ℝ) (cr : Bool) (L : ℕ) :
    (L : ℝ) * b0 - 1 ≤ (hi1D b0 cr L : ℝ) ∧ (hi1D b0 cr L : ℝ) ≤ (L : ℝ) * b0 := by
  unfold hi1D
  cases cr
  · simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_sub, Int.cast_one]
    exact ⟨by linarith [Int.le_ceil ((L : ℝ) * b0)], by linarith [Int.ceil_lt_add_one ((L : ℝ) * b0)]⟩
  · simp only [↓reduceIte]
    exact ⟨by linarith [Int.lt_floor_add_one ((L : ℝ) * b0)], Int.floor_le _⟩

private lemma mem_intervalCells_iff (a0 b0 : ℝ) (cl cr : Bool) (L : ℕ) (x : Fin 1 → ℤ) :
    x ∈ intervalCells a0 b0 cl cr L ↔ lo1D a0 cl L ≤ x 0 ∧ x 0 ≤ hi1D b0 cr L := by
  unfold intervalCells lo1D hi1D
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  have hcond_l : (if cl then (L : ℝ) * a0 ≤ (x 0 : ℝ) else (L : ℝ) * a0 < (x 0 : ℝ)) ↔
      (if cl then Int.ceil ((L : ℝ) * a0) else Int.floor ((L : ℝ) * a0) + 1) ≤ x 0 := by
    cases cl
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← Int.floor_lt]
      omega
    · simp only [↓reduceIte, Int.ceil_le]
  have hcond_r : (if cr then (x 0 : ℝ) ≤ (L : ℝ) * b0 else (x 0 : ℝ) < (L : ℝ) * b0) ↔
      x 0 ≤ (if cr then Int.floor ((L : ℝ) * b0) else Int.ceil ((L : ℝ) * b0) - 1) := by
    cases cr
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← Int.lt_ceil]
      omega
    · simp only [↓reduceIte, Int.le_floor]
  rw [hcond_l, hcond_r]
  constructor
  · exact fun h => h.2
  · intro ⟨hl, hr⟩
    refine ⟨fun i => ?_, hl, hr⟩
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    have hM_ge_a : |a0| ≤ max |a0| |b0| := le_max_left _ _
    have hM_ge_b : |b0| ≤ max |a0| |b0| := le_max_right _ _
    have hlo_real : (L : ℝ) * a0 ≤ (x 0 : ℝ) :=
      (lo1D_real_bounds a0 cl L).1.trans (by exact_mod_cast hl)
    have hhi_real : (x 0 : ℝ) ≤ (L : ℝ) * b0 :=
      (by exact_mod_cast hr : (x 0 : ℝ) ≤ (hi1D b0 cr L : ℝ)).trans (hi1D_real_bounds b0 cr L).2
    have hneg_a : -(max |a0| |b0| * (L : ℝ)) ≤ (L : ℝ) * a0 := by
      have h1 : -|a0| ≤ a0 := neg_abs_le a0
      nlinarith
    have hpos_b : (L : ℝ) * b0 ≤ max |a0| |b0| * (L : ℝ) := by
      have h1 : b0 ≤ |b0| := le_abs_self b0
      nlinarith
    have hceil : max |a0| |b0| * (L : ℝ) ≤ (Int.ceil (max |a0| |b0| * (L : ℝ)) : ℝ) := Int.le_ceil _
    constructor
    · have : (-(Int.ceil (max |a0| |b0| * (L : ℝ)) + 2) : ℝ) ≤ (x 0 : ℝ) := by linarith
      exact_mod_cast this
    · have : (x 0 : ℝ) ≤ ((Int.ceil (max |a0| |b0| * (L : ℝ)) + 2 : ℤ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this

private lemma card_intervalCells_eq (a0 b0 : ℝ) (cl cr : Bool) (L : ℕ) :
    (intervalCells a0 b0 cl cr L).card = (Finset.Icc (lo1D a0 cl L) (hi1D b0 cr L)).card := by
  refine Finset.card_bij (fun x _ => x 0)
    (fun x hx => Finset.mem_Icc.mpr ((mem_intervalCells_iff a0 b0 cl cr L x).mp hx))
    (fun x _ y _ hxy => funext fun i => by rw [Subsingleton.elim i 0]; exact hxy)
    (fun k hk => ⟨fun _ => k, (mem_intervalCells_iff a0 b0 cl cr L _).mpr (Finset.mem_Icc.mp hk), rfl⟩)

private lemma intervalCells_card_exact (a0 b0 : ℝ) (cl cr : Bool) (L : ℕ)
    (h : lo1D a0 cl L ≤ hi1D b0 cr L) :
    ((intervalCells a0 b0 cl cr L).card : ℤ) = hi1D b0 cr L + 1 - lo1D a0 cl L := by
  rw [card_intervalCells_eq, Int.card_Icc]
  omega

/-- Volume and Følner boundary decay for 1D interval sections `intervalCells a0 b0 cl cr L`. -/
theorem intervalCells_volume_and_folner (a0 b0 : ℝ) (cl cr : Bool) (hab : a0 < b0) :
    (∃ c1 c2 : ℝ, 0 < c1 ∧ 0 < c2 ∧ ∀ᶠ L : ℕ in atTop,
      c1 * (L : ℝ) ≤ ((intervalCells a0 b0 cl cr L).card : ℝ) ∧
      ((intervalCells a0 b0 cl cr L).card : ℝ) ≤ c2 * (L : ℝ)) ∧
    (∀ r : ℕ,
      Tendsto (fun L : ℕ =>
        (((intervalCells a0 b0 cl cr L).filter fun x =>
          ∃ δ ∈ Fintype.piFinset (fun _ : Fin 1 => Finset.Icc (-(r : ℤ)) (r : ℤ)),
            x + δ ∉ intervalCells a0 b0 cl cr L).card : ℝ) /
          ((intervalCells a0 b0 cl cr L).card : ℝ))
        atTop (nhds 0)) := by
  have hlen : 0 < b0 - a0 := sub_pos.mpr hab
  set c1 : ℝ := (b0 - a0) / 2
  set c2 : ℝ := 2 * (b0 - a0)
  have hc1_pos : 0 < c1 := by positivity
  have hc2_pos : 0 < c2 := by positivity
  have hvol : ∀ᶠ L : ℕ in atTop,
      c1 * (L : ℝ) ≤ ((intervalCells a0 b0 cl cr L).card : ℝ) ∧
      ((intervalCells a0 b0 cl cr L).card : ℝ) ≤ c2 * (L : ℝ) := by
    refine eventually_atTop.mpr ⟨Nat.ceil (4 / (b0 - a0)) + 2, fun L hL => ?_⟩
    have hL_ge : 4 / (b0 - a0) ≤ (L : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (4 / (b0 - a0)) ≤ L))
    have hprod : 4 ≤ (b0 - a0) * (L : ℝ) := by
      have := mul_le_mul_of_nonneg_left hL_ge hlen.le
      rwa [mul_div_cancel₀ _ hlen.ne'] at this
    have hlo := lo1D_real_bounds a0 cl L
    have hhi := hi1D_real_bounds b0 cr L
    have hle_z : lo1D a0 cl L ≤ hi1D b0 cr L := by
      have : (lo1D a0 cl L : ℝ) ≤ (hi1D b0 cr L : ℝ) := by linarith
      exact_mod_cast this
    have hcard_r : ((intervalCells a0 b0 cl cr L).card : ℝ) =
        (hi1D b0 cr L : ℝ) + 1 - (lo1D a0 cl L : ℝ) := by
      have hz := intervalCells_card_exact a0 b0 cl cr L hle_z
      have := congrArg (Int.cast (R := ℝ)) hz
      simpa using this
    rw [hcard_r]
    constructor <;> dsimp only [c1, c2] <;> linarith
  refine ⟨⟨c1, c2, hc1_pos, hc2_pos, hvol⟩, fun r => ?_⟩
  have hbdry_card : ∀ L : ℕ,
      (((intervalCells a0 b0 cl cr L).filter fun x =>
        ∃ δ ∈ Fintype.piFinset (fun _ : Fin 1 => Finset.Icc (-(r : ℤ)) (r : ℤ)),
          x + δ ∉ intervalCells a0 b0 cl cr L).card : ℝ) ≤ 2 * (r : ℝ) := by
    intro L
    set lo := lo1D a0 cl L
    set hi := hi1D b0 cr L
    set B := (intervalCells a0 b0 cl cr L).filter fun x =>
      ∃ δ ∈ Fintype.piFinset (fun _ : Fin 1 => Finset.Icc (-(r : ℤ)) (r : ℤ)),
        x + δ ∉ intervalCells a0 b0 cl cr L
    have hsub : B.image (fun x => x 0) ⊆ Finset.Ico lo (lo + (r : ℤ)) ∪ Finset.Ioc (hi - (r : ℤ)) hi := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
      rw [Finset.mem_filter] at hx
      obtain ⟨hxΛ, δ, hδ, hxδ⟩ := hx
      have hxI := (mem_intervalCells_iff a0 b0 cl cr L x).mp hxΛ
      have hδ0 : -(r : ℤ) ≤ δ 0 ∧ δ 0 ≤ (r : ℤ) :=
        Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hδ) 0)
      rw [mem_intervalCells_iff] at hxδ
      simp only [Pi.add_apply] at hxδ
      rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc]
      by_contra hnot
      push Not at hnot
      have h1 : lo + (r : ℤ) ≤ x 0 := hnot.1 hxI.1
      have h2 : x 0 ≤ hi - (r : ℤ) := by
        by_contra hgt
        push Not at hgt
        exact absurd hxI.2 (not_le.mpr (hnot.2 hgt))
      exact hxδ ⟨by omega, by omega⟩
    have hinj : Set.InjOn (fun x : Fin 1 → ℤ => x 0) (B : Set (Fin 1 → ℤ)) :=
      fun x _ y _ hxy => funext fun i => by rw [Subsingleton.elim i 0]; exact hxy
    have hcard_le : B.card ≤ 2 * r := by
      calc B.card = (B.image (fun x => x 0)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Ico lo (lo + (r : ℤ)) ∪ Finset.Ioc (hi - (r : ℤ)) hi).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.Ico lo (lo + (r : ℤ))).card + (Finset.Ioc (hi - (r : ℤ)) hi).card :=
            Finset.card_union_le _ _
        _ = r + r := by
            rw [Int.card_Ico, Int.card_Ioc]
            omega
        _ = 2 * r := by omega
    exact_mod_cast hcard_le
  have htend_upper : Tendsto (fun L : ℕ => (2 * (r : ℝ)) / (c1 * (L : ℝ))) atTop (nhds 0) := by
    have h1 : (fun L : ℕ => (2 * (r : ℝ)) / (c1 * (L : ℝ))) =
        fun L : ℕ => (2 * (r : ℝ) / c1) * ((L : ℝ)⁻¹) := by
      ext L; rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
    rw [h1]
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2 * (r : ℝ) / c1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_upper
    (Eventually.of_forall fun L => by positivity) ?_
  filter_upwards [hvol, eventually_ge_atTop 1] with L hL hL1
  have hLpos : (0 : ℝ) < c1 * (L : ℝ) := mul_pos hc1_pos (Nat.cast_pos.mpr hL1)
  exact div_le_div₀ (by positivity) (hbdry_card L) hLpos hL.1

/-! ## Section 2: 1D Periodic Ring DFT, Clipped-Log Bound, and Twist Averaging -/

private def ringMatrix1D {b : ℕ} (H : Symbol 1 b) (E : ℂ) (m' : ℕ) (u α : ℝ) :
    Matrix (Fin m' × Fin b) (Fin m' × Fin b) ℂ :=
  Matrix.of fun p q =>
    (∑ k ∈ H.support,
      if (((p.1 : ℤ) - (q.1 : ℤ) - k 0) : ℤ) % (m' : ℤ) = 0 then
        let wrap : ℤ := ((p.1 : ℤ) - (q.1 : ℤ) - k 0) / (m' : ℤ)
        Complex.exp (((k 0 : ℤ) : ℂ) * (u : ℂ) + Complex.I * ((wrap : ℤ) : ℂ) * (α : ℂ)) * H k p.2 q.2
      else 0) - (if p = q then E else 0)

private def mode1D (m' : ℕ) (β : ℝ) (ξ : Fin m') : ℝ :=
  (β + 2 * Real.pi * ((ξ : ℕ) : ℝ)) / (m' : ℝ)

private def dft1D {b : ℕ} (m' : ℕ) (β : ℝ) :
    Matrix (Fin b × Fin m') (Fin b × Fin m') ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 then
      ((Real.sqrt (m' : ℝ) : ℝ) : ℂ)⁻¹ *
        Complex.exp (((-(((p.2 : ℕ) : ℝ) * mode1D m' β q.2) : ℝ) : ℂ) * Complex.I)
    else 0

private lemma singularValues_le_of_row_col_sum1D {m n : Type*} [Fintype m] [DecidableEq m]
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
      exact norm_le_zero_iff.mp (le_trans (hj₀_max j (Finset.mem_univ j)) hzero_max)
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

private lemma eigenvalues_congr_symm1D {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {f₁ f₂ : E →ₗ[ℂ] E} (h : f₁ = f₂)
    (hs₁ : f₁.IsSymmetric) (hs₂ : f₂.IsSymmetric) {n : ℕ} (hn : Module.finrank ℂ E = n) :
    hs₁.eigenvalues hn = hs₂.eigenvalues hn := by
  subst h; rfl

private lemma sum_clipLog_singularValues_eq_charpoly_roots1D {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℂ) (Q : ℝ) :
    (∑ j ∈ Finset.range (Fintype.card ι),
      clipLog Q ((Matrix.toEuclideanLin W).singularValues j)) =
    ((Wᴴ * W).charpoly.roots.map
      (fun z : ℂ => clipLog Q (Real.sqrt z.re))).sum := by
  have hHerm : (Wᴴ * W).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hEqLin : LinearMap.adjoint (Matrix.toEuclideanLin W) ∘ₗ Matrix.toEuclideanLin W =
      Matrix.toEuclideanLin (Wᴴ * W) := by
    ext v j
    rw [LinearMap.comp_apply, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have heig_eq : (Matrix.toEuclideanLin W).isSymmetric_adjoint_comp_self.eigenvalues
      finrank_euclideanSpace = hHerm.eigenvalues₀ :=
    eigenvalues_congr_symm1D hEqLin _ _ finrank_euclideanSpace
  rw [hHerm.roots_charpoly_eq_eigenvalues₀, Multiset.map_map, ← Fin.sum_univ_eq_sum_range]
  change (∑ i : Fin (Fintype.card ι), _) = (Multiset.map _ Finset.univ.val).sum
  rw [← Finset.sum_map_val]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(Matrix.toEuclideanLin W).singularValues_fin finrank_euclideanSpace i, heig_eq]
  simp

private lemma sum_clipLog_le_log_max_det1D {b : ℕ} (hb : 1 ≤ b) (W : Matrix (Fin b) (Fin b) ℂ)
    {Q M_op : ℝ} (hQ : 0 ≤ Q) (hM : 1 ≤ M_op)
    (hW : ∀ l : ℕ, (Matrix.toEuclideanLin W).singularValues l ≤ M_op) :
    (∑ l ∈ Finset.range b, clipLog Q ((Matrix.toEuclideanLin W).singularValues l)) ≤
      Real.log (max (M_op ^ (b - 1) * Real.exp (-Q)) ‖W.det‖) := by
  set σ : ℕ → ℝ := fun l => (Matrix.toEuclideanLin W).singularValues l
  set s₀ : ℝ := M_op ^ (b - 1) * Real.exp (-Q)
  have hM_pos : 0 < M_op := lt_of_lt_of_le zero_lt_one hM
  have hs₀_pos : 0 < s₀ := by positivity
  set S_small : Finset ℕ := (Finset.range b).filter fun l => σ l ≤ Real.exp (-Q)
  by_cases hS : S_small = ∅
  · have hge : ∀ l ∈ Finset.range b, Real.exp (-Q) < σ l := by
      intro l hl
      by_contra hle
      have hmem : l ∈ S_small := Finset.mem_filter.mpr ⟨hl, not_lt.mp hle⟩
      rw [hS] at hmem
      exact Finset.notMem_empty l hmem
    have hclip_eq : ∀ l ∈ Finset.range b, clipLog Q (σ l) = Real.log (σ l) := by
      intro l hl
      have hpos : 0 < σ l := lt_trans (Real.exp_pos (-Q)) (hge l hl)
      have hlog : -Q ≤ Real.log (σ l) := by
        rw [← Real.log_exp (-Q)]
        exact Real.log_le_log (Real.exp_pos (-Q)) (hge l hl).le
      unfold clipLog
      have hnot : ¬ σ l ≤ 0 := not_le.mpr hpos
      simp only [hnot, ↓reduceIte, max_eq_right hlog]
    rw [Finset.sum_congr rfl hclip_eq, ← Real.log_prod fun l hl => (lt_trans (Real.exp_pos (-Q)) (hge l hl)).ne']
    have hdet : ‖W.det‖ = ∏ l ∈ Finset.range b, σ l := by
      simpa [Fintype.card_fin] using norm_det_eq_prod_singularValues W
    rw [← hdet]
    have hdet_pos : 0 < ‖W.det‖ := by
      rw [hdet]
      exact Finset.prod_pos fun l hl => lt_trans (Real.exp_pos (-Q)) (hge l hl)
    exact Real.log_le_log hdet_pos (le_max_right _ _)
  · have hne : S_small.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
    have hr_pos : 1 ≤ S_small.card := Nat.succ_le_of_lt hne.card_pos
    have hr_le : S_small.card ≤ b := by
      calc S_small.card ≤ (Finset.range b).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = b := Finset.card_range b
    have hsplit : (∑ l ∈ Finset.range b, clipLog Q (σ l)) =
        (∑ l ∈ S_small, clipLog Q (σ l)) + (∑ l ∈ Finset.range b \ S_small, clipLog Q (σ l)) :=
      (Finset.sum_sdiff (Finset.filter_subset _ _)).symm.trans (add_comm _ _)
    rw [hsplit]
    have h1 : (∑ l ∈ S_small, clipLog Q (σ l)) ≤ (S_small.card : ℝ) * (-Q) := by
      have hterm : ∀ l ∈ S_small, clipLog Q (σ l) ≤ -Q := by
        intro l hl
        have hle := (Finset.mem_filter.mp hl).2
        unfold clipLog
        split_ifs with h0
        · exact le_rfl
        · exact max_le le_rfl (by
            have := Real.log_le_log (not_le.mp h0) hle
            rwa [Real.log_exp] at this)
      calc (∑ l ∈ S_small, clipLog Q (σ l)) ≤ ∑ _l ∈ S_small, (-Q) := Finset.sum_le_sum hterm
        _ = (S_small.card : ℝ) * (-Q) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : (∑ l ∈ Finset.range b \ S_small, clipLog Q (σ l)) ≤
        ((b - S_small.card : ℕ) : ℝ) * Real.log M_op := by
      have hcard_sd : (Finset.range b \ S_small).card = b - S_small.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.2 (Finset.filter_subset _ _), Finset.card_range]
      calc (∑ l ∈ Finset.range b \ S_small, clipLog Q (σ l))
          ≤ ∑ _l ∈ Finset.range b \ S_small, Real.log M_op :=
            Finset.sum_le_sum fun l _ => clipLog_le_log hQ hM (hW l)
        _ = ((b - S_small.card : ℕ) : ℝ) * Real.log M_op := by
            rw [Finset.sum_const, hcard_sd, nsmul_eq_mul]
    have hlogM_nn : 0 ≤ Real.log M_op := Real.log_nonneg hM
    have hlog_s₀ : Real.log s₀ = ((b - 1 : ℕ) : ℝ) * Real.log M_op - Q := by
      dsimp only [s₀]
      rw [Real.log_mul (pow_pos hM_pos _).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
      ring
    have halg : (S_small.card : ℝ) * (-Q) + ((b - S_small.card : ℕ) : ℝ) * Real.log M_op ≤
        ((b - 1 : ℕ) : ℝ) * Real.log M_op - Q := by
      rw [Nat.cast_sub hr_le, Nat.cast_sub hb, Nat.cast_one]
      have hr1 : (1 : ℝ) ≤ (S_small.card : ℝ) := by exact_mod_cast hr_pos
      nlinarith
    calc (∑ l ∈ S_small, clipLog Q (σ l)) + (∑ l ∈ Finset.range b \ S_small, clipLog Q (σ l))
        ≤ (S_small.card : ℝ) * (-Q) + ((b - S_small.card : ℕ) : ℝ) * Real.log M_op := by linarith
      _ ≤ ((b - 1 : ℕ) : ℝ) * Real.log M_op - Q := halg
      _ = Real.log s₀ := hlog_s₀.symm
      _ ≤ Real.log (max s₀ ‖W.det‖) := Real.log_le_log hs₀_pos (le_max_left _ _)

private lemma geom_sum_root1D {m' : ℕ} (hm' : 0 < m') (a c : Fin m') :
    (∑ t : Fin m',
      (Complex.exp (((2 * Real.pi * (((a : ℕ) : ℝ) - ((c : ℕ) : ℝ)) / (m' : ℝ) : ℝ) : ℂ) *
        Complex.I)) ^ (t : ℕ)) =
    if a = c then (m' : ℂ) else 0 := by
  set ζ : ℂ := Complex.exp
    (((2 * Real.pi * (((a : ℕ) : ℝ) - ((c : ℕ) : ℝ)) / (m' : ℝ) : ℝ) : ℂ) * Complex.I)
  by_cases hac : a = c
  · subst hac; simp [ζ]
  · simp only [hac, ↓reduceIte]
    have hm'_ne : (m' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow : ζ ^ m' = 1 := by
      simp only [ζ, ← Complex.exp_nat_mul]
      have hexp_eq : (m' : ℂ) *
          (((2 * Real.pi * (((a : ℕ) : ℝ) - ((c : ℕ) : ℝ)) / (m' : ℝ) : ℝ) : ℂ) * Complex.I) =
          (((a : ℤ) - (c : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        have hm'_c : (m' : ℂ) ≠ 0 := by exact_mod_cast hm'_ne
        field_simp [hm'_c]
      rw [hexp_eq]
      exact Complex.exp_int_mul_two_pi_mul_I ((a : ℤ) - (c : ℤ))
    have hne1 : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have him : (2 * Real.pi * (((a : ℕ) : ℝ) - ((c : ℕ) : ℝ)) / (m' : ℝ)) = n * (2 * Real.pi) := by
        have h := congrArg Complex.im hn
        simp at h
        linarith
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hdiv : (((a : ℕ) : ℝ) - ((c : ℕ) : ℝ)) = (n : ℝ) * (m' : ℝ) := by
        have hmul : 2 * Real.pi * (((a : ℕ) : ℝ) - ((c : ℕ) : ℝ)) = 2 * Real.pi * ((n : ℝ) * (m' : ℝ)) := by
          have h1 : (2 * Real.pi * (((a : ℕ) : ℝ) - ((c : ℕ) : ℝ)) / (m' : ℝ)) * (m' : ℝ) =
              (n * (2 * Real.pi)) * (m' : ℝ) := congrArg (fun x => x * (m' : ℝ)) him
          rw [div_mul_cancel₀ _ hm'_ne] at h1
          linarith
        exact mul_left_cancel₀ hpi hmul
      have hz : (a : ℤ) - (c : ℤ) = n * (m' : ℤ) := by exact_mod_cast hdiv
      have hlt : |(a : ℤ) - (c : ℤ)| < (m' : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      have hne0 : (a : ℤ) - (c : ℤ) ≠ 0 := by
        intro h0; exact hac (Fin.ext (by omega))
      have hn0 : n = 0 := by
        by_contra hn_ne
        have habs : 1 ≤ |n| := Int.one_le_abs hn_ne
        have : (m' : ℤ) ≤ |n * (m' : ℤ)| := by
          rw [abs_mul, abs_of_pos (by exact_mod_cast hm' : (0 : ℤ) < (m' : ℤ))]
          nlinarith
        rw [← hz] at this
        omega
      rw [hn0, zero_mul] at hz
      exact hne0 hz
    rw [Fin.sum_univ_eq_sum_range (fun t => ζ ^ t) m', geom_sum_eq hne1, hpow, sub_self, zero_div]

private lemma dft1D_conjTranspose_mul_self {b : ℕ} {m' : ℕ} (hm' : 0 < m') (β : ℝ) :
    (dft1D (b := b) m' β)ᴴ * dft1D (b := b) m' β = 1 := by
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'
  ext ⟨γ₁, ξ₁⟩ ⟨γ₂, ξ₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, dft1D, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  by_cases hγ : γ₁ = γ₂
  · subst hγ
    have hsum_γ : ∀ γ : Fin b,
        (∑ t : Fin m',
          star (if γ = γ₁ then
            ((Real.sqrt (m' : ℝ) : ℝ) : ℂ)⁻¹ *
              Complex.exp (((-(((t : ℕ) : ℝ) * mode1D m' β ξ₁) : ℝ) : ℂ) * Complex.I)
          else 0) *
          (if γ = γ₁ then
            ((Real.sqrt (m' : ℝ) : ℝ) : ℂ)⁻¹ *
              Complex.exp (((-(((t : ℕ) : ℝ) * mode1D m' β ξ₂) : ℝ) : ℂ) * Complex.I)
          else 0)) =
        if γ = γ₁ then
          ((m' : ℂ)⁻¹) * ∑ t : Fin m',
            (Complex.exp (((2 * Real.pi * (((ξ₁ : ℕ) : ℝ) - ((ξ₂ : ℕ) : ℝ)) / (m' : ℝ) : ℝ) : ℂ) *
              Complex.I)) ^ (t : ℕ)
        else 0 := by
      intro γ
      by_cases h : γ = γ₁
      · subst h
        simp only [↓reduceIte, star_mul', Complex.star_def, ← Complex.exp_conj, map_mul,
          map_inv₀, Complex.conj_ofReal, Complex.conj_I, mul_neg]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hsqrt : ((Real.sqrt (m' : ℝ) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (m' : ℝ) : ℝ) : ℂ)⁻¹ = (m' : ℂ)⁻¹ := by
          rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hm'_pos.le, Complex.ofReal_natCast]
        have hexp : Complex.exp (-(((-(((t : ℕ) : ℝ) * mode1D m' β ξ₁) : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (((-(((t : ℕ) : ℝ) * mode1D m' β ξ₂) : ℝ) : ℂ) * Complex.I) =
            (Complex.exp (((2 * Real.pi * (((ξ₁ : ℕ) : ℝ) - ((ξ₂ : ℕ) : ℝ)) / (m' : ℝ) : ℝ) : ℂ) *
              Complex.I)) ^ (t : ℕ) := by
          rw [← Complex.exp_add, ← Complex.exp_nat_mul]
          congr 1
          unfold mode1D
          push_cast
          ring
        calc ((Real.sqrt (m' : ℝ) : ℝ) : ℂ)⁻¹ *
              Complex.exp (-(((-(((t : ℕ) : ℝ) * mode1D m' β ξ₁) : ℝ) : ℂ) * Complex.I)) *
              (((Real.sqrt (m' : ℝ) : ℝ) : ℂ)⁻¹ *
              Complex.exp (((-(((t : ℕ) : ℝ) * mode1D m' β ξ₂) : ℝ) : ℂ) * Complex.I))
            = (((Real.sqrt (m' : ℝ) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (m' : ℝ) : ℝ) : ℂ)⁻¹) *
              (Complex.exp (-(((-(((t : ℕ) : ℝ) * mode1D m' β ξ₁) : ℝ) : ℂ) * Complex.I)) *
              Complex.exp (((-(((t : ℕ) : ℝ) * mode1D m' β ξ₂) : ℝ) : ℂ) * Complex.I)) := by ring
          _ = _ := by rw [hsqrt, hexp]
      · simp [h]
    simp_rw [hsum_γ]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, geom_sum_root1D hm' ξ₁ ξ₂]
    by_cases hξ : ξ₁ = ξ₂
    · subst hξ
      have hm'_c : (m' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [hm'_c]
    · have hne : (γ₁, ξ₁) ≠ (γ₁, ξ₂) := fun h => hξ (Prod.mk.inj h).2
      simp only [hξ, hne, ↓reduceIte, mul_zero]
  · have hzero : ∀ γ : Fin b,
        (∑ t : Fin m',
          star (if γ = γ₁ then
            ((Real.sqrt (m' : ℝ) : ℝ) : ℂ)⁻¹ *
              Complex.exp (((-(((t : ℕ) : ℝ) * mode1D m' β ξ₁) : ℝ) : ℂ) * Complex.I)
          else 0) *
          (if γ = γ₂ then
            ((Real.sqrt (m' : ℝ) : ℝ) : ℂ)⁻¹ *
              Complex.exp (((-(((t : ℕ) : ℝ) * mode1D m' β ξ₂) : ℝ) : ℂ) * Complex.I)
          else 0)) = 0 := by
      intro γ
      refine Finset.sum_eq_zero fun t _ => ?_
      by_cases h1 : γ = γ₁
      · subst h1; simp [hγ]
      · simp [h1]
    have hne : (γ₁, ξ₁) ≠ (γ₂, ξ₂) := fun h => hγ (Prod.mk.inj h).1
    rw [Finset.sum_congr rfl fun γ _ => hzero γ, Finset.sum_const_zero]
    simp only [hne, ↓reduceIte]

private lemma ringMatrix1D_dft_blockDiagonal {b : ℕ} (H : Symbol 1 b) (E : ℂ)
    {m' : ℕ} (hm' : 0 < m') (u β : ℝ) :
    (dft1D (b := b) m' β)ᴴ *
      ((ringMatrix1D H E m' u (-β)).submatrix
        (Equiv.prodComm (Fin m') (Fin b)).symm
        (Equiv.prodComm (Fin m') (Fin b)).symm) *
      dft1D (b := b) m' β =
      Matrix.blockDiagonal (fun ξ : Fin m' =>
        evalSymbolExp H (fun _ => u) (fun _ => mode1D m' β ξ) - E • (1 : Matrix (Fin b) (Fin b) ℂ)) := by
  set eSwap := Equiv.prodComm (Fin m') (Fin b)
  set T' := (ringMatrix1D H E m' u (-β)).submatrix eSwap.symm eSwap.symm
  set U := dft1D (b := b) m' β
  have hm'_pos_z : (0 : ℤ) < (m' : ℤ) := by exact_mod_cast hm'
  have hm'_ne_r : (m' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  suffices hInter : T' * U =
      U * Matrix.blockDiagonal (fun ξ : Fin m' =>
        evalSymbolExp H (fun _ => u) (fun _ => mode1D m' β ξ) - E • (1 : Matrix (Fin b) (Fin b) ℂ)) by
    rw [Matrix.mul_assoc, hInter, ← Matrix.mul_assoc, dft1D_conjTranspose_mul_self hm' β, Matrix.one_mul]
  ext ⟨γ₁, x⟩ ⟨γ₂, ξ⟩
  set c_norm : ℂ := ((Real.sqrt (m' : ℝ) : ℝ) : ℂ)⁻¹
  have hRHS : (U * Matrix.blockDiagonal (fun ξ' : Fin m' =>
      evalSymbolExp H (fun _ => u) (fun _ => mode1D m' β ξ') - E • (1 : Matrix (Fin b) (Fin b) ℂ)))
      (γ₁, x) (γ₂, ξ) =
      c_norm * Complex.exp (((-(((x : ℕ) : ℝ) * mode1D m' β ξ) : ℝ) : ℂ) * Complex.I) *
        (evalSymbolExp H (fun _ => u) (fun _ => mode1D m' β ξ) - E • (1 : Matrix (Fin b) (Fin b) ℂ)) γ₁ γ₂ := by
    simp only [Matrix.mul_apply, Matrix.blockDiagonal_apply, U, dft1D, Matrix.of_apply, c_norm]
    rw [Fintype.sum_prod_type]
    have h1 : ∀ γ : Fin b,
        (∑ t : Fin m',
          (if γ₁ = γ then c_norm * Complex.exp (((-(((x : ℕ) : ℝ) * mode1D m' β t) : ℝ) : ℂ) * Complex.I) else 0) *
          (if t = ξ then
            (evalSymbolExp H (fun _ => u) (fun _ => mode1D m' β t) - E • (1 : Matrix (Fin b) (Fin b) ℂ)) γ γ₂
          else 0)) =
        if γ₁ = γ then
          c_norm * Complex.exp (((-(((x : ℕ) : ℝ) * mode1D m' β ξ) : ℝ) : ℂ) * Complex.I) *
            (evalSymbolExp H (fun _ => u) (fun _ => mode1D m' β ξ) - E • (1 : Matrix (Fin b) (Fin b) ℂ)) γ γ₂
        else 0 := by
      intro γ
      rw [Finset.sum_eq_single ξ]
      · by_cases hγ : γ₁ = γ
        · simp only [hγ, ↓reduceIte]
        · simp only [hγ, ↓reduceIte, zero_mul]
      · intro t _ ht
        simp only [ht, ↓reduceIte, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [Finset.sum_congr rfl fun γ _ => h1 γ]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, c_norm]
  rw [hRHS]
  simp only [Matrix.mul_apply, T', eSwap, Matrix.submatrix_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
    Prod.swap_prod_mk, ringMatrix1D, Matrix.of_apply, U, dft1D, c_norm]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single γ₂]
  · simp only [↓reduceIte, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Prod.swap_prod_mk]
    rw [Finset.sum_comm]
    have hE_part :
        (∑ y : Fin m', (if (x, γ₁) = (y, γ₂) then E else 0) *
          (c_norm * Complex.exp (((-(((y : ℕ) : ℝ) * mode1D m' β ξ) : ℝ) : ℂ) * Complex.I))) =
        c_norm * Complex.exp (((-(((x : ℕ) : ℝ) * mode1D m' β ξ) : ℝ) : ℂ) * Complex.I) *
          (E • (1 : Matrix (Fin b) (Fin b) ℂ)) γ₁ γ₂ := by
      have : ∀ y : Fin m',
          (if (x, γ₁) = (y, γ₂) then E else 0) *
            (c_norm * Complex.exp (((-(((y : ℕ) : ℝ) * mode1D m' β ξ) : ℝ) : ℂ) * Complex.I)) =
          if y = x then
            (if γ₁ = γ₂ then E else 0) *
              (c_norm * Complex.exp (((-(((x : ℕ) : ℝ) * mode1D m' β ξ) : ℝ) : ℂ) * Complex.I))
          else 0 := by
        intro y
        by_cases hy : y = x
        · subst hy; by_cases hγ : γ₁ = γ₂ <;> simp [hγ]
        · have hne : (x, γ₁) ≠ (y, γ₂) := fun h => hy (Prod.mk.inj h).1.symm
          simp [hy, hne]
      simp_rw [this]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hγ : γ₁ = γ₂
      · simp only [hγ, ↓reduceIte, mul_one]; ring
      · simp only [hγ, ↓reduceIte, zero_mul, mul_zero]
    have hH_part :
        (∑ k ∈ H.support, ∑ y : Fin m',
          (if (((x : ℤ) - (y : ℤ) - k 0) : ℤ) % (m' : ℤ) = 0 then
            let wrap : ℤ := ((x : ℤ) - (y : ℤ) - k 0) / (m' : ℤ)
            Complex.exp (((k 0 : ℤ) : ℂ) * (u : ℂ) + Complex.I * ((wrap : ℤ) : ℂ) * ((-β : ℝ) : ℂ)) * H k γ₁ γ₂
          else 0) *
          (c_norm * Complex.exp (((-(((y : ℕ) : ℝ) * mode1D m' β ξ) : ℝ) : ℂ) * Complex.I))) =
        c_norm * Complex.exp (((-(((x : ℕ) : ℝ) * mode1D m' β ξ) : ℝ) : ℂ) * Complex.I) *
          (evalSymbolExp H (fun _ => u) (fun _ => mode1D m' β ξ)) γ₁ γ₂ := by
      unfold evalSymbolExp
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      set y0_nat : ℕ := Int.toNat (((x : ℤ) - k 0) % (m' : ℤ))
      have hy0_lt : y0_nat < m' := by
        have h1 : 0 ≤ ((x : ℤ) - k 0) % (m' : ℤ) := Int.emod_nonneg _ (ne_of_gt hm'_pos_z)
        have h2 : ((x : ℤ) - k 0) % (m' : ℤ) < (m' : ℤ) := Int.emod_lt_of_pos _ hm'_pos_z
        omega
      let y0 : Fin m' := ⟨y0_nat, hy0_lt⟩
      have hy0_eq : (y0 : ℤ) = ((x : ℤ) - k 0) % (m' : ℤ) := by
        have h1 : 0 ≤ ((x : ℤ) - k 0) % (m' : ℤ) := Int.emod_nonneg _ (ne_of_gt hm'_pos_z)
        dsimp only [y0, y0_nat]
        exact Int.toNat_of_nonneg h1
      have hmod_iff : ∀ y : Fin m',
          (((x : ℤ) - (y : ℤ) - k 0) : ℤ) % (m' : ℤ) = 0 ↔ y = y0 := by
        intro y
        constructor
        · intro h0
          have hdvd : (m' : ℤ) ∣ ((x : ℤ) - k 0) - (y : ℤ) := by
            have : ((x : ℤ) - k 0) - (y : ℤ) = (x : ℤ) - (y : ℤ) - k 0 := by ring
            rw [this]; exact Int.dvd_of_emod_eq_zero h0
          have hmod_eq : ((x : ℤ) - k 0) % (m' : ℤ) = (y : ℤ) % (m' : ℤ) :=
            Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by simpa [sub_eq_add_neg] using hdvd))
          have hy_mod : (y : ℤ) % (m' : ℤ) = (y : ℤ) :=
            Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast y.2)
          apply Fin.ext
          have : (y : ℤ) = (y0 : ℤ) := by rw [hy0_eq, hmod_eq, hy_mod]
          exact_mod_cast this
        · rintro rfl
          have : (x : ℤ) - (y0 : ℤ) - k 0 = (m' : ℤ) * (((x : ℤ) - k 0) / (m' : ℤ)) := by
            have hdiv := Int.emod_add_mul_ediv ((x : ℤ) - k 0) (m' : ℤ)
            rw [← hy0_eq] at hdiv
            linarith
          rw [this, Int.mul_emod_right]
      have hsum_single : ∀ y : Fin m',
          (if (((x : ℤ) - (y : ℤ) - k 0) : ℤ) % (m' : ℤ) = 0 then
            let wrap : ℤ := ((x : ℤ) - (y : ℤ) - k 0) / (m' : ℤ)
            Complex.exp (((k 0 : ℤ) : ℂ) * (u : ℂ) + Complex.I * ((wrap : ℤ) : ℂ) * ((-β : ℝ) : ℂ)) * H k γ₁ γ₂
          else 0) *
          (c_norm * Complex.exp (((-(((y : ℕ) : ℝ) * mode1D m' β ξ) : ℝ) : ℂ) * Complex.I)) =
          if y = y0 then
            let wrap : ℤ := ((x : ℤ) - (y0 : ℤ) - k 0) / (m' : ℤ)
            Complex.exp (((k 0 : ℤ) : ℂ) * (u : ℂ) + Complex.I * ((wrap : ℤ) : ℂ) * ((-β : ℝ) : ℂ)) * H k γ₁ γ₂ *
              (c_norm * Complex.exp (((-(((y0 : ℕ) : ℝ) * mode1D m' β ξ) : ℝ) : ℂ) * Complex.I))
          else 0 := by
        intro y
        by_cases hy : y = y0
        · subst hy; simp only [(hmod_iff y0).mpr rfl, ↓reduceIte]
        · have hnot : ¬ (((x : ℤ) - (y : ℤ) - k 0) : ℤ) % (m' : ℤ) = 0 :=
            fun h => hy ((hmod_iff y).mp h)
          simp only [hy, hnot, ↓reduceIte, zero_mul]
      simp_rw [hsum_single]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      set wrap : ℤ := ((x : ℤ) - (y0 : ℤ) - k 0) / (m' : ℤ)
      have hwrap_eq : (x : ℤ) - (y0 : ℤ) - k 0 = (m' : ℤ) * wrap := by
        have h0 : ((x : ℤ) - (y0 : ℤ) - k 0) % (m' : ℤ) = 0 := (hmod_iff y0).mpr rfl
        have hdiv := Int.emod_add_mul_ediv ((x : ℤ) - (y0 : ℤ) - k 0) (m' : ℤ)
        rw [h0, zero_add] at hdiv
        exact hdiv.symm
      have hwrap_c : ((y0 : ℕ) : ℂ) = ((x : ℕ) : ℂ) - ((k 0 : ℤ) : ℂ) - ((m' : ℕ) : ℂ) * (wrap : ℂ) := by
        have hz : (y0 : ℤ) = (x : ℤ) - k 0 - (m' : ℤ) * wrap := by linarith
        have := congrArg (Int.cast (R := ℂ)) hz
        simpa using this
      have hexp_eq :
          Complex.exp (((k 0 : ℤ) : ℂ) * (u : ℂ) + Complex.I * ((wrap : ℤ) : ℂ) * ((-β : ℝ) : ℂ)) *
            Complex.exp (((-(((y0 : ℕ) : ℝ) * mode1D m' β ξ) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((-(((x : ℕ) : ℝ) * mode1D m' β ξ) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (∑ j : Fin 1, ((k j : ℤ) : ℂ) * ((u : ℂ) + Complex.I * (mode1D m' β ξ : ℂ))) := by
        rw [← Complex.exp_add, ← Complex.exp_add, Fin.sum_univ_one]
        have h2pi : Complex.exp (((-(wrap * (ξ : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
          Complex.exp_int_mul_two_pi_mul_I (-(wrap * (ξ : ℤ)))
        rw [← mul_one (Complex.exp _), ← h2pi, ← Complex.exp_add]
        congr 1
        have hm'_c : (m' : ℂ) ≠ 0 := by exact_mod_cast hm'_ne_r
        unfold mode1D
        push_cast
        rw [hwrap_c]
        field_simp [hm'_c]
        ring
      calc Complex.exp (((k 0 : ℤ) : ℂ) * (u : ℂ) + Complex.I * ((wrap : ℤ) : ℂ) * ((-β : ℝ) : ℂ)) *
            H k γ₁ γ₂ * (c_norm * Complex.exp (((-(((y0 : ℕ) : ℝ) * mode1D m' β ξ) : ℝ) : ℂ) * Complex.I))
          = c_norm *
            (Complex.exp (((k 0 : ℤ) : ℂ) * (u : ℂ) + Complex.I * ((wrap : ℤ) : ℂ) * ((-β : ℝ) : ℂ)) *
              Complex.exp (((-(((y0 : ℕ) : ℝ) * mode1D m' β ξ) : ℝ) : ℂ) * Complex.I)) * H k γ₁ γ₂ := by ring
        _ = _ := by rw [hexp_eq]; ring
    rw [hH_part, hE_part, Matrix.sub_apply]
    ring
  · intro γ _ hne
    refine Finset.sum_eq_zero fun y _ => ?_
    simp only [hne, ↓reduceIte, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma ringMatrix1D_det_eq_prod {b : ℕ} (H : Symbol 1 b) (E : ℂ)
    {m' : ℕ} (hm' : 0 < m') (u β : ℝ) :
    (ringMatrix1D H E m' u (-β)).det =
      ∏ ξ : Fin m', charPolySymbol H E (fun _ => u) (fun _ => mode1D m' β ξ) := by
  set eSwap := Equiv.prodComm (Fin m') (Fin b)
  set T' := (ringMatrix1D H E m' u (-β)).submatrix eSwap.symm eSwap.symm
  set U := dft1D (b := b) m' β
  have hdet_swap : T'.det = (ringMatrix1D H E m' u (-β)).det :=
    Matrix.det_reindex_self eSwap (ringMatrix1D H E m' u (-β))
  have hU : Uᴴ * U = 1 := dft1D_conjTranspose_mul_self hm' β
  have hU_det : (Uᴴ * T' * U).det = T'.det := by
    calc (Uᴴ * T' * U).det = Uᴴ.det * T'.det * U.det := by rw [Matrix.det_mul, Matrix.det_mul]
      _ = (Uᴴ.det * U.det) * T'.det := by ring
      _ = (Uᴴ * U).det * T'.det := by rw [Matrix.det_mul]
      _ = T'.det := by rw [hU, Matrix.det_one, one_mul]
  rw [← hdet_swap, ← hU_det, ringMatrix1D_dft_blockDiagonal H E hm' u β, Matrix.det_blockDiagonal]
  rfl

private lemma charpoly_blockDiagonal_eq_prod1D {o n : Type*} [Fintype o] [DecidableEq o]
    [Fintype n] [DecidableEq n] (M : o → Matrix n n ℂ) :
    (Matrix.blockDiagonal M).charpoly = ∏ k : o, (M k).charpoly := by
  have hcm : (Matrix.blockDiagonal M).charmatrix =
      Matrix.blockDiagonal (fun k => (M k).charmatrix) := by
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    by_cases hk : k₁ = k₂
    · subst hk
      by_cases hi : i₁ = i₂ <;>
        simp [Matrix.charmatrix, Matrix.blockDiagonal_apply, hi]
    · simp [Matrix.charmatrix, Matrix.blockDiagonal_apply, hk]
  unfold Matrix.charpoly
  rw [hcm, Matrix.det_blockDiagonal]

private lemma ringMatrix1D_clipLog_sum_eq {b : ℕ} (H : Symbol 1 b) (E : ℂ)
    {m' : ℕ} (hm' : 0 < m') (u β Q : ℝ) :
    (∑ j ∈ Finset.range (Fintype.card (Fin m' × Fin b)),
      clipLog Q ((Matrix.toEuclideanLin (ringMatrix1D H E m' u (-β))).singularValues j)) =
    ∑ ξ : Fin m',
      ∑ l ∈ Finset.range b,
        clipLog Q ((Matrix.toEuclideanLin
          (evalSymbolExp H (fun _ => u) (fun _ => mode1D m' β ξ) -
            E • (1 : Matrix (Fin b) (Fin b) ℂ))).singularValues l) := by
  set eSwap := Equiv.prodComm (Fin m') (Fin b)
  set T := ringMatrix1D H E m' u (-β)
  set T' := T.submatrix eSwap.symm eSwap.symm
  set U := dft1D (b := b) m' β
  set Z : Fin m' → Matrix (Fin b) (Fin b) ℂ := fun ξ =>
    evalSymbolExp H (fun _ => u) (fun _ => mode1D m' β ξ) - E • (1 : Matrix (Fin b) (Fin b) ℂ)
  have hU1 : Uᴴ * U = 1 := dft1D_conjTranspose_mul_self hm' β
  have hU2 : U * Uᴴ = 1 := by
    have hdet_ne : U.det ≠ 0 := by
      intro h0
      have h1 : (Uᴴ * U).det = 0 := by rw [Matrix.det_mul, h0, mul_zero]
      rw [hU1, Matrix.det_one] at h1
      exact one_ne_zero h1
    have hdet : IsUnit U.det := isUnit_iff_ne_zero.mpr hdet_ne
    have hA : Uᴴ = U⁻¹ := by
      calc Uᴴ = Uᴴ * (U * U⁻¹) := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
        _ = (Uᴴ * U) * U⁻¹ := (Matrix.mul_assoc _ _ _).symm
        _ = U⁻¹ := by rw [hU1, Matrix.one_mul]
    rw [hA, Matrix.mul_nonsing_inv _ hdet]
  have hdft : Uᴴ * T' * U = Matrix.blockDiagonal Z := ringMatrix1D_dft_blockDiagonal H E hm' u β
  have hgram_dft : Uᴴ * (T'ᴴ * T') * U = Matrix.blockDiagonal (fun ξ => (Z ξ)ᴴ * Z ξ) := by
    have h1 : (Uᴴ * T' * U)ᴴ * (Uᴴ * T' * U) = Uᴴ * (T'ᴴ * T') * U := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      have hmid : U * (Uᴴ * (T' * U)) = T' * U := by
        rw [← Matrix.mul_assoc, hU2, Matrix.one_mul]
      rw [hmid]
    rw [← h1, hdft, Matrix.blockDiagonal_conjTranspose, Matrix.blockDiagonal_mul]
  have hchar_sim : (Uᴴ * (T'ᴴ * T') * U).charpoly = (Tᴴ * T).charpoly := by
    have h1 : (Uᴴ * (T'ᴴ * T') * U).charpoly = (T'ᴴ * T').charpoly := by
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU2, Matrix.one_mul]
    have h2 : T'ᴴ * T' = (Tᴴ * T).submatrix eSwap.symm eSwap.symm := by
      ext p q
      simp only [T', Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp eSwap.symm fun r => star (T r (eSwap.symm p)) * T r (eSwap.symm q)
    rw [h1, h2]
    exact Matrix.charpoly_reindex eSwap (Tᴴ * T)
  have hchar_blk : (Matrix.blockDiagonal (fun ξ => (Z ξ)ᴴ * Z ξ)).charpoly =
      ∏ ξ : Fin m', ((Z ξ)ᴴ * Z ξ).charpoly :=
    charpoly_blockDiagonal_eq_prod1D (fun ξ => (Z ξ)ᴴ * Z ξ)
  rw [sum_clipLog_singularValues_eq_charpoly_roots1D T Q, ← hchar_sim, hgram_dft, hchar_blk]
  rw [Polynomial.roots_prod (fun ξ : Fin m' => ((Z ξ)ᴴ * Z ξ).charpoly) Finset.univ
    (Finset.prod_ne_zero_iff.mpr fun ξ _ => (Matrix.charpoly_monic ((Z ξ)ᴴ * Z ξ)).ne_zero)]
  rw [Multiset.map_bind]
  simp only [Multiset.sum_bind, ← Finset.sum_map_val]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  have hrhs := sum_clipLog_singularValues_eq_charpoly_roots1D (Z ξ) Q
  rw [Fintype.card_fin] at hrhs
  exact hrhs.symm

private def torusOneMeas1D : Measure ℝ :=
  ENNReal.ofReal (2 * Real.pi)⁻¹ • (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))

private instance torusOneMeas1D_isProb : IsProbabilityMeasure torusOneMeas1D := by
  constructor
  unfold torusOneMeas1D
  rw [Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹),
    inv_mul_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0), ENNReal.ofReal_one]

private lemma torusProbMeasure_one_integral (g : ℝ → ℝ) :
    (∫ θ : Fin 1 → ℝ, g (θ 0) ∂(torusProbMeasure 1)) =
      (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), g t := by
  have hpi : torusProbMeasure 1 = Measure.pi (fun _ : Fin 1 => torusOneMeas1D) := rfl
  have hmp : MeasurePreserving (fun θ : Fin 1 → ℝ => θ 0) (torusProbMeasure 1) torusOneMeas1D := by
    rw [hpi]
    exact MeasureTheory.measurePreserving_eval (fun _ : Fin 1 => torusOneMeas1D) 0
  have h1 : (∫ θ : Fin 1 → ℝ, g (θ 0) ∂(torusProbMeasure 1)) = ∫ t : ℝ, g t ∂torusOneMeas1D :=
    hmp.integral_comp (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding g
  rw [h1]
  simp only [torusOneMeas1D, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹), smul_eq_mul]
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]

private lemma integral_sum_mode1D {m' : ℕ} (hm' : 0 < m')
    {g : ℝ → ℝ} (hg : Integrable (fun θ : Fin 1 → ℝ => g (θ 0)) (torusProbMeasure 1)) :
    (∀ ξ : Fin m', Integrable (fun β : Fin 1 → ℝ => g (mode1D m' (β 0) ξ)) (torusProbMeasure 1)) ∧
    (∫ β : Fin 1 → ℝ, (∑ ξ : Fin m', g (mode1D m' (β 0) ξ)) ∂(torusProbMeasure 1)) =
      (m' : ℝ) * ∫ θ : Fin 1 → ℝ, g (θ 0) ∂(torusProbMeasure 1) := by
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'
  have hmp : MeasurePreserving (fun θ : Fin 1 → ℝ => θ 0) (torusProbMeasure 1) torusOneMeas1D :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin 1 => torusOneMeas1D) 0
  have hg_μ1 : Integrable g torusOneMeas1D :=
    (hmp.integrable_comp_emb (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding).mp hg
  have hg_vol : IntegrableOn g (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume := by
    have hpos : ENNReal.ofReal (2 * Real.pi)⁻¹ ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    exact (integrable_smul_measure hpos ENNReal.ofReal_ne_top).mp hg_μ1
  let pts : ℕ → ℝ := fun k => 2 * Real.pi * (k : ℝ) / (m' : ℝ)
  have hpts_mono : ∀ k : ℕ, pts k ≤ pts (k + 1) := fun k => by
    dsimp only [pts]
    apply div_le_div_of_nonneg_right _ hm'_pos.le
    push_cast; nlinarith [Real.pi_pos]
  have hsub : ∀ ξ : Fin m', Set.Ioc (pts ξ.1) (pts (ξ.1 + 1)) ⊆ Set.Ioc (0 : ℝ) (2 * Real.pi) := by
    intro ξ t ht
    refine ⟨lt_of_le_of_lt (by dsimp only [pts]; positivity) ht.1, ht.2.trans ?_⟩
    dsimp only [pts]
    rw [div_le_iff₀ hm'_pos]
    have hle : ((ξ.1 + 1 : ℕ) : ℝ) ≤ (m' : ℝ) := by exact_mod_cast ξ.2
    nlinarith [Real.pi_pos]
  have hint_ξ : ∀ ξ : Fin m',
      Integrable (fun β : Fin 1 → ℝ => g (mode1D m' (β 0) ξ)) (torusProbMeasure 1) := by
    intro ξ
    have hsub_int : IntegrableOn g (Set.Ioc (pts ξ.1) (pts (ξ.1 + 1))) volume :=
      hg_vol.mono_set (hsub ξ)
    have hμ1 : Integrable (fun x : ℝ => g (mode1D m' x ξ)) torusOneMeas1D := by
      have hon : IntegrableOn (fun x : ℝ => g (mode1D m' x ξ)) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume := by
        have hsub_ind : Integrable ((Set.Ioc (pts ξ.1) (pts (ξ.1 + 1))).indicator g) volume :=
          (integrable_indicator_iff measurableSet_Ioc).mpr hsub_int
        have hshift : Integrable (fun x : ℝ => (Set.Ioc (pts ξ.1) (pts (ξ.1 + 1))).indicator g
            (x + 2 * Real.pi * (ξ.1 : ℝ) / (m' : ℝ))) volume :=
          hsub_ind.comp_add_right (2 * Real.pi * (ξ.1 : ℝ) / (m' : ℝ))
        have hscale : Integrable (fun x : ℝ => (Set.Ioc (pts ξ.1) (pts (ξ.1 + 1))).indicator g
            ((m' : ℝ)⁻¹ * x + 2 * Real.pi * (ξ.1 : ℝ) / (m' : ℝ))) volume :=
          hshift.comp_mul_left' (inv_ne_zero hm'_pos.ne')
        refine (integrable_indicator_iff measurableSet_Ioc).mp ?_
        have hfun_eq : (Set.Ioc (0 : ℝ) (2 * Real.pi)).indicator (fun x => g (mode1D m' x ξ)) =
            fun x => (Set.Ioc (pts ξ.1) (pts (ξ.1 + 1))).indicator g
              ((m' : ℝ)⁻¹ * x + 2 * Real.pi * (ξ.1 : ℝ) / (m' : ℝ)) := by
          ext x
          have harg : mode1D m' x ξ = (m' : ℝ)⁻¹ * x + 2 * Real.pi * (ξ.1 : ℝ) / (m' : ℝ) := by
            unfold mode1D; ring
          have hmem : x ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) ↔
              (m' : ℝ)⁻¹ * x + 2 * Real.pi * (ξ.1 : ℝ) / (m' : ℝ) ∈ Set.Ioc (pts ξ.1) (pts (ξ.1 + 1)) := by
            simp only [Set.mem_Ioc, pts]
            constructor
            · intro ⟨h1, h2⟩
              constructor
              · have : 0 < (m' : ℝ)⁻¹ * x := mul_pos (inv_pos.mpr hm'_pos) h1
                linarith
              · have : (m' : ℝ)⁻¹ * x ≤ (m' : ℝ)⁻¹ * (2 * Real.pi) :=
                  mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hm'_pos.le)
                have : 2 * Real.pi * ((ξ.1 + 1 : ℕ) : ℝ) / (m' : ℝ) =
                    (m' : ℝ)⁻¹ * (2 * Real.pi) + 2 * Real.pi * (ξ.1 : ℝ) / (m' : ℝ) := by
                  push_cast; ring
                linarith
            · intro ⟨h1, h2⟩
              constructor
              · have : 0 < (m' : ℝ)⁻¹ * x := by linarith
                exact (mul_pos_iff_of_pos_left (inv_pos.mpr hm'_pos)).mp this
              · have hsplit : 2 * Real.pi * ((ξ.1 + 1 : ℕ) : ℝ) / (m' : ℝ) =
                    (m' : ℝ)⁻¹ * (2 * Real.pi) + 2 * Real.pi * (ξ.1 : ℝ) / (m' : ℝ) := by
                  push_cast; ring
                have : (m' : ℝ)⁻¹ * x ≤ (m' : ℝ)⁻¹ * (2 * Real.pi) := by linarith
                exact le_of_mul_le_mul_left this (inv_pos.mpr hm'_pos)
          by_cases hx : x ∈ Set.Ioc (0 : ℝ) (2 * Real.pi)
          · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.mp hx), harg]
          · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hmem.mpr hx)]
        rw [hfun_eq]; exact hscale
      exact hon.smul_measure ENNReal.ofReal_ne_top
    exact (hmp.integrable_comp_emb (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding).mpr hμ1
  refine ⟨hint_ξ, ?_⟩
  rw [integral_finsetSum Finset.univ (fun ξ _ => hint_ξ ξ)]
  have hterm : ∀ ξ : Fin m',
      (∫ β : Fin 1 → ℝ, g (mode1D m' (β 0) ξ) ∂(torusProbMeasure 1)) =
      (m' : ℝ) * (2 * Real.pi)⁻¹ * ∫ t in pts ξ.1..pts (ξ.1 + 1), g t := by
    intro ξ
    rw [torusProbMeasure_one_integral (fun x => g (mode1D m' x ξ))]
    have heq : (fun x : ℝ => g (mode1D m' x ξ)) =
        fun x => g ((m' : ℝ)⁻¹ * x + 2 * Real.pi * (ξ.1 : ℝ) / (m' : ℝ)) := by
      ext x; unfold mode1D; congr 1; ring
    rw [heq]
    have hchg := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 2 * Real.pi)
      (c := (m' : ℝ)⁻¹) (d := 2 * Real.pi * (ξ.1 : ℝ) / (m' : ℝ)) g (inv_ne_zero hm'_pos.ne')
    have ha : (m' : ℝ)⁻¹ * 0 + 2 * Real.pi * (ξ.1 : ℝ) / (m' : ℝ) = pts ξ.1 := by
      dsimp only [pts]; ring
    have hb : (m' : ℝ)⁻¹ * (2 * Real.pi) + 2 * Real.pi * (ξ.1 : ℝ) / (m' : ℝ) = pts (ξ.1 + 1) := by
      dsimp only [pts]; push_cast; ring
    rw [hchg, ha, hb, smul_eq_mul, inv_inv]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun k => ∫ t in pts k..pts (k + 1), g t) m']
  have hsum_adj : (∑ k ∈ Finset.range m', ∫ t in pts k..pts (k + 1), g t) =
      ∫ t in pts 0..pts m', g t := by
    refine intervalIntegral.sum_integral_adjacent_intervals fun k hk => ?_
    have hk_lt : k < m' := hk
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (hpts_mono k)).mpr (hg_vol.mono_set (hsub ⟨k, hk_lt⟩))
  rw [hsum_adj]
  have hpts0 : pts 0 = 0 := by simp [pts]
  have hptsm : pts m' = 2 * Real.pi := by
    dsimp only [pts]; field_simp [hm'_pos.ne']
  rw [hpts0, hptsm, torusProbMeasure_one_integral g]
  ring

private lemma integral_log_max_le_ronkin_add_tail1D {b : ℕ} (H : Symbol 1 b) (E : ℂ)
    {C_tail β_exp : ℝ} (hC : 0 < C_tail) (hβ : 0 < β_exp)
    (htail : ∀ (u : Fin 1 → ℝ) (s : ℝ), 0 < s → s ≤ 1 →
      torusProbMeasure 1 {θ : Fin 1 → ℝ | ‖charPolySymbol H E u θ‖ < s} ≤
        ENNReal.ofReal (C_tail * s ^ β_exp))
    (hint : ∀ u : Fin 1 → ℝ,
      Integrable (fun θ => Real.log ‖charPolySymbol H E u θ‖) (torusProbMeasure 1))
    (u : ℝ) {s₀ : ℝ} (hs₀_pos : 0 < s₀) (hs₀_le : s₀ ≤ 1) :
    let uu : Fin 1 → ℝ := fun _ => u
    Integrable (fun θ => Real.log (max s₀ ‖charPolySymbol H E uu θ‖)) (torusProbMeasure 1) ∧
    (∫ θ, Real.log (max s₀ ‖charPolySymbol H E uu θ‖) ∂(torusProbMeasure 1)) ≤
      ronkinReal H E uu + (C_tail * (2 : ℝ) ^ β_exp / (1 - ((2 : ℝ) ^ β_exp)⁻¹)) * s₀ ^ β_exp := by
  intro uu
  have : IsProbabilityMeasure (torusProbMeasure 1) := torusProbMeasure_isProbability 1
  have hcont : Continuous (fun θ : Fin 1 → ℝ => charPolySymbol H E uu θ) := by
    unfold charPolySymbol evalSymbolExp
    fun_prop
  have hcont_log : Continuous (fun θ : Fin 1 → ℝ => Real.log (max s₀ ‖charPolySymbol H E uu θ‖)) := by
    refine Continuous.log (continuous_const.max hcont.norm) fun θ =>
      ne_of_gt (lt_of_lt_of_le hs₀_pos (le_max_left _ _))
  have hint_max : Integrable (fun θ => Real.log (max s₀ ‖charPolySymbol H E uu θ‖)) (torusProbMeasure 1) := by
    have hK : IsCompact (Set.univ.pi fun _ : Fin 1 => Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcont_log.continuousOn
    refine Integrable.of_bound hcont_log.aestronglyMeasurable B ?_
    have hae_mem : ∀ᵐ θ : Fin 1 → ℝ ∂(torusProbMeasure 1),
        θ ∈ Set.univ.pi fun _ : Fin 1 => Set.Icc (0 : ℝ) (2 * Real.pi) := by
      have hI : torusProbMeasure 1 (Set.univ.pi fun _ : Fin 1 => Set.Ioc (0 : ℝ) (2 * Real.pi)) = 1 := by
        have hpi : torusProbMeasure 1 = Measure.pi (fun _ : Fin 1 => torusOneMeas1D) := rfl
        rw [hpi, Measure.pi_pi, Fin.prod_univ_one]
        unfold torusOneMeas1D
        rw [Measure.smul_apply, Measure.restrict_apply_self, Real.volume_Ioc, sub_zero, smul_eq_mul,
          ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹),
          inv_mul_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0), ENNReal.ofReal_one]
      have hcompl : torusProbMeasure 1 (Set.univ.pi fun _ : Fin 1 => Set.Ioc (0 : ℝ) (2 * Real.pi))ᶜ = 0 := by
        rw [measure_compl (MeasurableSet.univ_pi fun _ => measurableSet_Ioc) (measure_ne_top _ _),
          measure_univ, hI, tsub_self]
      have hae_ioc : ∀ᵐ θ ∂(torusProbMeasure 1),
          θ ∈ Set.univ.pi fun _ : Fin 1 => Set.Ioc (0 : ℝ) (2 * Real.pi) := by
        rwa [ae_iff]
      filter_upwards [hae_ioc] with θ hθ i _
      exact Set.Ioc_subset_Icc_self (hθ i trivial)
    filter_upwards [hae_mem] with θ hθ
    exact hB θ hθ
  refine ⟨hint_max, ?_⟩
  have hzero_meas : torusProbMeasure 1 {θ | charPolySymbol H E uu θ = 0} = 0 := by
    apply le_antisymm _ zero_le
    by_contra hgt
    push Not at hgt
    set δ := (torusProbMeasure 1 {θ | charPolySymbol H E uu θ = 0}).toReal
    have hδ_pos : 0 < δ := ENNReal.toReal_pos (ne_of_gt hgt) (measure_ne_top _ _)
    have h2β_gt1 : (1 : ℝ) < (2 : ℝ) ^ β_exp := Real.one_lt_rpow one_lt_two hβ
    have htend : Tendsto (fun k : ℕ => C_tail * (((2 : ℝ) ^ β_exp)⁻¹) ^ k) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ h2β_gt1)).const_mul C_tail
    obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hδ_pos)).exists
    set s : ℝ := ((2 : ℝ) ^ k)⁻¹
    have hs_pos : 0 < s := by positivity
    have hs_le1 : s ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
    have hle : torusProbMeasure 1 {θ | charPolySymbol H E uu θ = 0} ≤ ENNReal.ofReal (C_tail * s ^ β_exp) := by
      refine (measure_mono fun θ hθ => ?_).trans (htail uu s hs_pos hs_le1)
      change ‖charPolySymbol H E uu θ‖ < s
      rw [hθ, norm_zero]; exact hs_pos
    have hpow : s ^ β_exp = (((2 : ℝ) ^ β_exp)⁻¹) ^ k := by
      dsimp only [s]
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_comm, Real.rpow_mul (by positivity), Real.rpow_natCast, inv_pow]
    rw [hpow] at hle
    have hδ_le : δ ≤ C_tail * (((2 : ℝ) ^ β_exp)⁻¹) ^ k := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    linarith
  set diff : (Fin 1 → ℝ) → ℝ :=
    fun θ => Real.log (max s₀ ‖charPolySymbol H E uu θ‖) - Real.log ‖charPolySymbol H E uu θ‖
  have hdiff_int : Integrable diff (torusProbMeasure 1) := hint_max.sub (hint uu)
  suffices hdiff_le : (∫ θ, diff θ ∂(torusProbMeasure 1)) ≤
      (C_tail * (2 : ℝ) ^ β_exp / (1 - ((2 : ℝ) ^ β_exp)⁻¹)) * s₀ ^ β_exp by
    have hsub_eq : (∫ θ, diff θ ∂(torusProbMeasure 1)) =
        (∫ θ, Real.log (max s₀ ‖charPolySymbol H E uu θ‖) ∂(torusProbMeasure 1)) - ronkinReal H E uu := by
      unfold ronkinReal
      exact integral_sub hint_max (hint uu)
    linarith
  -- Bound diff by dyadic sum via lintegral_tsum
  have h2β_gt1 : (1 : ℝ) < (2 : ℝ) ^ β_exp := Real.one_lt_rpow one_lt_two hβ
  have hr_lt1 : ((2 : ℝ) ^ β_exp)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2β_gt1
  have hr_nn : (0 : ℝ) ≤ ((2 : ℝ) ^ β_exp)⁻¹ := by positivity
  let A : ℕ → Set (Fin 1 → ℝ) := fun k => {θ | ‖charPolySymbol H E uu θ‖ < s₀ / (2 : ℝ) ^ k}
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k =>
    measurableSet_lt hcont.measurable.norm measurable_const
  have hA_tail : ∀ k, torusProbMeasure 1 (A k) ≤
      ENNReal.ofReal (C_tail * s₀ ^ β_exp * (((2 : ℝ) ^ β_exp)⁻¹) ^ k) := by
    intro k
    have hs_pos : 0 < s₀ / (2 : ℝ) ^ k := by positivity
    have hs_le1 : s₀ / (2 : ℝ) ^ k ≤ 1 := by
      calc s₀ / (2 : ℝ) ^ k ≤ s₀ / 1 := div_le_div_of_nonneg_left hs₀_pos.le zero_lt_one (one_le_pow₀ one_le_two)
        _ = s₀ := div_one _
        _ ≤ 1 := hs₀_le
    have hle := htail uu (s₀ / (2 : ℝ) ^ k) hs_pos hs_le1
    have hpow : (s₀ / (2 : ℝ) ^ k) ^ β_exp = s₀ ^ β_exp * (((2 : ℝ) ^ β_exp)⁻¹) ^ k := by
      rw [Real.div_rpow hs₀_pos.le (by positivity), div_eq_mul_inv, inv_pow,
        ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm (k : ℝ) β_exp,
        Real.rpow_mul (by positivity), Real.rpow_natCast]
    rw [hpow] at hle
    simpa [mul_assoc] using hle
  have hdiff_nn : ∀ᵐ θ ∂(torusProbMeasure 1), 0 ≤ diff θ := by
    have hae_nz : ∀ᵐ θ ∂(torusProbMeasure 1), charPolySymbol H E uu θ ≠ 0 := by
      rw [ae_iff]; simpa using hzero_meas
    filter_upwards [hae_nz] with θ hnz
    have hpos : 0 < ‖charPolySymbol H E uu θ‖ := norm_pos_iff.mpr hnz
    exact sub_nonneg.mpr (Real.log_le_log hpos (le_max_right _ _))
  have hpw_enn : ∀ᵐ θ ∂(torusProbMeasure 1),
      ENNReal.ofReal (diff θ) ≤ ∑' k : ℕ, (A k).indicator (1 : (Fin 1 → ℝ) → ℝ≥0∞) θ := by
    have hae_nz : ∀ᵐ θ ∂(torusProbMeasure 1), charPolySymbol H E uu θ ≠ 0 := by
      rw [ae_iff]; simpa using hzero_meas
    filter_upwards [hae_nz] with θ hnz
    have hnorm_pos : 0 < ‖charPolySymbol H E uu θ‖ := norm_pos_iff.mpr hnz
    by_cases hge : s₀ ≤ ‖charPolySymbol H E uu θ‖
    · have h0 : diff θ = 0 := by dsimp only [diff]; rw [max_eq_right hge, sub_self]
      rw [h0, ENNReal.ofReal_zero]; exact bot_le
    · push Not at hge
      have hdiff_eq : diff θ = Real.log (s₀ / ‖charPolySymbol H E uu θ‖) := by
        dsimp only [diff]
        rw [max_eq_left hge.le, Real.log_div hs₀_pos.ne' hnorm_pos.ne']
      rw [hdiff_eq]
      set r_val : ℝ := s₀ / ‖charPolySymbol H E uu θ‖
      have hr_gt1 : 1 < r_val := (one_lt_div hnorm_pos).mpr hge
      obtain ⟨m, hm⟩ : ∃ m : ℕ, r_val ≤ (2 : ℝ) ^ (m + 1) ∧ (2 : ℝ) ^ m < r_val := by
        let S_m := {n : ℕ | r_val ≤ (2 : ℝ) ^ n}
        have hS_ne : S_m.Nonempty := by
          obtain ⟨n, hn⟩ := exists_nat_gt r_val
          refine ⟨n, hn.le.trans ?_⟩
          have h2n : (n : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
          simpa using h2n
        let n0 := Nat.find hS_ne
        have hn0_spec : r_val ≤ (2 : ℝ) ^ n0 := Nat.find_spec hS_ne
        have hn0_pos : 0 < n0 := by
          by_contra h0
          have : n0 = 0 := by omega
          rw [this, pow_zero] at hn0_spec; linarith
        refine ⟨n0 - 1, ?_, ?_⟩
        · have : n0 - 1 + 1 = n0 := by omega
          rw [this]; exact hn0_spec
        · exact not_le.mp (Nat.find_min hS_ne (show n0 - 1 < n0 by omega))
      have hlog2_lt1 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hlog_le : Real.log r_val ≤ ((m + 1 : ℕ) : ℝ) := by
        have h1 := Real.log_le_log (by linarith) hm.1
        rw [Real.log_pow] at h1
        have h2 : ((m + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((m + 1 : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hlog2_lt1 (Nat.cast_nonneg _)
        linarith
      have hmem : ∀ k ∈ Finset.range (m + 1), θ ∈ A k := by
        intro k hk
        rw [Finset.mem_range] at hk
        change ‖charPolySymbol H E uu θ‖ < s₀ / (2 : ℝ) ^ k
        rw [lt_div_iff₀ (by positivity)]
        have h2k : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ one_le_two (by omega)
        have : (2 : ℝ) ^ m * ‖charPolySymbol H E uu θ‖ < s₀ := (lt_div_iff₀ hnorm_pos).mp hm.2
        nlinarith
      calc ENNReal.ofReal (Real.log r_val)
          ≤ ENNReal.ofReal ((m + 1 : ℕ) : ℝ) := ENNReal.ofReal_le_ofReal hlog_le
        _ = ((m + 1 : ℕ) : ℝ≥0∞) := ENNReal.ofReal_natCast (m + 1)
        _ = ∑ _k ∈ Finset.range (m + 1), (1 : ℝ≥0∞) := by simp
        _ ≤ ∑ k ∈ Finset.range (m + 1), (A k).indicator (1 : (Fin 1 → ℝ) → ℝ≥0∞) θ :=
            Finset.sum_le_sum fun k hk => by rw [Set.indicator_of_mem (hmem k hk), Pi.one_apply]
        _ ≤ ∑' k : ℕ, (A k).indicator (1 : (Fin 1 → ℝ) → ℝ≥0∞) θ := ENNReal.sum_le_tsum _
  have hlint : (∫⁻ θ, ENNReal.ofReal (diff θ) ∂(torusProbMeasure 1)) ≤
      ENNReal.ofReal ((C_tail * (2 : ℝ) ^ β_exp / (1 - ((2 : ℝ) ^ β_exp)⁻¹)) * s₀ ^ β_exp) := by
    calc (∫⁻ θ, ENNReal.ofReal (diff θ) ∂(torusProbMeasure 1))
        ≤ ∫⁻ θ, (∑' k : ℕ, (A k).indicator (1 : (Fin 1 → ℝ) → ℝ≥0∞) θ) ∂(torusProbMeasure 1) :=
          lintegral_mono_ae hpw_enn
      _ = ∑' k : ℕ, ∫⁻ θ, (A k).indicator (1 : (Fin 1 → ℝ) → ℝ≥0∞) θ ∂(torusProbMeasure 1) :=
          lintegral_tsum fun k => (measurable_const.indicator (hA_meas k)).aemeasurable
      _ = ∑' k : ℕ, torusProbMeasure 1 (A k) := by
          congr 1; ext k; rw [lintegral_indicator_one (hA_meas k)]
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (C_tail * s₀ ^ β_exp * (((2 : ℝ) ^ β_exp)⁻¹) ^ k) :=
          ENNReal.tsum_le_tsum hA_tail
      _ = ENNReal.ofReal (∑' k : ℕ, C_tail * s₀ ^ β_exp * (((2 : ℝ) ^ β_exp)⁻¹) ^ k) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
            ((summable_geometric_of_lt_one hr_nn hr_lt1).mul_left _)]
      _ ≤ ENNReal.ofReal ((C_tail * (2 : ℝ) ^ β_exp / (1 - ((2 : ℝ) ^ β_exp)⁻¹)) * s₀ ^ β_exp) := by
          apply ENNReal.ofReal_le_ofReal
          rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt1]
          have hden_pos : 0 < 1 - ((2 : ℝ) ^ β_exp)⁻¹ := sub_pos.mpr hr_lt1
          rw [div_eq_mul_inv]
          have h1 : C_tail * s₀ ^ β_exp ≤ C_tail * (2 : ℝ) ^ β_exp * s₀ ^ β_exp := by
            have : 0 ≤ C_tail * s₀ ^ β_exp := by positivity
            nlinarith
          have := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hden_pos.le)
          linarith
  have heq_lint : ENNReal.ofReal (∫ θ, diff θ ∂(torusProbMeasure 1)) =
      ∫⁻ θ, ENNReal.ofReal (diff θ) ∂(torusProbMeasure 1) :=
    ofReal_integral_eq_lintegral_ofReal hdiff_int hdiff_nn
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (heq_lint ▸ hlint)
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hdiff_nn),
    ENNReal.toReal_ofReal (by have : 0 < 1 - ((2 : ℝ) ^ β_exp)⁻¹ := sub_pos.mpr hr_lt1; positivity)] at htr
  exact htr

private def symbolBaseConst1D {b : ℕ} (H : Symbol 1 b) (E : ℂ) : ℝ :=
  1 + ‖E‖ + ∑ k ∈ H.support, ∑ γ₁ : Fin b, ∑ γ₂ : Fin b, ‖H k γ₁ γ₂‖

private def symbolOpBound1D {b : ℕ} (H : Symbol 1 b) (E : ℂ) (V_u : ℝ) : ℝ :=
  symbolBaseConst1D H E * Real.exp ((symbolRange H : ℝ) * V_u)

private lemma one_le_symbolBaseConst1D {b : ℕ} (H : Symbol 1 b) (E : ℂ) :
    1 ≤ symbolBaseConst1D H E := by
  unfold symbolBaseConst1D
  have h1 : 0 ≤ ∑ k ∈ H.support, ∑ γ₁ : Fin b, ∑ γ₂ : Fin b, ‖H k γ₁ γ₂‖ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  linarith [norm_nonneg E]

private lemma one_le_symbolOpBound1D {b : ℕ} (H : Symbol 1 b) (E : ℂ) {V_u : ℝ} (hV : 0 ≤ V_u) :
    1 ≤ symbolOpBound1D H E V_u := by
  unfold symbolOpBound1D
  have h1 := one_le_symbolBaseConst1D H E
  have h2 : 1 ≤ Real.exp ((symbolRange H : ℝ) * V_u) :=
    Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hV)
  nlinarith

private lemma support_coord_lt_symbolRange1D {b : ℕ} (H : Symbol 1 b) {k : Fin 1 → ℤ}
    (hk : k ∈ H.support) : (k 0).natAbs < symbolRange H := by
  unfold symbolRange
  have h1 : (k 0).natAbs ≤ Finset.univ.sup (fun j : Fin 1 => (k j).natAbs) :=
    Finset.le_sup (f := fun j : Fin 1 => (k j).natAbs) (Finset.mem_univ (0 : Fin 1))
  have h2 : Finset.univ.sup (fun j : Fin 1 => (k j).natAbs) ≤
      H.support.sup (fun k' => Finset.univ.sup (fun j : Fin 1 => (k' j).natAbs)) :=
    Finset.le_sup (f := fun k' => Finset.univ.sup (fun j : Fin 1 => (k' j).natAbs)) hk
  omega

private lemma ringMatrix1D_row_col_sum_le {b : ℕ} (H : Symbol 1 b) (E : ℂ)
    {m' : ℕ} (hm' : 0 < m') (u α : ℝ) {V_u : ℝ} (hu : |u| ≤ V_u) :
    (∀ p : Fin m' × Fin b, ∑ q : Fin m' × Fin b, ‖ringMatrix1D H E m' u α p q‖ ≤ symbolOpBound1D H E V_u) ∧
    (∀ q : Fin m' × Fin b, ∑ p : Fin m' × Fin b, ‖ringMatrix1D H E m' u α p q‖ ≤ symbolOpBound1D H E V_u) := by
  have hV_nn : 0 ≤ V_u := le_trans (abs_nonneg u) hu
  have hm'_pos_z : (0 : ℤ) < (m' : ℤ) := by exact_mod_cast hm'
  have hexp_le : ∀ k ∈ H.support, ∀ wrap : ℤ,
      ‖Complex.exp (((k 0 : ℤ) : ℂ) * (u : ℂ) + Complex.I * ((wrap : ℤ) : ℂ) * (α : ℂ))‖ ≤
        Real.exp ((symbolRange H : ℝ) * V_u) := by
    intro k hk wrap
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre : (((k 0 : ℤ) : ℂ) * (u : ℂ) + Complex.I * ((wrap : ℤ) : ℂ) * (α : ℂ)).re =
        (k 0 : ℝ) * u := by
      simp [Complex.add_re, Complex.mul_re]
    rw [hre]
    have hk_abs : |(k 0 : ℝ)| ≤ (symbolRange H : ℝ) := by
      have := support_coord_lt_symbolRange1D H hk
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast this.le
    calc (k 0 : ℝ) * u ≤ |(k 0 : ℝ) * u| := le_abs_self _
      _ = |(k 0 : ℝ)| * |u| := abs_mul _ _
      _ ≤ (symbolRange H : ℝ) * V_u := mul_le_mul hk_abs hu (abs_nonneg u) (Nat.cast_nonneg _)
  have h1_le_exp : 1 ≤ Real.exp ((symbolRange H : ℝ) * V_u) :=
    Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hV_nn)
  have hrow_aux : ∀ p : Fin m' × Fin b,
      ∑ q : Fin m' × Fin b, ‖ringMatrix1D H E m' u α p q‖ ≤ symbolOpBound1D H E V_u := by
    intro ⟨x, γ₁⟩
    calc ∑ q : Fin m' × Fin b, ‖ringMatrix1D H E m' u α (x, γ₁) q‖
        ≤ ∑ q : Fin m' × Fin b,
            ((∑ k ∈ H.support,
              if (((x : ℤ) - (q.1 : ℤ) - k 0) : ℤ) % (m' : ℤ) = 0 then
                Real.exp ((symbolRange H : ℝ) * V_u) * ‖H k γ₁ q.2‖
              else 0) + (if (x, γ₁) = q then ‖E‖ else 0)) := by
          refine Finset.sum_le_sum fun q _ => ?_
          unfold ringMatrix1D; simp only [Matrix.of_apply]
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
            split_ifs
            · rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (hexp_le k hk _) (norm_nonneg _)
            · simp
          · split_ifs <;> simp
      _ = (∑ k ∈ H.support, ∑ γ₂ : Fin b, ∑ y : Fin m',
            if (((x : ℤ) - (y : ℤ) - k 0) : ℤ) % (m' : ℤ) = 0 then
              Real.exp ((symbolRange H : ℝ) * V_u) * ‖H k γ₁ γ₂‖
            else 0) + ‖E‖ := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
          simp only [Finset.mem_univ, ↓reduceIte]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Fintype.sum_prod_type_right]
      _ ≤ (∑ k ∈ H.support, ∑ γ₂ : Fin b, Real.exp ((symbolRange H : ℝ) * V_u) * ‖H k γ₁ γ₂‖) + ‖E‖ := by
          refine add_le_add (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun γ₂ _ => ?_) le_rfl
          have huniq : ∀ y₁ y₂ : Fin m',
              (((x : ℤ) - (y₁ : ℤ) - k 0) : ℤ) % (m' : ℤ) = 0 →
              (((x : ℤ) - (y₂ : ℤ) - k 0) : ℤ) % (m' : ℤ) = 0 → y₁ = y₂ := by
            intro y₁ y₂ h1 h2
            have hd : (m' : ℤ) ∣ ((y₂ : ℤ) - (y₁ : ℤ)) := by
              have hsub : (y₂ : ℤ) - (y₁ : ℤ) = ((x : ℤ) - (y₁ : ℤ) - k 0) - ((x : ℤ) - (y₂ : ℤ) - k 0) := by ring
              rw [hsub]; exact dvd_sub (Int.dvd_of_emod_eq_zero h1) (Int.dvd_of_emod_eq_zero h2)
            rcases hd with ⟨q, hq⟩
            have hlt : |(y₂ : ℤ) - (y₁ : ℤ)| < (m' : ℤ) := by rw [abs_lt]; constructor <;> omega
            have hq0 : q = 0 := by
              by_contra hqne
              have : 1 ≤ |q| := Int.one_le_abs hqne
              have : (m' : ℤ) ≤ |(m' : ℤ) * q| := by
                rw [abs_mul, abs_of_pos hm'_pos_z]; nlinarith
              rw [← hq] at this; omega
            rw [hq0, mul_zero] at hq
            exact Fin.ext (by omega)
          by_cases hex : ∃ y0 : Fin m', (((x : ℤ) - (y0 : ℤ) - k 0) : ℤ) % (m' : ℤ) = 0
          · rcases hex with ⟨y0, hy0⟩
            have hite : ∀ y : Fin m',
                (if (((x : ℤ) - (y : ℤ) - k 0) : ℤ) % (m' : ℤ) = 0 then
                  Real.exp ((symbolRange H : ℝ) * V_u) * ‖H k γ₁ γ₂‖
                else 0) =
                if y = y0 then Real.exp ((symbolRange H : ℝ) * V_u) * ‖H k γ₁ γ₂‖ else 0 := by
              intro y
              by_cases hy : y = y0
              · subst hy; simp only [hy0, ↓reduceIte]
              · have hne : ¬ ((((x : ℤ) - (y : ℤ) - k 0) : ℤ) % (m' : ℤ) = 0) :=
                  fun h => hy (huniq y y0 h hy0)
                simp only [hy, hne, ↓reduceIte]
            simp_rw [hite]
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; exact le_rfl
          · push Not at hex
            simp only [hex, ↓reduceIte, Finset.sum_const_zero]
            positivity
      _ ≤ symbolOpBound1D H E V_u := by
          unfold symbolOpBound1D symbolBaseConst1D
          have hsub : (∑ k ∈ H.support, ∑ γ₂ : Fin b, ‖H k γ₁ γ₂‖) ≤
              ∑ k ∈ H.support, ∑ γ₁' : Fin b, ∑ γ₂ : Fin b, ‖H k γ₁' γ₂‖ :=
            Finset.sum_le_sum fun k _ =>
              Finset.single_le_sum (f := fun γ₁' => ∑ γ₂ : Fin b, ‖H k γ₁' γ₂‖)
                (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ γ₁)
          have hfact : (∑ k ∈ H.support, ∑ γ₂ : Fin b, Real.exp ((symbolRange H : ℝ) * V_u) * ‖H k γ₁ γ₂‖) =
              Real.exp ((symbolRange H : ℝ) * V_u) * ∑ k ∈ H.support, ∑ γ₂ : Fin b, ‖H k γ₁ γ₂‖ := by
            simp_rw [← Finset.mul_sum]
          rw [hfact]
          nlinarith [norm_nonneg E, Real.exp_pos ((symbolRange H : ℝ) * V_u)]
  have hcol_aux : ∀ q : Fin m' × Fin b,
      ∑ p : Fin m' × Fin b, ‖ringMatrix1D H E m' u α p q‖ ≤ symbolOpBound1D H E V_u := by
    intro ⟨y, γ₂⟩
    calc ∑ p : Fin m' × Fin b, ‖ringMatrix1D H E m' u α p (y, γ₂)‖
        ≤ ∑ p : Fin m' × Fin b,
            ((∑ k ∈ H.support,
              if (((p.1 : ℤ) - (y : ℤ) - k 0) : ℤ) % (m' : ℤ) = 0 then
                Real.exp ((symbolRange H : ℝ) * V_u) * ‖H k p.2 γ₂‖
              else 0) + (if p = (y, γ₂) then ‖E‖ else 0)) := by
          refine Finset.sum_le_sum fun p _ => ?_
          unfold ringMatrix1D; simp only [Matrix.of_apply]
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
            split_ifs
            · rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (hexp_le k hk _) (norm_nonneg _)
            · simp
          · split_ifs <;> simp
      _ = (∑ k ∈ H.support, ∑ γ₁ : Fin b, ∑ x : Fin m',
            if (((x : ℤ) - (y : ℤ) - k 0) : ℤ) % (m' : ℤ) = 0 then
              Real.exp ((symbolRange H : ℝ) * V_u) * ‖H k γ₁ γ₂‖
            else 0) + ‖E‖ := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Fintype.sum_prod_type_right]
      _ ≤ (∑ k ∈ H.support, ∑ γ₁ : Fin b, Real.exp ((symbolRange H : ℝ) * V_u) * ‖H k γ₁ γ₂‖) + ‖E‖ := by
          refine add_le_add (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun γ₁ _ => ?_) le_rfl
          have huniq : ∀ x₁ x₂ : Fin m',
              (((x₁ : ℤ) - (y : ℤ) - k 0) : ℤ) % (m' : ℤ) = 0 →
              (((x₂ : ℤ) - (y : ℤ) - k 0) : ℤ) % (m' : ℤ) = 0 → x₁ = x₂ := by
            intro x₁ x₂ h1 h2
            have hd : (m' : ℤ) ∣ ((x₁ : ℤ) - (x₂ : ℤ)) := by
              have hsub : (x₁ : ℤ) - (x₂ : ℤ) = ((x₁ : ℤ) - (y : ℤ) - k 0) - ((x₂ : ℤ) - (y : ℤ) - k 0) := by ring
              rw [hsub]; exact dvd_sub (Int.dvd_of_emod_eq_zero h1) (Int.dvd_of_emod_eq_zero h2)
            rcases hd with ⟨q, hq⟩
            have hlt : |(x₁ : ℤ) - (x₂ : ℤ)| < (m' : ℤ) := by rw [abs_lt]; constructor <;> omega
            have hq0 : q = 0 := by
              by_contra hqne
              have : 1 ≤ |q| := Int.one_le_abs hqne
              have : (m' : ℤ) ≤ |(m' : ℤ) * q| := by
                rw [abs_mul, abs_of_pos hm'_pos_z]; nlinarith
              rw [← hq] at this; omega
            rw [hq0, mul_zero] at hq
            exact Fin.ext (by omega)
          by_cases hex : ∃ x0 : Fin m', (((x0 : ℤ) - (y : ℤ) - k 0) : ℤ) % (m' : ℤ) = 0
          · rcases hex with ⟨x0, hx0⟩
            have hite : ∀ x : Fin m',
                (if (((x : ℤ) - (y : ℤ) - k 0) : ℤ) % (m' : ℤ) = 0 then
                  Real.exp ((symbolRange H : ℝ) * V_u) * ‖H k γ₁ γ₂‖
                else 0) =
                if x = x0 then Real.exp ((symbolRange H : ℝ) * V_u) * ‖H k γ₁ γ₂‖ else 0 := by
              intro x
              by_cases hx : x = x0
              · subst hx; simp only [hx0, ↓reduceIte]
              · have hne : ¬ ((((x : ℤ) - (y : ℤ) - k 0) : ℤ) % (m' : ℤ) = 0) :=
                  fun h => hx (huniq x x0 h hx0)
                simp only [hx, hne, ↓reduceIte]
            simp_rw [hite]
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; exact le_rfl
          · push Not at hex
            simp only [hex, ↓reduceIte, Finset.sum_const_zero]
            positivity
      _ ≤ symbolOpBound1D H E V_u := by
          unfold symbolOpBound1D symbolBaseConst1D
          have hsub : (∑ k ∈ H.support, ∑ γ₁ : Fin b, ‖H k γ₁ γ₂‖) ≤
              ∑ k ∈ H.support, ∑ γ₁ : Fin b, ∑ γ₂' : Fin b, ‖H k γ₁ γ₂'‖ :=
            Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun γ₁ _ =>
              Finset.single_le_sum (f := fun γ₂' => ‖H k γ₁ γ₂'‖)
                (fun _ _ => norm_nonneg _) (Finset.mem_univ γ₂)
          have hfact : (∑ k ∈ H.support, ∑ γ₁ : Fin b, Real.exp ((symbolRange H : ℝ) * V_u) * ‖H k γ₁ γ₂‖) =
              Real.exp ((symbolRange H : ℝ) * V_u) * ∑ k ∈ H.support, ∑ γ₁ : Fin b, ‖H k γ₁ γ₂‖ := by
            simp_rw [← Finset.mul_sum]
          rw [hfact]
          nlinarith [norm_nonneg E, Real.exp_pos ((symbolRange H : ℝ) * V_u)]
  exact ⟨hrow_aux, hcol_aux⟩

private lemma evalSymbolExp_singularValues_le1D {b : ℕ} (H : Symbol 1 b) (E : ℂ)
    (u θ : ℝ) {V_u : ℝ} (hu : |u| ≤ V_u) :
    ∀ l : ℕ, (Matrix.toEuclideanLin
      (evalSymbolExp H (fun _ => u) (fun _ => θ) - E • (1 : Matrix (Fin b) (Fin b) ℂ))).singularValues l ≤
        symbolOpBound1D H E V_u := by
  have hV_nn : 0 ≤ V_u := le_trans (abs_nonneg u) hu
  have hM_nn : 0 ≤ symbolOpBound1D H E V_u := (one_le_symbolOpBound1D H E hV_nn).trans' zero_le_one
  have hexp_le : ∀ k ∈ H.support,
      ‖Complex.exp (∑ j : Fin 1, ((k j : ℤ) : ℂ) * ((u : ℂ) + Complex.I * (θ : ℂ)))‖ ≤
        Real.exp ((symbolRange H : ℝ) * V_u) := by
    intro k hk
    rw [Fin.sum_univ_one, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre : (((k 0 : ℤ) : ℂ) * ((u : ℂ) + Complex.I * (θ : ℂ))).re = (k 0 : ℝ) * u := by
      simp [Complex.mul_re, Complex.add_re]
    rw [hre]
    have hk_abs : |(k 0 : ℝ)| ≤ (symbolRange H : ℝ) := by
      have := support_coord_lt_symbolRange1D H hk
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast this.le
    calc (k 0 : ℝ) * u ≤ |(k 0 : ℝ) * u| := le_abs_self _
      _ = |(k 0 : ℝ)| * |u| := abs_mul _ _
      _ ≤ (symbolRange H : ℝ) * V_u := mul_le_mul hk_abs hu (abs_nonneg u) (Nat.cast_nonneg _)
  have h1_le_exp : 1 ≤ Real.exp ((symbolRange H : ℝ) * V_u) :=
    Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hV_nn)
  refine singularValues_le_of_row_col_sum1D _ hM_nn (fun γ₁ => ?_) (fun γ₂ => ?_)
  · calc ∑ γ₂ : Fin b, ‖(evalSymbolExp H (fun _ => u) (fun _ => θ) - E • (1 : Matrix (Fin b) (Fin b) ℂ)) γ₁ γ₂‖
        ≤ ∑ γ₂ : Fin b, ((∑ k ∈ H.support, Real.exp ((symbolRange H : ℝ) * V_u) * ‖H k γ₁ γ₂‖) +
            (if γ₁ = γ₂ then ‖E‖ else 0)) := by
          refine Finset.sum_le_sum fun γ₂ _ => ?_
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
            evalSymbolExp, Matrix.sum_apply]
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hexp_le k hk) (norm_nonneg _)
          · split_ifs <;> simp
      _ = Real.exp ((symbolRange H : ℝ) * V_u) * (∑ k ∈ H.support, ∑ γ₂ : Fin b, ‖H k γ₁ γ₂‖) + ‖E‖ := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
          simp only [Finset.mem_univ, ↓reduceIte]
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum]
      _ ≤ symbolOpBound1D H E V_u := by
          unfold symbolOpBound1D symbolBaseConst1D
          have hsub : (∑ k ∈ H.support, ∑ γ₂ : Fin b, ‖H k γ₁ γ₂‖) ≤
              ∑ k ∈ H.support, ∑ γ₁' : Fin b, ∑ γ₂ : Fin b, ‖H k γ₁' γ₂‖ :=
            Finset.sum_le_sum fun k _ =>
              Finset.single_le_sum (f := fun γ₁' => ∑ γ₂ : Fin b, ‖H k γ₁' γ₂‖)
                (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ γ₁)
          nlinarith [norm_nonneg E, Real.exp_pos ((symbolRange H : ℝ) * V_u)]
  · calc ∑ γ₁ : Fin b, ‖(evalSymbolExp H (fun _ => u) (fun _ => θ) - E • (1 : Matrix (Fin b) (Fin b) ℂ)) γ₁ γ₂‖
        ≤ ∑ γ₁ : Fin b, ((∑ k ∈ H.support, Real.exp ((symbolRange H : ℝ) * V_u) * ‖H k γ₁ γ₂‖) +
            (if γ₁ = γ₂ then ‖E‖ else 0)) := by
          refine Finset.sum_le_sum fun γ₁ _ => ?_
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
            evalSymbolExp, Matrix.sum_apply]
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hexp_le k hk) (norm_nonneg _)
          · split_ifs <;> simp
      _ = Real.exp ((symbolRange H : ℝ) * V_u) * (∑ k ∈ H.support, ∑ γ₁ : Fin b, ‖H k γ₁ γ₂‖) + ‖E‖ := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum]
      _ ≤ symbolOpBound1D H E V_u := by
          unfold symbolOpBound1D symbolBaseConst1D
          have hsub : (∑ k ∈ H.support, ∑ γ₁ : Fin b, ‖H k γ₁ γ₂‖) ≤
              ∑ k ∈ H.support, ∑ γ₁ : Fin b, ∑ γ₂' : Fin b, ‖H k γ₁ γ₂'‖ :=
            Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun γ₁ _ =>
              Finset.single_le_sum (f := fun γ₂' => ‖H k γ₁ γ₂'‖)
                (fun _ _ => norm_nonneg _) (Finset.mem_univ γ₂)
          nlinarith [norm_nonneg E, Real.exp_pos ((symbolRange H : ℝ) * V_u)]

private lemma exists_twist1D_clipLog_le {b : ℕ} (hb : 1 ≤ b) (H : Symbol 1 b) (E : ℂ)
    {m' : ℕ} (hm' : 0 < m')
    {C_tail β_exp : ℝ} (hC : 0 < C_tail) (hβ : 0 < β_exp)
    (htail : ∀ (u : Fin 1 → ℝ) (s : ℝ), 0 < s → s ≤ 1 →
      torusProbMeasure 1 {θ : Fin 1 → ℝ | ‖charPolySymbol H E u θ‖ < s} ≤
        ENNReal.ofReal (C_tail * s ^ β_exp))
    (hint : ∀ u : Fin 1 → ℝ,
      Integrable (fun θ => Real.log ‖charPolySymbol H E u θ‖) (torusProbMeasure 1))
    (u : ℝ) {V_u Q : ℝ} (hu : |u| ≤ V_u) (hQ : 0 ≤ Q)
    (hs₀_le : (symbolOpBound1D H E V_u) ^ (b - 1) * Real.exp (-Q) ≤ 1) :
    ∃ α : ℝ,
      (∑ j ∈ Finset.range (Fintype.card (Fin m' × Fin b)),
        clipLog Q ((Matrix.toEuclideanLin (ringMatrix1D H E m' u α)).singularValues j)) ≤
        (m' : ℝ) * (ronkinReal H E (fun _ => u) +
          (C_tail * (2 : ℝ) ^ β_exp / (1 - ((2 : ℝ) ^ β_exp)⁻¹)) *
            ((symbolOpBound1D H E V_u) ^ (b - 1) * Real.exp (-Q)) ^ β_exp) := by
  have : IsProbabilityMeasure (torusProbMeasure 1) := torusProbMeasure_isProbability 1
  have hV_nn : 0 ≤ V_u := le_trans (abs_nonneg u) hu
  set M_op := symbolOpBound1D H E V_u
  have hM : 1 ≤ M_op := one_le_symbolOpBound1D H E hV_nn
  set s₀ : ℝ := M_op ^ (b - 1) * Real.exp (-Q)
  have hs₀_pos : 0 < s₀ := by positivity
  obtain ⟨hint_max, hint_bound⟩ :=
    integral_log_max_le_ronkin_add_tail1D H E hC hβ htail hint u hs₀_pos hs₀_le
  set g : ℝ → ℝ := fun θ => Real.log (max s₀ ‖charPolySymbol H E (fun _ => u) (fun _ => θ)‖)
  have hg_eq : (fun θ : Fin 1 → ℝ => g (θ 0)) =
      fun θ : Fin 1 → ℝ => Real.log (max s₀ ‖charPolySymbol H E (fun _ => u) θ‖) := by
    ext θ
    have hθ : (fun _ : Fin 1 => θ 0) = θ := funext fun i => by rw [Subsingleton.elim i 0]
    simp only [g, hθ]
  have hg_int : Integrable (fun θ : Fin 1 → ℝ => g (θ 0)) (torusProbMeasure 1) := by
    rw [hg_eq]; exact hint_max
  obtain ⟨hint_ξ, havg⟩ := integral_sum_mode1D hm' hg_int
  set F : (Fin 1 → ℝ) → ℝ := fun β => ∑ ξ : Fin m', g (mode1D m' (β 0) ξ)
  have hint_F : Integrable F (torusProbMeasure 1) := integrable_finsetSum Finset.univ fun ξ _ => hint_ξ ξ
  have hex_β : ∃ β : Fin 1 → ℝ, F β ≤ ∫ β', F β' ∂(torusProbMeasure 1) := by
    by_contra hall
    push Not at hall
    set μ_mean : ℝ := ∫ β', F β' ∂(torusProbMeasure 1)
    have hint_diff : Integrable (fun β => F β - μ_mean) (torusProbMeasure 1) :=
      hint_F.sub (integrable_const μ_mean)
    have hint_zero : ∫ β, (F β - μ_mean) ∂(torusProbMeasure 1) = 0 := by
      rw [integral_sub hint_F (integrable_const μ_mean), integral_const, probReal_univ, one_smul, sub_self]
    have hae_nn : 0 ≤ᵐ[torusProbMeasure 1] (fun β => F β - μ_mean) :=
      Eventually.of_forall fun β => (sub_pos.mpr (hall β)).le
    have hae_eq0 : (fun β => F β - μ_mean) =ᵐ[torusProbMeasure 1] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hae_nn hint_diff).mp hint_zero
    have hae_false : ∀ᵐ _β ∂(torusProbMeasure 1), False := by
      filter_upwards [hae_eq0] with β hβ0
      exact ne_of_gt (sub_pos.mpr (hall β)) hβ0
    rw [ae_iff] at hae_false
    simp only [not_false_eq_true, Set.ofPred_true, measure_univ] at hae_false
    exact one_ne_zero hae_false
  obtain ⟨β, hβ_le⟩ := hex_β
  refine ⟨-(β 0), ?_⟩
  rw [ringMatrix1D_clipLog_sum_eq H E hm' u (β 0) Q]
  calc (∑ ξ : Fin m', ∑ l ∈ Finset.range b,
          clipLog Q ((Matrix.toEuclideanLin
            (evalSymbolExp H (fun _ => u) (fun _ => mode1D m' (β 0) ξ) -
              E • (1 : Matrix (Fin b) (Fin b) ℂ))).singularValues l))
      ≤ F β := Finset.sum_le_sum fun ξ _ =>
          sum_clipLog_le_log_max_det1D hb _ hQ hM (evalSymbolExp_singularValues_le1D H E u _ hu)
    _ ≤ ∫ β', F β' ∂(torusProbMeasure 1) := hβ_le
    _ = (m' : ℝ) * ∫ θ, Real.log (max s₀ ‖charPolySymbol H E (fun _ => u) θ‖) ∂(torusProbMeasure 1) := by
          rw [havg, hg_eq]
    _ ≤ (m' : ℝ) * (ronkinReal H E (fun _ => u) +
          (C_tail * (2 : ℝ) ^ β_exp / (1 - ((2 : ℝ) ^ β_exp)⁻¹)) * s₀ ^ β_exp) :=
          mul_le_mul_of_nonneg_left hint_bound (Nat.cast_nonneg _)

private lemma exists_twist1D_det_ge {b : ℕ} (H : Symbol 1 b) (E : ℂ)
    {m' : ℕ} (hm' : 0 < m')
    {C_tail β_exp : ℝ} (hC : 0 < C_tail) (hβ : 0 < β_exp)
    (htail : ∀ (u : Fin 1 → ℝ) (s : ℝ), 0 < s → s ≤ 1 →
      torusProbMeasure 1 {θ : Fin 1 → ℝ | ‖charPolySymbol H E u θ‖ < s} ≤
        ENNReal.ofReal (C_tail * s ^ β_exp))
    (hint : ∀ u : Fin 1 → ℝ,
      Integrable (fun θ => Real.log ‖charPolySymbol H E u θ‖) (torusProbMeasure 1))
    (u : ℝ) :
    ∃ α : ℝ,
      (ringMatrix1D H E m' u α).det ≠ 0 ∧
      (m' : ℝ) * ronkinReal H E (fun _ => u) ≤ Real.log ‖(ringMatrix1D H E m' u α).det‖ := by
  have : IsProbabilityMeasure (torusProbMeasure 1) := torusProbMeasure_isProbability 1
  set uu : Fin 1 → ℝ := fun _ => u
  have hzero_meas : torusProbMeasure 1 {θ | charPolySymbol H E uu θ = 0} = 0 := by
    apply le_antisymm _ zero_le
    by_contra hgt
    push Not at hgt
    set δ := (torusProbMeasure 1 {θ | charPolySymbol H E uu θ = 0}).toReal
    have hδ_pos : 0 < δ := ENNReal.toReal_pos (ne_of_gt hgt) (measure_ne_top _ _)
    have h2β_gt1 : (1 : ℝ) < (2 : ℝ) ^ β_exp := Real.one_lt_rpow one_lt_two hβ
    have htend : Tendsto (fun k : ℕ => C_tail * (((2 : ℝ) ^ β_exp)⁻¹) ^ k) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ h2β_gt1)).const_mul C_tail
    obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hδ_pos)).exists
    set s : ℝ := ((2 : ℝ) ^ k)⁻¹
    have hs_pos : 0 < s := by positivity
    have hs_le1 : s ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
    have hle : torusProbMeasure 1 {θ | charPolySymbol H E uu θ = 0} ≤ ENNReal.ofReal (C_tail * s ^ β_exp) := by
      refine (measure_mono fun θ hθ => ?_).trans (htail uu s hs_pos hs_le1)
      change ‖charPolySymbol H E uu θ‖ < s
      rw [hθ, norm_zero]; exact hs_pos
    have hpow : s ^ β_exp = (((2 : ℝ) ^ β_exp)⁻¹) ^ k := by
      dsimp only [s]
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_comm, Real.rpow_mul (by positivity), Real.rpow_natCast, inv_pow]
    rw [hpow] at hle
    have hδ_le : δ ≤ C_tail * (((2 : ℝ) ^ β_exp)⁻¹) ^ k := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    linarith
  set g : ℝ → ℝ := fun θ => Real.log ‖charPolySymbol H E uu (fun _ => θ)‖
  have hg_eq : (fun θ : Fin 1 → ℝ => g (θ 0)) = fun θ => Real.log ‖charPolySymbol H E uu θ‖ := by
    ext θ
    have hθ : (fun _ : Fin 1 => θ 0) = θ := funext fun i => by rw [Subsingleton.elim i 0]
    simp only [g, hθ]
  have hg_int : Integrable (fun θ : Fin 1 → ℝ => g (θ 0)) (torusProbMeasure 1) := by
    rw [hg_eq]; exact hint uu
  obtain ⟨hint_ξ, havg⟩ := integral_sum_mode1D hm' hg_int
  set F : (Fin 1 → ℝ) → ℝ := fun β => ∑ ξ : Fin m', g (mode1D m' (β 0) ξ)
  have hint_F : Integrable F (torusProbMeasure 1) := integrable_finsetSum Finset.univ fun ξ _ => hint_ξ ξ
  have hmean : ∫ β, F β ∂(torusProbMeasure 1) = (m' : ℝ) * ronkinReal H E uu := by
    rw [havg, hg_eq]; rfl
  -- Also a.e. β has all factors nonzero
  have hae_nz_all : ∀ᵐ β : Fin 1 → ℝ ∂(torusProbMeasure 1),
      ∀ ξ : Fin m', charPolySymbol H E uu (fun _ => mode1D m' (β 0) ξ) ≠ 0 := by
    rw [ae_all_iff]
    intro ξ
    have hmeas0 : torusProbMeasure 1 {β : Fin 1 → ℝ | charPolySymbol H E uu (fun _ => mode1D m' (β 0) ξ) = 0} = 0 := by
      -- Compare indicator integral via integral_sum_mode1D
      set ind0 : ℝ → ℝ := fun θ => if charPolySymbol H E uu (fun _ => θ) = 0 then 1 else 0
      have hcont : Continuous (fun θ : Fin 1 → ℝ => charPolySymbol H E uu θ) := by
        unfold charPolySymbol evalSymbolExp; fun_prop
      have hset_meas : MeasurableSet {θ : Fin 1 → ℝ | charPolySymbol H E uu θ = 0} :=
        isClosed_eq hcont continuous_const |>.measurableSet
      have hind_eq : (fun θ : Fin 1 → ℝ => ind0 (θ 0)) =
          Set.indicator {θ : Fin 1 → ℝ | charPolySymbol H E uu θ = 0} (1 : (Fin 1 → ℝ) → ℝ) := by
        ext θ
        have hθ : (fun _ : Fin 1 => θ 0) = θ := funext fun i => by rw [Subsingleton.elim i 0]
        simp [ind0, Set.indicator, hθ]
      have hind_int : Integrable (fun θ : Fin 1 → ℝ => ind0 (θ 0)) (torusProbMeasure 1) := by
        rw [hind_eq]; exact (integrable_const (1 : ℝ)).indicator hset_meas
      obtain ⟨hint_i, havg_i⟩ := integral_sum_mode1D hm' hind_int
      have htot0 : ∫ β : Fin 1 → ℝ, (∑ ξ' : Fin m', ind0 (mode1D m' (β 0) ξ')) ∂(torusProbMeasure 1) = 0 := by
        rw [havg_i, hind_eq, integral_indicator_one hset_meas, Measure.real_def, hzero_meas]
        simp
      have hle_tot : ∫ β : Fin 1 → ℝ, ind0 (mode1D m' (β 0) ξ) ∂(torusProbMeasure 1) ≤ 0 := by
        rw [← htot0]
        refine integral_mono (hint_i ξ) (integrable_finsetSum Finset.univ fun ξ' _ => hint_i ξ') fun β => ?_
        exact Finset.single_le_sum (f := fun ξ' => ind0 (mode1D m' (β 0) ξ'))
          (fun ξ' _ => by simp only [ind0]; split_ifs <;> norm_num) (Finset.mem_univ ξ)
      have hset_ξ : MeasurableSet {β : Fin 1 → ℝ | charPolySymbol H E uu (fun _ => mode1D m' (β 0) ξ) = 0} := by
        have hc : Continuous (fun β : Fin 1 → ℝ => charPolySymbol H E uu (fun _ => mode1D m' (β 0) ξ)) :=
          hcont.comp (continuous_pi fun _ => ((continuous_apply 0).add continuous_const).div_const _)
        exact (isClosed_eq hc continuous_const).measurableSet
      have hrew : (fun β : Fin 1 → ℝ => ind0 (mode1D m' (β 0) ξ)) =
          Set.indicator {β : Fin 1 → ℝ | charPolySymbol H E uu (fun _ => mode1D m' (β 0) ξ) = 0}
            (1 : (Fin 1 → ℝ) → ℝ) := by
        ext β; simp [ind0, Set.indicator]
      rw [hrew, integral_indicator_one hset_ξ, Measure.real_def] at hle_tot
      exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hle_tot ENNReal.toReal_nonneg) |>.resolve_right
        (measure_ne_top _ _)
    rw [ae_iff]; simpa using hmeas0
  have hex_β : ∃ β : Fin 1 → ℝ,
      (∀ ξ : Fin m', charPolySymbol H E uu (fun _ => mode1D m' (β 0) ξ) ≠ 0) ∧
      (m' : ℝ) * ronkinReal H E uu ≤ F β := by
    by_contra hall
    push Not at hall
    have hae_lt : ∀ᵐ β ∂(torusProbMeasure 1), F β < (m' : ℝ) * ronkinReal H E uu := by
      filter_upwards [hae_nz_all] with β hβ
      exact hall β hβ
    have hint_diff : Integrable (fun β => (m' : ℝ) * ronkinReal H E uu - F β) (torusProbMeasure 1) :=
      (integrable_const _).sub hint_F
    have hint_zero : ∫ β, ((m' : ℝ) * ronkinReal H E uu - F β) ∂(torusProbMeasure 1) = 0 := by
      rw [integral_sub (integrable_const _) hint_F, integral_const, probReal_univ, one_smul, hmean, sub_self]
    have hae_nn : 0 ≤ᵐ[torusProbMeasure 1] (fun β => (m' : ℝ) * ronkinReal H E uu - F β) := by
      filter_upwards [hae_lt] with β hβ
      exact (sub_pos.mpr hβ).le
    have hae_eq0 := (integral_eq_zero_iff_of_nonneg_ae hae_nn hint_diff).mp hint_zero
    have hae_false : ∀ᵐ _β ∂(torusProbMeasure 1), False := by
      filter_upwards [hae_lt, hae_eq0] with β hlt h0
      exact ne_of_gt (sub_pos.mpr hlt) h0
    rw [ae_iff] at hae_false
    simp only [not_false_eq_true, Set.ofPred_true, measure_univ] at hae_false
    exact one_ne_zero hae_false
  obtain ⟨β, hβ_nz, hβ_ge⟩ := hex_β
  refine ⟨-(β 0), ?_, ?_⟩
  · rw [ringMatrix1D_det_eq_prod H E hm' u (β 0)]
    exact Finset.prod_ne_zero_iff.mpr fun ξ _ => hβ_nz ξ
  · rw [ringMatrix1D_det_eq_prod H E hm' u (β 0), norm_prod,
      Real.log_prod fun ξ _ => norm_ne_zero_iff.mpr (hβ_nz ξ)]
    exact hβ_ge

/-! ## Section 3: 1D Single-Ring Local Volume Upper Bound & 1D Torus Cutting Lower Bound -/

private lemma rank_le_bad_rows_add_cols {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (BR BC : Finset ι)
    (hzero : ∀ i j, i ∉ BR → j ∉ BC → M i j = 0) :
    M.rank ≤ BR.card + BC.card := by
  let M1 : Matrix ι ι ℂ := Matrix.of fun i j => if i ∈ BR then M i j else 0
  let M2 : Matrix ι ι ℂ := Matrix.of fun i j => if i ∈ BR then 0 else M i j
  have hsplit : M = M1 + M2 := by
    ext i j; simp only [Matrix.add_apply, M1, M2, Matrix.of_apply]; split_ifs <;> ring
  have hrank_add : M.rank ≤ M1.rank + M2.rank := by
    unfold Matrix.rank
    rw [hsplit, Matrix.mulVecLin_add]
    have hsup : LinearMap.range (M1.mulVecLin + M2.mulVecLin) ≤
        LinearMap.range M1.mulVecLin ⊔ LinearMap.range M2.mulVecLin := by
      rintro v ⟨x, rfl⟩
      exact Submodule.add_mem_sup (LinearMap.mem_range_self _ x) (LinearMap.mem_range_self _ x)
    have hfin := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range M1.mulVecLin) (LinearMap.range M2.mulVecLin)
    have hle := Submodule.finrank_mono hsup
    omega
  have hrank1 : M1.rank ≤ BR.card := by
    unfold Matrix.rank
    let f1 : {i // i ∈ BR} → (ι → ℂ) := fun i => Pi.single i.1 (1 : ℂ)
    let S : Submodule ℂ (ι → ℂ) := Submodule.span ℂ (Set.range f1)
    have hrange_le : LinearMap.range M1.mulVecLin ≤ S := by
      rintro v ⟨x, rfl⟩
      have hv : M1.mulVecLin x = ∑ i : {i // i ∈ BR}, (M1 *ᵥ x) i.1 • f1 i := by
        ext k
        simp only [Matrix.mulVecLin_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f1, Pi.single_apply]
        by_cases hk : k ∈ BR
        · rw [Finset.sum_eq_single ⟨k, hk⟩]
          · simp
          · intro b _ hne
            have hne' : k ≠ b.1 := fun h => hne (Subtype.ext h.symm)
            simp [hne']
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · rw [Finset.sum_eq_zero]
          · simp only [Matrix.mulVec, dotProduct, M1, Matrix.of_apply, hk, ↓reduceIte, zero_mul,
              Finset.sum_const_zero]
          · intro b _
            have hne : k ≠ b.1 := fun h => hk (h.symm ▸ b.2)
            simp [hne]
      rw [hv]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    calc Module.finrank ℂ (LinearMap.range M1.mulVecLin)
        ≤ Module.finrank ℂ S := Submodule.finrank_mono hrange_le
      _ ≤ (Set.range f1).toFinset.card := finrank_span_le_card _
      _ ≤ Fintype.card {i // i ∈ BR} := by
          rw [Set.toFinset_range]; exact Finset.card_image_le
      _ = BR.card := Fintype.card_coe BR
  have hrank2 : M2.rank ≤ BC.card := by
    unfold Matrix.rank
    let f2 : {j // j ∈ BC} → (ι → ℂ) := fun j i => M2 i j.1
    let S : Submodule ℂ (ι → ℂ) := Submodule.span ℂ (Set.range f2)
    have hrange_le : LinearMap.range M2.mulVecLin ≤ S := by
      rintro v ⟨x, rfl⟩
      have hv : M2.mulVecLin x = ∑ j : {j // j ∈ BC}, x j.1 • f2 j := by
        ext i
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, f2]
        calc ∑ j : ι, M2 i j * x j
            = ∑ j : ι, if j ∈ BC then M2 i j * x j else 0 := by
                refine Finset.sum_congr rfl fun j _ => ?_
                by_cases hj : j ∈ BC
                · simp [hj]
                · simp only [hj, ↓reduceIte, M2, Matrix.of_apply]
                  split_ifs with hi
                  · simp
                  · rw [hzero i j hi hj, zero_mul]
          _ = ∑ j ∈ BC, M2 i j * x j := by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          _ = ∑ j : {j // j ∈ BC}, M2 i j.1 * x j.1 := by
                rw [← Finset.sum_attach BC (fun j => M2 i j * x j)]
                rfl
          _ = ∑ j : {j // j ∈ BC}, x j.1 * M2 i j.1 :=
                Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hv]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    calc Module.finrank ℂ (LinearMap.range M2.mulVecLin)
        ≤ Module.finrank ℂ S := Submodule.finrank_mono hrange_le
      _ ≤ (Set.range f2).toFinset.card := finrank_span_le_card _
      _ ≤ Fintype.card {j // j ∈ BC} := by
          rw [Set.toFinset_range]; exact Finset.card_image_le
      _ = BC.card := Fintype.card_coe BC
  omega

private def paddedMat1D {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (retR retC : Finset ι)
    (eRem : {p // p ∈ Finset.univ \ retR} ≃ {q // q ∈ Finset.univ \ retC}) :
    Matrix ι ι ℂ :=
  Matrix.of fun p q =>
    if hp : p ∈ retR then
      if _hq : q ∈ retC then M p q else 0
    else if hq : q ∈ Finset.univ \ retC then
      if eRem ⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp⟩⟩ = ⟨q, hq⟩ then 1 else 0
    else 0

/-- Determinant norm of a matrix padded by an identity bijection on the complement of `retR × retC`. -/
private lemma padded_submatrix_det_norm_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (M : Matrix ι ι ℂ) (retR retC : Finset ι)
    (eR : Fin k ≃ {p // p ∈ retR}) (eC : Fin k ≃ {q // q ∈ retC})
    (eRem : {p // p ∈ Finset.univ \ retR} ≃ {q // q ∈ Finset.univ \ retC}) :
    ‖(paddedMat1D M retR retC eRem).det‖ =
      ‖(M.submatrix (fun i => (eR i).1) (fun j => (eC j).1)).det‖ := by
  set B_mat := paddedMat1D M retR retC eRem
  let eTotR : Fin k ⊕ {p // p ∈ Finset.univ \ retR} ≃ ι :=
    { toFun := Sum.elim (fun i => (eR i).1) (fun p => p.1)
      invFun := fun p =>
        if hp : p ∈ retR then Sum.inl (eR.symm ⟨p, hp⟩)
        else Sum.inr ⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp⟩⟩
      left_inv := fun s => by
        cases s with
        | inl i => simp [(eR i).2]
        | inr p =>
          have hp : p.1 ∉ retR := (Finset.mem_sdiff.mp p.2).2
          simp [hp]
      right_inv := fun p => by
        by_cases hp : p ∈ retR <;> simp [hp] }
  let eTotC : Fin k ⊕ {p // p ∈ Finset.univ \ retR} ≃ ι :=
    { toFun := Sum.elim (fun j => (eC j).1) (fun p => (eRem p).1)
      invFun := fun q =>
        if hq : q ∈ retC then Sum.inl (eC.symm ⟨q, hq⟩)
        else Sum.inr (eRem.symm ⟨q, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hq⟩⟩)
      left_inv := fun s => by
        cases s with
        | inl j => simp [(eC j).2]
        | inr p =>
          have hq : (eRem p).1 ∉ retC := (Finset.mem_sdiff.mp (eRem p).2).2
          simp [hq]
      right_inv := fun q => by
        by_cases hq : q ∈ retC <;> simp [hq] }
  have hsub_eq : B_mat.submatrix eTotR eTotC =
      Matrix.fromBlocks (M.submatrix (fun i => (eR i).1) (fun j => (eC j).1)) 0 0 1 := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp [eTotR, eTotC, B_mat, paddedMat1D, (eR i).2, (eC j).2]
      | inr q =>
        have hq_not : (eRem q).1 ∉ retC := (Finset.mem_sdiff.mp (eRem q).2).2
        simp [eTotR, eTotC, B_mat, paddedMat1D, (eR i).2, hq_not]
    | inr p =>
      cases y with
      | inl j =>
        have hp_not : p.1 ∉ retR := (Finset.mem_sdiff.mp p.2).2
        simp [eTotR, eTotC, B_mat, paddedMat1D, hp_not]
      | inr q =>
        have hp_not : p.1 ∉ retR := (Finset.mem_sdiff.mp p.2).2
        have hq_mem : (eRem q).1 ∈ Finset.univ \ retC := (eRem q).2
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.one_apply,
          eTotR, eTotC, Equiv.coe_fn_mk, Sum.elim_inr, B_mat, paddedMat1D, Matrix.of_apply,
          hp_not, hq_mem, ↓reduceDIte]
        have heq : (eRem ⟨p.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp_not⟩⟩ = ⟨(eRem q).1, hq_mem⟩) ↔ p = q := by
          have h1 : (⟨p.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp_not⟩⟩ : {x // x ∈ Finset.univ \ retR}) = p :=
            Subtype.ext rfl
          have h2 : (⟨(eRem q).1, hq_mem⟩ : {x // x ∈ Finset.univ \ retC}) = eRem q := Subtype.ext rfl
          rw [h1, h2]
          exact eRem.injective.eq_iff
        simp [heq]
  have hperm : ‖(B_mat.submatrix eTotR eTotC).det‖ = ‖B_mat.det‖ := by
    let π : Equiv.Perm ι := eTotR.symm.trans eTotC
    have h1 : B_mat.submatrix eTotR eTotC =
        Matrix.reindex eTotR.symm eTotR.symm (B_mat.submatrix id π) := by
      ext x y; simp [π]
    rw [h1, Matrix.det_reindex_self, Matrix.det_permute', norm_mul]
    have hsign : ‖((Equiv.Perm.sign π : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
    rw [hsign, one_mul]
  rw [← hperm, hsub_eq, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

private lemma det_submatrix_cast {ι : Type*} {m n : ℕ} (h : m = n)
    (M : Matrix ι ι ℂ) (r c : Fin n → ι) :
    (M.submatrix (fun i : Fin m => r (Equiv.cast (congrArg Fin h) i))
      (fun j : Fin m => c (Equiv.cast (congrArg Fin h) j))).det =
      (M.submatrix r c).det := by
  subst h; rfl

/-- Exact entrywise agreement of `ringMatrix1D` on `{0, ..., n - 1}` with the tilted clean matrix
when `n + symbolRange H ≤ m'`. -/
private lemma ringMatrix1D_entry_eq_subTilt {b : ℕ} (H : Symbol 1 b) (E : ℂ)
    (a0 b0 : ℝ) (cl cr : Bool) (L : ℕ) (u α : ℝ)
    {n m' : ℕ} (hm' : n + symbolRange H ≤ m')
    (o1 o2 : Orbital (intervalCells a0 b0 cl cr L) b)
    (p1 p2 : Fin m')
    (hp1 : (p1 : ℤ) = o1.1.1 0 - lo1D a0 cl L) (hp1_lt : (p1 : ℕ) < n)
    (hp2 : (p2 : ℤ) = o2.1.1 0 - lo1D a0 cl L) (hp2_lt : (p2 : ℕ) < n) :
    ringMatrix1D H E m' u α (p1, o1.2) (p2, o2.2) =
      Complex.exp (((((o1.1.1 0 - lo1D a0 cl L : ℤ) : ℝ) * u -
        ((o2.1.1 0 - lo1D a0 cl L : ℤ) : ℝ) * u : ℝ) : ℂ)) *
        (cleanMatrix H (intervalCells a0 b0 cl cr L) -
          E • (1 : Matrix (Orbital (intervalCells a0 b0 cl cr L) b)
            (Orbital (intervalCells a0 b0 cl cr L) b) ℂ)) o1 o2 := by
  have hrH_pos : 1 ≤ symbolRange H := by unfold symbolRange; omega
  have hm'_pos : 0 < m' := by omega
  have hdiag_eq : ((p1, o1.2) = (p2, o2.2)) ↔ (o1 = o2) := by
    constructor
    · intro h
      have h1 : p1 = p2 := (Prod.mk.inj h).1
      have h2 : o1.2 = o2.2 := (Prod.mk.inj h).2
      apply Prod.ext
      · apply Subtype.ext; ext j; rw [Subsingleton.elim j 0]
        have : (p1 : ℤ) = (p2 : ℤ) := congrArg (fun x : Fin m' => (x : ℤ)) h1
        omega
      · exact h2
    · intro h
      have h2 : o1.2 = o2.2 := congrArg Prod.snd h
      have h1 : p1 = p2 := Fin.ext (by
        have h0 : o1.1.1 0 = o2.1.1 0 := congrArg (fun o => o.1.1 0) h
        omega)
      exact Prod.ext h1 h2
  unfold ringMatrix1D cleanMatrix
  simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hsum_eq :
      (∑ k ∈ H.support,
        if (((p1 : ℤ) - (p2 : ℤ) - k 0) : ℤ) % (m' : ℤ) = 0 then
          let wrap : ℤ := ((p1 : ℤ) - (p2 : ℤ) - k 0) / (m' : ℤ)
          Complex.exp (((k 0 : ℤ) : ℂ) * (u : ℂ) + Complex.I * ((wrap : ℤ) : ℂ) * (α : ℂ)) * H k o1.2 o2.2
        else 0) =
      Complex.exp (((((o1.1.1 0 - lo1D a0 cl L : ℤ) : ℝ) * u -
        ((o2.1.1 0 - lo1D a0 cl L : ℤ) : ℝ) * u : ℝ) : ℂ)) * H (o1.1.1 - o2.1.1) o1.2 o2.2 := by
    have hterm : ∀ k ∈ H.support,
        (if (((p1 : ℤ) - (p2 : ℤ) - k 0) : ℤ) % (m' : ℤ) = 0 then
          let wrap : ℤ := ((p1 : ℤ) - (p2 : ℤ) - k 0) / (m' : ℤ)
          Complex.exp (((k 0 : ℤ) : ℂ) * (u : ℂ) + Complex.I * ((wrap : ℤ) : ℂ) * (α : ℂ)) * H k o1.2 o2.2
        else 0) =
        if k = o1.1.1 - o2.1.1 then
          Complex.exp (((((o1.1.1 0 - lo1D a0 cl L : ℤ) : ℝ) * u -
            ((o2.1.1 0 - lo1D a0 cl L : ℤ) : ℝ) * u : ℝ) : ℂ)) * H k o1.2 o2.2
        else 0 := by
      intro k hk
      have hk_lt : (k 0).natAbs < symbolRange H := support_coord_lt_symbolRange1D H hk
      have hk_abs : -(symbolRange H : ℤ) < k 0 ∧ k 0 < (symbolRange H : ℤ) := by omega
      have habs_lt : |((p1 : ℤ) - (p2 : ℤ) - k 0)| < (m' : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      have hmod0 : (((p1 : ℤ) - (p2 : ℤ) - k 0) : ℤ) % (m' : ℤ) = 0 ↔ k = o1.1.1 - o2.1.1 := by
        constructor
        · intro h0
          rcases Int.dvd_of_emod_eq_zero h0 with ⟨q, hq⟩
          have hq0 : q = 0 := by
            by_contra hqne
            have : 1 ≤ |q| := Int.one_le_abs hqne
            have : (m' : ℤ) ≤ |(m' : ℤ) * q| := by
              rw [abs_mul, abs_of_pos (by exact_mod_cast hm'_pos : (0 : ℤ) < (m' : ℤ))]; nlinarith
            rw [← hq] at this; omega
          rw [hq0, mul_zero] at hq
          ext j; rw [Subsingleton.elim j 0]; simp only [Pi.sub_apply]; omega
        · intro hkeq
          have h0 : (p1 : ℤ) - (p2 : ℤ) - k 0 = 0 := by rw [hkeq, Pi.sub_apply]; omega
          rw [h0]; simp
      by_cases hkeq : k = o1.1.1 - o2.1.1
      · have hm0 : ((p1 : ℤ) - (p2 : ℤ) - k 0) % (m' : ℤ) = 0 := hmod0.mpr hkeq
        have h0 : (p1 : ℤ) - (p2 : ℤ) - k 0 = 0 := by rw [hkeq, Pi.sub_apply]; omega
        rw [ite_eq_left_iff.mpr (fun h => absurd hm0 h), ite_eq_left_iff.mpr (fun h => absurd hkeq h)]
        dsimp only
        rw [h0, Int.zero_ediv]
        simp only [Int.cast_zero, mul_zero, zero_mul, add_zero]
        congr 2; rw [hkeq, Pi.sub_apply]; push_cast; ring
      · have hnot : ¬ (((p1 : ℤ) - (p2 : ℤ) - k 0) : ℤ) % (m' : ℤ) = 0 :=
          fun h => hkeq (hmod0.mp h)
        simp only [hnot, hkeq, ↓reduceIte]
    rw [Finset.sum_congr rfl hterm]
    by_cases hmem : o1.1.1 - o2.1.1 ∈ H.support
    · rw [Finset.sum_ite_eq' H.support (o1.1.1 - o2.1.1)]
      simp only [hmem, ↓reduceIte]
    · rw [Finset.sum_ite_eq' H.support (o1.1.1 - o2.1.1)]
      simp only [hmem, ↓reduceIte]
      have hzero : H (o1.1.1 - o2.1.1) = 0 := Finsupp.notMem_support_iff.mp hmem
      simp [hzero]
  rw [hsum_eq]
  by_cases h12 : o1 = o2
  · have h12' : (p1, o1.2) = (p2, o2.2) := hdiag_eq.mpr h12
    simp only [h12', ↓reduceIte]
    simp only [h12, ↓reduceIte, sub_self, Complex.ofReal_zero, Complex.exp_zero]
    ring
  · have h12' : (p1, o1.2) ≠ (p2, o2.2) := fun h => h12 (hdiag_eq.mp h)
    simp only [h12', h12, ↓reduceIte, sub_zero, mul_zero]

set_option maxHeartbeats 400000 in
/-- Deterministic 1D single-ring local volume upper bound: for any `n ≥ 1`, interval `[lo, hi]`
of length `n`, any equal-size hole subsets `HR, HC ⊆ Orbital Λ b`, and any tilt `u : ℝ` with
`|u| ≤ U` (`U ≥ 1`), the tilted retained minor satisfies
`Real.log ‖D_u‖ ≤ n * ronkinReal H E (fun _ => u) + C_vol * (U + Real.log (2 * (n + 1)))`. -/
private lemma one_dim_local_volume_upper {b : ℕ} (hb : 1 ≤ b) (H : Symbol 1 b) (E : ℂ)
    {C_tail β_exp L_lip : ℝ} (hC : 0 < C_tail) (hβ : 0 < β_exp) (hL_lip : 0 ≤ L_lip)
    (htail : ∀ (u : Fin 1 → ℝ) (s : ℝ), 0 < s → s ≤ 1 →
      torusProbMeasure 1 {θ : Fin 1 → ℝ | ‖charPolySymbol H E u θ‖ < s} ≤
        ENNReal.ofReal (C_tail * s ^ β_exp))
    (hint : ∀ u : Fin 1 → ℝ,
      Integrable (fun θ => Real.log ‖charPolySymbol H E u θ‖) (torusProbMeasure 1))
    (hR_lip : ∀ u v : Fin 1 → ℝ, |ronkinReal H E v - ronkinReal H E u| ≤ L_lip * euclidNorm (v - u)) :
    ∃ C_vol : ℝ, 0 < C_vol ∧
      ∀ (a0 b0 : ℝ) (cl cr : Bool) (L : ℕ),
        let Λ := intervalCells a0 b0 cl cr L
        let rH := symbolRange H
        1 ≤ Λ.card →
        ∀ (HR HC : Finset (Orbital Λ b)) (hcard : HR.card = HC.card),
          HR.card ≤ 2 * b * rH →
          ∀ (u U : ℝ), 1 ≤ U → |u| ≤ U →
            let retR : Finset (Orbital Λ b) := Finset.univ \ HR
            let retC : Finset (Orbital Λ b) := Finset.univ \ HC
            let eR : Fin retR.card ≃ {x // x ∈ retR} := (Fintype.equivFinOfCardEq (by simp)).symm
            let eC : Fin retR.card ≃ {x // x ∈ retC} :=
              (Fintype.equivFinOfCardEq (by
                have h1 : retR.card = retC.card := by simp [retR, retC, Finset.card_sdiff, hcard]
                simp [h1])).symm
            let g : Orbital Λ b → ℝ := fun o => ((o.1.1 0 - lo1D a0 cl L : ℤ) : ℝ) * u
            let Du := (subTiltMatrix g (cleanMatrix H Λ - E • (1 : Matrix _ _ ℂ))
              (fun i => (eR i).1) (fun j => (eC j).1)).det
            Du ≠ 0 →
            Real.log ‖Du‖ ≤ (Λ.card : ℝ) * ronkinReal H E (fun _ => u) +
              C_vol * (U + Real.log (2 * ((Λ.card : ℝ) + 1))) := by
  set rH := symbolRange H
  have hrH_pos : 1 ≤ rH := by unfold rH symbolRange; omega
  set K_rank : ℕ := 2 * ((2 * rH + 2) * b + 2 * b * rH)
  set B_base : ℝ := symbolBaseConst1D H E
  have hB_ge1 : 1 ≤ B_base := one_le_symbolBaseConst1D H E
  have hlogB_nn : 0 ≤ Real.log B_base := Real.log_nonneg hB_ge1
  set C_t : ℝ := C_tail * (2 : ℝ) ^ β_exp / (1 - ((2 : ℝ) ^ β_exp)⁻¹)
  have h2β_gt1 : (1 : ℝ) < (2 : ℝ) ^ β_exp := Real.one_lt_rpow one_lt_two hβ
  have hCt_pos : 0 < C_t := by
    dsimp only [C_t]
    exact div_pos (by positivity) (sub_pos.mpr (inv_lt_one_of_one_lt₀ h2β_gt1))
  -- Choose Q(U, n) = (b - 1) * (log B_base + rH * U) + (2 / β_exp) * log(2 * (n + 1)) + 1
  -- So s₀ = M_op^(b-1) * exp(-Q) = exp(-(2/β) log(2(n+1)) - 1) ≤ (2(n+1))^(-2/β) ≤ 1
  -- And s₀^β ≤ (2(n+1))^(-2)
  set C_vol : ℝ :=
    ((2 * rH + 2 : ℕ) : ℝ) * (|ronkinReal H E 0| + L_lip) +
    C_t * ((2 * rH + 3 : ℕ) : ℝ) +
    (K_rank : ℝ) * ((b : ℝ) * (Real.log B_base + (rH : ℝ)) + 2 / β_exp + 1) + 1
  have hCvol_pos : 0 < C_vol := by
    have : 0 ≤ ((2 * rH + 2 : ℕ) : ℝ) * (|ronkinReal H E 0| + L_lip) := by positivity
    have : 0 ≤ C_t * ((2 * rH + 3 : ℕ) : ℝ) := by positivity
    have : 0 ≤ (K_rank : ℝ) * ((b : ℝ) * (Real.log B_base + (rH : ℝ)) + 2 / β_exp + 1) := by positivity
    linarith
  refine ⟨C_vol, hCvol_pos, ?_⟩
  intro a0 b0 cl cr L Λ rH' hn_pos HR HC hcard hHR_le u U hU_ge1 hu_le retR retC eR eC g Du hDu_ne
  set n := Λ.card
  set m' := n + 2 * rH + 2
  have hm'_pos : 0 < m' := by omega
  set lo := lo1D a0 cl L
  set hi := hi1D b0 cr L
  have hlo_le_hi : lo ≤ hi := by
    have hne : Λ.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨x, hx⟩
    have hxI := (mem_intervalCells_iff a0 b0 cl cr L x).mp hx
    omega
  have hn_eq : (n : ℤ) = hi + 1 - lo := intervalCells_card_exact a0 b0 cl cr L hlo_le_hi
  -- Embedding Orbital Λ b into Fin m' × Fin b
  let embSite : {x : Fin 1 → ℤ // x ∈ Λ} → Fin m' := fun x =>
    ⟨Int.toNat (x.1 0 - lo), by
      have hxI := (mem_intervalCells_iff a0 b0 cl cr L x.1).mp x.2
      omega⟩
  have hembSite_val : ∀ x : {x // x ∈ Λ}, ((embSite x : ℕ) : ℤ) = x.1 0 - lo := fun x => by
    have hxI := (mem_intervalCells_iff a0 b0 cl cr L x.1).mp x.2
    exact Int.toNat_of_nonneg (by omega)
  have hembSite_lt_n : ∀ x : {x // x ∈ Λ}, (embSite x : ℕ) < n := fun x => by
    have hxI := (mem_intervalCells_iff a0 b0 cl cr L x.1).mp x.2
    have hv := hembSite_val x
    omega
  have hembSite_inj : Function.Injective embSite := by
    intro x y hxy
    have hv : (x.1 0 - lo : ℤ) = y.1 0 - lo := by
      rw [← hembSite_val x, ← hembSite_val y, hxy]
    apply Subtype.ext; ext i; rw [Subsingleton.elim i 0]; omega
  let embOrb : Orbital Λ b → Fin m' × Fin b := fun o => (embSite o.1, o.2)
  have hembOrb_inj : Function.Injective embOrb := fun o1 o2 h =>
    Prod.ext (hembSite_inj (Prod.mk.inj h).1) (Prod.mk.inj h).2
  -- Set clipping threshold Q
  set M_op := symbolOpBound1D H E U
  have hM_ge1 : 1 ≤ M_op := one_le_symbolOpBound1D H E (by linarith)
  have hlogM : Real.log M_op = Real.log B_base + (rH : ℝ) * U := by
    have hB_pos : 0 < symbolBaseConst1D H E := lt_of_lt_of_le zero_lt_one (one_le_symbolBaseConst1D H E)
    dsimp only [M_op, symbolOpBound1D, B_base, rH]
    rw [Real.log_mul hB_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  set Q : ℝ := ((b - 1 : ℕ) : ℝ) * Real.log M_op + (2 / β_exp) * Real.log (2 * ((n : ℝ) + 1)) + 1
  have hlog2n_nn : 0 ≤ Real.log (2 * ((n : ℝ) + 1)) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    exact Real.log_nonneg (by linarith)
  have hQ_nn : 0 ≤ Q := by
    have h1 : 0 ≤ ((b - 1 : ℕ) : ℝ) * Real.log M_op := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hM_ge1)
    have h2 : 0 ≤ (2 / β_exp) * Real.log (2 * ((n : ℝ) + 1)) := by positivity
    linarith
  have hs₀_eq : M_op ^ (b - 1) * Real.exp (-Q) =
      Real.exp (-((2 / β_exp) * Real.log (2 * ((n : ℝ) + 1)) + 1)) := by
    have h1 : M_op ^ (b - 1) = Real.exp (((b - 1 : ℕ) : ℝ) * Real.log M_op) := by
      have hM_pos : 0 < M_op := lt_of_lt_of_le zero_lt_one hM_ge1
      rw [← Real.log_pow, Real.exp_log (pow_pos hM_pos _)]
    rw [h1, ← Real.exp_add]
    congr 1; dsimp only [Q]; ring
  have hs₀_le1 : M_op ^ (b - 1) * Real.exp (-Q) ≤ 1 := by
    rw [hs₀_eq]
    have hpos2 : 0 ≤ (2 / β_exp) * Real.log (2 * ((n : ℝ) + 1)) := by positivity
    exact Real.exp_le_one_iff.mpr (by linarith)
  obtain ⟨α, hα_clip⟩ :=
    exists_twist1D_clipLog_le hb H E hm'_pos hC hβ htail hint u hu_le hQ_nn hs₀_le1
  -- Construct the padded (m' * b) × (m' * b) matrix B_mat via paddedMat1D
  let retR_img : Finset (Fin m' × Fin b) := retR.image embOrb
  let retC_img : Finset (Fin m' × Fin b) := retC.image embOrb
  have hcard_R : retR_img.card = retR.card := Finset.card_image_of_injective _ hembOrb_inj
  have hcard_C : retC_img.card = retC.card := Finset.card_image_of_injective _ hembOrb_inj
  have hcard_RC : retR.card = retC.card := by simp [retR, retC, Finset.card_sdiff, hcard]
  let remR : Finset (Fin m' × Fin b) := Finset.univ \ retR_img
  let remC : Finset (Fin m' × Fin b) := Finset.univ \ retC_img
  have hcard_rem : remR.card = remC.card := by
    simp [remR, remC, Finset.card_sdiff, hcard_R, hcard_C, hcard_RC]
  let eRem : {p // p ∈ Finset.univ \ retR_img} ≃ {q // q ∈ Finset.univ \ retC_img} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe]; exact hcard_rem)
  set B_mat : Matrix (Fin m' × Fin b) (Fin m' × Fin b) ℂ :=
    paddedMat1D (ringMatrix1D H E m' u α) retR_img retC_img eRem
  -- Key agreement: on retR × retC, ringMatrix1D equals subTiltMatrix!
  have hring_eq_tilt : ∀ (i j : Fin retR.card),
      ringMatrix1D H E m' u α (embOrb (eR i).1) (embOrb (eC j).1) =
        subTiltMatrix g (cleanMatrix H Λ - E • (1 : Matrix _ _ ℂ)) (fun i => (eR i).1) (fun j => (eC j).1) i j :=
    fun i j => ringMatrix1D_entry_eq_subTilt H E a0 b0 cl cr L u α (by omega)
      (eR i).1 (eC j).1 (embSite (eR i).1.1) (embSite (eC j).1.1)
      (hembSite_val (eR i).1.1) (hembSite_lt_n (eR i).1.1)
      (hembSite_val (eC j).1.1) (hembSite_lt_n (eC j).1.1)
  -- ‖B_mat.det‖ = ‖Du‖ via padded_submatrix_det_norm_eq
  have hB_det : ‖B_mat.det‖ = ‖Du‖ := by
    let eR_img : Fin retR.card ≃ {p // p ∈ retR_img} :=
      eR.trans
        { toFun := fun o => ⟨embOrb o.1, Finset.mem_image_of_mem _ o.2⟩
          invFun := fun p =>
            ⟨(Finset.mem_image.mp p.2).choose, (Finset.mem_image.mp p.2).choose_spec.1⟩
          left_inv := fun o => Subtype.ext (hembOrb_inj (Finset.mem_image.mp (Finset.mem_image_of_mem embOrb o.2)).choose_spec.2)
          right_inv := fun p => Subtype.ext (Finset.mem_image.mp p.2).choose_spec.2 }
    let eC_img : Fin retR.card ≃ {q // q ∈ retC_img} :=
      eC.trans
        { toFun := fun o => ⟨embOrb o.1, Finset.mem_image_of_mem _ o.2⟩
          invFun := fun q =>
            ⟨(Finset.mem_image.mp q.2).choose, (Finset.mem_image.mp q.2).choose_spec.1⟩
          left_inv := fun o => Subtype.ext (hembOrb_inj (Finset.mem_image.mp (Finset.mem_image_of_mem embOrb o.2)).choose_spec.2)
          right_inv := fun q => Subtype.ext (Finset.mem_image.mp q.2).choose_spec.2 }
    have h1 := padded_submatrix_det_norm_eq (ringMatrix1D H E m' u α) retR_img retC_img eR_img eC_img eRem
    rw [show B_mat = paddedMat1D (ringMatrix1D H E m' u α) retR_img retC_img eRem from rfl, h1]
    exact congrArg (fun M : Matrix (Fin retR.card) (Fin retR.card) ℂ => ‖M.det‖)
      (Matrix.ext fun i j => hring_eq_tilt i j)
  -- Singular value bounds for ringMatrix1D and B_mat
  have hring_rc := ringMatrix1D_row_col_sum_le H E hm'_pos u α hu_le
  have hring_sv : ∀ j : ℕ, (Matrix.toEuclideanLin (ringMatrix1D H E m' u α)).singularValues j ≤ M_op :=
    singularValues_le_of_row_col_sum1D _ (by linarith) hring_rc.1 hring_rc.2
  have hB_sv : ∀ j : ℕ, (Matrix.toEuclideanLin B_mat).singularValues j ≤ M_op := by
    refine singularValues_le_of_row_col_sum1D B_mat (by linarith) (fun p => ?_) (fun q => ?_)
    · by_cases hp : p ∈ retR_img
      · refine (Finset.sum_le_sum fun q _ => ?_).trans (hring_rc.1 p)
        simp only [B_mat, paddedMat1D, Matrix.of_apply, hp, ↓reduceDIte]
        split_ifs
        · exact le_rfl
        · simp
      · have hsum1 : ∑ q : Fin m' × Fin b, ‖B_mat p q‖ = 1 := by
          set q0 := eRem ⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp⟩⟩
          rw [Finset.sum_eq_single q0.1]
          · simp only [B_mat, paddedMat1D, Matrix.of_apply, hp, q0.2, ↓reduceDIte]
            have h1 : (⟨q0.1, q0.2⟩ : {x // x ∈ Finset.univ \ retC_img}) = q0 := Subtype.ext rfl
            rw [h1]; simp [q0]
          · intro q _ hne
            simp only [B_mat, paddedMat1D, Matrix.of_apply, hp, ↓reduceDIte]
            split_ifs with hq heq
            · exfalso; exact hne (congrArg Subtype.val heq.symm)
            · simp
            · simp
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        linarith
    · by_cases hq : q ∈ retC_img
      · refine (Finset.sum_le_sum fun p _ => ?_).trans (hring_rc.2 q)
        simp only [B_mat, paddedMat1D, Matrix.of_apply, hq, ↓reduceDIte]
        have hq_not_rem : q ∉ Finset.univ \ retC_img := by simp [hq]
        simp only [hq_not_rem, ↓reduceDIte]
        split_ifs
        · exact le_rfl
        · simp
      · have hq_rem : q ∈ Finset.univ \ retC_img := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hq⟩
        have hsum1 : ∑ p : Fin m' × Fin b, ‖B_mat p q‖ = 1 := by
          set p0 := eRem.symm ⟨q, hq_rem⟩
          have hp0_not : p0.1 ∉ retR_img := (Finset.mem_sdiff.mp p0.2).2
          rw [Finset.sum_eq_single p0.1]
          · simp only [B_mat, paddedMat1D, Matrix.of_apply, hp0_not, hq_rem, ↓reduceDIte]
            have h1 : (⟨p0.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp0_not⟩⟩ : {x // x ∈ Finset.univ \ retR_img}) = p0 :=
              Subtype.ext rfl
            rw [h1, Equiv.apply_symm_apply]; simp
          · intro p _ hne
            simp only [B_mat, paddedMat1D, Matrix.of_apply, hq, hq_rem, ↓reduceDIte]
            split_ifs with hp heq
            · simp
            · exfalso
              have h1 : (⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp⟩⟩ : {x // x ∈ Finset.univ \ retR_img}) = p0 := by
                apply eRem.injective
                rw [heq]; simp [p0]
              exact hne (congrArg Subtype.val h1)
            · simp
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        linarith
  -- Rank bound: B_mat - ringMatrix1D is zero on retR_img × retC_img
  have hrank : (B_mat - ringMatrix1D H E m' u α).rank ≤ K_rank := by
    have h1 := rank_le_bad_rows_add_cols (B_mat - ringMatrix1D H E m' u α) remR remC fun p q hp hq => by
      have hp' : p ∈ retR_img := by
        by_contra hnot; exact hp (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
      have hq' : q ∈ retC_img := by
        by_contra hnot; exact hq (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
      simp [B_mat, paddedMat1D, hp', hq']
    have hrem_card : remR.card ≤ (2 * rH + 2) * b + 2 * b * rH := by
      have htot : Fintype.card (Fin m' × Fin b) = m' * b := by simp
      have hret_card : retR.card = n * b - HR.card := by
        have hU : (Finset.univ : Finset (Orbital Λ b)).card = n * b := by simp [Orbital, n]
        rw [Finset.card_sdiff, Finset.inter_eq_left.2 (Finset.subset_univ _), hU]
      have hHR_le_nb : HR.card ≤ n * b := by
        calc HR.card ≤ (Finset.univ : Finset (Orbital Λ b)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = n * b := by simp [Orbital, n]
      have hrem_eq : remR.card = m' * b - retR.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.2 (Finset.subset_univ _), Finset.card_univ, htot, hcard_R]
      have hmul : m' * b = n * b + (2 * rH + 2) * b := by dsimp only [m']; ring
      have hHR_le' : HR.card ≤ 2 * b * rH := hHR_le
      rw [hrem_eq, hret_card, hmul]
      omega
    omega
  -- Apply Weyl clipped singular-value rank perturbation!
  have hweyl := clipped_log_singularValues_rank_pert B_mat (ringMatrix1D H E m' u α)
    hrank hQ_nn hM_ge1 hB_sv hring_sv
  have hlog_le_clip : Real.log ‖Du‖ ≤
      ∑ j ∈ Finset.range (Fintype.card (Fin m' × Fin b)),
        clipLog Q ((Matrix.toEuclideanLin B_mat).singularValues j) := by
    rw [← hB_det, norm_det_eq_prod_singularValues B_mat]
    have hB_nz : B_mat.det ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hB_det; exact hDu_ne (norm_eq_zero.mp hB_det.symm)
    have hprod_ne : ∏ j ∈ Finset.range (Fintype.card (Fin m' × Fin b)),
        (Matrix.toEuclideanLin B_mat).singularValues j ≠ 0 := by
      rw [← norm_det_eq_prod_singularValues]; exact norm_ne_zero_iff.mpr hB_nz
    have hsv_pos : ∀ j ∈ Finset.range (Fintype.card (Fin m' × Fin b)),
        0 < (Matrix.toEuclideanLin B_mat).singularValues j := fun j hj =>
      lt_of_le_of_ne ((Matrix.toEuclideanLin B_mat).singularValues_nonneg j)
        (Ne.symm (Finset.prod_ne_zero_iff.mp hprod_ne j hj))
    rw [Real.log_prod fun j hj => (hsv_pos j hj).ne']
    refine Finset.sum_le_sum fun j hj => ?_
    unfold clipLog
    have hnot : ¬ (Matrix.toEuclideanLin B_mat).singularValues j ≤ 0 := not_le.mpr (hsv_pos j hj)
    simp only [hnot, ↓reduceIte]
    exact le_max_right _ _
  have hstep1 : Real.log ‖Du‖ ≤
      (m' : ℝ) * (ronkinReal H E (fun _ => u) +
        C_t * (M_op ^ (b - 1) * Real.exp (-Q)) ^ β_exp) +
      (K_rank : ℝ) * (Q + Real.log M_op) := by
    have hdiff := (le_abs_self _).trans hweyl
    linarith
  -- Bound each extra term cleanly
  have hs₀_pow_le : (M_op ^ (b - 1) * Real.exp (-Q)) ^ β_exp ≤ ((2 * ((n : ℝ) + 1)) ^ 2)⁻¹ := by
    rw [hs₀_eq, ← Real.exp_mul]
    have harg : -((2 / β_exp) * Real.log (2 * ((n : ℝ) + 1)) + 1) * β_exp ≤
        -Real.log ((2 * ((n : ℝ) + 1)) ^ 2) := by
      rw [Real.log_pow]
      have : ((2 / β_exp) * Real.log (2 * ((n : ℝ) + 1)) + 1) * β_exp =
          2 * Real.log (2 * ((n : ℝ) + 1)) + β_exp := by field_simp [hβ.ne']
      push_cast; linarith
    calc Real.exp (-((2 / β_exp) * Real.log (2 * ((n : ℝ) + 1)) + 1) * β_exp)
        ≤ Real.exp (-Real.log ((2 * ((n : ℝ) + 1)) ^ 2)) := Real.exp_le_exp.mpr harg
      _ = ((2 * ((n : ℝ) + 1)) ^ 2)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]
  have htail_term : (m' : ℝ) * (C_t * (M_op ^ (b - 1) * Real.exp (-Q)) ^ β_exp) ≤
      C_t * ((2 * rH + 3 : ℕ) : ℝ) := by
    have hm'_le : (m' : ℝ) ≤ ((2 * rH + 3 : ℕ) : ℝ) * ((n : ℝ) + 1) := by
      have hm'_cast : (m' : ℝ) = (n : ℝ) + ((2 * rH + 2 : ℕ) : ℝ) := by dsimp only [m']; push_cast; ring
      have h3_cast : ((2 * rH + 3 : ℕ) : ℝ) = ((2 * rH + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
      have hprod : (0 : ℝ) ≤ ((2 * rH + 2 : ℕ) : ℝ) * (n : ℝ) :=
        mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hmul_eq : ((2 * rH + 3 : ℕ) : ℝ) * ((n : ℝ) + 1) =
          (n : ℝ) + ((2 * rH + 2 : ℕ) : ℝ) + ((2 * rH + 2 : ℕ) : ℝ) * (n : ℝ) + 1 := by
        rw [h3_cast]; ring
      linarith only [hm'_cast, hmul_eq, hprod]
    have hinv_le : ((2 * ((n : ℝ) + 1)) ^ 2)⁻¹ ≤ ((n : ℝ) + 1)⁻¹ := by
      rw [inv_le_inv₀ (by positivity) (by positivity)]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hsq : (2 * ((n : ℝ) + 1)) ^ 2 = ((n : ℝ) + 1) * (4 * (n : ℝ) + 4) := by ring
      have hge1 : (1 : ℝ) ≤ 4 * (n : ℝ) + 4 := by linarith only [hn0]
      have := mul_le_mul_of_nonneg_left hge1 (show (0 : ℝ) ≤ (n : ℝ) + 1 by linarith only [hn0])
      linarith only [hsq, this]
    calc (m' : ℝ) * (C_t * (M_op ^ (b - 1) * Real.exp (-Q)) ^ β_exp)
        ≤ (((2 * rH + 3 : ℕ) : ℝ) * ((n : ℝ) + 1)) * (C_t * ((n : ℝ) + 1)⁻¹) :=
          mul_le_mul hm'_le (mul_le_mul_of_nonneg_left (hs₀_pow_le.trans hinv_le) hCt_pos.le)
            (by positivity) (by positivity)
      _ = C_t * ((2 * rH + 3 : ℕ) : ℝ) := by
          have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hne]
  have hR_upper : ronkinReal H E (fun _ => u) ≤ |ronkinReal H E 0| + L_lip * U := by
    have h1 := (le_abs_self _).trans (hR_lip 0 (fun _ => u))
    have hnorm : euclidNorm ((fun _ : Fin 1 => u) - 0) = |u| := by
      unfold euclidNorm; simp [Real.sqrt_sq_eq_abs]
    rw [hnorm] at h1
    have h2 : L_lip * |u| ≤ L_lip * U := mul_le_mul_of_nonneg_left hu_le hL_lip
    linarith [le_abs_self (ronkinReal H E 0)]
  have hmn_term : ((m' : ℝ) - (n : ℝ)) * ronkinReal H E (fun _ => u) ≤
      ((2 * rH + 2 : ℕ) : ℝ) * (|ronkinReal H E 0| + L_lip) * U := by
    have hdiff_mn : (m' : ℝ) - (n : ℝ) = ((2 * rH + 2 : ℕ) : ℝ) := by dsimp only [m']; push_cast; ring
    rw [hdiff_mn]
    have h1 : |ronkinReal H E 0| + L_lip * U ≤ (|ronkinReal H E 0| + L_lip) * U := by
      have hmul := mul_le_mul_of_nonneg_left hU_ge1 (abs_nonneg (ronkinReal H E 0))
      linarith only [hmul]
    have := mul_le_mul_of_nonneg_left (hR_upper.trans h1) (Nat.cast_nonneg (α := ℝ) (2 * rH + 2))
    linarith only [this]
  have hQ_plus_logM : Q + Real.log M_op ≤
      ((b : ℝ) * (Real.log B_base + (rH : ℝ)) + 2 / β_exp + 1) * (U + Real.log (2 * ((n : ℝ) + 1))) := by
    have hsum_b : ((b - 1 : ℕ) : ℝ) * Real.log M_op + Real.log M_op = (b : ℝ) * Real.log M_op := by
      rw [Nat.cast_sub hb, Nat.cast_one]; ring
    have h1 : Q + Real.log M_op =
        (b : ℝ) * (Real.log B_base + (rH : ℝ) * U) + (2 / β_exp) * Real.log (2 * ((n : ℝ) + 1)) + 1 := by
      have hQ_def : Q = ((b - 1 : ℕ) : ℝ) * Real.log M_op + (2 / β_exp) * Real.log (2 * ((n : ℝ) + 1)) + 1 := rfl
      rw [← hlogM]
      linarith only [hQ_def, hsum_b]
    rw [h1]
    have hlogB_U : Real.log B_base + (rH : ℝ) * U ≤ (Real.log B_base + (rH : ℝ)) * U := by
      have hU_ge1' : 1 ≤ U := hU_ge1
      have := mul_le_mul_of_nonneg_left hU_ge1' hlogB_nn
      linarith only [this]
    have h2 : (b : ℝ) * (Real.log B_base + (rH : ℝ) * U) ≤
        (b : ℝ) * (Real.log B_base + (rH : ℝ)) * U := by
      have := mul_le_mul_of_nonneg_left hlogB_U (Nat.cast_nonneg b)
      linarith only [this]
    have h3 : (b : ℝ) * (Real.log B_base + (rH : ℝ)) * U ≤
        (b : ℝ) * (Real.log B_base + (rH : ℝ)) * (U + Real.log (2 * ((n : ℝ) + 1))) := by
      have hnn : 0 ≤ (b : ℝ) * (Real.log B_base + (rH : ℝ)) := by positivity
      have := mul_le_mul_of_nonneg_left (show U ≤ U + Real.log (2 * ((n : ℝ) + 1)) by linarith only [hlog2n_nn]) hnn
      linarith only [this]
    have h4 : (2 / β_exp) * Real.log (2 * ((n : ℝ) + 1)) ≤
        (2 / β_exp) * (U + Real.log (2 * ((n : ℝ) + 1))) := by
      have hnn : 0 ≤ 2 / β_exp := by positivity
      have := mul_le_mul_of_nonneg_left (show Real.log (2 * ((n : ℝ) + 1)) ≤ U + Real.log (2 * ((n : ℝ) + 1)) by linarith only [hU_ge1]) hnn
      linarith only [this]
    have h5 : (1 : ℝ) ≤ 1 * (U + Real.log (2 * ((n : ℝ) + 1))) := by linarith only [hU_ge1, hlog2n_nn]
    have hexp : ((b : ℝ) * (Real.log B_base + (rH : ℝ)) + 2 / β_exp + 1) * (U + Real.log (2 * ((n : ℝ) + 1))) =
        (b : ℝ) * (Real.log B_base + (rH : ℝ)) * (U + Real.log (2 * ((n : ℝ) + 1))) +
        (2 / β_exp) * (U + Real.log (2 * ((n : ℝ) + 1))) + 1 * (U + Real.log (2 * ((n : ℝ) + 1))) := by ring
    linarith only [h2, h3, h4, h5, hexp]
  have h1_le_UL : 1 ≤ U + Real.log (2 * ((n : ℝ) + 1)) := by linarith only [hU_ge1, hlog2n_nn]
  have hU_le_UL : U ≤ U + Real.log (2 * ((n : ℝ) + 1)) := by linarith only [hlog2n_nn]
  have hstep2 : (m' : ℝ) * ronkinReal H E (fun _ => u) =
      (n : ℝ) * ronkinReal H E (fun _ => u) + ((m' : ℝ) - (n : ℝ)) * ronkinReal H E (fun _ => u) := by ring
  have hA1 : ((2 * rH + 2 : ℕ) : ℝ) * (|ronkinReal H E 0| + L_lip) * U ≤
      ((2 * rH + 2 : ℕ) : ℝ) * (|ronkinReal H E 0| + L_lip) * (U + Real.log (2 * ((n : ℝ) + 1))) :=
    mul_le_mul_of_nonneg_left hU_le_UL (by positivity)
  have hA2 : C_t * ((2 * rH + 3 : ℕ) : ℝ) ≤
      C_t * ((2 * rH + 3 : ℕ) : ℝ) * (U + Real.log (2 * ((n : ℝ) + 1))) := by
    have := mul_le_mul_of_nonneg_left h1_le_UL (show 0 ≤ C_t * ((2 * rH + 3 : ℕ) : ℝ) by positivity)
    linarith only [this]
  have hA3 : (K_rank : ℝ) * (Q + Real.log M_op) ≤
      (K_rank : ℝ) * ((b : ℝ) * (Real.log B_base + (rH : ℝ)) + 2 / β_exp + 1) *
        (U + Real.log (2 * ((n : ℝ) + 1))) := by
    have := mul_le_mul_of_nonneg_left hQ_plus_logM (Nat.cast_nonneg K_rank)
    linarith only [this]
  have hCvol_exp : C_vol * (U + Real.log (2 * ((n : ℝ) + 1))) =
      ((2 * rH + 2 : ℕ) : ℝ) * (|ronkinReal H E 0| + L_lip) * (U + Real.log (2 * ((n : ℝ) + 1))) +
      C_t * ((2 * rH + 3 : ℕ) : ℝ) * (U + Real.log (2 * ((n : ℝ) + 1))) +
      (K_rank : ℝ) * ((b : ℝ) * (Real.log B_base + (rH : ℝ)) + 2 / β_exp + 1) *
        (U + Real.log (2 * ((n : ℝ) + 1))) + (U + Real.log (2 * ((n : ℝ) + 1))) := by
    dsimp only [C_vol]; ring
  have hUL_nn : 0 ≤ U + Real.log (2 * ((n : ℝ) + 1)) := by linarith only [h1_le_UL]
  have hstep1' : Real.log ‖Du‖ ≤ (m' : ℝ) * ronkinReal H E (fun _ => u) +
      (m' : ℝ) * (C_t * (M_op ^ (b - 1) * Real.exp (-Q)) ^ β_exp) +
      (K_rank : ℝ) * (Q + Real.log M_op) := by
    have hmul : (m' : ℝ) * (ronkinReal H E (fun _ => u) + C_t * (M_op ^ (b - 1) * Real.exp (-Q)) ^ β_exp) =
        (m' : ℝ) * ronkinReal H E (fun _ => u) + (m' : ℝ) * (C_t * (M_op ^ (b - 1) * Real.exp (-Q)) ^ β_exp) := by ring
    linarith only [hstep1, hmul]
  linarith only [hstep1', hstep2, hmn_term, htail_term, hA1, hA2, hA3, hCvol_exp, hUL_nn]

/-- Elementary permutation-fiber identity for cutting a matrix `T` along a subset `B` of indices:
grouping all permutations `σ` by their cross-cut pattern `pat B σ`, the fiber sum equals
`(± 1) * (∏_{x ∈ K} T x (σ₀ x)) * det(T|_{A \ HR, A \ HC})`. -/
private lemma cut_fiber_det_norm_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Finset ι) (T : Matrix ι ι ℂ) (σ₀ : Equiv.Perm ι) :
    let pat : Equiv.Perm ι → (ι → Option ι) := fun σ x =>
      if x ∈ B ∨ σ x ∈ B then some (σ x) else none
    let K : Finset ι := Finset.univ.filter fun x => x ∈ B ∨ σ₀ x ∈ B
    let A : Finset ι := Finset.univ \ B
    let HR : Finset ι := A.filter fun x => σ₀ x ∈ B
    let HC : Finset ι := A.filter fun y => σ₀.symm y ∈ B
    HR.card = HC.card ∧
    ∀ (eR : Fin (A \ HR).card ≃ {x // x ∈ A \ HR})
      (eC : Fin (A \ HR).card ≃ {y // y ∈ A \ HC}),
      ‖∑ σ ∈ Finset.univ.filter (fun σ => pat σ = pat σ₀),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ x : ι, T x (σ x)‖ =
        (∏ x ∈ K, ‖T x (σ₀ x)‖) *
          ‖(T.submatrix (fun i => (eR i).1) (fun j => (eC j).1)).det‖ := by
  intro pat K A HR HC
  have hKc_eq : Finset.univ \ K = A \ HR := by
    ext x; simp only [K, A, HR, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and]
    tauto
  have hmap_in : ∀ x, x ∈ A \ HR → σ₀ x ∈ A \ HC := by
    intro x hx
    simp only [A, HR, HC, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and] at hx ⊢
    exact ⟨fun hB => hx.2 ⟨hx.1, hB⟩, fun h => hx.1 (by simpa using h.2)⟩
  have hmap_inv : ∀ y, y ∈ A \ HC → σ₀.symm y ∈ A \ HR := by
    intro y hy
    simp only [A, HR, HC, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and] at hy ⊢
    exact ⟨fun hB => hy.2 ⟨hy.1, hB⟩, fun h => hy.1 (by simpa using h.2)⟩
  have hcard_ret : (A \ HR).card = (A \ HC).card := by
    refine Finset.card_bij (fun x _ => σ₀ x) hmap_in (fun _ _ _ _ h => σ₀.injective h)
      (fun y hy => ⟨σ₀.symm y, hmap_inv y hy, by simp⟩)
  have hcard_HR_HC : HR.card = HC.card := by
    have h1 : HR ⊆ A := Finset.filter_subset _ _
    have h2 : HC ⊆ A := Finset.filter_subset _ _
    have h3 : (A \ HR).card + HR.card = A.card := Finset.card_sdiff_add_card_eq_card h1
    have h4 : (A \ HC).card + HC.card = A.card := Finset.card_sdiff_add_card_eq_card h2
    omega
  refine ⟨hcard_HR_HC, fun eR eC => ?_⟩
  have hpat_iff : ∀ σ : Equiv.Perm ι, pat σ = pat σ₀ ↔ ∀ x ∈ K, σ x = σ₀ x := by
    intro σ
    constructor
    · intro heq x hx
      have h1 := congrFun heq x
      have hxK : x ∈ B ∨ σ₀ x ∈ B := (Finset.mem_filter.mp hx).2
      simp only [pat, hxK, ↓reduceIte] at h1
      by_cases hσ : x ∈ B ∨ σ x ∈ B
      · simp only [hσ, ↓reduceIte] at h1
        exact Option.some.inj h1
      · simp only [hσ, ↓reduceIte] at h1
        cases h1
    · intro hagree
      ext x
      by_cases hxK : x ∈ K
      · have h1 : x ∈ B ∨ σ₀ x ∈ B := (Finset.mem_filter.mp hxK).2
        have h2 : σ x = σ₀ x := hagree x hxK
        simp [pat, h1, h2]
      · have h1 : ¬ (x ∈ B ∨ σ₀ x ∈ B) := fun h => hxK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have h2 : ¬ (x ∈ B ∨ σ x ∈ B) := by
          rintro (hxB | hσB)
          · exact h1 (Or.inl hxB)
          · set y := σ₀.symm (σ x)
            have hyK : y ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (by simpa [y] using hσB)⟩
            have hy_eq : σ y = σ₀ y := hagree y hyK
            have hxy : x = y := σ.injective (by simp [hy_eq, y])
            exact hxK (hxy ▸ hyK)
        simp [pat, h1, h2]
  -- Embed Equiv.Perm (Fin (A \ HR).card) into Equiv.Perm ι fixing K pointwise
  let embPerm : Equiv.Perm (Fin (A \ HR).card) →* Equiv.Perm ι :=
    Equiv.Perm.extendDomainHom (p := fun x : ι => x ∈ A \ HR) eR
  have hemb_apply : ∀ τ (i : Fin (A \ HR).card), embPerm τ (eR i).1 = (eR (τ i)).1 := fun τ i =>
    Equiv.Perm.extendDomain_apply_image τ eR i
  have hemb_fix : ∀ τ x, x ∈ K → embPerm τ x = x := fun τ x hx => by
    have hx_not : x ∉ A \ HR := by
      rw [← hKc_eq]; exact fun h => (Finset.mem_sdiff.mp h).2 hx
    exact Equiv.Perm.extendDomain_apply_not_subtype τ eR hx_not
  have hemb_sign : ∀ τ, Equiv.Perm.sign (embPerm τ) = Equiv.Perm.sign τ := fun τ =>
    Equiv.Perm.sign_extendDomain τ eR
  -- Bijection between Finset.univ (Perm (Fin (A \ HR).card)) and fiber
  have hbij : ∑ σ ∈ Finset.univ.filter (fun σ => pat σ = pat σ₀),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ x : ι, T x (σ x) =
      ∑ τ : Equiv.Perm (Fin (A \ HR).card),
        ((Equiv.Perm.sign (σ₀ * embPerm τ) : ℤ) : ℂ) * ∏ x : ι, T x ((σ₀ * embPerm τ) x) := by
    symm
    refine Finset.sum_bij (fun τ _ => σ₀ * embPerm τ)
      (fun τ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpat_iff _).mpr fun x hx => by
        simp [Equiv.Perm.mul_apply, hemb_fix τ x hx]⟩)
      (fun τ₁ _ τ₂ _ h => by
        have h1 : embPerm τ₁ = embPerm τ₂ := mul_left_cancel h
        ext1 i
        have h2 : embPerm τ₁ (eR i).1 = embPerm τ₂ (eR i).1 := congrArg (fun f => f (eR i).1) h1
        rw [hemb_apply, hemb_apply] at h2
        exact eR.injective (Subtype.ext h2))
      (fun σ hσ => ?_)
      (fun _ _ => rfl)
    have hagree := (hpat_iff σ).mp (Finset.mem_filter.mp hσ).2
    let ρ : Equiv.Perm ι := σ₀⁻¹ * σ
    have hρ_fix : ∀ x ∈ K, ρ x = x := fun x hx => by
      simp [ρ, Equiv.Perm.mul_apply, hagree x hx]
    have hρ_mem : ∀ x, x ∈ A \ HR → ρ x ∈ A \ HR := fun x hx => by
      rw [← hKc_eq] at hx ⊢
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hK => ?_⟩
      have h1 : ρ (ρ x) = ρ x := hρ_fix (ρ x) hK
      exact (Finset.mem_sdiff.mp hx).2 (ρ.injective h1 ▸ hK)
    have hρ_inv_mem : ∀ x, x ∈ A \ HR → ρ.symm x ∈ A \ HR := fun x hx => by
      rw [← hKc_eq] at hx ⊢
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hK => ?_⟩
      have h1 : ρ (ρ.symm x) = ρ.symm x := hρ_fix (ρ.symm x) hK
      rw [Equiv.apply_symm_apply] at h1
      exact (Finset.mem_sdiff.mp hx).2 (h1 ▸ hK)
    let τ : Equiv.Perm (Fin (A \ HR).card) :=
      { toFun := fun i => eR.symm ⟨ρ (eR i).1, hρ_mem _ (eR i).2⟩
        invFun := fun i => eR.symm ⟨ρ.symm (eR i).1, hρ_inv_mem _ (eR i).2⟩
        left_inv := fun i => by simp
        right_inv := fun i => by simp }
    refine ⟨τ, Finset.mem_univ _, ?_⟩
    ext x
    by_cases hx : x ∈ K
    · simp [Equiv.Perm.mul_apply, hemb_fix τ x hx, hagree x hx]
    · have hxA : x ∈ A \ HR := by rw [← hKc_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
      set i := eR.symm ⟨x, hxA⟩
      have hxi : (eR i).1 = x := by simp [i]
      rw [← hxi, Equiv.Perm.mul_apply, hemb_apply τ i]
      simp [τ, ρ, hxi]
  rw [hbij]
  let eC₀ : Fin (A \ HR).card ≃ {y // y ∈ A \ HC} :=
    eR.trans
      { toFun := fun x => ⟨σ₀ x.1, hmap_in x.1 x.2⟩
        invFun := fun y => ⟨σ₀.symm y.1, hmap_inv y.1 y.2⟩
        left_inv := fun x => Subtype.ext (by simp)
        right_inv := fun y => Subtype.ext (by simp) }
  have hsum_fact :
      (∑ τ : Equiv.Perm (Fin (A \ HR).card),
        ((Equiv.Perm.sign (σ₀ * embPerm τ) : ℤ) : ℂ) * ∏ x : ι, T x ((σ₀ * embPerm τ) x)) =
      ((Equiv.Perm.sign σ₀ : ℤ) : ℂ) * (∏ x ∈ K, T x (σ₀ x)) *
        (T.submatrix (fun i => (eR i).1) (fun j => (eC₀ j).1)).det := by
    rw [← Matrix.det_transpose, Matrix.det_apply', Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [map_mul, hemb_sign, Units.val_mul, Int.cast_mul]
    have hprod_split : (∏ x : ι, T x ((σ₀ * embPerm τ) x)) =
        (∏ x ∈ K, T x (σ₀ x)) * ∏ i : Fin (A \ HR).card, T (eR i).1 (eC₀ (τ i)).1 := by
      have h1 : (∏ x : ι, T x ((σ₀ * embPerm τ) x)) =
          (∏ x ∈ K, T x ((σ₀ * embPerm τ) x)) * ∏ x ∈ Finset.univ \ K, T x ((σ₀ * embPerm τ) x) :=
        (Finset.prod_sdiff (Finset.subset_univ K)).symm.trans (mul_comm _ _)
      rw [h1, hKc_eq]
      congr 1
      · refine Finset.prod_congr rfl fun x hx => ?_
        simp [Equiv.Perm.mul_apply, hemb_fix τ x hx]
      · symm
        refine Finset.prod_bij (fun i _ => (eR i).1)
          (fun i _ => (eR i).2)
          (fun i₁ _ i₂ _ h => eR.injective (Subtype.ext h))
          (fun x hx => ⟨eR.symm ⟨x, hx⟩, Finset.mem_univ _, by simp⟩)
          (fun i _ => by simp [eC₀, Equiv.Perm.mul_apply, hemb_apply τ i])
    rw [hprod_split]
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply]
    ring
  rw [hsum_fact, norm_mul, norm_mul, norm_prod]
  have hsign1 : ‖((Equiv.Perm.sign σ₀ : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ₀) with h | h <;> simp [h]
  rw [hsign1, one_mul]
  congr 1
  -- Changing column enumeration from eC₀ to eC preserves ‖det‖
  set π : Equiv.Perm (Fin (A \ HR).card) := eC.trans eC₀.symm
  have hcol : T.submatrix (fun i => (eR i).1) (fun j => (eC j).1) =
      (T.submatrix (fun i => (eR i).1) (fun j => (eC₀ j).1)).submatrix id π := by
    ext i j; simp [π]
  rw [hcol, Matrix.det_permute', norm_mul]
  have hsign2 : ‖((Equiv.Perm.sign π : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  rw [hsign2, one_mul]

/-- 1D Torus Cutting Lower Bound (`p = 0`): for any `n ≥ 2 * rH` and any tilt `u : ℝ`, there exist
equal-size end-strip hole subsets `HR, HC` with `0 < ‖D_u‖` and
`n * ronkinReal H E (fun _ => u) - C_cut * (1 + |u|) ≤ Real.log ‖D_u‖`. -/
private lemma one_dim_torus_cutting_lower {b : ℕ} (_hb : 1 ≤ b) (H : Symbol 1 b) (E : ℂ)
    {C_tail β_exp : ℝ} (hC : 0 < C_tail) (hβ : 0 < β_exp)
    (htail : ∀ (u : Fin 1 → ℝ) (s : ℝ), 0 < s → s ≤ 1 →
      torusProbMeasure 1 {θ : Fin 1 → ℝ | ‖charPolySymbol H E u θ‖ < s} ≤
        ENNReal.ofReal (C_tail * s ^ β_exp))
    (hint : ∀ u : Fin 1 → ℝ,
      Integrable (fun θ => Real.log ‖charPolySymbol H E u θ‖) (torusProbMeasure 1))
    (hbdd : BddBelow (Set.range (ronkinReal H E))) :
    ∃ C_cut : ℝ, 0 < C_cut ∧
      ∀ (a0 b0 : ℝ) (cl cr : Bool) (L : ℕ),
        let Λ := intervalCells a0 b0 cl cr L
        let rH := symbolRange H
        let lo := lo1D a0 cl L
        let hi := hi1D b0 cr L
        let endStrip : Finset (Fin 1 → ℤ) := Λ.filter fun x => x 0 < lo + (rH : ℤ) ∨ hi - (rH : ℤ) < x 0
        2 * rH ≤ Λ.card →
        ∀ u : ℝ,
          ∃ (HR HC : Finset (Orbital Λ b)) (hcard : HR.card = HC.card),
            (∀ o ∈ HR, o.1.1 ∈ endStrip) ∧
            (∀ o ∈ HC, o.1.1 ∈ endStrip) ∧
            (let retR : Finset (Orbital Λ b) := Finset.univ \ HR
             let retC : Finset (Orbital Λ b) := Finset.univ \ HC
             let eR : Fin retR.card ≃ {x // x ∈ retR} := (Fintype.equivFinOfCardEq (by simp)).symm
             let eC : Fin retR.card ≃ {x // x ∈ retC} :=
               (Fintype.equivFinOfCardEq (by
                 have h1 : retR.card = retC.card := by simp [retR, retC, Finset.card_sdiff, hcard]
                 simp [h1])).symm
             let g : Orbital Λ b → ℝ := fun o => ((o.1.1 0 - lo : ℤ) : ℝ) * u
             let Du := (subTiltMatrix g (cleanMatrix H Λ - E • (1 : Matrix _ _ ℂ))
               (fun i => (eR i).1) (fun j => (eC j).1)).det
             0 < ‖Du‖ ∧
             (Λ.card : ℝ) * ronkinReal H E (fun _ => u) - C_cut * (1 + |u|) ≤ Real.log ‖Du‖) := by
  set rH := symbolRange H
  have hrH_pos : 1 ≤ rH := by unfold rH symbolRange; omega
  set K_bnd : ℕ := (4 * rH + 2) * b
  set φ := amoebaPotentialReal H E
  set B_base := symbolBaseConst1D H E
  have hB_ge1 : 1 ≤ B_base := one_le_symbolBaseConst1D H E
  set C_cut : ℝ :=
    ((2 * rH + 2 : ℕ) : ℝ) * |φ| +
    (K_bnd : ℝ) * Real.log ((K_bnd + 1 : ℕ) : ℝ) +
    (K_bnd : ℝ) * (Real.log B_base + (rH : ℝ)) + 1
  have hCcut_pos : 0 < C_cut := by
    have h1 : 0 ≤ ((2 * rH + 2 : ℕ) : ℝ) * |φ| := by positivity
    have h2 : 0 ≤ (K_bnd : ℝ) * Real.log ((K_bnd + 1 : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)))
    have h3 : 0 ≤ (K_bnd : ℝ) * (Real.log B_base + (rH : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Real.log_nonneg hB_ge1) (Nat.cast_nonneg _))
    linarith
  refine ⟨C_cut, hCcut_pos, ?_⟩
  intro a0 b0 cl cr L Λ rH' lo hi endStrip hn_ge u
  set n := Λ.card
  set m' := n + 2 * rH + 2
  have hm'_pos : 0 < m' := by omega
  have hlo_le_hi : lo ≤ hi := by
    have hne : Λ.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨x, hx⟩
    have hxI := (mem_intervalCells_iff a0 b0 cl cr L x).mp hx
    omega
  have hn_eq : (n : ℤ) = hi + 1 - lo := intervalCells_card_exact a0 b0 cl cr L hlo_le_hi
  obtain ⟨α, hdet_ne, hdet_ge⟩ := exists_twist1D_det_ge H E hm'_pos hC hβ htail hint u
  set T := ringMatrix1D H E m' u α
  -- Partition Fin m' × Fin b into A = {p | p.1 < n} and B = {p | n ≤ p.1}
  set B : Finset (Fin m' × Fin b) := Finset.univ.filter fun p => n ≤ (p.1 : ℕ)
  set A : Finset (Fin m' × Fin b) := Finset.univ \ B
  have hmemA : ∀ p : Fin m' × Fin b, p ∈ A ↔ (p.1 : ℕ) < n := fun p => by
    simp [A, B]
  -- Define boundary zone S_zone = B ∪ {p ∈ A | p.1 < rH ∨ n - rH ≤ p.1}
  set S_end : Finset (Fin m' × Fin b) := A.filter fun p => (p.1 : ℕ) < rH ∨ n - rH ≤ (p.1 : ℕ)
  set S_zone : Finset (Fin m' × Fin b) := B ∪ S_end
  have hS_zone_card : S_zone.card ≤ K_bnd := by
    have hB_card : B.card ≤ (2 * rH + 2) * b := by
      have hsub : B ⊆ (Finset.univ.filter fun x : Fin m' => n ≤ (x : ℕ)) ×ˢ (Finset.univ : Finset (Fin b)) := by
        intro p hp
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩,
          Finset.mem_univ _⟩
      have h1 : (Finset.univ.filter fun x : Fin m' => n ≤ (x : ℕ)).card ≤ 2 * rH + 2 := by
        have himg : ((Finset.univ.filter fun x : Fin m' => n ≤ (x : ℕ)).image (fun x : Fin m' => (x : ℕ))).card ≤
            (Finset.Ico n m').card :=
          Finset.card_le_card fun k hk => by
            rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
            exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hx).2, x.2⟩
        rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at himg
        omega
      calc B.card ≤ ((Finset.univ.filter fun x : Fin m' => n ≤ (x : ℕ)) ×ˢ (Finset.univ : Finset (Fin b))).card :=
            Finset.card_le_card hsub
        _ = (Finset.univ.filter fun x : Fin m' => n ≤ (x : ℕ)).card * b := by simp
        _ ≤ (2 * rH + 2) * b := Nat.mul_le_mul_right b h1
    have hSend_card : S_end.card ≤ 2 * rH * b := by
      have hsub : S_end ⊆ (Finset.univ.filter fun x : Fin m' => (x : ℕ) < rH ∨ (n - rH ≤ (x : ℕ) ∧ (x : ℕ) < n)) ×ˢ
          (Finset.univ : Finset (Fin b)) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpA, h1 | h2⟩
        · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h1⟩, Finset.mem_univ _⟩
        · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨h2, (hmemA p).mp hpA⟩⟩,
            Finset.mem_univ _⟩
      have h1 : (Finset.univ.filter fun x : Fin m' => (x : ℕ) < rH ∨ (n - rH ≤ (x : ℕ) ∧ (x : ℕ) < n)).card ≤
          2 * rH := by
        have himg : ((Finset.univ.filter fun x : Fin m' => (x : ℕ) < rH ∨ (n - rH ≤ (x : ℕ) ∧ (x : ℕ) < n)).image
            (fun x : Fin m' => (x : ℕ))).card ≤ (Finset.range rH ∪ Finset.Ico (n - rH) n).card :=
          Finset.card_le_card fun k hk => by
            rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
            simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
            exact (Finset.mem_filter.mp hx).2
        rw [Finset.card_image_of_injective _ Fin.val_injective] at himg
        have h2 := (Finset.card_union_le (Finset.range rH) (Finset.Ico (n - rH) n))
        rw [Finset.card_range, Nat.card_Ico] at h2
        omega
      calc S_end.card ≤ _ := Finset.card_le_card hsub
        _ = _ * b := by simp
        _ ≤ 2 * rH * b := Nat.mul_le_mul_right b h1
    calc S_zone.card ≤ B.card + S_end.card := Finset.card_union_le _ _
      _ ≤ (2 * rH + 2) * b + 2 * rH * b := add_le_add hB_card hSend_card
      _ = K_bnd := by dsimp only [K_bnd]; ring
  -- Key vanishing of cross-cut entries outside S_end
  have hcross_out : ∀ p q : Fin m' × Fin b, p ∈ A → q ∈ B → p ∉ S_end → T p q = 0 := by
    intro p q hpA hqB hp_not
    have hp_lt : (p.1 : ℕ) < n := (hmemA p).mp hpA
    have hq_ge : n ≤ (q.1 : ℕ) := (Finset.mem_filter.mp hqB).2
    have hp_mid : rH ≤ (p.1 : ℕ) ∧ (p.1 : ℕ) < n - rH := by
      have : ¬ ((p.1 : ℕ) < rH ∨ n - rH ≤ (p.1 : ℕ)) := fun h => hp_not (Finset.mem_filter.mpr ⟨hpA, h⟩)
      omega
    have hne : p ≠ q := fun h => by subst h; omega
    unfold T ringMatrix1D; simp only [Matrix.of_apply, hne, ↓reduceIte, sub_zero]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_lt : (k 0).natAbs < rH := support_coord_lt_symbolRange1D H hk
    have hk_abs : -(rH : ℤ) < k 0 ∧ k 0 < (rH : ℤ) := by
      have : (k 0).natAbs < rH := hk_lt
      omega
    have hneg : -(m' : ℤ) < (p.1 : ℤ) - (q.1 : ℤ) - k 0 ∧ (p.1 : ℤ) - (q.1 : ℤ) - k 0 < 0 := by
      have hq_lt : (q.1 : ℕ) < m' := q.1.2
      constructor <;> omega
    have hmod_ne : ((p.1 : ℤ) - (q.1 : ℤ) - k 0) % (m' : ℤ) ≠ 0 := by
      intro h0
      rcases Int.dvd_of_emod_eq_zero h0 with ⟨q', hq'⟩
      have hq'0 : q' = 0 := by
        by_contra hne0
        have : 1 ≤ |q'| := Int.one_le_abs hne0
        have : (m' : ℤ) ≤ |(m' : ℤ) * q'| := by
          rw [abs_mul, abs_of_pos (by exact_mod_cast hm'_pos : (0 : ℤ) < (m' : ℤ))]; nlinarith
        rw [← hq'] at this
        have : |(p.1 : ℤ) - (q.1 : ℤ) - k 0| < (m' : ℤ) := by rw [abs_lt]; constructor <;> omega
        omega
      rw [hq'0, mul_zero] at hq'; omega
    simp [hmod_ne]
  have hcross_in : ∀ p q : Fin m' × Fin b, p ∈ B → q ∈ A → q ∉ S_end → T p q = 0 := by
    intro p q hpB hqA hq_not
    have hq_lt : (q.1 : ℕ) < n := (hmemA q).mp hqA
    have hp_ge : n ≤ (p.1 : ℕ) := (Finset.mem_filter.mp hpB).2
    have hq_mid : rH ≤ (q.1 : ℕ) ∧ (q.1 : ℕ) < n - rH := by
      have : ¬ ((q.1 : ℕ) < rH ∨ n - rH ≤ (q.1 : ℕ)) := fun h => hq_not (Finset.mem_filter.mpr ⟨hqA, h⟩)
      omega
    have hne : p ≠ q := fun h => by subst h; omega
    unfold T ringMatrix1D; simp only [Matrix.of_apply, hne, ↓reduceIte, sub_zero]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_lt : (k 0).natAbs < rH := support_coord_lt_symbolRange1D H hk
    have hk_abs : -(rH : ℤ) < k 0 ∧ k 0 < (rH : ℤ) := by
      have : (k 0).natAbs < rH := hk_lt
      omega
    have hpos : 0 < (p.1 : ℤ) - (q.1 : ℤ) - k 0 ∧ (p.1 : ℤ) - (q.1 : ℤ) - k 0 < (m' : ℤ) := by
      have hp_lt : (p.1 : ℕ) < m' := p.1.2
      constructor <;> omega
    have hmod_ne : ((p.1 : ℤ) - (q.1 : ℤ) - k 0) % (m' : ℤ) ≠ 0 := by
      intro h0
      rcases Int.dvd_of_emod_eq_zero h0 with ⟨q', hq'⟩
      have hq'0 : q' = 0 := by
        by_contra hne0
        have : 1 ≤ |q'| := Int.one_le_abs hne0
        have : (m' : ℤ) ≤ |(m' : ℤ) * q'| := by
          rw [abs_mul, abs_of_pos (by exact_mod_cast hm'_pos : (0 : ℤ) < (m' : ℤ))]; nlinarith
        rw [← hq'] at this
        have : |(p.1 : ℤ) - (q.1 : ℤ) - k 0| < (m' : ℤ) := by rw [abs_lt]; constructor <;> omega
        omega
      rw [hq'0, mul_zero] at hq'; omega
    simp [hmod_ne]
  -- Group det T by cut patterns pat B σ
  let pat : Equiv.Perm (Fin m' × Fin b) → (Fin m' × Fin b → Option (Fin m' × Fin b)) :=
    fun σ x => if x ∈ B ∨ σ x ∈ B then some (σ x) else none
  let activePats : Finset (Fin m' × Fin b → Option (Fin m' × Fin b)) :=
    (Finset.univ.image pat).filter fun γ =>
      (∑ σ ∈ Finset.univ.filter (fun σ => pat σ = γ),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ x, T x (σ x)) ≠ 0
  have hdet_sum : T.det = ∑ γ ∈ activePats,
      ∑ σ ∈ Finset.univ.filter (fun σ => pat σ = γ),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ x, T x (σ x) := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    simp only [Matrix.transpose_apply]
    have h1 := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image pat)
      (g := pat) (fun σ _ => Finset.mem_image_of_mem pat (Finset.mem_univ σ))
      (fun σ => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ x, T x (σ x))).symm
    rw [h1]
    exact (Finset.sum_filter_ne_zero _).symm
  -- Count activePats: every active pattern is supported inside S_zone → Option S_zone
  have hactive_card : activePats.card ≤ (K_bnd + 1) ^ K_bnd := by
    let restrict : (Fin m' × Fin b → Option (Fin m' × Fin b)) →
        ({x // x ∈ S_zone} → Option {y // y ∈ S_zone}) := fun γ x =>
      match γ x.1 with
      | none => none
      | some y => if hy : y ∈ S_zone then some ⟨y, hy⟩ else none
    have hinj : Set.InjOn restrict (activePats : Set _) := by
      intro γ₁ hγ₁ γ₂ hγ₂ hreq
      have hprop : ∀ γ ∈ activePats, ∀ x,
          (x ∉ S_zone → γ x = none) ∧
          (∀ y, γ x = some y → y ∈ S_zone) := by
        intro γ hγ
        rcases Finset.mem_filter.mp hγ with ⟨himg, hsum_ne⟩
        rcases Finset.mem_image.mp himg with ⟨σ₀, _, rfl⟩
        have hK_nz : ∀ x, (x ∈ B ∨ σ₀ x ∈ B) → T x (σ₀ x) ≠ 0 := by
          intro x hx hT0
          apply hsum_ne
          let HR₀ : Finset (Fin m' × Fin b) := A.filter fun p => σ₀ p ∈ B
          let HC₀ : Finset (Fin m' × Fin b) := A.filter fun q => σ₀.symm q ∈ B
          have h1 : HR₀.card = HC₀.card := (cut_fiber_det_norm_eq B T σ₀).1
          have h2 : (A \ HR₀).card = (A \ HC₀).card := by
            have hs1 : HR₀ ⊆ A := Finset.filter_subset _ _
            have hs2 : HC₀ ⊆ A := Finset.filter_subset _ _
            have ha := Finset.card_sdiff_add_card_eq_card hs1
            have hb' := Finset.card_sdiff_add_card_eq_card hs2
            omega
          have hfiber := (cut_fiber_det_norm_eq B T σ₀).2
            (Fintype.equivFinOfCardEq (Fintype.card_coe (A \ HR₀))).symm
            (Fintype.equivFinOfCardEq ((Fintype.card_coe (A \ HC₀)).trans h2.symm)).symm
          have hprod0 : (∏ z ∈ Finset.univ.filter (fun z => z ∈ B ∨ σ₀ z ∈ B), ‖T z (σ₀ z)‖) = 0 :=
            Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩) (by simp [hT0])
          rw [hprod0, zero_mul] at hfiber
          exact norm_eq_zero.mp hfiber
        intro x
        constructor
        · intro hx_not
          have hxB : x ∉ B := fun h => hx_not (Finset.mem_union_left _ h)
          have hxA : x ∈ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxB⟩
          have hxEnd : x ∉ S_end := fun h => hx_not (Finset.mem_union_right _ h)
          have hσB : σ₀ x ∉ B := fun h => hK_nz x (Or.inr h) (hcross_out x (σ₀ x) hxA h hxEnd)
          simp [pat, hxB, hσB]
        · intro y hy
          simp only [pat] at hy
          by_cases hcond : x ∈ B ∨ σ₀ x ∈ B
          · simp only [hcond, ↓reduceIte] at hy
            rcases Option.some.inj hy with rfl
            by_cases hyB : σ₀ x ∈ B
            · exact Finset.mem_union_left _ hyB
            · have hxB : x ∈ B := hcond.resolve_right hyB
              have hyA : σ₀ x ∈ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyB⟩
              by_contra hy_not
              have hyEnd : σ₀ x ∉ S_end := fun h => hy_not (Finset.mem_union_right _ h)
              exact hK_nz x (Or.inl hxB) (hcross_in x (σ₀ x) hxB hyA hyEnd)
          · simp only [hcond, ↓reduceIte] at hy
            cases hy
      have hp1 := hprop γ₁ hγ₁
      have hp2 := hprop γ₂ hγ₂
      funext x
      by_cases hx : x ∈ S_zone
      · have hx_eq := congrFun hreq ⟨x, hx⟩
        dsimp only [restrict] at hx_eq
        cases h1 : γ₁ x with
        | none =>
          cases h2 : γ₂ x with
          | none => rfl
          | some y2 =>
            simp only [h1, h2, (hp2 x).2 y2 h2, ↓reduceDIte] at hx_eq
            cases hx_eq
        | some y1 =>
          cases h2 : γ₂ x with
          | none =>
            simp only [h1, h2, (hp1 x).2 y1 h1, ↓reduceDIte] at hx_eq
            cases hx_eq
          | some y2 =>
            simp only [h1, h2, (hp1 x).2 y1 h1, (hp2 x).2 y2 h2, ↓reduceDIte] at hx_eq
            exact congrArg some (congrArg Subtype.val (Option.some.inj hx_eq))
      · rw [(hp1 x).1 hx, (hp2 x).1 hx]
    calc activePats.card
        = (activePats.image restrict).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card ({x // x ∈ S_zone} → Option {y // y ∈ S_zone}) := Finset.card_le_univ _
      _ = (S_zone.card + 1) ^ S_zone.card := by simp [Fintype.card_option]
      _ ≤ (K_bnd + 1) ^ K_bnd :=
          (Nat.pow_le_pow_left (Nat.add_le_add_right hS_zone_card 1) _).trans
            (Nat.pow_le_pow_right (by omega) hS_zone_card)
  -- Pigeonhole on activePats
  have hactive_ne : activePats.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hdet_sum
    exact hdet_ne hdet_sum
  obtain ⟨γ_max, hγ_mem, hγ_max⟩ := Finset.exists_max_image activePats
    (fun γ => ‖∑ σ ∈ Finset.univ.filter (fun σ => pat σ = γ),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ x, T x (σ x)‖) hactive_ne
  have hnorm_le_pigeon : ‖T.det‖ ≤ (activePats.card : ℝ) *
      ‖∑ σ ∈ Finset.univ.filter (fun σ => pat σ = γ_max),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ x, T x (σ x)‖ := by
    rw [hdet_sum]
    calc ‖∑ γ ∈ activePats, _‖
        ≤ ∑ γ ∈ activePats, ‖∑ σ ∈ Finset.univ.filter (fun σ => pat σ = γ),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ x, T x (σ x)‖ := norm_sum_le _ _
      _ ≤ ∑ _γ ∈ activePats, ‖∑ σ ∈ Finset.univ.filter (fun σ => pat σ = γ_max),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ x, T x (σ x)‖ := Finset.sum_le_sum hγ_max
      _ = (activePats.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rcases Finset.mem_filter.mp hγ_mem with ⟨hγ_img, hγ_sum_ne⟩
  rcases Finset.mem_image.mp hγ_img with ⟨σ₀, _, rfl⟩
  -- Pull back HR, HC from Fin m' × Fin b to Orbital Λ b
  let eOrbA : Orbital Λ b ≃ {p : Fin m' × Fin b // p ∈ A} :=
    { toFun := fun o =>
        ⟨(⟨Int.toNat (o.1.1 0 - lo), by
            have hxI := (mem_intervalCells_iff a0 b0 cl cr L o.1.1).mp o.1.2
            have h1 : ((Int.toNat (o.1.1 0 - lo) : ℕ) : ℤ) = o.1.1 0 - lo := Int.toNat_of_nonneg (by omega)
            omega⟩, o.2), by
          rw [hmemA]
          have hxI := (mem_intervalCells_iff a0 b0 cl cr L o.1.1).mp o.1.2
          have h1 : ((Int.toNat (o.1.1 0 - lo) : ℕ) : ℤ) = o.1.1 0 - lo := Int.toNat_of_nonneg (by omega)
          simp only
          omega⟩
      invFun := fun p =>
        (⟨fun _ => lo + (p.1.1 : ℤ), (mem_intervalCells_iff a0 b0 cl cr L _).mpr (by
            have hlt : (p.1.1 : ℕ) < n := (hmemA p.1).mp p.2
            omega)⟩, p.1.2)
      left_inv := fun o => by
        apply Prod.ext
        · apply Subtype.ext; ext i; rw [Subsingleton.elim i 0]
          have hxI := (mem_intervalCells_iff a0 b0 cl cr L o.1.1).mp o.1.2
          have h1 : ((Int.toNat (o.1.1 0 - lo) : ℕ) : ℤ) = o.1.1 0 - lo := Int.toNat_of_nonneg (by omega)
          dsimp only; omega
        · rfl
      right_inv := fun p => by
        apply Subtype.ext; apply Prod.ext
        · apply Fin.ext; dsimp only; omega
        · rfl }
  set HR_A : Finset (Fin m' × Fin b) := A.filter fun p => σ₀ p ∈ B
  set HC_A : Finset (Fin m' × Fin b) := A.filter fun q => σ₀.symm q ∈ B
  set HR : Finset (Orbital Λ b) := Finset.univ.filter fun o => (eOrbA o).1 ∈ HR_A
  set HC : Finset (Orbital Λ b) := Finset.univ.filter fun o => (eOrbA o).1 ∈ HC_A
  have hfiber := cut_fiber_det_norm_eq B T σ₀
  have hHR_card : HR.card = HR_A.card := by
    refine Finset.card_bij (fun o _ => (eOrbA o).1)
      (fun o ho => (Finset.mem_filter.mp ho).2)
      (fun o₁ _ o₂ _ h => eOrbA.injective (Subtype.ext h))
      (fun p hp => ⟨eOrbA.symm ⟨p, (Finset.mem_filter.mp hp).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hp⟩, by simp⟩)
  have hHC_card : HC.card = HC_A.card := by
    refine Finset.card_bij (fun o _ => (eOrbA o).1)
      (fun o ho => (Finset.mem_filter.mp ho).2)
      (fun o₁ _ o₂ _ h => eOrbA.injective (Subtype.ext h))
      (fun q hq => ⟨eOrbA.symm ⟨q, (Finset.mem_filter.mp hq).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hq⟩, by simp⟩)
  have hcard_eq : HR.card = HC.card := by rw [hHR_card, hHC_card]; exact hfiber.1
  -- Set up canonical enumerations and relate T submatrix to subTiltMatrix
  set retR : Finset (Orbital Λ b) := Finset.univ \ HR
  set retC : Finset (Orbital Λ b) := Finset.univ \ HC
  set eR : Fin retR.card ≃ {x // x ∈ retR} := (Fintype.equivFinOfCardEq (by simp)).symm
  set eC : Fin retR.card ≃ {x // x ∈ retC} :=
    (Fintype.equivFinOfCardEq (by
      have h1 : retR.card = retC.card := by simp [retR, retC, Finset.card_sdiff, hcard_eq]
      simp [h1])).symm
  have hretR_card_eq : retR.card = (A \ HR_A).card := by
    refine Finset.card_bij (fun o _ => (eOrbA o).1)
      (fun o ho => Finset.mem_sdiff.mpr ⟨(eOrbA o).2, fun h => (Finset.mem_sdiff.mp ho).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩)
      (fun o₁ _ o₂ _ h => eOrbA.injective (Subtype.ext h))
      (fun p hp => ⟨eOrbA.symm ⟨p, (Finset.mem_sdiff.mp hp).1⟩,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => (Finset.mem_sdiff.mp hp).2
          (by simpa using (Finset.mem_filter.mp h).2)⟩, by simp⟩)
  let eR_A : Fin (A \ HR_A).card ≃ {p // p ∈ A \ HR_A} :=
    (Equiv.cast (congrArg Fin hretR_card_eq.symm)).trans (eR.trans
      { toFun := fun x => ⟨(eOrbA x.1).1, Finset.mem_sdiff.mpr ⟨(eOrbA x.1).2, fun h =>
          (Finset.mem_sdiff.mp x.2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩⟩
        invFun := fun p => ⟨eOrbA.symm ⟨p.1, (Finset.mem_sdiff.mp p.2).1⟩,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
            (Finset.mem_sdiff.mp p.2).2 (by simpa using (Finset.mem_filter.mp h).2)⟩⟩
        left_inv := fun x => Subtype.ext (by simp)
        right_inv := fun p => Subtype.ext (by simp) })
  let eC_A : Fin (A \ HR_A).card ≃ {q // q ∈ A \ HC_A} :=
    (Equiv.cast (congrArg Fin hretR_card_eq.symm)).trans (eC.trans
      { toFun := fun y => ⟨(eOrbA y.1).1, Finset.mem_sdiff.mpr ⟨(eOrbA y.1).2, fun h =>
          (Finset.mem_sdiff.mp y.2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩⟩
        invFun := fun q => ⟨eOrbA.symm ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
            (Finset.mem_sdiff.mp q.2).2 (by simpa using (Finset.mem_filter.mp h).2)⟩⟩
        left_inv := fun y => Subtype.ext (by simp)
        right_inv := fun q => Subtype.ext (by simp) })
  have hfiber_eq := hfiber.2 eR_A eC_A
  set g : Orbital Λ b → ℝ := fun o => ((o.1.1 0 - lo : ℤ) : ℝ) * u
  set Du := (subTiltMatrix g (cleanMatrix H Λ - E • (1 : Matrix _ _ ℂ))
    (fun i => (eR i).1) (fun j => (eC j).1)).det
  have hsub_det_eq : ‖(T.submatrix (fun i => (eR_A i).1) (fun j => (eC_A j).1)).det‖ = ‖Du‖ := by
    have hcast : (T.submatrix (fun i => (eR_A i).1) (fun j => (eC_A j).1)).det =
        (T.submatrix (fun i : Fin retR.card => (eOrbA (eR i).1).1)
          (fun j : Fin retR.card => (eOrbA (eC j).1).1)).det :=
      det_submatrix_cast hretR_card_eq.symm T
        (fun i : Fin retR.card => (eOrbA (eR i).1).1)
        (fun j : Fin retR.card => (eOrbA (eC j).1).1)
    rw [hcast]
    refine congrArg (fun M : Matrix (Fin retR.card) (Fin retR.card) ℂ => ‖M.det‖) (Matrix.ext fun i j => ?_)
    have hv1 : (((eOrbA (eR i).1).1.1 : ℕ) : ℤ) = (eR i).1.1.1 0 - lo := by
      have hxI := (mem_intervalCells_iff a0 b0 cl cr L (eR i).1.1.1).mp (eR i).1.1.2
      exact Int.toNat_of_nonneg (by omega)
    have hv2 : (((eOrbA (eC j).1).1.1 : ℕ) : ℤ) = (eC j).1.1.1 0 - lo := by
      have hxI := (mem_intervalCells_iff a0 b0 cl cr L (eC j).1.1.1).mp (eC j).1.1.2
      exact Int.toNat_of_nonneg (by omega)
    exact ringMatrix1D_entry_eq_subTilt H E a0 b0 cl cr L u α (by omega)
      (eR i).1 (eC j).1 (eOrbA (eR i).1).1.1 (eOrbA (eC j).1).1.1
      hv1 ((hmemA (eOrbA (eR i).1).1).mp (eOrbA (eR i).1).2)
      hv2 ((hmemA (eOrbA (eC j).1).1).mp (eOrbA (eC j).1).2)
  -- Nonzero fiber implies K ⊆ S_zone, HR ⊆ endStrip, HC ⊆ endStrip, and 0 < ‖Du‖
  set K : Finset (Fin m' × Fin b) := Finset.univ.filter fun x => x ∈ B ∨ σ₀ x ∈ B
  have hK_nz : ∀ x ∈ K, T x (σ₀ x) ≠ 0 := by
    intro x hx hT0
    apply hγ_sum_ne
    have hprod0 : (∏ z ∈ K, ‖T z (σ₀ z)‖) = 0 := Finset.prod_eq_zero hx (by simp [hT0])
    rw [hprod0, zero_mul] at hfiber_eq
    exact norm_eq_zero.mp hfiber_eq
  have hDu_pos : 0 < ‖Du‖ := by
    rw [← hsub_det_eq]
    by_contra hle
    have h0 : ‖(T.submatrix (fun i => (eR_A i).1) (fun j => (eC_A j).1)).det‖ = 0 :=
      le_antisymm (not_lt.mp hle) (norm_nonneg _)
    rw [h0, mul_zero] at hfiber_eq
    exact hγ_sum_ne (norm_eq_zero.mp hfiber_eq)
  have hK_sub_zone : K ⊆ S_zone := by
    intro x hx
    rcases (Finset.mem_filter.mp hx).2 with hxB | hσB
    · exact Finset.mem_union_left _ hxB
    · by_cases hxB : x ∈ B
      · exact Finset.mem_union_left _ hxB
      · have hxA : x ∈ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxB⟩
        by_contra hx_not
        have hxEnd : x ∉ S_end := fun h => hx_not (Finset.mem_union_right _ h)
        exact hK_nz x hx (hcross_out x (σ₀ x) hxA hσB hxEnd)
  have hHR_end : ∀ o ∈ HR, o.1.1 ∈ endStrip := by
    intro o ho
    have hpA : (eOrbA o).1 ∈ A := (eOrbA o).2
    have hσB : σ₀ (eOrbA o).1 ∈ B := (Finset.mem_filter.mp (Finset.mem_filter.mp ho).2).2
    have hpK : (eOrbA o).1 ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hσB⟩
    have hpEnd : (eOrbA o).1 ∈ S_end := by
      by_contra hnot
      exact hK_nz _ hpK (hcross_out _ _ hpA hσB hnot)
    have hcond := (Finset.mem_filter.mp hpEnd).2
    have hv : (((eOrbA o).1.1 : ℕ) : ℤ) = o.1.1 0 - lo := by
      have hxI := (mem_intervalCells_iff a0 b0 cl cr L o.1.1).mp o.1.2
      exact Int.toNat_of_nonneg (by omega)
    refine Finset.mem_filter.mpr ⟨o.1.2, ?_⟩
    rcases hcond with h1 | h2
    · left; omega
    · right; omega
  have hHC_end : ∀ o ∈ HC, o.1.1 ∈ endStrip := by
    intro o ho
    have hqA : (eOrbA o).1 ∈ A := (eOrbA o).2
    have hpB : σ₀.symm (eOrbA o).1 ∈ B := (Finset.mem_filter.mp (Finset.mem_filter.mp ho).2).2
    have hpK : σ₀.symm (eOrbA o).1 ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hpB⟩
    have hqEnd : (eOrbA o).1 ∈ S_end := by
      by_contra hnot
      have h0 := hcross_in (σ₀.symm (eOrbA o).1) (eOrbA o).1 hpB hqA hnot
      have h0' : T (σ₀.symm (eOrbA o).1) (σ₀ (σ₀.symm (eOrbA o).1)) = 0 := by
        simpa [Equiv.apply_symm_apply] using h0
      exact hK_nz _ hpK h0'
    have hcond := (Finset.mem_filter.mp hqEnd).2
    have hv : (((eOrbA o).1.1 : ℕ) : ℤ) = o.1.1 0 - lo := by
      have hxI := (mem_intervalCells_iff a0 b0 cl cr L o.1.1).mp o.1.2
      exact Int.toNat_of_nonneg (by omega)
    refine Finset.mem_filter.mpr ⟨o.1.2, ?_⟩
    rcases hcond with h1 | h2
    · left; omega
    · right; omega
  -- Final numerical bound from hnorm_le_pigeon, hfiber_eq, hdet_ge
  set M_op := symbolOpBound1D H E |u|
  have hM_ge1 : 1 ≤ M_op := one_le_symbolOpBound1D H E (abs_nonneg u)
  have hrow_rc := (ringMatrix1D_row_col_sum_le H E hm'_pos u α le_rfl).1
  have hprod_le : (∏ x ∈ K, ‖T x (σ₀ x)‖) ≤ M_op ^ K.card := by
    have hgen : ∀ s : Finset (Fin m' × Fin b), (∏ x ∈ s, ‖T x (σ₀ x)‖) ≤ M_op ^ s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
        have ha_le : ‖T a (σ₀ a)‖ ≤ M_op :=
          (Finset.single_le_sum (fun q _ => norm_nonneg (T a q)) (Finset.mem_univ (σ₀ a))).trans (hrow_rc a)
        exact mul_le_mul ha_le ih (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by linarith only [hM_ge1])
    exact hgen K
  have hK_card_le : K.card ≤ K_bnd := (Finset.card_le_card hK_sub_zone).trans hS_zone_card
  have hM_pow_le : M_op ^ K.card ≤ M_op ^ K_bnd := pow_le_pow_right₀ hM_ge1 hK_card_le
  have hpat_le_r : (activePats.card : ℝ) ≤ ((K_bnd + 1 : ℕ) : ℝ) ^ K_bnd := by exact_mod_cast hactive_card
  have hdet_bound : ‖T.det‖ ≤ ((K_bnd + 1 : ℕ) : ℝ) ^ K_bnd * M_op ^ K_bnd * ‖Du‖ := by
    rw [hfiber_eq, hsub_det_eq] at hnorm_le_pigeon
    calc ‖T.det‖
        ≤ (activePats.card : ℝ) * ((∏ x ∈ K, ‖T x (σ₀ x)‖) * ‖Du‖) := hnorm_le_pigeon
      _ ≤ ((K_bnd + 1 : ℕ) : ℝ) ^ K_bnd * (M_op ^ K_bnd * ‖Du‖) :=
          mul_le_mul hpat_le_r (mul_le_mul_of_nonneg_right (hprod_le.trans hM_pow_le) (norm_nonneg _))
            (by positivity) (by positivity)
      _ = ((K_bnd + 1 : ℕ) : ℝ) ^ K_bnd * M_op ^ K_bnd * ‖Du‖ := by ring
  have hlog_det_le : Real.log ‖T.det‖ ≤
      (K_bnd : ℝ) * Real.log ((K_bnd + 1 : ℕ) : ℝ) + (K_bnd : ℝ) * Real.log M_op + Real.log ‖Du‖ := by
    have h1 := Real.log_le_log (norm_pos_iff.mpr hdet_ne) hdet_bound
    have hpos1 : (0 : ℝ) < ((K_bnd + 1 : ℕ) : ℝ) ^ K_bnd := by positivity
    have hpos2 : (0 : ℝ) < M_op ^ K_bnd := pow_pos (by linarith) _
    rw [Real.log_mul (mul_pos hpos1 hpos2).ne' hDu_pos.ne', Real.log_mul hpos1.ne' hpos2.ne',
      Real.log_pow, Real.log_pow] at h1
    exact h1
  have hlogM : Real.log M_op = Real.log B_base + (rH : ℝ) * |u| := by
    have hB_pos : 0 < symbolBaseConst1D H E := lt_of_lt_of_le zero_lt_one (one_le_symbolBaseConst1D H E)
    dsimp only [M_op, symbolOpBound1D, B_base, rH]
    rw [Real.log_mul hB_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hphi_le : φ ≤ ronkinReal H E (fun _ => u) :=
    csInf_le hbdd ⟨fun _ => u, rfl⟩
  have hm'_eq : (m' : ℝ) * ronkinReal H E (fun _ => u) =
      (n : ℝ) * ronkinReal H E (fun _ => u) + ((2 * rH + 2 : ℕ) : ℝ) * ronkinReal H E (fun _ => u) := by
    dsimp only [m']; push_cast; ring
  have hmn_ge : -(((2 * rH + 2 : ℕ) : ℝ) * |φ|) ≤ ((2 * rH + 2 : ℕ) : ℝ) * ronkinReal H E (fun _ => u) := by
    have h1 : -|φ| ≤ ronkinReal H E (fun _ => u) := (neg_abs_le φ).trans hphi_le
    have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (2 * rH + 2))
    linarith only [this]
  have hlogM_le : (K_bnd : ℝ) * Real.log M_op ≤ (K_bnd : ℝ) * (Real.log B_base + (rH : ℝ)) * (1 + |u|) := by
    rw [hlogM]
    have h1 : Real.log B_base + (rH : ℝ) * |u| ≤ (Real.log B_base + (rH : ℝ)) * (1 + |u|) := by
      have hb_nn : 0 ≤ Real.log B_base := Real.log_nonneg hB_ge1
      have hr_nn : 0 ≤ (rH : ℝ) := Nat.cast_nonneg _
      have hu_nn : 0 ≤ |u| := abs_nonneg u
      have hbu : 0 ≤ Real.log B_base * |u| := mul_nonneg hb_nn hu_nn
      have hexp : (Real.log B_base + (rH : ℝ)) * (1 + |u|) =
          Real.log B_base + (rH : ℝ) * |u| + Real.log B_base * |u| + (rH : ℝ) := by ring
      linarith only [hexp, hbu, hr_nn]
    have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg K_bnd)
    linarith only [this]
  have h1u : 1 ≤ 1 + |u| := by linarith only [abs_nonneg u]
  have hA1 : ((2 * rH + 2 : ℕ) : ℝ) * |φ| ≤ ((2 * rH + 2 : ℕ) : ℝ) * |φ| * (1 + |u|) := by
    have := mul_le_mul_of_nonneg_left h1u (show 0 ≤ ((2 * rH + 2 : ℕ) : ℝ) * |φ| by positivity)
    linarith only [this]
  have hA2 : (K_bnd : ℝ) * Real.log ((K_bnd + 1 : ℕ) : ℝ) ≤
      (K_bnd : ℝ) * Real.log ((K_bnd + 1 : ℕ) : ℝ) * (1 + |u|) := by
    have hnn : 0 ≤ (K_bnd : ℝ) * Real.log ((K_bnd + 1 : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)))
    have := mul_le_mul_of_nonneg_left h1u hnn
    linarith only [this]
  refine ⟨HR, HC, hcard_eq, hHR_end, hHC_end, hDu_pos, ?_⟩
  have hCcut_exp : C_cut * (1 + |u|) =
      ((2 * rH + 2 : ℕ) : ℝ) * |φ| * (1 + |u|) +
      (K_bnd : ℝ) * Real.log ((K_bnd + 1 : ℕ) : ℝ) * (1 + |u|) +
      (K_bnd : ℝ) * (Real.log B_base + (rH : ℝ)) * (1 + |u|) + (1 + |u|) := by
    dsimp only [C_cut]; ring
  have h0u : (0 : ℝ) ≤ 1 + |u| := by linarith only [h1u]
  linarith only [hdet_ge, hlog_det_le, hm'_eq, hmn_ge, hlogM_le, hA1, hA2, hCcut_exp, h0u]

/-! ## Section 4: 1D Smoothing, Bernoulli Compactness, DPP Encoding, and Balanced Minor Extraction -/

private def smooth1D (R : ℝ → ℝ) (r u : ℝ) : ℝ :=
  (2 * r)⁻¹ * ∫ y in (u - r)..(u + r), R y

private def smooth1D' (R : ℝ → ℝ) (r u : ℝ) : ℝ :=
  (R (u + r) - R (u - r)) / (2 * r)

private lemma continuous_of_lip1D {R : ℝ → ℝ} {L_lip : ℝ} (hL : 0 ≤ L_lip)
    (hR : ∀ u v : ℝ, |R v - R u| ≤ L_lip * |v - u|) : Continuous R := by
  rw [Metric.continuous_iff]
  intro u ε hε
  refine ⟨ε / (L_lip + 1), by positivity, fun v hv => ?_⟩
  rw [Real.dist_eq] at hv ⊢
  calc |R v - R u| ≤ L_lip * |v - u| := hR u v
    _ ≤ (L_lip + 1) * |v - u| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (L_lip + 1) * (ε / (L_lip + 1)) := mul_lt_mul_of_pos_left hv (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma smooth1D_hasDerivAt {R : ℝ → ℝ} (hR_cont : Continuous R) {r : ℝ} (_hr : 0 < r) (u : ℝ) :
    HasDerivAt (smooth1D R r) (smooth1D' R r u) u := by
  have hint : ∀ a b : ℝ, IntervalIntegrable R volume a b := fun a b => hR_cont.intervalIntegrable a b
  have hfun : smooth1D R r = fun x =>
      (2 * r)⁻¹ * ((∫ y in (0 : ℝ)..(x + r), R y) - (∫ y in (0 : ℝ)..(x - r), R y)) := by
    ext x
    unfold smooth1D
    congr 1
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hint 0 (x - r)) (hint (x - r) (x + r))
    linarith
  rw [hfun]
  have hd_int : ∀ a : ℝ, HasDerivAt (fun t : ℝ => ∫ y in (0 : ℝ)..t, R y) (R a) a := fun a =>
    intervalIntegral.integral_hasDerivAt_right (hint 0 a)
      (hR_cont.stronglyMeasurableAtFilter volume (nhds a)) hR_cont.continuousAt
  have hd1 : HasDerivAt (fun x : ℝ => ∫ y in (0 : ℝ)..(x + r), R y) (R (u + r) * 1) u := by
    simpa [Function.comp_def] using HasDerivAt.comp u (hd_int (u + r)) ((hasDerivAt_id u).add_const r)
  have hd2 : HasDerivAt (fun x : ℝ => ∫ y in (0 : ℝ)..(x - r), R y) (R (u - r) * 1) u := by
    simpa [Function.comp_def] using HasDerivAt.comp u (hd_int (u - r)) ((hasDerivAt_id u).sub_const r)
  have hsub := (hd1.sub hd2).const_mul (2 * r)⁻¹
  convert hsub using 1
  unfold smooth1D'
  ring

private lemma smooth1D_continuous {R : ℝ → ℝ} (hR_cont : Continuous R) {r : ℝ} (hr : 0 < r) :
    Continuous (smooth1D R r) :=
  continuous_iff_continuousAt.mpr fun u => (smooth1D_hasDerivAt hR_cont hr u).continuousAt

private lemma smooth1D_ge {R : ℝ → ℝ} (hR_cont : Continuous R) {r φ : ℝ} (hr : 0 < r)
    (hφ : ∀ y, φ ≤ R y) (u : ℝ) : φ ≤ smooth1D R r u := by
  unfold smooth1D
  have hle : u - r ≤ u + r := by linarith
  have h1 : ∫ _y in (u - r)..(u + r), φ ≤ ∫ y in (u - r)..(u + r), R y :=
    intervalIntegral.integral_mono_on hle intervalIntegrable_const (hR_cont.intervalIntegrable _ _)
      fun y _ => hφ y
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  have hlen : (u + r) - (u - r) = 2 * r := by ring
  rw [hlen] at h1
  have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ 2 * r))
  have hinv : (2 * r)⁻¹ * (2 * r * φ) = φ := by field_simp [hr.ne']
  linarith

private lemma smooth1D_zero_le {R : ℝ → ℝ} {L_lip : ℝ} (hL : 0 ≤ L_lip)
    (hR_lip : ∀ u v : ℝ, |R v - R u| ≤ L_lip * |v - u|) {r : ℝ} (hr : 0 < r) :
    smooth1D R r 0 ≤ R 0 + L_lip * r := by
  have hR_cont : Continuous R := continuous_of_lip1D hL hR_lip
  unfold smooth1D
  have hle : (0 : ℝ) - r ≤ 0 + r := by linarith
  have h1 : ∫ y in ((0 : ℝ) - r)..(0 + r), R y ≤ ∫ _y in ((0 : ℝ) - r)..(0 + r), (R 0 + L_lip * r) := by
    refine intervalIntegral.integral_mono_on hle (hR_cont.intervalIntegrable _ _) intervalIntegrable_const
      fun y hy => ?_
    have habs : |y - 0| ≤ r := by rw [sub_zero, abs_le]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hlip := (le_abs_self _).trans (hR_lip 0 y)
    have hmul := mul_le_mul_of_nonneg_left habs hL
    linarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  have hlen : (0 + r) - (0 - r) = 2 * r := by ring
  rw [hlen] at h1
  have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ 2 * r))
  have hinv : (2 * r)⁻¹ * (2 * r * (R 0 + L_lip * r)) = R 0 + L_lip * r := by field_simp [hr.ne']
  linarith

private lemma smooth1D_convex {R : ℝ → ℝ} (hR_cont : Continuous R) (hR_conv : ConvexOn ℝ Set.univ R)
    {r : ℝ} (hr : 0 < r) : ConvexOn ℝ Set.univ (smooth1D R r) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hshift : ∀ u : ℝ, smooth1D R r u = (2 * r)⁻¹ * ∫ s in (-r)..r, R (u + s) := fun u => by
    unfold smooth1D
    congr 1
    have h := intervalIntegral.integral_comp_add_left R u (a := -r) (b := r)
    have h1 : u + -r = u - r := by ring
    rw [h1] at h
    exact h.symm
  simp only [smul_eq_mul]
  rw [hshift (a * x + b * y), hshift x, hshift y]
  have hle : -r ≤ r := by linarith
  have hint_x : IntervalIntegrable (fun s => R (x + s)) volume (-r) r :=
    (hR_cont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
  have hint_y : IntervalIntegrable (fun s => R (y + s)) volume (-r) r :=
    (hR_cont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
  have hint_xy : IntervalIntegrable (fun s => R (a * x + b * y + s)) volume (-r) r :=
    (hR_cont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
  have hmono : ∫ s in (-r)..r, R (a * x + b * y + s) ≤
      ∫ s in (-r)..r, (a * R (x + s) + b * R (y + s)) := by
    refine intervalIntegral.integral_mono_on hle hint_xy ((hint_x.const_mul a).add (hint_y.const_mul b))
      fun s _ => ?_
    have hcomb : a * x + b * y + s = a • (x + s) + b • (y + s) := by
      simp only [smul_eq_mul]
      calc a * x + b * y + s = a * x + b * y + (a + b) * s := by rw [hab, one_mul]
        _ = a * (x + s) + b * (y + s) := by ring
    rw [hcomb]
    exact hR_conv.2 trivial trivial ha hb hab
  rw [intervalIntegral.integral_add (hint_x.const_mul a) (hint_y.const_mul b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ 2 * r))
  linarith

private lemma smooth1D_taylor_le {R : ℝ → ℝ} {L_lip : ℝ} (hL : 0 ≤ L_lip)
    (hR_lip : ∀ u v : ℝ, |R v - R u| ≤ L_lip * |v - u|) {r h : ℝ} (hr : 0 < r) (hh : 0 < h) (v : ℝ) :
    smooth1D R r (v + h) - smooth1D R r v ≤ h * smooth1D' R r v + (L_lip / r) * h ^ 2 ∧
    smooth1D R r (v - h) - smooth1D R r v ≤ -h * smooth1D' R r v + (L_lip / r) * h ^ 2 := by
  have hR_cont : Continuous R := continuous_of_lip1D hL hR_lip
  have hS'_lip : ∀ u₁ u₂ : ℝ, |smooth1D' R r u₁ - smooth1D' R r u₂| ≤ (L_lip / r) * |u₁ - u₂| := by
    intro u₁ u₂
    unfold smooth1D'
    rw [← sub_div, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * r)]
    have hsplit : (R (u₁ + r) - R (u₁ - r)) - (R (u₂ + r) - R (u₂ - r)) =
        (R (u₁ + r) - R (u₂ + r)) - (R (u₁ - r) - R (u₂ - r)) := by ring
    rw [hsplit]
    have h1 := hR_lip (u₂ + r) (u₁ + r)
    have h2 := hR_lip (u₂ - r) (u₁ - r)
    have hd1 : (u₁ + r) - (u₂ + r) = u₁ - u₂ := by ring
    have hd2 : (u₁ - r) - (u₂ - r) = u₁ - u₂ := by ring
    rw [hd1] at h1; rw [hd2] at h2
    have htri := (abs_sub _ _).trans (add_le_add h1 h2)
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * r)]
    have hrhs : (L_lip / r) * |u₁ - u₂| * (2 * r) = 2 * L_lip * |u₁ - u₂| := by field_simp [hr.ne']
    linarith
  constructor
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (smooth1D R r) (smooth1D' R r) (by linarith : v < v + h)
      (smooth1D_continuous hR_cont hr).continuousOn
      (fun x _ => smooth1D_hasDerivAt hR_cont hr x)
    have hdiff : smooth1D R r (v + h) - smooth1D R r v = h * smooth1D' R r c := by
      have h1 : (v + h) - v = h := by ring
      rw [h1, eq_div_iff hh.ne'] at hslope
      linarith
    have hcv : |c - v| ≤ h := by rw [abs_le]; exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
    have hd := (le_abs_self _).trans (hS'_lip c v)
    have hmul := mul_le_mul_of_nonneg_left hcv (div_nonneg hL hr.le)
    have hmul_h := mul_le_mul_of_nonneg_left (hd.trans hmul) hh.le
    nlinarith [hdiff, hmul_h]
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (smooth1D R r) (smooth1D' R r) (by linarith : v - h < v)
      (smooth1D_continuous hR_cont hr).continuousOn
      (fun x _ => smooth1D_hasDerivAt hR_cont hr x)
    have hdiff : smooth1D R r (v - h) - smooth1D R r v = -h * smooth1D' R r c := by
      have h1 : v - (v - h) = h := by ring
      rw [h1, eq_div_iff hh.ne'] at hslope
      linarith
    have hcv : |v - c| ≤ h := by rw [abs_le]; exact ⟨by linarith [hc.2], by linarith [hc.1]⟩
    have hd := (le_abs_self _).trans (hS'_lip v c)
    have hmul := mul_le_mul_of_nonneg_left hcv (div_nonneg hL hr.le)
    have hmul_h := mul_le_mul_of_nonneg_left (hd.trans hmul) hh.le
    nlinarith [hdiff, hmul_h]

private lemma smooth1D_ball_minimizer {R : ℝ → ℝ} {L_lip φ r V : ℝ}
    (hL : 0 ≤ L_lip) (hR_lip : ∀ u v : ℝ, |R v - R u| ≤ L_lip * |v - u|)
    (hR_conv : ConvexOn ℝ Set.univ R) (hφ : ∀ y, φ ≤ R y) (hr : 0 < r) (hV : 0 < V) :
    ∃ v : ℝ, |v| ≤ V ∧
      v * smooth1D' R r v ≤ 0 ∧
      |smooth1D' R r v| ≤ (R 0 + L_lip * r - φ) / V := by
  have hR_cont : Continuous R := continuous_of_lip1D hL hR_lip
  have hS_cont : Continuous (smooth1D R r) := smooth1D_continuous hR_cont hr
  have hS_conv : ConvexOn ℝ Set.univ (smooth1D R r) := smooth1D_convex hR_cont hR_conv hr
  have hne : (Set.Icc (-V) V).Nonempty := ⟨0, by linarith, by linarith⟩
  obtain ⟨v, hv_mem, hv_min⟩ := isCompact_Icc.exists_isMinOn hne hS_cont.continuousOn
  have hv_abs : |v| ≤ V := abs_le.mpr hv_mem
  -- 1st-order optimality: ∀ w ∈ [-V, V], 0 ≤ smooth1D' R r v * (w - v)
  have hopt : ∀ w ∈ Set.Icc (-V) V, 0 ≤ smooth1D' R r v * (w - v) := by
    intro w hw
    have hderiv_line : HasDerivAt (fun t : ℝ => smooth1D R r (v + t * (w - v)))
        (smooth1D' R r v * (w - v)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => v + t * (w - v)) (w - v) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w - v)).const_add v
      have h2 := HasDerivAt.comp (0 : ℝ) (smooth1D_hasDerivAt hR_cont hr (v + 0 * (w - v))) h1
      simpa [Function.comp_def] using h2
    have htend : Tendsto (fun t : ℝ => (smooth1D R r (v + t * (w - v)) - smooth1D R r v) / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (smooth1D' R r v * (w - v))) := by
      have hslope := hderiv_line.tendsto_slope_zero_right
      simpa [smul_eq_mul, div_eq_inv_mul] using hslope
    have hnn : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        0 ≤ (smooth1D R r (v + t * (w - v)) - smooth1D R r v) / t := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hpt : v + t * (w - v) ∈ Set.Icc (-V) V := by
        have hconv := convex_Icc (-V) V hv_mem hw (show 0 ≤ 1 - t by linarith [ht.2]) ht.1.le (by ring)
        simpa [smul_eq_mul, show (1 - t) * v + t * w = v + t * (w - v) by ring] using hconv
      exact div_nonneg (sub_nonneg.mpr (hv_min hpt)) ht.1.le
    exact ge_of_tendsto htend hnn
  -- Convex tangent inequality: smooth1D R r v + smooth1D' R r v * (-v) ≤ smooth1D R r 0
  have htan : smooth1D R r v + smooth1D' R r v * (-v) ≤ smooth1D R r 0 := by
    have hderiv_line : HasDerivAt (fun t : ℝ => smooth1D R r (v + t * (-v)))
        (smooth1D' R r v * (-v)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => v + t * (-v)) (-v) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (-v)).const_add v
      have h2 := HasDerivAt.comp (0 : ℝ) (smooth1D_hasDerivAt hR_cont hr (v + 0 * (-v))) h1
      simpa [Function.comp_def] using h2
    have htend : Tendsto (fun t : ℝ => (smooth1D R r (v + t * (-v)) - smooth1D R r v) / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (smooth1D' R r v * (-v))) := by
      simpa [smul_eq_mul, div_eq_inv_mul] using hderiv_line.tendsto_slope_zero_right
    have hle : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (smooth1D R r (v + t * (-v)) - smooth1D R r v) / t ≤ smooth1D R r 0 - smooth1D R r v := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hpt : v + t * (-v) = (1 - t) • v + t • (0 : ℝ) := by simp [smul_eq_mul]; ring
      have hc := hS_conv.2 (x := v) (y := (0 : ℝ)) trivial trivial (show 0 ≤ 1 - t by linarith [ht.2]) ht.1.le (by ring)
      rw [← hpt, smul_eq_mul, smul_eq_mul] at hc
      rw [div_le_iff₀ ht.1]
      linarith
    have hlim := le_of_tendsto htend hle
    linarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-V) V := ⟨by linarith, by linarith⟩
  have hprod_le : v * smooth1D' R r v ≤ 0 := by
    have := hopt 0 h0_mem
    linarith
  have hnum_le : smooth1D' R r v * (-v) ≤ R 0 + L_lip * r - φ := by
    have h1 := smooth1D_ge hR_cont hr hφ v
    have h2 := smooth1D_zero_le hL hR_lip hr
    linarith
  have hgrad_abs : |smooth1D' R r v| ≤ (R 0 + L_lip * r - φ) / V := by
    rw [le_div_iff₀ hV]
    rcases lt_trichotomy (smooth1D' R r v) 0 with hneg | hzero | hpos
    · have hV_opt := hopt V ⟨by linarith, le_rfl⟩
      have hv_eq : v = V := by nlinarith [hv_mem.2]
      rw [abs_of_neg hneg]
      rw [hv_eq] at hnum_le ⊢
      have hrew : -smooth1D' R r V * V = smooth1D' R r V * -V := by ring
      rw [hrew]; exact hnum_le
    · rw [hzero, abs_zero, zero_mul]
      have := hφ 0
      nlinarith
    · have hV_opt := hopt (-V) ⟨le_rfl, by linarith⟩
      have hv_eq : v = -V := by nlinarith [hv_mem.1]
      rw [abs_of_pos hpos]
      rw [hv_eq] at hnum_le ⊢
      have hrew : smooth1D' R r (-V) * V = smooth1D' R r (-V) * - -V := by ring
      rw [hrew]; exact hnum_le
  exact ⟨v, hv_abs, hprod_le, hgrad_abs⟩

private lemma smooth1D_riemann_approx {R : ℝ → ℝ} {L_lip : ℝ} (hL : 0 ≤ L_lip)
    (hR_lip : ∀ u v : ℝ, |R v - R u| ≤ L_lip * |v - u|) {r : ℝ} (hr : 0 < r)
    (v : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    let u : Fin N → ℝ := fun k => v - r + 2 * r * ((k.1 : ℝ) + 1 / 2) / (N : ℝ)
    |(N : ℝ)⁻¹ * (∑ k : Fin N, R (u k)) - smooth1D R r v| ≤ L_lip * (2 * r / (N : ℝ)) := by
  intro u
  have hR_cont : Continuous R := continuous_of_lip1D hL hR_lip
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let pts : ℕ → ℝ := fun k => v - r + 2 * r * (k : ℝ) / (N : ℝ)
  have hpts_mono : ∀ k : ℕ, pts k ≤ pts (k + 1) := fun k => by
    dsimp only [pts]
    have : 2 * r * (k : ℝ) / (N : ℝ) ≤ 2 * r * ((k + 1 : ℕ) : ℝ) / (N : ℝ) := by
      apply div_le_div_of_nonneg_right _ hN_pos.le
      push_cast; nlinarith
    linarith
  have hpts0 : pts 0 = v - r := by simp [pts]
  have hptsN : pts N = v + r := by
    dsimp only [pts]
    have : 2 * r * (N : ℝ) / (N : ℝ) = 2 * r := mul_div_cancel_right₀ (2 * r) hN_pos.ne'
    linarith
  have hsum_int : ∫ y in (v - r)..(v + r), R y = ∑ k ∈ Finset.range N, ∫ y in pts k..pts (k + 1), R y := by
    rw [← hpts0, ← hptsN]
    exact (intervalIntegral.sum_integral_adjacent_intervals fun k _ =>
      hR_cont.intervalIntegrable (pts k) (pts (k + 1))).symm
  have hsum_const : (2 * r) * ((N : ℝ)⁻¹ * ∑ k : Fin N, R (u k)) =
      ∑ k : Fin N, ∫ _y in pts k.1..pts (k.1 + 1), R (u k) := by
    have hterm : ∀ k : Fin N, ∫ _y in pts k.1..pts (k.1 + 1), R (u k) = (2 * r / (N : ℝ)) * R (u k) := by
      intro k
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hlen : pts (k.1 + 1) - pts k.1 = 2 * r / (N : ℝ) := by
        dsimp only [pts]; push_cast; ring
      rw [hlen]
    simp_rw [hterm, ← Finset.mul_sum]
    ring
  have hdiff_eq : (N : ℝ)⁻¹ * (∑ k : Fin N, R (u k)) - smooth1D R r v =
      (2 * r)⁻¹ * ∑ k : Fin N, ∫ y in pts k.1..pts (k.1 + 1), (R (u k) - R y) := by
    unfold smooth1D
    rw [hsum_int, ← Fin.sum_univ_eq_sum_range (fun k => ∫ y in pts k..pts (k + 1), R y) N]
    have hsub : (∑ k : Fin N, ∫ y in pts k.1..pts (k.1 + 1), (R (u k) - R y)) =
        (∑ k : Fin N, ∫ _y in pts k.1..pts (k.1 + 1), R (u k)) -
        (∑ k : Fin N, ∫ y in pts k.1..pts (k.1 + 1), R y) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ =>
        intervalIntegral.integral_sub intervalIntegrable_const (hR_cont.intervalIntegrable _ _)
    rw [hsub, ← hsum_const]
    have h2r : (2 * r) ≠ 0 := by linarith
    field_simp [h2r]
  rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr (by linarith : (0 : ℝ) < 2 * r))]
  have hbound_k : ∀ k : Fin N,
      |∫ y in pts k.1..pts (k.1 + 1), (R (u k) - R y)| ≤
        (2 * r / (N : ℝ)) * (L_lip * (2 * r / (N : ℝ))) := by
    intro k
    have hle := hpts_mono k.1
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := pts k.1) (b := pts (k.1 + 1))
      (f := fun y => R (u k) - R y) (C := L_lip * (2 * r / (N : ℝ))) fun y hy => by
      rw [Set.uIoc_of_le hle] at hy
      rw [Real.norm_eq_abs]
      have hdist : |u k - y| ≤ 2 * r / (N : ℝ) := by
        have hlen : pts (k.1 + 1) - pts k.1 = 2 * r / (N : ℝ) := by
          dsimp only [pts]; push_cast; ring
        have hu_lo : pts k.1 ≤ u k := by
          dsimp only [pts, u]
          have : 0 ≤ 2 * r * (1 / 2) / (N : ℝ) := by positivity
          have h1 : 2 * r * ((k.1 : ℝ) + 1 / 2) / (N : ℝ) =
              2 * r * (k.1 : ℝ) / (N : ℝ) + 2 * r * (1 / 2) / (N : ℝ) := by ring
          linarith
        have hu_hi : u k ≤ pts (k.1 + 1) := by
          dsimp only [pts, u]
          have : 0 ≤ 2 * r * (1 / 2) / (N : ℝ) := by positivity
          have h1 : 2 * r * ((k.1 + 1 : ℕ) : ℝ) / (N : ℝ) =
              2 * r * ((k.1 : ℝ) + 1 / 2) / (N : ℝ) + 2 * r * (1 / 2) / (N : ℝ) := by push_cast; ring
          linarith
        rw [abs_le]
        exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
      exact (hR_lip y (u k)).trans (mul_le_mul_of_nonneg_left hdist hL)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)] at hnorm
    have hlen : pts (k.1 + 1) - pts k.1 = 2 * r / (N : ℝ) := by dsimp only [pts]; push_cast; ring
    rw [hlen] at hnorm
    linarith
  have hsum_le : |∑ k : Fin N, ∫ y in pts k.1..pts (k.1 + 1), (R (u k) - R y)| ≤
      (N : ℝ) * ((2 * r / (N : ℝ)) * (L_lip * (2 * r / (N : ℝ)))) := by
    calc |∑ k : Fin N, _|
        ≤ ∑ k : Fin N, |∫ y in pts k.1..pts (k.1 + 1), (R (u k) - R y)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin N, (2 * r / (N : ℝ)) * (L_lip * (2 * r / (N : ℝ))) :=
          Finset.sum_le_sum fun k _ => hbound_k k
      _ = (N : ℝ) * ((2 * r / (N : ℝ)) * (L_lip * (2 * r / (N : ℝ)))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc (2 * r)⁻¹ * |∑ k : Fin N, ∫ y in pts k.1..pts (k.1 + 1), (R (u k) - R y)|
      ≤ (2 * r)⁻¹ * ((N : ℝ) * ((2 * r / (N : ℝ)) * (L_lip * (2 * r / (N : ℝ))))) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ 2 * r))
    _ = L_lip * (2 * r / (N : ℝ)) := by field_simp [hr.ne', hN_pos.ne']

/-- Explicit subset-sum formula for the `target`-th coefficient of `z^cJ ∏_{i < M0} (1 - p_i + p_i z)`. -/
private def bernCoeff (M0 cJ target : ℕ) (p : Fin M0 → ℝ) : ℝ :=
  if cJ ≤ target then
    ∑ S ∈ (Finset.univ : Finset (Fin M0)).powersetCard (target - cJ),
      (∏ i ∈ S, p i) * (∏ i ∈ Finset.univ \ S, (1 - p i))
  else 0

private lemma bernCoeff_continuous (M0 cJ target : ℕ) :
    Continuous (bernCoeff M0 cJ target) := by
  unfold bernCoeff
  split_ifs
  · fun_prop
  · exact continuous_const

private lemma bernCoeff_eq_poly_coeff {M0 cJ target : ℕ} (p : Fin M0 → ℝ) :
    (Polynomial.X ^ cJ * ∏ i : Fin M0, (Polynomial.C (1 - p i) + Polynomial.C (p i) * Polynomial.X)).coeff target =
      bernCoeff M0 cJ target p := by
  have hprod : (∏ i : Fin M0, (Polynomial.C (1 - p i) + Polynomial.C (p i) * Polynomial.X)) =
      ∑ S ∈ (Finset.univ : Finset (Fin M0)).powerset,
        Polynomial.C ((∏ i ∈ S, p i) * (∏ i ∈ Finset.univ \ S, (1 - p i))) * Polynomial.X ^ S.card := by
    have hcomm : (∏ i : Fin M0, (Polynomial.C (1 - p i) + Polynomial.C (p i) * Polynomial.X)) =
        ∏ i : Fin M0, (Polynomial.C (p i) * Polynomial.X + Polynomial.C (1 - p i)) :=
      Finset.prod_congr rfl fun i _ => add_comm _ _
    rw [hcomm, Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    have h1 : (∏ i ∈ Finset.univ \ S, Polynomial.C (1 - p i)) =
        Polynomial.C (∏ i ∈ Finset.univ \ S, (1 - p i)) := (map_prod Polynomial.C _ _).symm
    have h2 : (∏ i ∈ S, (Polynomial.C (p i) * Polynomial.X)) =
        Polynomial.C (∏ i ∈ S, p i) * Polynomial.X ^ S.card := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, map_prod Polynomial.C]
    rw [h1, h2, map_mul]
    ring
  rw [hprod, Finset.mul_sum, Polynomial.finsetSum_coeff]
  have hterm : ∀ S ∈ (Finset.univ : Finset (Fin M0)).powerset,
      (Polynomial.X ^ cJ * (Polynomial.C ((∏ i ∈ S, p i) * (∏ i ∈ Finset.univ \ S, (1 - p i))) *
        Polynomial.X ^ S.card)).coeff target =
      if cJ + S.card = target then (∏ i ∈ S, p i) * (∏ i ∈ Finset.univ \ S, (1 - p i)) else 0 := by
    intro S _
    have hrew : Polynomial.X ^ cJ * (Polynomial.C ((∏ i ∈ S, p i) * (∏ i ∈ Finset.univ \ S, (1 - p i))) *
        Polynomial.X ^ S.card) =
        Polynomial.C ((∏ i ∈ S, p i) * (∏ i ∈ Finset.univ \ S, (1 - p i))) * Polynomial.X ^ (cJ + S.card) := by
      rw [pow_add]; ring
    rw [hrew, Polynomial.coeff_C_mul_X_pow]
    by_cases h : target = cJ + S.card
    · subst h; simp
    · have h' : cJ + S.card ≠ target := Ne.symm h
      simp [h, h']
  rw [Finset.sum_congr rfl hterm]
  unfold bernCoeff
  by_cases hle : cJ ≤ target
  · simp only [hle, ↓reduceIte]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_powersetCard]
    omega
  · simp only [hle, ↓reduceIte]
    refine Finset.sum_eq_zero fun S _ => ?_
    have : cJ + S.card ≠ target := by omega
    simp [this]

private lemma bernCoeff_pos_of_sum_eq {M0 cJ target : ℕ} (p : Fin M0 → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hsum : (cJ : ℝ) + ∑ i : Fin M0, p i = (target : ℝ)) :
    0 < bernCoeff M0 cJ target p := by
  set S1 : Finset (Fin M0) := Finset.univ.filter fun i => p i = 1
  set Sf : Finset (Fin M0) := Finset.univ.filter fun i => 0 < p i ∧ p i < 1
  have hdisj : Disjoint S1 Sf := Finset.disjoint_left.mpr fun i h1 hf => by
    have hp1 := (Finset.mem_filter.mp h1).2
    have hpf := (Finset.mem_filter.mp hf).2
    linarith
  have hsum_split : ∑ i : Fin M0, p i = (S1.card : ℝ) + ∑ i ∈ Sf, p i := by
    have hsub : S1 ∪ Sf ⊆ Finset.univ := Finset.subset_univ _
    have hzero : ∀ i ∈ Finset.univ \ (S1 ∪ Sf), p i = 0 := by
      intro i hi
      have hnot := (Finset.mem_sdiff.mp hi).2
      have hnot1 : p i ≠ 1 := fun h => hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      have hnotf : ¬ (0 < p i ∧ p i < 1) := fun h => hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      have h01 := hp i
      have hlt1 : p i < 1 := lt_of_le_of_ne h01.2 hnot1
      by_contra hne0
      have hpos : 0 < p i := lt_of_le_of_ne h01.1 (Ne.symm hne0)
      exact hnotf ⟨hpos, hlt1⟩
    calc ∑ i : Fin M0, p i
        = (∑ i ∈ S1 ∪ Sf, p i) + ∑ i ∈ Finset.univ \ (S1 ∪ Sf), p i :=
          (Finset.sum_sdiff hsub).symm.trans (add_comm _ _)
      _ = ∑ i ∈ S1 ∪ Sf, p i := by rw [Finset.sum_eq_zero hzero, add_zero]
      _ = (∑ i ∈ S1, p i) + ∑ i ∈ Sf, p i := Finset.sum_union hdisj
      _ = (S1.card : ℝ) + ∑ i ∈ Sf, p i := by
          congr 1
          rw [Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hSf_nn : 0 ≤ ∑ i ∈ Sf, p i := Finset.sum_nonneg fun i _ => (hp i).1
  have hSf_le : ∑ i ∈ Sf, p i ≤ (Sf.card : ℝ) := by
    calc ∑ i ∈ Sf, p i ≤ ∑ _i ∈ Sf, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hp i).2
      _ = (Sf.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcJ_le : cJ + S1.card ≤ target := by
    have : ((cJ + S1.card : ℕ) : ℝ) ≤ (target : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have htarget_le : target ≤ cJ + S1.card + Sf.card := by
    have : (target : ℝ) ≤ ((cJ + S1.card + Sf.card : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq (show target - cJ - S1.card ≤ Sf.card by omega)
  set S : Finset (Fin M0) := S1 ∪ T
  have hS_disj : Disjoint S1 T := Disjoint.mono_right hT_sub hdisj
  have hS_card : S.card = target - cJ := by
    rw [Finset.card_union_of_disjoint hS_disj, hT_card]; omega
  have hS_mem : S ∈ (Finset.univ : Finset (Fin M0)).powersetCard (target - cJ) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS_card⟩
  have hterm_pos : 0 < (∏ i ∈ S, p i) * (∏ i ∈ Finset.univ \ S, (1 - p i)) := by
    refine mul_pos (Finset.prod_pos fun i hi => ?_) (Finset.prod_pos fun i hi => ?_)
    · rcases Finset.mem_union.mp hi with h1 | hT
      · rw [(Finset.mem_filter.mp h1).2]; exact zero_lt_one
      · exact (Finset.mem_filter.mp (hT_sub hT)).2.1
    · have hnotS : i ∉ S := (Finset.mem_sdiff.mp hi).2
      have hnot1 : p i ≠ 1 := fun h => hnotS (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      linarith [lt_of_le_of_ne (hp i).2 hnot1]
  unfold bernCoeff
  have hcle : cJ ≤ target := by omega
  simp only [hcle, ↓reduceIte]
  refine lt_of_lt_of_le hterm_pos (Finset.single_le_sum
    (f := fun S' => (∏ i ∈ S', p i) * (∏ i ∈ Finset.univ \ S', (1 - p i))) (fun S' _ => ?_) hS_mem)
  exact mul_nonneg (Finset.prod_nonneg fun i _ => (hp i).1)
    (Finset.prod_nonneg fun i _ => by linarith [(hp i).2])

/-- **Bernoulli-sum compactness lemma** (Section 9, Corollary 9.2):
For fixed `M0` and `target ≤ M0`, there exist `δ0 > 0` and `c0 > 0` such that ANY sum of at most
`M0` independent Bernoullis plus a deterministic offset `cJ` whose mean is within `δ0` of `target`
places probability at least `c0` on the exact integer `target`. -/
private lemma bernoulli_sum_target_prob_lower (M0 target : ℕ) :
    ∃ (δ0 c0 : ℝ), 0 < δ0 ∧ 0 < c0 ∧
      ∀ {k cJ : ℕ} (p : Fin k → ℝ), k ≤ M0 →
        (∀ i, 0 ≤ p i ∧ p i ≤ 1) →
        |(cJ : ℝ) + (∑ i : Fin k, p i) - (target : ℝ)| ≤ δ0 →
        ∀ (P : Polynomial ℝ),
          (∀ z : ℝ, P.eval z = z ^ cJ * ∏ i : Fin k, (1 - p i + p i * z)) →
          c0 ≤ P.coeff target := by
  have hfixed : ∀ cJ ∈ Finset.range (target + 1),
      ∃ (δ c : ℝ), 0 < δ ∧ 0 < c ∧
        ∀ p : Fin M0 → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ 1) →
          |(cJ : ℝ) + (∑ i : Fin M0, p i) - (target : ℝ)| ≤ δ →
          c ≤ bernCoeff M0 cJ target p := by
    intro cJ _
    by_contra hnot
    push Not at hnot
    have hseq : ∀ n : ℕ, ∃ p : Fin M0 → ℝ,
        (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧
        |(cJ : ℝ) + (∑ i : Fin M0, p i) - (target : ℝ)| ≤ ((n + 1 : ℕ) : ℝ)⁻¹ ∧
        bernCoeff M0 cJ target p < ((n + 1 : ℕ) : ℝ)⁻¹ := fun n =>
      hnot ((n + 1 : ℕ) : ℝ)⁻¹ ((n + 1 : ℕ) : ℝ)⁻¹ (by positivity) (by positivity)
    choose p_seq hp01 hmean hcoeff using hseq
    let K : Set (Fin M0 → ℝ) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1
    have hK_compact : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
    obtain ⟨p_lim, hp_lim_mem, φ, hφ_mono, hφ_lim⟩ :=
      hK_compact.tendsto_subseq fun n => fun i _ => hp01 n i
    have hinv_tend : Tendsto (fun n : ℕ => (((φ n + 1 : ℕ) : ℝ)⁻¹)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      exact h1.comp hφ_mono.tendsto_atTop
    have hmean_tend : Tendsto (fun n : ℕ => |(cJ : ℝ) + (∑ i : Fin M0, p_seq (φ n) i) - (target : ℝ)|)
        atTop (nhds |(cJ : ℝ) + (∑ i : Fin M0, p_lim i) - (target : ℝ)|) := by
      have hcont : Continuous (fun p : Fin M0 → ℝ => |(cJ : ℝ) + (∑ i : Fin M0, p i) - (target : ℝ)|) := by
        fun_prop
      exact (hcont.tendsto p_lim).comp hφ_lim
    have hmean_eq0 : |(cJ : ℝ) + (∑ i : Fin M0, p_lim i) - (target : ℝ)| = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto hmean_tend hinv_tend (Eventually.of_forall fun n => hmean (φ n)))
        (abs_nonneg _)
    have hsum_eq : (cJ : ℝ) + ∑ i : Fin M0, p_lim i = (target : ℝ) := sub_eq_zero.mp (abs_eq_zero.mp hmean_eq0)
    have hcoeff_tend : Tendsto (fun n : ℕ => bernCoeff M0 cJ target (p_seq (φ n)))
        atTop (nhds (bernCoeff M0 cJ target p_lim)) :=
      ((bernCoeff_continuous M0 cJ target).tendsto p_lim).comp hφ_lim
    have hcoeff_le0 : bernCoeff M0 cJ target p_lim ≤ 0 :=
      le_of_tendsto_of_tendsto hcoeff_tend hinv_tend (Eventually.of_forall fun n => (hcoeff (φ n)).le)
    have hpos := bernCoeff_pos_of_sum_eq p_lim (fun i => hp_lim_mem i trivial) hsum_eq
    linarith
  choose δ_fn c_fn hδ_pos hc_pos hbound using fun cJ : {x // x ∈ Finset.range (target + 1)} => hfixed cJ.1 cJ.2
  have hne : (Finset.univ : Finset {x // x ∈ Finset.range (target + 1)}).Nonempty :=
    ⟨⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩, Finset.mem_univ _⟩
  set δ_min := (Finset.univ : Finset {x // x ∈ Finset.range (target + 1)}).inf' hne δ_fn
  set c_min := (Finset.univ : Finset {x // x ∈ Finset.range (target + 1)}).inf' hne c_fn
  have hδ_min_pos : 0 < δ_min := (Finset.lt_inf'_iff hne).mpr fun x _ => hδ_pos x
  have hc_min_pos : 0 < c_min := (Finset.lt_inf'_iff hne).mpr fun x _ => hc_pos x
  refine ⟨min (1 / 2) δ_min, c_min, lt_min (by norm_num) hδ_min_pos, hc_min_pos, ?_⟩
  intro k cJ p hk hp01 hmean P hP_eval
  have hcJ_le : cJ ≤ target := by
    have h1 : |(cJ : ℝ) + (∑ i : Fin k, p i) - (target : ℝ)| ≤ 1 / 2 := hmean.trans (min_le_left _ _)
    have hsum_nn : 0 ≤ ∑ i : Fin k, p i := Finset.sum_nonneg fun i _ => (hp01 i).1
    have h2 : (cJ : ℝ) ≤ (target : ℝ) + 1 / 2 := by linarith [(abs_le.mp h1).2]
    by_contra hgt
    push Not at hgt
    have : ((target + 1 : ℕ) : ℝ) ≤ (cJ : ℝ) := by exact_mod_cast hgt
    push_cast at this; linarith
  let p' : Fin M0 → ℝ := fun j => if h : j.1 < k then p ⟨j.1, h⟩ else 0
  have hp'01 : ∀ j : Fin M0, 0 ≤ p' j ∧ p' j ≤ 1 := fun j => by
    dsimp only [p']; split_ifs with h
    · exact hp01 ⟨j.1, h⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hsum_pad : ∑ j : Fin M0, p' j = ∑ i : Fin k, p i := by
    have h1 : ∑ j : Fin M0, p' j = ∑ j ∈ Finset.univ.filter (fun j : Fin M0 => j.1 < k), p' j := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
      have hnot : ¬ j.1 < k := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [p', hnot]
    rw [h1]
    refine Finset.sum_bij (fun j hj => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin k))
      (fun _ _ => Finset.mem_univ _)
      (fun j₁ _ j₂ _ h => Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
      (fun i _ => ⟨⟨i.1, lt_of_lt_of_le i.2 hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, Fin.ext rfl⟩)
      (fun j hj => by simp [p', (Finset.mem_filter.mp hj).2])
  have hprod_pad : ∀ z : ℝ, (∏ j : Fin M0, (1 - p' j + p' j * z)) = ∏ i : Fin k, (1 - p i + p i * z) := by
    intro z
    have h1 : (∏ j : Fin M0, (1 - p' j + p' j * z)) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin M0 => j.1 < k), (1 - p' j + p' j * z) := by
      symm
      refine Finset.prod_subset (Finset.filter_subset _ _) fun j _ hj => ?_
      have hnot : ¬ j.1 < k := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [p', hnot]
    rw [h1]
    refine Finset.prod_bij (fun j hj => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin k))
      (fun _ _ => Finset.mem_univ _)
      (fun j₁ _ j₂ _ h => Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
      (fun i _ => ⟨⟨i.1, lt_of_lt_of_le i.2 hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, Fin.ext rfl⟩)
      (fun j hj => by simp [p', (Finset.mem_filter.mp hj).2])
  have hP_eq : P = Polynomial.X ^ cJ * ∏ j : Fin M0, (Polynomial.C (1 - p' j) + Polynomial.C (p' j) * Polynomial.X) := by
    apply Polynomial.funext
    intro z
    rw [hP_eval z, ← hprod_pad z]
    simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_prod, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X]
  rw [hP_eq, bernCoeff_eq_poly_coeff]
  let idx : {x // x ∈ Finset.range (target + 1)} := ⟨cJ, Finset.mem_range.mpr (by omega)⟩
  have hc_le : c_min ≤ c_fn idx := Finset.inf'_le c_fn (Finset.mem_univ idx)
  have hδ_le : δ_min ≤ δ_fn idx := Finset.inf'_le δ_fn (Finset.mem_univ idx)
  refine hc_le.trans (hbound idx p' hp'01 ?_)
  rw [hsum_pad]
  exact hmean.trans ((min_le_right _ _).trans hδ_le)

/-- Derivative at `z = 1` of a Bernoulli-sum PGF `z ^ cJ * ∏ i, (1 - p i + p i * z)` equals `cJ + ∑ p i`. -/
private lemma bernoulli_pgf_mean_eq1D {α : Type*} [DecidableEq α] (F : Finset α)
    (π : α → ℝ) (X : α → ℕ) {k cJ : ℕ} (p : Fin k → ℝ)
    (hpgf : ∀ z : ℝ, ∑ I ∈ F, π I * z ^ (X I) = z ^ cJ * ∏ i : Fin k, (1 - p i + p i * z)) :
    ∑ I ∈ F, π I * (X I : ℝ) = (cJ : ℝ) + ∑ i : Fin k, p i := by
  have hL : HasDerivAt (fun z : ℝ => ∑ I ∈ F, π I * z ^ (X I))
      (∑ I ∈ F, π I * ((X I : ℝ) * (1 : ℝ) ^ (X I - 1))) 1 :=
    HasDerivAt.fun_sum fun I _ => (hasDerivAt_pow (X I) (1 : ℝ)).const_mul (π I)
  have hprod_deriv : ∀ (s : Finset (Fin k)),
      HasDerivAt (fun z : ℝ => ∏ i ∈ s, (1 - p i + p i * z)) (∑ i ∈ s, p i) 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [hasDerivAt_const]
    | @insert a t ha ih =>
      simp_rw [Finset.prod_insert ha]
      rw [Finset.sum_insert ha]
      have ha_d : HasDerivAt (fun z : ℝ => 1 - p a + p a * z) (p a) 1 := by
        simpa using ((hasDerivAt_id (1 : ℝ)).const_mul (p a)).const_add (1 - p a)
      have hmul := ha_d.mul ih
      have hval1 : 1 - p a + p a * (1 : ℝ) = 1 := by ring
      have hval2 : ∏ i ∈ t, (1 - p i + p i * (1 : ℝ)) = 1 :=
        Finset.prod_eq_one fun i _ => by ring
      rw [hval1, hval2, mul_one, one_mul] at hmul
      exact hmul
  have hR : HasDerivAt (fun z : ℝ => z ^ cJ * ∏ i : Fin k, (1 - p i + p i * z))
      ((cJ : ℝ) + ∑ i : Fin k, p i) 1 := by
    have h1 := (hasDerivAt_pow cJ (1 : ℝ)).mul (hprod_deriv Finset.univ)
    have hval2 : ∏ i : Fin k, (1 - p i + p i * (1 : ℝ)) = 1 :=
      Finset.prod_eq_one fun i _ => by ring
    have h1' : HasDerivAt (fun z : ℝ => z ^ cJ * ∏ i : Fin k, (1 - p i + p i * z))
        ((cJ : ℝ) * (1 : ℝ) ^ (cJ - 1) * (∏ i : Fin k, (1 - p i + p i * (1 : ℝ))) +
          (1 : ℝ) ^ cJ * (∑ i : Fin k, p i)) 1 := h1
    simpa [one_pow, mul_one, one_mul, hval2] using h1'
  have hfun : (fun z : ℝ => ∑ I ∈ F, π I * z ^ (X I)) =
      fun z : ℝ => z ^ cJ * ∏ i : Fin k, (1 - p i + p i * z) := funext hpgf
  rw [hfun] at hL
  have heq := hL.unique hR
  simpa [one_pow, mul_one] using heq

/-- Horizontal DPP block matrix `[A | I_m]` of size `m × (2 * m)`: for any `m`-column subset `I`
selecting `retC ⊆ Fin m` from the left block and `HR ⊆ Fin m` from the right block,
`‖(M[:, I]).det‖ = ‖(A[univ \ HR, retC]).det‖`. -/
private def dppBlockMatrix1D {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin m) (Fin (2 * m)) ℂ :=
  Matrix.of fun i j =>
    if h : j.1 < m then A i ⟨j.1, h⟩
    else if i.1 = j.1 - m then 1 else 0

private lemma dppBlockMatrix1D_det_norm_eq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (HR HC : Finset (Fin m)) (hcard : HR.card = HC.card)
    (I : {S : Finset (Fin (2 * m)) // S.card = m})
    (hI_eq : I.1 = ((Finset.univ \ HC).image fun j : Fin m => (⟨j.1, by omega⟩ : Fin (2 * m))) ∪
      (HR.image fun i : Fin m => (⟨m + i.1, by omega⟩ : Fin (2 * m)))) :
    let retR : Finset (Fin m) := Finset.univ \ HR
    let retC : Finset (Fin m) := Finset.univ \ HC
    let eR : Fin retR.card ≃ {i // i ∈ retR} := (Fintype.equivFinOfCardEq (by simp)).symm
    let eC : Fin retR.card ≃ {j // j ∈ retC} :=
      (Fintype.equivFinOfCardEq (by
        have h1 : retR.card = retC.card := by simp [retR, retC, Finset.card_sdiff, hcard]
        simp [h1])).symm
    ‖((dppBlockMatrix1D A).submatrix id (I.1.orderEmbOfFin I.2)).det‖ =
      ‖(A.submatrix (fun i => (eR i).1) (fun j => (eC j).1)).det‖ := by
  intro retR retC eR eC
  let eRow : Fin retR.card ⊕ {i // i ∈ HR} ≃ Fin m :=
    { toFun := Sum.elim (fun a => (eR a).1) (fun b => b.1)
      invFun := fun i =>
        if hi : i ∈ HR then Sum.inr ⟨i, hi⟩
        else Sum.inl (eR.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩)
      left_inv := fun s => by
        cases s with
        | inl a =>
          have hnot : (eR a).1 ∉ HR := (Finset.mem_sdiff.mp (eR a).2).2
          simp [hnot]
        | inr b => simp [b.2]
      right_inv := fun i => by by_cases hi : i ∈ HR <;> simp [hi] }
  let eCol_I : Fin retR.card ⊕ {i // i ∈ HR} ≃ {c // c ∈ I.1} :=
    { toFun := Sum.elim
        (fun a => ⟨⟨(eC a).1.1, by omega⟩, by
          rw [hI_eq]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (eC a).2)⟩)
        (fun b => ⟨⟨m + b.1.1, by omega⟩, by
          rw [hI_eq]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ b.2)⟩)
      invFun := fun c =>
        let cval : Fin (2 * m) := c.1
        if hc : cval.1 < m then
          have hmem : (⟨cval.1, hc⟩ : Fin m) ∈ retC := by
            have h1 : cval ∈ I.1 := c.2
            rw [hI_eq, Finset.mem_union] at h1
            rcases h1 with hL | hR
            · rcases Finset.mem_image.mp hL with ⟨j, hj, hj_eq⟩
              have : (⟨cval.1, hc⟩ : Fin m) = j := Fin.ext (congrArg Fin.val hj_eq).symm
              exact this ▸ hj
            · rcases Finset.mem_image.mp hR with ⟨i, _, hi_eq⟩
              have : cval.1 = m + i.1 := (congrArg Fin.val hi_eq).symm
              omega
          Sum.inl (eC.symm ⟨⟨cval.1, hc⟩, hmem⟩)
        else
          have hlt : cval.1 - m < m := by have := cval.2; omega
          have hmem : (⟨cval.1 - m, hlt⟩ : Fin m) ∈ HR := by
            have h1 : cval ∈ I.1 := c.2
            rw [hI_eq, Finset.mem_union] at h1
            rcases h1 with hL | hR
            · rcases Finset.mem_image.mp hL with ⟨j, _, hj_eq⟩
              have : cval.1 = j.1 := (congrArg Fin.val hj_eq).symm
              omega
            · rcases Finset.mem_image.mp hR with ⟨i, hi, hi_eq⟩
              have hval : cval.1 = m + i.1 := (congrArg Fin.val hi_eq).symm
              have : (⟨cval.1 - m, hlt⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
              exact this ▸ hi
          Sum.inr ⟨⟨cval.1 - m, hlt⟩, hmem⟩
      left_inv := fun s => by
        cases s with
        | inl a =>
          have hlt : (eC a).1.1 < m := (eC a).1.2
          simp only [Sum.elim_inl, hlt, ↓reduceDIte]
          congr 1
          exact (eC.symm_apply_eq).mpr (Subtype.ext (Fin.ext rfl))
        | inr b =>
          have hnot : ¬ m + b.1.1 < m := by omega
          simp only [Sum.elim_inr, hnot, ↓reduceDIte]
          congr 1; apply Subtype.ext; apply Fin.ext; dsimp only; omega
      right_inv := fun c => by
        by_cases hc : c.1.1 < m
        · simp only [hc, ↓reduceDIte, Sum.elim_inl, Equiv.apply_symm_apply]
        · simp only [hc, ↓reduceDIte, Sum.elim_inr]
          apply Subtype.ext; apply Fin.ext; dsimp only; omega }
  -- Use Equiv.ofBijective on orderEmbOfFin directly!
  let fOrd : Fin m → {c // c ∈ I.1} := fun k => ⟨I.1.orderEmbOfFin I.2 k, Finset.orderEmbOfFin_mem I.1 I.2 k⟩
  have hfOrd_inj : Function.Injective fOrd := fun a b h =>
    (I.1.orderEmbOfFin I.2).injective (congrArg Subtype.val h)
  have hfOrd_bij : Function.Bijective fOrd := by
    refine ⟨hfOrd_inj, ?_⟩
    have hcard_eq : Fintype.card (Fin m) = Fintype.card {c // c ∈ I.1} := by simp [I.2]
    exact (Fintype.bijective_iff_injective_and_card fOrd).mpr ⟨hfOrd_inj, hcard_eq⟩ |>.2
  let eOrd' : Fin m ≃ {c // c ∈ I.1} := Equiv.ofBijective fOrd hfOrd_bij
  let eCol : Fin retR.card ⊕ {i // i ∈ HR} ≃ Fin m := eCol_I.trans eOrd'.symm
  have hM_sub : ((dppBlockMatrix1D A).submatrix id (I.1.orderEmbOfFin I.2)).submatrix eRow eCol =
      Matrix.fromBlocks (A.submatrix (fun i => (eR i).1) (fun j => (eC j).1)) 0
        (A.submatrix (fun i : {i // i ∈ HR} => i.1) (fun j => (eC j).1)) 1 := by
    have heCol_val : ∀ s, I.1.orderEmbOfFin I.2 (eCol s) = (eCol_I s).1 := fun s => by
      have h1 : fOrd (eOrd'.symm (eCol_I s)) = eCol_I s := eOrd'.apply_symm_apply (eCol_I s)
      exact congrArg Subtype.val h1
    ext x y
    cases x with
    | inl a =>
      cases y with
      | inl c =>
        simp only [Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₁₁, heCol_val,
          eRow, eCol_I, Equiv.coe_fn_mk, Sum.elim_inl, dppBlockMatrix1D, Matrix.of_apply,
          (eC c).1.2, ↓reduceDIte]
      | inr d =>
        have hnot : ¬ m + d.1.1 < m := by omega
        have hne : (eR a).1.1 ≠ m + d.1.1 - m := by
          have h1 : (eR a).1 ≠ d.1 := fun h => (Finset.mem_sdiff.mp (eR a).2).2 (h ▸ d.2)
          intro heq; exact h1 (Fin.ext (by omega))
        simp only [Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
          heCol_val, eRow, eCol_I, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
          dppBlockMatrix1D, Matrix.of_apply, hnot, ↓reduceDIte, hne, ↓reduceIte]
    | inr b =>
      cases y with
      | inl c =>
        simp only [Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₂₁, heCol_val,
          eRow, eCol_I, Equiv.coe_fn_mk, Sum.elim_inr, Sum.elim_inl, dppBlockMatrix1D,
          Matrix.of_apply, (eC c).1.2, ↓reduceDIte]
      | inr d =>
        have hnot : ¬ m + d.1.1 < m := by omega
        have heq : (b.1.1 = m + d.1.1 - m) ↔ b = d := by
          constructor
          · intro h; exact Subtype.ext (Fin.ext (by omega))
          · intro h; rw [h]; omega
        simp only [Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₂₂, Matrix.one_apply,
          heCol_val, eRow, eCol_I, Equiv.coe_fn_mk, Sum.elim_inr, dppBlockMatrix1D,
          Matrix.of_apply, hnot, ↓reduceDIte, heq]
  set M0 := (dppBlockMatrix1D A).submatrix id (I.1.orderEmbOfFin I.2)
  have hperm : ‖(M0.submatrix eRow eCol).det‖ = ‖M0.det‖ := by
    let π : Equiv.Perm (Fin m) := eRow.symm.trans eCol
    have h1 : M0.submatrix eRow eCol = Matrix.reindex eRow.symm eRow.symm (M0.submatrix id π) := by
      ext x y; simp [π]
    rw [h1, Matrix.det_reindex_self, Matrix.det_permute', norm_mul]
    have hsign : ‖((Equiv.Perm.sign π : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
    rw [hsign, one_mul]
  rw [← hperm, hM_sub, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]

/-- Helper: negative real power `(L : ℝ) ^ (-α)` tends to `0`. -/
private lemma tendsto_nat_rpow_neg1D {α : ℝ} (hα : 0 < α) :
    Tendsto (fun L : ℕ => (L : ℝ) ^ (-α)) atTop (nhds 0) :=
  (tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop

/-- Helper: `Real.log (2 * (L : ℝ) + 2) / (L : ℝ) ^ α → 0` for `α > 0`. -/
private lemma tendsto_log_div_rpow1D {α : ℝ} (hα : 0 < α) :
    Tendsto (fun L : ℕ => Real.log (2 * ((L : ℝ) + 1)) / (L : ℝ) ^ α) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ α) atTop (nhds 0) := by
    have := isLittleO_log_rpow_atTop hα
    exact this.tendsto_div_nhds_zero
  have hcomp : Tendsto (fun L : ℕ => Real.log (2 * ((L : ℝ) + 1)) / (2 * ((L : ℝ) + 1)) ^ α) atTop (nhds 0) := by
    refine h1.comp ?_
    have : Tendsto (fun L : ℕ => (L : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact Filter.Tendsto.const_mul_atTop zero_lt_two this
  have hscale : Tendsto (fun L : ℕ => ((4 : ℝ) ^ α) * (Real.log (2 * ((L : ℝ) + 1)) / (2 * ((L : ℝ) + 1)) ^ α))
      atTop (nhds 0) := by
    simpa using hcomp.const_mul ((4 : ℝ) ^ α)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hscale ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with L hL
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    exact div_nonneg (Real.log_nonneg (by linarith)) (Real.rpow_nonneg hLpos.le α)
  · filter_upwards [eventually_ge_atTop 1] with L hL
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have h2 : 2 * ((L : ℝ) + 1) ≤ 4 * (L : ℝ) := by linarith
    have hpow : (2 * ((L : ℝ) + 1)) ^ α ≤ (4 : ℝ) ^ α * (L : ℝ) ^ α := by
      rw [← Real.mul_rpow (by norm_num) (by linarith)]
      exact Real.rpow_le_rpow (by positivity) h2 hα.le
    have hlog_nn : 0 ≤ Real.log (2 * ((L : ℝ) + 1)) := Real.log_nonneg (by linarith)
    have hLα : 0 < (L : ℝ) ^ α := Real.rpow_pos_of_pos (by linarith) α
    have h4α : 0 < (4 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
    have h2α : 0 < (2 * ((L : ℝ) + 1)) ^ α := Real.rpow_pos_of_pos (by linarith) α
    rw [div_le_iff₀ hLα]
    have hmul : (4 : ℝ) ^ α * (Real.log (2 * ((L : ℝ) + 1)) / (2 * ((L : ℝ) + 1)) ^ α) * (L : ℝ) ^ α =
        Real.log (2 * ((L : ℝ) + 1)) * (((4 : ℝ) ^ α * (L : ℝ) ^ α) / (2 * ((L : ℝ) + 1)) ^ α) := by
      ring
    rw [hmul]
    have hge1 : 1 ≤ ((4 : ℝ) ^ α * (L : ℝ) ^ α) / (2 * ((L : ℝ) + 1)) ^ α :=
      (one_le_div h2α).mpr hpow
    nlinarith

/-! ## Section 4B: Modular 1D DPP Encoding, End Bijection, and Per-`L` Markov Extraction -/

private def embLeft1D {m : ℕ} (j : Fin m) : Fin (2 * m) := ⟨j.1, by omega⟩
private def embRight1D {m : ℕ} (i : Fin m) : Fin (2 * m) := ⟨m + i.1, by omega⟩

private lemma embLeft1D_inj {m : ℕ} : Function.Injective (@embLeft1D m) :=
  fun _ _ h => Fin.ext (congrArg (Fin.val : Fin (2 * m) → ℕ) h)

private lemma embRight1D_inj {m : ℕ} : Function.Injective (@embRight1D m) :=
  fun _ _ h => Fin.ext (by have hv := congrArg Fin.val h; dsimp only [embRight1D] at hv; omega)

private lemma embLeft1D_ne_embRight1D {m : ℕ} (j i : Fin m) : embLeft1D j ≠ embRight1D i := by
  intro h; have hv := congrArg Fin.val h; dsimp only [embLeft1D, embRight1D] at hv; omega

private def canonMinorDet1D {b : ℕ} {Λ : Finset (Fin 1 → ℤ)}
    (M : Matrix (Orbital Λ b) (Orbital Λ b) ℂ)
    (HR HC : Finset (Orbital Λ b)) (hcard : HR.card = HC.card) : ℂ :=
  let retR : Finset (Orbital Λ b) := Finset.univ \ HR
  let retC : Finset (Orbital Λ b) := Finset.univ \ HC
  let eR : Fin retR.card ≃ {x // x ∈ retR} := (Fintype.equivFinOfCardEq (by simp)).symm
  let eC : Fin retR.card ≃ {x // x ∈ retC} :=
    (Fintype.equivFinOfCardEq (by
      have h1 : retR.card = retC.card := by simp [retR, retC, Finset.card_sdiff, hcard]
      simp [h1])).symm
  (M.submatrix (fun i => (eR i).1) (fun j => (eC j).1)).det

private lemma canonMinorDet1D_congr {b : ℕ} {Λ : Finset (Fin 1 → ℤ)}
    (M : Matrix (Orbital Λ b) (Orbital Λ b) ℂ)
    {HR₁ HR₂ HC₁ HC₂ : Finset (Orbital Λ b)}
    (hR : HR₁ = HR₂) (hC : HC₁ = HC₂) (h1 : HR₁.card = HC₁.card) (h2 : HR₂.card = HC₂.card) :
    canonMinorDet1D M HR₁ HC₁ h1 = canonMinorDet1D M HR₂ HC₂ h2 := by
  subst hR; subst hC; rfl

private lemma canonMinorDet1D_subTilt_log {b : ℕ} {Λ : Finset (Fin 1 → ℤ)}
    (M : Matrix (Orbital Λ b) (Orbital Λ b) ℂ)
    (HR HC : Finset (Orbital Λ b)) (hcard : HR.card = HC.card)
    (lo : ℤ) (u : ℝ)
    (hD0_ne : canonMinorDet1D M HR HC hcard ≠ 0) :
    let retR : Finset (Orbital Λ b) := Finset.univ \ HR
    let retC : Finset (Orbital Λ b) := Finset.univ \ HC
    let eR : Fin retR.card ≃ {x // x ∈ retR} := (Fintype.equivFinOfCardEq (by simp)).symm
    let eC : Fin retR.card ≃ {x // x ∈ retC} :=
      (Fintype.equivFinOfCardEq (by
        have h1 : retR.card = retC.card := by simp [retR, retC, Finset.card_sdiff, hcard]
        simp [h1])).symm
    let g : Orbital Λ b → ℝ := fun o => ((o.1.1 0 - lo : ℤ) : ℝ) * u
    let Du := (subTiltMatrix g M (fun i => (eR i).1) (fun j => (eC j).1)).det
    Du ≠ 0 ∧
    Real.log ‖Du‖ = Real.log ‖canonMinorDet1D M HR HC hcard‖ +
      u * (∑ o : Orbital Λ b, ((o.1.1 0 - lo : ℤ) : ℝ) *
        ((if o ∈ HC then (1 : ℝ) else 0) - (if o ∈ HR then 1 else 0))) := by
  intro retR retC eR eC g Du
  have hsim := tilted_minor_similarity_and_slope_identity.{0, 0, 0}.1 g M (fun i => (eR i).1) (fun j => (eC j).1)
  have hDu_ne : Du ≠ 0 := by
    dsimp only [Du]; rw [hsim]; exact mul_ne_zero (Complex.exp_ne_zero _) hD0_ne
  refine ⟨hDu_ne, ?_⟩
  have hlog := tilted_minor_similarity_and_slope_identity.{0, 0, 0}.2.2 g M (fun i => (eR i).1) (fun j => (eC j).1) hD0_ne
  have hsumR : ∑ i : Fin retR.card, g (eR i).1 = ∑ o ∈ retR, g o :=
    Finset.sum_bij (fun i _ => (eR i).1) (fun i _ => (eR i).2)
      (fun _ _ _ _ h => eR.injective (Subtype.ext h))
      (fun o ho => ⟨eR.symm ⟨o, ho⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
  have hsumC : ∑ j : Fin retR.card, g (eC j).1 = ∑ o ∈ retC, g o :=
    Finset.sum_bij (fun j _ => (eC j).1) (fun j _ => (eC j).2)
      (fun _ _ _ _ h => eC.injective (Subtype.ext h))
      (fun o ho => ⟨eC.symm ⟨o, ho⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
  have hslope := (tilted_minor_similarity_and_slope_identity.{0, 0, 0}.2.1 Finset.univ HR HC g
    (Finset.subset_univ _) (Finset.subset_univ _) hcard).2
  rw [hlog, hsumR, hsumC, hslope]
  congr 1
  dsimp only [g]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => by ring

/-- Direct left/right end bijection `eMatch` from a balanced minor `(HR, HC)` inside `leftStrip ∪ rightStrip`. -/
private lemma one_dim_end_bijection {b : ℕ} (a0 b0 : ℝ) (cl cr : Bool) (L rH M_end : ℕ)
    (hrH_pos : 1 ≤ rH) (hrH_le_M : rH ≤ M_end)
    (hn_ge : 2 * rH ≤ (intervalCells a0 b0 cl cr L).card)
    (HR HC : Finset (Orbital (intervalCells a0 b0 cl cr L) b))
    (hcard : HR.card = HC.card)
    (hHR_end : ∀ o ∈ HR, o.1.1 0 < lo1D a0 cl L + (rH : ℤ) ∨ hi1D b0 cr L - (rH : ℤ) < o.1.1 0)
    (hHC_end : ∀ o ∈ HC, o.1.1 0 < lo1D a0 cl L + (rH : ℤ) ∨ hi1D b0 cr L - (rH : ℤ) < o.1.1 0)
    (hbal_right :
      (HR.filter fun o => hi1D b0 cr L - (rH : ℤ) < o.1.1 0).card =
      (HC.filter fun o => hi1D b0 cr L - (rH : ℤ) < o.1.1 0).card) :
    ∃ eMatch : {u // u ∈ HR} ≃ {v // v ∈ HC},
      ∀ u : {u // u ∈ HR},
        ((u.1.1.1, u.1.2), ((eMatch u).1.1.1, (eMatch u).1.2)) ∈
          endPairs1D a0 b0 cl cr b L M_end := by
  have hlo_le_hi : lo1D a0 cl L ≤ hi1D b0 cr L := by
    have hne : (intervalCells a0 b0 cl cr L).Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨x, hx⟩
    have hxI := (mem_intervalCells_iff a0 b0 cl cr L x).mp hx
    omega
  have hn_eq : ((intervalCells a0 b0 cl cr L).card : ℤ) = hi1D b0 cr L + 1 - lo1D a0 cl L :=
    intervalCells_card_exact a0 b0 cl cr L hlo_le_hi
  have hdisj_pred : ∀ o : Orbital (intervalCells a0 b0 cl cr L) b,
      ¬ (o.1.1 0 < lo1D a0 cl L + (rH : ℤ) ∧ hi1D b0 cr L - (rH : ℤ) < o.1.1 0) := by
    intro o ⟨h1, h2⟩; omega
  let HR_L : Finset (Orbital (intervalCells a0 b0 cl cr L) b) := HR.filter fun o => o.1.1 0 < lo1D a0 cl L + (rH : ℤ)
  let HC_L : Finset (Orbital (intervalCells a0 b0 cl cr L) b) := HC.filter fun o => o.1.1 0 < lo1D a0 cl L + (rH : ℤ)
  let HR_R : Finset (Orbital (intervalCells a0 b0 cl cr L) b) := HR.filter fun o => hi1D b0 cr L - (rH : ℤ) < o.1.1 0
  let HC_R : Finset (Orbital (intervalCells a0 b0 cl cr L) b) := HC.filter fun o => hi1D b0 cr L - (rH : ℤ) < o.1.1 0
  have hHR_u : HR = HR_L ∪ HR_R := by
    ext o; simp only [HR_L, HR_R, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ho; rcases hHR_end o ho with h1 | h2
      · exact Or.inl ⟨ho, h1⟩
      · exact Or.inr ⟨ho, h2⟩
    · rintro (⟨ho, _⟩ | ⟨ho, _⟩) <;> exact ho
  have hHC_u : HC = HC_L ∪ HC_R := by
    ext o; simp only [HC_L, HC_R, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ho; rcases hHC_end o ho with h1 | h2
      · exact Or.inl ⟨ho, h1⟩
      · exact Or.inr ⟨ho, h2⟩
    · rintro (⟨ho, _⟩ | ⟨ho, _⟩) <;> exact ho
  have hHR_disj : Disjoint HR_L HR_R := Finset.disjoint_left.mpr fun o h1 h2 =>
    hdisj_pred o ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
  have hHC_disj : Disjoint HC_L HC_R := Finset.disjoint_left.mpr fun o h1 h2 =>
    hdisj_pred o ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
  have hcard_L : HR_L.card = HC_L.card := by
    have h1 : HR.card = HR_L.card + HR_R.card := by rw [hHR_u, Finset.card_union_of_disjoint hHR_disj]
    have h2 : HC.card = HC_L.card + HC_R.card := by rw [hHC_u, Finset.card_union_of_disjoint hHC_disj]
    have hR : HR_R.card = HC_R.card := hbal_right
    omega
  let eL : {u // u ∈ HR_L} ≃ {v // v ∈ HC_L} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe]; exact hcard_L)
  let eR' : {u // u ∈ HR_R} ≃ {v // v ∈ HC_R} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe]; exact hbal_right)
  let eMatch : {u // u ∈ HR} ≃ {v // v ∈ HC} :=
    { toFun := fun u =>
        if huL : u.1.1.1 0 < lo1D a0 cl L + (rH : ℤ) then
          let v := eL ⟨u.1, Finset.mem_filter.mpr ⟨u.2, huL⟩⟩
          ⟨v.1, (Finset.mem_filter.mp v.2).1⟩
        else
          have huR : hi1D b0 cr L - (rH : ℤ) < u.1.1.1 0 := (hHR_end u.1 u.2).resolve_left huL
          let v := eR' ⟨u.1, Finset.mem_filter.mpr ⟨u.2, huR⟩⟩
          ⟨v.1, (Finset.mem_filter.mp v.2).1⟩
      invFun := fun v =>
        if hvL : v.1.1.1 0 < lo1D a0 cl L + (rH : ℤ) then
          let u := eL.symm ⟨v.1, Finset.mem_filter.mpr ⟨v.2, hvL⟩⟩
          ⟨u.1, (Finset.mem_filter.mp u.2).1⟩
        else
          have hvR : hi1D b0 cr L - (rH : ℤ) < v.1.1.1 0 := (hHC_end v.1 v.2).resolve_left hvL
          let u := eR'.symm ⟨v.1, Finset.mem_filter.mpr ⟨v.2, hvR⟩⟩
          ⟨u.1, (Finset.mem_filter.mp u.2).1⟩
      left_inv := fun u => by
        apply Subtype.ext
        by_cases huL : u.1.1.1 0 < lo1D a0 cl L + (rH : ℤ)
        · simp only [huL, ↓reduceDIte]
          have hvL : (eL ⟨u.1, Finset.mem_filter.mpr ⟨u.2, huL⟩⟩).1.1.1 0 < lo1D a0 cl L + (rH : ℤ) :=
            (Finset.mem_filter.mp (eL ⟨u.1, Finset.mem_filter.mpr ⟨u.2, huL⟩⟩).2).2
          simp only [hvL, ↓reduceDIte]
          have h1 : (⟨(eL ⟨u.1, Finset.mem_filter.mpr ⟨u.2, huL⟩⟩).1,
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (eL ⟨u.1, Finset.mem_filter.mpr ⟨u.2, huL⟩⟩).2).1, hvL⟩⟩ :
              {v // v ∈ HC_L}) = eL ⟨u.1, Finset.mem_filter.mpr ⟨u.2, huL⟩⟩ := Subtype.ext rfl
          exact congrArg Subtype.val ((congrArg eL.symm h1).trans (Equiv.symm_apply_apply eL _))
        · simp only [huL, ↓reduceDIte]
          have huR : hi1D b0 cr L - (rH : ℤ) < u.1.1.1 0 := (hHR_end u.1 u.2).resolve_left huL
          have hvR : hi1D b0 cr L - (rH : ℤ) < (eR' ⟨u.1, Finset.mem_filter.mpr ⟨u.2, huR⟩⟩).1.1.1 0 :=
            (Finset.mem_filter.mp (eR' ⟨u.1, Finset.mem_filter.mpr ⟨u.2, huR⟩⟩).2).2
          have hvL : ¬ (eR' ⟨u.1, Finset.mem_filter.mpr ⟨u.2, huR⟩⟩).1.1.1 0 < lo1D a0 cl L + (rH : ℤ) :=
            fun h => hdisj_pred _ ⟨h, hvR⟩
          simp only [hvL, ↓reduceDIte]
          have h1 : (⟨(eR' ⟨u.1, Finset.mem_filter.mpr ⟨u.2, huR⟩⟩).1,
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (eR' ⟨u.1, Finset.mem_filter.mpr ⟨u.2, huR⟩⟩).2).1, hvR⟩⟩ :
              {v // v ∈ HC_R}) = eR' ⟨u.1, Finset.mem_filter.mpr ⟨u.2, huR⟩⟩ := Subtype.ext rfl
          exact congrArg Subtype.val ((congrArg eR'.symm h1).trans (Equiv.symm_apply_apply eR' _))
      right_inv := fun v => by
        apply Subtype.ext
        by_cases hvL : v.1.1.1 0 < lo1D a0 cl L + (rH : ℤ)
        · simp only [hvL, ↓reduceDIte]
          have huL : (eL.symm ⟨v.1, Finset.mem_filter.mpr ⟨v.2, hvL⟩⟩).1.1.1 0 < lo1D a0 cl L + (rH : ℤ) :=
            (Finset.mem_filter.mp (eL.symm ⟨v.1, Finset.mem_filter.mpr ⟨v.2, hvL⟩⟩).2).2
          simp only [huL, ↓reduceDIte]
          have h1 : (⟨(eL.symm ⟨v.1, Finset.mem_filter.mpr ⟨v.2, hvL⟩⟩).1,
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (eL.symm ⟨v.1, Finset.mem_filter.mpr ⟨v.2, hvL⟩⟩).2).1, huL⟩⟩ :
              {u // u ∈ HR_L}) = eL.symm ⟨v.1, Finset.mem_filter.mpr ⟨v.2, hvL⟩⟩ := Subtype.ext rfl
          exact congrArg Subtype.val ((congrArg eL h1).trans (Equiv.apply_symm_apply eL _))
        · simp only [hvL, ↓reduceDIte]
          have hvR : hi1D b0 cr L - (rH : ℤ) < v.1.1.1 0 := (hHC_end v.1 v.2).resolve_left hvL
          have huR : hi1D b0 cr L - (rH : ℤ) < (eR'.symm ⟨v.1, Finset.mem_filter.mpr ⟨v.2, hvR⟩⟩).1.1.1 0 :=
            (Finset.mem_filter.mp (eR'.symm ⟨v.1, Finset.mem_filter.mpr ⟨v.2, hvR⟩⟩).2).2
          have huL : ¬ (eR'.symm ⟨v.1, Finset.mem_filter.mpr ⟨v.2, hvR⟩⟩).1.1.1 0 < lo1D a0 cl L + (rH : ℤ) :=
            fun h => hdisj_pred _ ⟨h, huR⟩
          simp only [huL, ↓reduceDIte]
          have h1 : (⟨(eR'.symm ⟨v.1, Finset.mem_filter.mpr ⟨v.2, hvR⟩⟩).1,
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (eR'.symm ⟨v.1, Finset.mem_filter.mpr ⟨v.2, hvR⟩⟩).2).1, huR⟩⟩ :
              {u // u ∈ HR_R}) = eR'.symm ⟨v.1, Finset.mem_filter.mpr ⟨v.2, hvR⟩⟩ := Subtype.ext rfl
          exact congrArg Subtype.val ((congrArg eR' h1).trans (Equiv.apply_symm_apply eR' _)) }
  refine ⟨eMatch, fun u => ?_⟩
  have hrM : (rH : ℤ) ≤ (M_end : ℤ) := by exact_mod_cast hrH_le_M
  unfold endPairs1D
  rw [Finset.mem_union]
  by_cases huL : u.1.1.1 0 < lo1D a0 cl L + (rH : ℤ)
  · left
    have hvL : (eMatch u).1.1.1 0 < lo1D a0 cl L + (rH : ℤ) := by
      simp only [eMatch, Equiv.coe_fn_mk, huL, ↓reduceDIte]
      exact (Finset.mem_filter.mp (eL ⟨u.1, Finset.mem_filter.mpr ⟨u.2, huL⟩⟩).2).2
    refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩,
      Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩⟩
    · exact Finset.mem_filter.mpr ⟨u.1.1.2, by dsimp only [lo1D] at huL ⊢; omega⟩
    · exact Finset.mem_filter.mpr ⟨(eMatch u).1.1.2, by dsimp only [lo1D] at hvL ⊢; omega⟩
  · right
    have huR : hi1D b0 cr L - (rH : ℤ) < u.1.1.1 0 := (hHR_end u.1 u.2).resolve_left huL
    have hvR : hi1D b0 cr L - (rH : ℤ) < (eMatch u).1.1.1 0 := by
      simp only [eMatch, Equiv.coe_fn_mk, huL, ↓reduceDIte]
      exact (Finset.mem_filter.mp (eR' ⟨u.1, Finset.mem_filter.mpr ⟨u.2, huR⟩⟩).2).2
    refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩,
      Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩⟩
    · exact Finset.mem_filter.mpr ⟨u.1.1.2, by dsimp only [hi1D] at huR ⊢; omega⟩
    · exact Finset.mem_filter.mpr ⟨(eMatch u).1.1.2, by dsimp only [hi1D] at hvR ⊢; omega⟩

/-- Standalone DPP encoding bundle for a single 1D interval section `Λ = intervalCells a0 b0 cl cr L`. -/
private structure OneDimDPPBundle {b : ℕ} (H : Symbol 1 b) (E : ℂ) (a0 b0 : ℝ) (cl cr : Bool) (L : ℕ) where
  m : ℕ
  eOrb : Fin m ≃ Orbital (intervalCells a0 b0 cl cr L) b
  M_dpp : Matrix (Fin m) (Fin (2 * m)) ℂ
  comp : Finset (Fin (2 * m))
  forb : Finset (Fin (2 * m))
  J : Finset (Fin (2 * m))
  HR_of : {S : Finset (Fin (2 * m)) // S.card = m} → Finset (Orbital (intervalCells a0 b0 cl cr L) b)
  HC_of : {S : Finset (Fin (2 * m)) // S.card = m} → Finset (Orbital (intervalCells a0 b0 cl cr L) b)
  hI_card_eq : ∀ I, (HR_of I).card = (HC_of I).card
  hI_end : ∀ I ∈ AdmissibleMinors M_dpp comp forb,
    (∀ o ∈ HR_of I, o.1.1 0 < lo1D a0 cl L + (symbolRange H : ℤ) ∨ hi1D b0 cr L - (symbolRange H : ℤ) < o.1.1 0) ∧
    (∀ o ∈ HC_of I, o.1.1 0 < lo1D a0 cl L + (symbolRange H : ℤ) ∨ hi1D b0 cr L - (symbolRange H : ℤ) < o.1.1 0) ∧
    (HR_of I).card ≤ 2 * b * symbolRange H
  hI_det_eq : ∀ I,
    ‖(M_dpp.submatrix id (I.1.orderEmbOfFin I.2)).det‖ =
      ‖canonMinorDet1D (cleanMatrix H (intervalCells a0 b0 cl cr L) - E • (1 : Matrix _ _ ℂ))
        (HR_of I) (HC_of I) (hI_card_eq I)‖
  henc : ∀ (HR HC : Finset (Orbital (intervalCells a0 b0 cl cr L) b)) (hcard : HR.card = HC.card),
    (∀ o ∈ HR, o.1.1 0 < lo1D a0 cl L + (symbolRange H : ℤ) ∨ hi1D b0 cr L - (symbolRange H : ℤ) < o.1.1 0) →
    (∀ o ∈ HC, o.1.1 0 < lo1D a0 cl L + (symbolRange H : ℤ) ∨ hi1D b0 cr L - (symbolRange H : ℤ) < o.1.1 0) →
    canonMinorDet1D (cleanMatrix H (intervalCells a0 b0 cl cr L) - E • (1 : Matrix _ _ ℂ)) HR HC hcard ≠ 0 →
    ∃ I ∈ AdmissibleMinors M_dpp comp forb, HR_of I = HR ∧ HC_of I = HC
  hF_card_le : (AdmissibleMinors M_dpp comp forb).card ≤ 2 ^ (4 * b * symbolRange H)
  hJ_card : J.card = 2 * b * symbolRange H
  hIJ_eq : ∀ I,
    ((I.1 ∩ J).card : ℝ) = (b * symbolRange H : ℝ) -
      ∑ o : Orbital (intervalCells a0 b0 cl cr L) b,
        if hi1D b0 cr L - (symbolRange H : ℤ) < o.1.1 0 then
          ((if o ∈ HC_of I then (1 : ℝ) else 0) - (if o ∈ HR_of I then 1 else 0))
        else 0
  hMq_marginal : ∀ (π π0 : {S : Finset (Fin (2 * m)) // S.card = m} → ℝ),
    ∑ I ∈ AdmissibleMinors M_dpp comp forb, π I = 1 →
    ∑ I ∈ AdmissibleMinors M_dpp comp forb, π0 I = 1 →
    (∀ j : Fin (2 * m),
      ∑ I ∈ AdmissibleMinors M_dpp comp forb, π I * (if j ∈ I.1 then (1 : ℝ) else 0) =
      ∑ I ∈ AdmissibleMinors M_dpp comp forb, π0 I * (if j ∈ I.1 then (1 : ℝ) else 0)) →
    ∑ I ∈ AdmissibleMinors M_dpp comp forb,
      π I * (∑ o : Orbital (intervalCells a0 b0 cl cr L) b,
        ((o.1.1 0 - lo1D a0 cl L : ℤ) : ℝ) *
          ((if o ∈ HC_of I then (1 : ℝ) else 0) - (if o ∈ HR_of I then 1 else 0))) =
    ∑ I ∈ AdmissibleMinors M_dpp comp forb,
      π0 I * (∑ o : Orbital (intervalCells a0 b0 cl cr L) b,
        ((o.1.1 0 - lo1D a0 cl L : ℤ) : ℝ) *
          ((if o ∈ HC_of I then (1 : ℝ) else 0) - (if o ∈ HR_of I then 1 else 0)))

private lemma dpp_Mq_marginal_aux {b m : ℕ} {Λ : Finset (Fin 1 → ℤ)} (lo : ℤ)
    (eOrb : Fin m ≃ Orbital Λ b)
    (F0 : Finset {S : Finset (Fin (2 * m)) // S.card = m})
    (π π0 : {S : Finset (Fin (2 * m)) // S.card = m} → ℝ)
    (hπ1 : ∑ I ∈ F0, π I = 1) (hπ01 : ∑ I ∈ F0, π0 I = 1)
    (hmarg : ∀ j : Fin (2 * m),
      ∑ I ∈ F0, π I * (if j ∈ I.1 then (1 : ℝ) else 0) =
      ∑ I ∈ F0, π0 I * (if j ∈ I.1 then (1 : ℝ) else 0)) :
    let HR_of : {S : Finset (Fin (2 * m)) // S.card = m} → Finset (Orbital Λ b) :=
      fun I => Finset.univ.filter fun o => embRight1D (eOrb.symm o) ∈ I.1
    let HC_of : {S : Finset (Fin (2 * m)) // S.card = m} → Finset (Orbital Λ b) :=
      fun I => Finset.univ.filter fun o => embLeft1D (eOrb.symm o) ∉ I.1
    ∑ I ∈ F0, π I * (∑ o : Orbital Λ b, ((o.1.1 0 - lo : ℤ) : ℝ) *
        ((if o ∈ HC_of I then (1 : ℝ) else 0) - (if o ∈ HR_of I then 1 else 0))) =
    ∑ I ∈ F0, π0 I * (∑ o : Orbital Λ b, ((o.1.1 0 - lo : ℤ) : ℝ) *
        ((if o ∈ HC_of I then (1 : ℝ) else 0) - (if o ∈ HR_of I then 1 else 0))) := by
  intro HR_of HC_of
  have hexp_any : ∀ (w : {S : Finset (Fin (2 * m)) // S.card = m} → ℝ),
      ∑ I ∈ F0, w I = 1 →
      ∑ I ∈ F0, w I * (∑ o : Orbital Λ b, ((o.1.1 0 - lo : ℤ) : ℝ) *
          ((if o ∈ HC_of I then (1 : ℝ) else 0) - (if o ∈ HR_of I then 1 else 0))) =
      ∑ o : Orbital Λ b, ((o.1.1 0 - lo : ℤ) : ℝ) *
        (1 - (∑ I ∈ F0, w I * (if embLeft1D (eOrb.symm o) ∈ I.1 then (1 : ℝ) else 0)) -
          (∑ I ∈ F0, w I * (if embRight1D (eOrb.symm o) ∈ I.1 then (1 : ℝ) else 0))) := by
    intro w hw1
    have hstep1 : ∑ I ∈ F0, w I * (∑ o : Orbital Λ b, ((o.1.1 0 - lo : ℤ) : ℝ) *
          ((if o ∈ HC_of I then (1 : ℝ) else 0) - (if o ∈ HR_of I then 1 else 0))) =
        ∑ I ∈ F0, ∑ o : Orbital Λ b, w I * (((o.1.1 0 - lo : ℤ) : ℝ) *
          ((1 - (if embLeft1D (eOrb.symm o) ∈ I.1 then (1 : ℝ) else 0)) -
            (if embRight1D (eOrb.symm o) ∈ I.1 then (1 : ℝ) else 0))) := by
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun o _ => ?_
      congr 2; simp only [HC_of, HR_of, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> ring
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun o _ => ?_
    have h1 : ∑ I ∈ F0, w I * (((o.1.1 0 - lo : ℤ) : ℝ) *
        ((1 - (if embLeft1D (eOrb.symm o) ∈ I.1 then (1 : ℝ) else 0)) -
          (if embRight1D (eOrb.symm o) ∈ I.1 then (1 : ℝ) else 0))) =
        ((o.1.1 0 - lo : ℤ) : ℝ) * ∑ I ∈ F0,
          (w I - w I * (if embLeft1D (eOrb.symm o) ∈ I.1 then (1 : ℝ) else 0) -
            w I * (if embRight1D (eOrb.symm o) ∈ I.1 then (1 : ℝ) else 0)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun I _ => by ring
    rw [h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hw1]
  rw [hexp_any π hπ1, hexp_any π0 hπ01]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [hmarg (embLeft1D (eOrb.symm o)), hmarg (embRight1D (eOrb.symm o))]

set_option maxHeartbeats 600000 in
private def mkOneDimDPPBundle {b : ℕ} (H : Symbol 1 b) (E : ℂ) (a0 b0 : ℝ) (cl cr : Bool) (L : ℕ)
    (hn_ge : 2 * symbolRange H ≤ (intervalCells a0 b0 cl cr L).card) :
    OneDimDPPBundle H E a0 b0 cl cr L := by
  set Λ := intervalCells a0 b0 cl cr L
  set rH := symbolRange H
  have hrH_pos : 1 ≤ rH := by unfold rH symbolRange; omega
  set lo := lo1D a0 cl L
  set hi := hi1D b0 cr L
  have hlo_le_hi : lo ≤ hi := by
    have hne : Λ.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨x, hx⟩
    have hxI := (mem_intervalCells_iff a0 b0 cl cr L x).mp hx
    omega
  have hn_eq : (Λ.card : ℤ) = hi + 1 - lo := intervalCells_card_exact a0 b0 cl cr L hlo_le_hi
  set leftStrip : Finset (Fin 1 → ℤ) := Λ.filter fun x => x 0 < lo + (rH : ℤ)
  set rightStrip : Finset (Fin 1 → ℤ) := Λ.filter fun x => hi - (rH : ℤ) < x 0
  set endStrip : Finset (Fin 1 → ℤ) := Λ.filter fun x => x 0 < lo + (rH : ℤ) ∨ hi - (rH : ℤ) < x 0
  have hend_eq_union : endStrip = leftStrip ∪ rightStrip := by
    ext x; simp only [endStrip, leftStrip, rightStrip, Finset.mem_union, Finset.mem_filter]; tauto
  have hlr_disj : Disjoint leftStrip rightStrip := Finset.disjoint_left.mpr fun x hl hr => by
    have h1 := (Finset.mem_filter.mp hl).2; have h2 := (Finset.mem_filter.mp hr).2; omega
  have hright_card : rightStrip.card = rH := by
    have hbij : rightStrip.card = (Finset.Ioc (hi - (rH : ℤ)) hi).card :=
      Finset.card_bij (fun x _ => x 0)
        (fun x hx => Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp hx).2,
          ((mem_intervalCells_iff a0 b0 cl cr L x).mp (Finset.mem_filter.mp hx).1).2⟩)
        (fun x _ y _ hxy => funext fun i => by rw [Subsingleton.elim i 0]; exact hxy)
        (fun k hk => ⟨fun _ => k, Finset.mem_filter.mpr
          ⟨(mem_intervalCells_iff a0 b0 cl cr L _).mpr ⟨by have := (Finset.mem_Ioc.mp hk).1; omega,
            (Finset.mem_Ioc.mp hk).2⟩, (Finset.mem_Ioc.mp hk).1⟩, rfl⟩)
    rw [hbij, Int.card_Ioc]; omega
  have hleft_card : leftStrip.card = rH := by
    have hbij : leftStrip.card = (Finset.Ico lo (lo + (rH : ℤ))).card :=
      Finset.card_bij (fun x _ => x 0)
        (fun x hx => Finset.mem_Ico.mpr ⟨((mem_intervalCells_iff a0 b0 cl cr L x).mp (Finset.mem_filter.mp hx).1).1,
          (Finset.mem_filter.mp hx).2⟩)
        (fun x _ y _ hxy => funext fun i => by rw [Subsingleton.elim i 0]; exact hxy)
        (fun k hk => ⟨fun _ => k, Finset.mem_filter.mpr
          ⟨(mem_intervalCells_iff a0 b0 cl cr L _).mpr ⟨(Finset.mem_Ico.mp hk).1,
            by have := (Finset.mem_Ico.mp hk).2; omega⟩, (Finset.mem_Ico.mp hk).2⟩, rfl⟩)
    rw [hbij, Int.card_Ico]; omega
  have hend_card : endStrip.card = 2 * rH := by
    rw [hend_eq_union, Finset.card_union_of_disjoint hlr_disj, hleft_card, hright_card]; omega
  set m : ℕ := Fintype.card (Orbital Λ b)
  let eOrb : Fin m ≃ Orbital Λ b := (Fintype.equivFin (Orbital Λ b)).symm
  let A : Matrix (Fin m) (Fin m) ℂ := (cleanMatrix H Λ - E • (1 : Matrix _ _ ℂ)).submatrix eOrb eOrb
  let M_dpp : Matrix (Fin m) (Fin (2 * m)) ℂ := dppBlockMatrix1D A
  set endIdx : Finset (Fin m) := Finset.univ.filter fun i => (eOrb i).1.1 ∈ endStrip
  set rightIdx : Finset (Fin m) := Finset.univ.filter fun i => (eOrb i).1.1 ∈ rightStrip
  have hrightIdx_card : rightIdx.card = b * rH := by
    have hbij : rightIdx.card = (rightStrip ×ˢ (Finset.univ : Finset (Fin b))).card :=
      Finset.card_bij (fun i _ => ((eOrb i).1.1, (eOrb i).2))
        (fun i hi => Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hi).2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => eOrb.injective (Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2))
        (fun p hp => by
          have hx : p.1 ∈ Λ := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1
          exact ⟨eOrb.symm (⟨p.1, hx⟩, p.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_product.mp hp).1⟩, by simp⟩)
    rw [hbij, Finset.card_product, hright_card, Finset.card_univ, Fintype.card_fin, mul_comm]
  have hendIdx_card : endIdx.card = 2 * b * rH := by
    have hbij : endIdx.card = (endStrip ×ˢ (Finset.univ : Finset (Fin b))).card :=
      Finset.card_bij (fun i _ => ((eOrb i).1.1, (eOrb i).2))
        (fun i hi => Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hi).2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => eOrb.injective (Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2))
        (fun p hp => by
          have hx : p.1 ∈ Λ := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1
          exact ⟨eOrb.symm (⟨p.1, hx⟩, p.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_product.mp hp).1⟩, by simp⟩)
    rw [hbij, Finset.card_product, hend_card, Finset.card_univ, Fintype.card_fin]; ring
  set comp : Finset (Fin (2 * m)) := (Finset.univ \ endIdx).image embLeft1D
  set forb : Finset (Fin (2 * m)) := (Finset.univ \ endIdx).image embRight1D
  set J : Finset (Fin (2 * m)) := rightIdx.image embLeft1D ∪ rightIdx.image embRight1D
  let HR_of : {S : Finset (Fin (2 * m)) // S.card = m} → Finset (Orbital Λ b) := fun I =>
    Finset.univ.filter fun o => embRight1D (eOrb.symm o) ∈ I.1
  let HC_of : {S : Finset (Fin (2 * m)) // S.card = m} → Finset (Orbital Λ b) := fun I =>
    Finset.univ.filter fun o => embLeft1D (eOrb.symm o) ∉ I.1
  have hI_card_eq : ∀ I : {S : Finset (Fin (2 * m)) // S.card = m}, (HR_of I).card = (HC_of I).card := by
    intro I
    let I_left : Finset (Fin (2 * m)) := I.1.filter fun c => c.1 < m
    let I_right : Finset (Fin (2 * m)) := I.1.filter fun c => ¬ c.1 < m
    have hpart : I_left.card + I_right.card = m := by
      have hdisj : Disjoint I_left I_right := Finset.disjoint_left.mpr fun c h1 h2 =>
        (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hunion : I_left ∪ I_right = I.1 := by
        ext c; simp only [I_left, I_right, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
        · intro hc; by_cases h : c.1 < m
          · exact Or.inl ⟨hc, h⟩
          · exact Or.inr ⟨hc, h⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion, I.2]
    have hHR_eq : (HR_of I).card = I_right.card :=
      Finset.card_bij (fun o _ => embRight1D (eOrb.symm o))
        (fun o ho => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ho).2, by dsimp only [embRight1D]; omega⟩)
        (fun _ _ _ _ h => eOrb.symm.injective (embRight1D_inj h))
        (fun c hc => by
          rcases Finset.mem_filter.mp hc with ⟨hcI, hge⟩
          refine ⟨eOrb ⟨c.1 - m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · have h1 : embRight1D (eOrb.symm (eOrb ⟨c.1 - m, by omega⟩)) = c := by
              rw [Equiv.symm_apply_apply]; apply Fin.ext; dsimp only [embRight1D]; omega
            rwa [h1]
          · rw [Equiv.symm_apply_apply]; apply Fin.ext; dsimp only [embRight1D]; omega)
    have hHC_eq : (Finset.univ \ HC_of I).card = I_left.card :=
      Finset.card_bij (fun o _ => embLeft1D (eOrb.symm o))
        (fun o ho => by
          have hnot : o ∉ HC_of I := (Finset.mem_sdiff.mp ho).2
          have hmem : embLeft1D (eOrb.symm o) ∈ I.1 := by
            by_contra hnm; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnm⟩)
          exact Finset.mem_filter.mpr ⟨hmem, (eOrb.symm o).2⟩)
        (fun _ _ _ _ h => eOrb.symm.injective (embLeft1D_inj h))
        (fun c hc => by
          rcases Finset.mem_filter.mp hc with ⟨hcI, hlt⟩
          refine ⟨eOrb ⟨c.1, hlt⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => ?_⟩, ?_⟩
          · have h1 : embLeft1D (eOrb.symm (eOrb ⟨c.1, hlt⟩)) = c := by
              rw [Equiv.symm_apply_apply]; exact Fin.ext rfl
            have hnot : embLeft1D (eOrb.symm (eOrb ⟨c.1, hlt⟩)) ∉ I.1 := (Finset.mem_filter.mp h).2
            rw [h1] at hnot; exact hnot hcI
          · rw [Equiv.symm_apply_apply]; exact Fin.ext rfl)
    have hsdiff : (Finset.univ \ HC_of I).card + (HC_of I).card = m := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (HC_of I))
      simpa [Finset.card_univ, m] using this
    omega
  have hI_end : ∀ I ∈ AdmissibleMinors M_dpp comp forb,
      (∀ o ∈ HR_of I, o.1.1 0 < lo + (rH : ℤ) ∨ hi - (rH : ℤ) < o.1.1 0) ∧
      (∀ o ∈ HC_of I, o.1.1 0 < lo + (rH : ℤ) ∨ hi - (rH : ℤ) < o.1.1 0) ∧
      (HR_of I).card ≤ 2 * b * rH := by
    intro I hIF
    have hmemF := (Finset.mem_filter.mp hIF).2
    have hHR_e : ∀ o ∈ HR_of I, o.1.1 ∈ endStrip := by
      intro o ho
      have hmemI : embRight1D (eOrb.symm o) ∈ I.1 := (Finset.mem_filter.mp ho).2
      by_contra hnot
      have hnot_idx : eOrb.symm o ∉ endIdx := fun h => hnot (by simpa using (Finset.mem_filter.mp h).2)
      have hforb : embRight1D (eOrb.symm o) ∈ forb :=
        Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot_idx⟩)
      exact Finset.disjoint_left.mp hmemF.2.1 hforb hmemI
    have hHC_e : ∀ o ∈ HC_of I, o.1.1 ∈ endStrip := by
      intro o ho
      have hnotI : embLeft1D (eOrb.symm o) ∉ I.1 := (Finset.mem_filter.mp ho).2
      by_contra hnot
      have hnot_idx : eOrb.symm o ∉ endIdx := fun h => hnot (by simpa using (Finset.mem_filter.mp h).2)
      have hcomp : embLeft1D (eOrb.symm o) ∈ comp :=
        Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot_idx⟩)
      exact hnotI (hmemF.1 hcomp)
    have hcard_le : (HR_of I).card ≤ 2 * b * rH := by
      have hsub : (HR_of I).image eOrb.symm ⊆ endIdx := by
        intro i hi
        rcases Finset.mem_image.mp hi with ⟨o, ho, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hHR_e o ho⟩
      calc (HR_of I).card = ((HR_of I).image eOrb.symm).card :=
            (Finset.card_image_of_injective _ eOrb.symm.injective).symm
        _ ≤ endIdx.card := Finset.card_le_card hsub
        _ = 2 * b * rH := hendIdx_card
    exact ⟨fun o ho => (Finset.mem_filter.mp (hHR_e o ho)).2,
      fun o ho => (Finset.mem_filter.mp (hHC_e o ho)).2, hcard_le⟩
  have hI_det_eq : ∀ I : {S : Finset (Fin (2 * m)) // S.card = m},
      ‖(M_dpp.submatrix id (I.1.orderEmbOfFin I.2)).det‖ =
        ‖canonMinorDet1D (cleanMatrix H Λ - E • (1 : Matrix _ _ ℂ)) (HR_of I) (HC_of I) (hI_card_eq I)‖ := by
    intro I
    set HR_idx : Finset (Fin m) := (HR_of I).image eOrb.symm
    set HC_idx : Finset (Fin m) := (HC_of I).image eOrb.symm
    have hcard_idx : HR_idx.card = HC_idx.card := by
      rw [Finset.card_image_of_injective _ eOrb.symm.injective,
        Finset.card_image_of_injective _ eOrb.symm.injective]
      exact hI_card_eq I
    have hI_eq : I.1 = ((Finset.univ \ HC_idx).image fun j : Fin m => (⟨j.1, by omega⟩ : Fin (2 * m))) ∪
        (HR_idx.image fun i : Fin m => (⟨m + i.1, by omega⟩ : Fin (2 * m))) := by
      ext c
      rw [Finset.mem_union]
      by_cases hc : c.1 < m
      · constructor
        · intro hcI
          left
          refine Finset.mem_image.mpr ⟨⟨c.1, hc⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩, Fin.ext rfl⟩
          rcases Finset.mem_image.mp hmem with ⟨o, ho, ho_eq⟩
          have hc_eq : embLeft1D (eOrb.symm o) = c := Fin.ext (congrArg (Fin.val : Fin m → ℕ) ho_eq)
          exact (Finset.mem_filter.mp ho).2 (hc_eq ▸ hcI)
        · rintro (hL | hR)
          · rcases Finset.mem_image.mp hL with ⟨j, hj, rfl⟩
            have hj_not : j ∉ HC_idx := (Finset.mem_sdiff.mp hj).2
            by_contra hnotI
            have ho_mem : eOrb j ∈ HC_of I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [embLeft1D] using hnotI⟩
            exact hj_not (Finset.mem_image.mpr ⟨eOrb j, ho_mem, by simp⟩)
          · rcases Finset.mem_image.mp hR with ⟨i, _, hi⟩
            have : m + i.1 = c.1 := congrArg Fin.val hi; omega
      · constructor
        · intro hcI
          right
          refine Finset.mem_image.mpr ⟨⟨c.1 - m, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
          refine Finset.mem_image.mpr ⟨eOrb ⟨c.1 - m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
          have h1 : embRight1D (eOrb.symm (eOrb ⟨c.1 - m, by omega⟩)) = c := by
            rw [Equiv.symm_apply_apply]; exact Fin.ext (by dsimp only [embRight1D]; omega)
          rwa [h1]
        · rintro (hL | hR)
          · rcases Finset.mem_image.mp hL with ⟨j, _, hj⟩
            have : j.1 = c.1 := congrArg Fin.val hj; omega
          · rcases Finset.mem_image.mp hR with ⟨i, hi, rfl⟩
            rcases Finset.mem_image.mp hi with ⟨o, ho, rfl⟩
            exact (Finset.mem_filter.mp ho).2
    rw [dppBlockMatrix1D_det_norm_eq A HR_idx HC_idx hcard_idx I hI_eq]
    unfold canonMinorDet1D
    set retR_idx : Finset (Fin m) := Finset.univ \ HR_idx
    set retC_idx : Finset (Fin m) := Finset.univ \ HC_idx
    set retR : Finset (Orbital Λ b) := Finset.univ \ HR_of I
    set retC : Finset (Orbital Λ b) := Finset.univ \ HC_of I
    have hcard_c : retR.card = retC.card := by
      rw [Finset.card_sdiff, Finset.card_sdiff,
        Finset.inter_eq_left.2 (Finset.subset_univ _), Finset.inter_eq_left.2 (Finset.subset_univ _), hI_card_eq I]
    have hcard_c_idx : retR_idx.card = retC_idx.card := by
      rw [Finset.card_sdiff, Finset.card_sdiff,
        Finset.inter_eq_left.2 (Finset.subset_univ _), Finset.inter_eq_left.2 (Finset.subset_univ _), hcard_idx]
    let eR_idx : Fin retR_idx.card ≃ {i // i ∈ retR_idx} := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
    let eC_idx : Fin retR_idx.card ≃ {j // j ∈ retC_idx} :=
      (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans hcard_c_idx.symm)).symm
    let eR : Fin retR.card ≃ {x // x ∈ retR} := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
    let eC : Fin retR.card ≃ {x // x ∈ retC} :=
      (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans hcard_c.symm)).symm
    let eR_bij : {i // i ∈ retR_idx} ≃ {x // x ∈ retR} :=
      { toFun := fun i => ⟨eOrb i.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
          (Finset.mem_sdiff.mp i.2).2 (Finset.mem_image.mpr ⟨eOrb i.1, h, by simp⟩)⟩⟩
        invFun := fun x => ⟨eOrb.symm x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
          rcases Finset.mem_image.mp h with ⟨o, ho, ho_eq⟩
          exact (Finset.mem_sdiff.mp x.2).2 (eOrb.symm.injective ho_eq ▸ ho)⟩⟩
        left_inv := fun i => Subtype.ext (by simp)
        right_inv := fun x => Subtype.ext (by simp) }
    let eC_bij : {j // j ∈ retC_idx} ≃ {y // y ∈ retC} :=
      { toFun := fun j => ⟨eOrb j.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
          (Finset.mem_sdiff.mp j.2).2 (Finset.mem_image.mpr ⟨eOrb j.1, h, by simp⟩)⟩⟩
        invFun := fun y => ⟨eOrb.symm y.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
          rcases Finset.mem_image.mp h with ⟨o, ho, ho_eq⟩
          exact (Finset.mem_sdiff.mp y.2).2 (eOrb.symm.injective ho_eq ▸ ho)⟩⟩
        left_inv := fun j => Subtype.ext (by simp)
        right_inv := fun y => Subtype.ext (by simp) }
    let eqR : Fin retR_idx.card ≃ Fin retR.card := (eR_idx.trans eR_bij).trans eR.symm
    let eqC : Fin retR_idx.card ≃ Fin retR.card := (eC_idx.trans eC_bij).trans eC.symm
    let M_clean := cleanMatrix H Λ - E • (1 : Matrix (Orbital Λ b) (Orbital Λ b) ℂ)
    let M_sub : Matrix (Fin retR.card) (Fin retR.card) ℂ :=
      M_clean.submatrix (fun i => (eR i).1) (fun j => (eC j).1)
    have hmat_eq : A.submatrix (fun i => (eR_idx i).1) (fun j => (eC_idx j).1) = M_sub.submatrix eqR eqC := by
      ext i j
      have hr1 : (eR (eqR i)).1 = eOrb (eR_idx i).1 := by simp [eqR, eR_bij]
      have hc1 : (eC (eqC j)).1 = eOrb (eC_idx j).1 := by simp [eqC, eC_bij]
      simp [A, M_sub, M_clean, hr1, hc1]
    rw [hmat_eq]
    let π : Equiv.Perm (Fin retR.card) := eqR.symm.trans eqC
    have hrew : M_sub.submatrix eqR eqC = Matrix.reindex eqR.symm eqR.symm (M_sub.submatrix id π) := by
      ext i j; simp [π]
    rw [hrew, Matrix.det_reindex_self, Matrix.det_permute', norm_mul]
    have hsign : ‖((Equiv.Perm.sign π : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
    rw [hsign, one_mul]
  have henc : ∀ (HR HC : Finset (Orbital Λ b)) (hcard : HR.card = HC.card),
      (∀ o ∈ HR, o.1.1 0 < lo + (rH : ℤ) ∨ hi - (rH : ℤ) < o.1.1 0) →
      (∀ o ∈ HC, o.1.1 0 < lo + (rH : ℤ) ∨ hi - (rH : ℤ) < o.1.1 0) →
      canonMinorDet1D (cleanMatrix H Λ - E • (1 : Matrix _ _ ℂ)) HR HC hcard ≠ 0 →
      ∃ I ∈ AdmissibleMinors M_dpp comp forb, HR_of I = HR ∧ HC_of I = HC := by
    intro HR HC hcard hHR_e hHC_e hdet_nz
    let S : Finset (Fin (2 * m)) :=
      ((Finset.univ.filter fun j : Fin m => eOrb j ∉ HC).image embLeft1D) ∪
      ((Finset.univ.filter fun i : Fin m => eOrb i ∈ HR).image embRight1D)
    have hS_card : S.card = m := by
      have hdisj : Disjoint
          ((Finset.univ.filter fun j : Fin m => eOrb j ∉ HC).image embLeft1D)
          ((Finset.univ.filter fun i : Fin m => eOrb i ∈ HR).image embRight1D) :=
        Finset.disjoint_left.mpr fun x h1 h2 => by
          rcases Finset.mem_image.mp h1 with ⟨j, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨i, _, hi⟩
          exact embLeft1D_ne_embRight1D j i hi.symm
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ embLeft1D_inj,
        Finset.card_image_of_injective _ embRight1D_inj]
      have hc1 : (Finset.univ.filter fun j : Fin m => eOrb j ∉ HC).card = m - HC.card := by
        have hbij : (Finset.univ.filter fun j : Fin m => eOrb j ∉ HC).card = (Finset.univ \ HC).card :=
          Finset.card_bij (fun j _ => eOrb j)
            (fun j hj => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
            (fun _ _ _ _ h => eOrb.injective h)
            (fun o ho => ⟨eOrb.symm o, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_sdiff.mp ho).2⟩, by simp⟩)
        rw [hbij, Finset.card_sdiff, Finset.inter_eq_left.2 (Finset.subset_univ _), Finset.card_univ]
      have hc2 : (Finset.univ.filter fun i : Fin m => eOrb i ∈ HR).card = HR.card :=
        Finset.card_bij (fun i _ => eOrb i)
          (fun i hi => (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h => eOrb.injective h)
          (fun o ho => ⟨eOrb.symm o, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using ho⟩, by simp⟩)
      have hle : HC.card ≤ m := Finset.card_le_univ HC
      rw [hc1, hc2]; omega
    let I : {S : Finset (Fin (2 * m)) // S.card = m} := ⟨S, hS_card⟩
    have hHR_dec : HR_of I = HR := by
      ext o
      simp only [HR_of, I, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro (hL | hR)
        · rcases Finset.mem_image.mp hL with ⟨j, _, hj⟩
          exact absurd hj (embLeft1D_ne_embRight1D j (eOrb.symm o))
        · rcases Finset.mem_image.mp hR with ⟨i, hi, hi_eq⟩
          rw [embRight1D_inj hi_eq] at hi
          simpa using (Finset.mem_filter.mp hi).2
      · intro ho
        right
        exact Finset.mem_image.mpr ⟨eOrb.symm o, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using ho⟩, rfl⟩
    have hHC_dec : HC_of I = HC := by
      ext o
      simp only [HC_of, I, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro hnot
        by_contra ho
        apply hnot; left
        exact Finset.mem_image.mpr ⟨eOrb.symm o, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using ho⟩, rfl⟩
      · intro ho
        rintro (hL | hR)
        · rcases Finset.mem_image.mp hL with ⟨j, hj, hj_eq⟩
          rw [embLeft1D_inj hj_eq] at hj
          exact (Finset.mem_filter.mp hj).2 (by simpa using ho)
        · rcases Finset.mem_image.mp hR with ⟨i, _, hi⟩
          exact absurd hi.symm (embLeft1D_ne_embRight1D (eOrb.symm o) i)
    have hcomp_sub : comp ⊆ I.1 := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨j, hj, rfl⟩
      have hj_not : j ∉ endIdx := (Finset.mem_sdiff.mp hj).2
      have hj_notHC : eOrb j ∉ HC := fun h =>
        hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨(eOrb j).1.2, hHC_e _ h⟩⟩)
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_notHC⟩, rfl⟩)
    have hforb_disj : Disjoint forb I.1 :=
      Finset.disjoint_left.mpr fun c hcF hcI => by
        rcases Finset.mem_image.mp hcF with ⟨i, hi, rfl⟩
        have hi_not : i ∉ endIdx := (Finset.mem_sdiff.mp hi).2
        rcases Finset.mem_union.mp hcI with hL | hR
        · rcases Finset.mem_image.mp hL with ⟨j, _, hj⟩
          exact embLeft1D_ne_embRight1D j i hj
        · rcases Finset.mem_image.mp hR with ⟨i', hi', hi_eq⟩
          rw [embRight1D_inj hi_eq] at hi'
          exact hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨(eOrb i).1.2, hHR_e _ (Finset.mem_filter.mp hi').2⟩⟩)
    have hdet_I : (M_dpp.submatrix id (I.1.orderEmbOfFin I.2)).det ≠ 0 := by
      intro h0
      have h1 := hI_det_eq I
      rw [h0, norm_zero, canonMinorDet1D_congr _ hHR_dec hHC_dec (hI_card_eq I) hcard] at h1
      exact hdet_nz (norm_eq_zero.mp h1.symm)
    exact ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcomp_sub, hforb_disj, hdet_I⟩, hHR_dec, hHC_dec⟩
  have hF_card_le : (AdmissibleMinors M_dpp comp forb).card ≤ 2 ^ (4 * b * rH) := by
    set endCols : Finset (Fin (2 * m)) := endIdx.image embLeft1D ∪ endIdx.image embRight1D
    have hendCols_card : endCols.card = 4 * b * rH := by
      have hdisj : Disjoint (endIdx.image embLeft1D) (endIdx.image embRight1D) :=
        Finset.disjoint_left.mpr fun _ h1 h2 => by
          rcases Finset.mem_image.mp h1 with ⟨j, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨i, _, hi⟩
          exact embLeft1D_ne_embRight1D j i hi.symm
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ embLeft1D_inj,
        Finset.card_image_of_injective _ embRight1D_inj, hendIdx_card]
      ring
    have hinj : Set.InjOn (fun I : {S : Finset (Fin (2 * m)) // S.card = m} => I.1 ∩ endCols)
        (AdmissibleMinors M_dpp comp forb : Set _) := by
      intro I₁ hI₁ I₂ hI₂ heq
      have hf1 := (Finset.mem_filter.mp hI₁).2
      have hf2 := (Finset.mem_filter.mp hI₂).2
      apply Subtype.ext; ext c
      by_cases hc : c ∈ endCols
      · have heq' : I₁.1 ∩ endCols = I₂.1 ∩ endCols := heq
        have h1 : c ∈ I₁.1 ∩ endCols ↔ c ∈ I₂.1 ∩ endCols := by rw [heq']
        simpa [Finset.mem_inter, hc] using h1
      · by_cases hlt : c.1 < m
        · have hnot_end : (⟨c.1, hlt⟩ : Fin m) ∉ endIdx := fun h =>
            hc (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨c.1, hlt⟩, h, Fin.ext rfl⟩))
          have hcomp : c ∈ comp := Finset.mem_image.mpr ⟨⟨c.1, hlt⟩,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot_end⟩, Fin.ext rfl⟩
          exact ⟨fun _ => hf2.1 hcomp, fun _ => hf1.1 hcomp⟩
        · have hnot_end : (⟨c.1 - m, by omega⟩ : Fin m) ∉ endIdx := fun h =>
            hc (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨c.1 - m, by omega⟩, h, Fin.ext (by dsimp only [embRight1D]; omega)⟩))
          have hforb : c ∈ forb := Finset.mem_image.mpr ⟨⟨c.1 - m, by omega⟩,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot_end⟩, Fin.ext (by dsimp only [embRight1D]; omega)⟩
          exact ⟨fun h => absurd h (Finset.disjoint_left.mp hf1.2.1 hforb),
            fun h => absurd h (Finset.disjoint_left.mp hf2.2.1 hforb)⟩
    calc (AdmissibleMinors M_dpp comp forb).card
        = ((AdmissibleMinors M_dpp comp forb).image fun I => I.1 ∩ endCols).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ endCols.powerset.card := Finset.card_le_card fun s hs => by
          rcases Finset.mem_image.mp hs with ⟨I, _, rfl⟩
          exact Finset.mem_powerset.mpr Finset.inter_subset_right
      _ = 2 ^ endCols.card := Finset.card_powerset endCols
      _ = 2 ^ (4 * b * rH) := by rw [hendCols_card]
  have hJ_card : J.card = 2 * b * rH := by
    have hdisj : Disjoint (rightIdx.image embLeft1D) (rightIdx.image embRight1D) :=
      Finset.disjoint_left.mpr fun _ h1 h2 => by
        rcases Finset.mem_image.mp h1 with ⟨j, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨i, _, hi⟩
        exact embLeft1D_ne_embRight1D j i hi.symm
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ embLeft1D_inj,
      Finset.card_image_of_injective _ embRight1D_inj, hrightIdx_card]
    ring
  have hIJ_eq : ∀ I : {S : Finset (Fin (2 * m)) // S.card = m},
      ((I.1 ∩ J).card : ℝ) = (b * rH : ℝ) -
        ∑ o : Orbital Λ b,
          if hi - (rH : ℤ) < o.1.1 0 then
            ((if o ∈ HC_of I then (1 : ℝ) else 0) - (if o ∈ HR_of I then 1 else 0))
          else 0 := by
    intro I
    set J1 := rightIdx.image embLeft1D
    set J2 := rightIdx.image embRight1D
    have hdisj : Disjoint (I.1 ∩ J1) (I.1 ∩ J2) :=
      Finset.disjoint_left.mpr fun _ h1 h2 => by
        rcases Finset.mem_image.mp (Finset.mem_inter.mp h1).2 with ⟨j, _, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_inter.mp h2).2 with ⟨i, _, hi⟩
        exact embLeft1D_ne_embRight1D j i hi.symm
    have hcard_split : (I.1 ∩ J).card = (I.1 ∩ J1).card + (I.1 ∩ J2).card := by
      rw [show I.1 ∩ J = (I.1 ∩ J1) ∪ (I.1 ∩ J2) from Finset.inter_union_distrib_left _ _ _,
        Finset.card_union_of_disjoint hdisj]
    have h1 : ((I.1 ∩ J1).card : ℝ) =
        ∑ o : Orbital Λ b, if hi - (rH : ℤ) < o.1.1 0 then (1 - (if o ∈ HC_of I then (1 : ℝ) else 0)) else 0 := by
      have hbij : (I.1 ∩ J1).card = (Finset.univ.filter fun o : Orbital Λ b => hi - (rH : ℤ) < o.1.1 0 ∧ o ∉ HC_of I).card := by
        symm
        refine Finset.card_bij (fun o _ => embLeft1D (eOrb.symm o))
          (fun o ho => by
            rcases (Finset.mem_filter.mp ho).2 with ⟨hr, hnotC⟩
            have hmemI : embLeft1D (eOrb.symm o) ∈ I.1 := by
              by_contra hnot; exact hnotC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
            exact Finset.mem_inter.mpr ⟨hmemI, Finset.mem_image.mpr
              ⟨eOrb.symm o, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨by simp, by simpa using hr⟩⟩, rfl⟩⟩)
          (fun _ _ _ _ h => eOrb.symm.injective (embLeft1D_inj h))
          (fun c hc => by
            rcases Finset.mem_inter.mp hc with ⟨hcI, hcJ1⟩
            rcases Finset.mem_image.mp hcJ1 with ⟨j, hj, rfl⟩
            refine ⟨eOrb j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp hj).2).2,
              fun hC => (Finset.mem_filter.mp hC).2 (by simpa using hcI)⟩, by simp⟩)
      rw [hbij, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun o _ => by
        by_cases hp : hi - (rH : ℤ) < o.1.1 0 <;> by_cases hq : o ∈ HC_of I <;> simp [hp, hq]
    have h2 : ((I.1 ∩ J2).card : ℝ) =
        ∑ o : Orbital Λ b, if hi - (rH : ℤ) < o.1.1 0 then (if o ∈ HR_of I then (1 : ℝ) else 0) else 0 := by
      have hbij : (I.1 ∩ J2).card = (Finset.univ.filter fun o : Orbital Λ b => hi - (rH : ℤ) < o.1.1 0 ∧ o ∈ HR_of I).card := by
        symm
        refine Finset.card_bij (fun o _ => embRight1D (eOrb.symm o))
          (fun o ho => by
            rcases (Finset.mem_filter.mp ho).2 with ⟨hr, hR⟩
            exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hR).2, Finset.mem_image.mpr
              ⟨eOrb.symm o, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨by simp, by simpa using hr⟩⟩, rfl⟩⟩)
          (fun _ _ _ _ h => eOrb.symm.injective (embRight1D_inj h))
          (fun c hc => by
            rcases Finset.mem_inter.mp hc with ⟨hcI, hcJ2⟩
            rcases Finset.mem_image.mp hcJ2 with ⟨i, hi', rfl⟩
            refine ⟨eOrb i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp hi').2).2,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hcI⟩⟩, by simp⟩)
      rw [hbij, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun o _ => by
        by_cases hp : hi - (rH : ℤ) < o.1.1 0 <;> by_cases hq : o ∈ HR_of I <;> simp [hp, hq]
    have hcard_rOrb : (Finset.univ.filter fun o : Orbital Λ b => hi - (rH : ℤ) < o.1.1 0).card = b * rH := by
      rw [← hrightIdx_card]
      refine Finset.card_bij (fun o _ => eOrb.symm o)
        (fun o ho => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨by simp, by simpa using (Finset.mem_filter.mp ho).2⟩⟩)
        (fun _ _ _ _ h => eOrb.symm.injective h)
        (fun i hi' => ⟨eOrb i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp hi').2).2⟩, by simp⟩)
    have hsum1 : (∑ o : Orbital Λ b, if hi - (rH : ℤ) < o.1.1 0 then (1 : ℝ) else 0) = (b * rH : ℝ) := by
      have hnat : (∑ o : Orbital Λ b, if hi - (rH : ℤ) < o.1.1 0 then (1 : ℕ) else 0) = b * rH := by
        rw [← Finset.card_filter, hcard_rOrb]
      have hcast := congrArg (Nat.cast (R := ℝ)) hnat
      push_cast at hcast
      refine (Finset.sum_congr rfl fun o _ => ?_).trans hcast
      split_ifs <;> simp
    rw [hcard_split, Nat.cast_add, h1, h2, ← hsum1, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun o _ => by split_ifs <;> ring
  have hMq_marginal : ∀ (π π0 : {S : Finset (Fin (2 * m)) // S.card = m} → ℝ),
      ∑ I ∈ AdmissibleMinors M_dpp comp forb, π I = 1 →
      ∑ I ∈ AdmissibleMinors M_dpp comp forb, π0 I = 1 →
      (∀ j : Fin (2 * m),
        ∑ I ∈ AdmissibleMinors M_dpp comp forb, π I * (if j ∈ I.1 then (1 : ℝ) else 0) =
        ∑ I ∈ AdmissibleMinors M_dpp comp forb, π0 I * (if j ∈ I.1 then (1 : ℝ) else 0)) →
      ∑ I ∈ AdmissibleMinors M_dpp comp forb,
        π I * (∑ o : Orbital Λ b, ((o.1.1 0 - lo : ℤ) : ℝ) *
          ((if o ∈ HC_of I then (1 : ℝ) else 0) - (if o ∈ HR_of I then 1 else 0))) =
      ∑ I ∈ AdmissibleMinors M_dpp comp forb,
        π0 I * (∑ o : Orbital Λ b, ((o.1.1 0 - lo : ℤ) : ℝ) *
          ((if o ∈ HC_of I then (1 : ℝ) else 0) - (if o ∈ HR_of I then 1 else 0))) :=
    fun π π0 hπ1 hπ01 hmarg => dpp_Mq_marginal_aux lo eOrb (AdmissibleMinors M_dpp comp forb) π π0 hπ1 hπ01 hmarg
  exact ⟨m, eOrb, M_dpp, comp, forb, J, HR_of, HC_of, hI_card_eq, hI_end, hI_det_eq,
    henc, hF_card_le, hJ_card, hIJ_eq, hMq_marginal⟩

/-- Standalone dipole bounds on end-strip minors `HR, HC`:
`|M_q - (hi - lo) * q_R| ≤ 2 b r_H^2` and `|M_q| ≤ 2 b r_H n`. -/
private lemma one_dim_dipole_bounds {b : ℕ} (a0 b0 : ℝ) (cl cr : Bool) (L rH : ℕ)
    (hn_ge : 2 * rH ≤ (intervalCells a0 b0 cl cr L).card)
    (hrH_pos : 1 ≤ rH)
    (HR HC : Finset (Orbital (intervalCells a0 b0 cl cr L) b))
    (hHR_end : ∀ o ∈ HR, o.1.1 0 < lo1D a0 cl L + (rH : ℤ) ∨ hi1D b0 cr L - (rH : ℤ) < o.1.1 0)
    (hHC_end : ∀ o ∈ HC, o.1.1 0 < lo1D a0 cl L + (rH : ℤ) ∨ hi1D b0 cr L - (rH : ℤ) < o.1.1 0) :
    let Λ := intervalCells a0 b0 cl cr L
    let lo := lo1D a0 cl L
    let hi := hi1D b0 cr L
    let Mq : ℝ := ∑ o : Orbital Λ b, ((o.1.1 0 - lo : ℤ) : ℝ) *
      ((if o ∈ HC then (1 : ℝ) else 0) - (if o ∈ HR then 1 else 0))
    let qR : ℝ := ∑ o : Orbital Λ b, if hi - (rH : ℤ) < o.1.1 0 then
      ((if o ∈ HC then (1 : ℝ) else 0) - (if o ∈ HR then 1 else 0)) else 0
    |Mq - ((hi - lo : ℤ) : ℝ) * qR| ≤ (2 * b * rH ^ 2 : ℝ) ∧
    |Mq| ≤ (2 * b * rH : ℝ) * (Λ.card : ℝ) := by
  intro Λ lo hi Mq qR
  have hlo_le_hi : lo ≤ hi := by
    have hne : Λ.Nonempty := Finset.card_pos.mp (by change 2 * rH ≤ Λ.card at hn_ge; omega)
    rcases hne with ⟨x, hx⟩
    have hxI := (mem_intervalCells_iff a0 b0 cl cr L x).mp hx
    omega
  have hn_eq : (Λ.card : ℤ) = hi + 1 - lo := intervalCells_card_exact a0 b0 cl cr L hlo_le_hi
  set endOrb : Finset (Orbital Λ b) :=
    Finset.univ.filter fun o => o.1.1 0 < lo + (rH : ℤ) ∨ hi - (rH : ℤ) < o.1.1 0
  have hendOrb_card : endOrb.card ≤ 2 * b * rH := by
    let emb : Orbital Λ b → ℤ × Fin b := fun o => (o.1.1 0, o.2)
    have hinj : Function.Injective emb := fun o₁ o₂ h =>
      Prod.ext (Subtype.ext (funext fun i => by rw [Subsingleton.elim i 0]; exact (Prod.mk.inj h).1))
        (Prod.mk.inj h).2
    have hsub : endOrb.image emb ⊆
        (Finset.Ico lo (lo + (rH : ℤ)) ∪ Finset.Ioc (hi - (rH : ℤ)) hi) ×ˢ (Finset.univ : Finset (Fin b)) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨o, ho, rfl⟩
      have hoI := (mem_intervalCells_iff a0 b0 cl cr L o.1.1).mp o.1.2
      refine Finset.mem_product.mpr ⟨Finset.mem_union.mpr ?_, Finset.mem_univ _⟩
      rcases (Finset.mem_filter.mp ho).2 with h1 | h2
      · exact Or.inl (Finset.mem_Ico.mpr ⟨hoI.1, h1⟩)
      · exact Or.inr (Finset.mem_Ioc.mpr ⟨h2, hoI.2⟩)
    have hcard_u : (Finset.Ico lo (lo + (rH : ℤ))).card + (Finset.Ioc (hi - (rH : ℤ)) hi).card = 2 * rH := by
      rw [Int.card_Ico, Int.card_Ioc]; omega
    calc endOrb.card = (endOrb.image emb).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ ((Finset.Ico lo (lo + (rH : ℤ)) ∪ Finset.Ioc (hi - (rH : ℤ)) hi) ×ˢ (Finset.univ : Finset (Fin b))).card :=
          Finset.card_le_card hsub
      _ = (Finset.Ico lo (lo + (rH : ℤ)) ∪ Finset.Ioc (hi - (rH : ℤ)) hi).card * b := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      _ ≤ ((Finset.Ico lo (lo + (rH : ℤ))).card + (Finset.Ioc (hi - (rH : ℤ)) hi).card) * b :=
          Nat.mul_le_mul_right b (Finset.card_union_le _ _)
      _ = 2 * b * rH := by rw [hcard_u]; ring
  let q_orb : Orbital Λ b → ℝ := fun o => (if o ∈ HC then (1 : ℝ) else 0) - (if o ∈ HR then 1 else 0)
  have hq_abs : ∀ o, |q_orb o| ≤ 1 := fun o => by dsimp only [q_orb]; split_ifs <;> norm_num
  have hq_supp : ∀ o, o ∉ endOrb → q_orb o = 0 := fun o hnot => by
    have hnot' : ¬ (o.1.1 0 < lo + (rH : ℤ) ∨ hi - (rH : ℤ) < o.1.1 0) :=
      fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have h1 : o ∉ HC := fun h => hnot' (hHC_end o h)
    have h2 : o ∉ HR := fun h => hnot' (hHR_end o h)
    simp [q_orb, h1, h2]
  constructor
  · have hdiff_eq : Mq - ((hi - lo : ℤ) : ℝ) * qR =
        ∑ o ∈ endOrb,
          (((o.1.1 0 - lo : ℤ) : ℝ) - if hi - (rH : ℤ) < o.1.1 0 then ((hi - lo : ℤ) : ℝ) else 0) * q_orb o := by
      have h1 : Mq - ((hi - lo : ℤ) : ℝ) * qR =
          ∑ o : Orbital Λ b,
            (((o.1.1 0 - lo : ℤ) : ℝ) - if hi - (rH : ℤ) < o.1.1 0 then ((hi - lo : ℤ) : ℝ) else 0) * q_orb o := by
        dsimp only [Mq, qR, q_orb]
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun o _ => by split_ifs <;> ring
      rw [h1]
      symm
      refine Finset.sum_subset (Finset.subset_univ endOrb) fun o _ ho => by rw [hq_supp o ho, mul_zero]
    rw [hdiff_eq]
    calc |∑ o ∈ endOrb, _|
        ≤ ∑ o ∈ endOrb,
            |(((o.1.1 0 - lo : ℤ) : ℝ) - if hi - (rH : ℤ) < o.1.1 0 then ((hi - lo : ℤ) : ℝ) else 0) * q_orb o| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _o ∈ endOrb, (rH : ℝ) := by
          refine Finset.sum_le_sum fun o ho => ?_
          have hoI := (mem_intervalCells_iff a0 b0 cl cr L o.1.1).mp o.1.2
          rw [abs_mul]
          have hcoef : |((o.1.1 0 - lo : ℤ) : ℝ) - if hi - (rH : ℤ) < o.1.1 0 then ((hi - lo : ℤ) : ℝ) else 0| ≤ (rH : ℝ) := by
            by_cases hr : hi - (rH : ℤ) < o.1.1 0
            · simp only [hr, ↓reduceIte]
              have hsub : ((o.1.1 0 - lo : ℤ) : ℝ) - ((hi - lo : ℤ) : ℝ) = ((o.1.1 0 - hi : ℤ) : ℝ) := by
                push_cast; ring
              rw [hsub, abs_le]
              exact ⟨by exact_mod_cast (by omega : -(rH : ℤ) ≤ o.1.1 0 - hi),
                by exact_mod_cast (by omega : o.1.1 0 - hi ≤ (rH : ℤ))⟩
            · simp only [hr, ↓reduceIte, sub_zero]
              have hl : o.1.1 0 < lo + (rH : ℤ) := (Finset.mem_filter.mp ho).2.resolve_right hr
              rw [abs_le]
              exact ⟨by exact_mod_cast (by omega : -(rH : ℤ) ≤ o.1.1 0 - lo),
                by exact_mod_cast (by omega : o.1.1 0 - lo ≤ (rH : ℤ))⟩
          calc _ ≤ (rH : ℝ) * 1 := mul_le_mul hcoef (hq_abs o) (abs_nonneg _) (Nat.cast_nonneg _)
            _ = (rH : ℝ) := mul_one _
      _ = (endOrb.card : ℝ) * (rH : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * b * rH : ℕ) : ℝ) * (rH : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hendOrb_card) (Nat.cast_nonneg _)
      _ = (2 * b * rH ^ 2 : ℝ) := by push_cast; ring
  · have hMq_eq : Mq = ∑ o ∈ endOrb, ((o.1.1 0 - lo : ℤ) : ℝ) * q_orb o := by
      symm
      refine Finset.sum_subset (Finset.subset_univ endOrb) fun o _ ho => by rw [hq_supp o ho, mul_zero]
    rw [hMq_eq]
    calc |∑ o ∈ endOrb, ((o.1.1 0 - lo : ℤ) : ℝ) * q_orb o|
        ≤ ∑ o ∈ endOrb, |((o.1.1 0 - lo : ℤ) : ℝ) * q_orb o| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _o ∈ endOrb, (Λ.card : ℝ) := by
          refine Finset.sum_le_sum fun o _ => ?_
          have hoI := (mem_intervalCells_iff a0 b0 cl cr L o.1.1).mp o.1.2
          rw [abs_mul]
          have hcoef : |((o.1.1 0 - lo : ℤ) : ℝ)| ≤ (Λ.card : ℝ) := by
            rw [abs_le]
            exact ⟨by exact_mod_cast (by omega : -(Λ.card : ℤ) ≤ o.1.1 0 - lo),
              by exact_mod_cast (by omega : o.1.1 0 - lo ≤ (Λ.card : ℤ))⟩
          calc _ ≤ (Λ.card : ℝ) * 1 := mul_le_mul hcoef (hq_abs o) (abs_nonneg _) (Nat.cast_nonneg _)
            _ = (Λ.card : ℝ) := mul_one _
      _ = (endOrb.card : ℝ) * (Λ.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * b * rH : ℕ) : ℝ) * (Λ.card : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hendOrb_card) (Nat.cast_nonneg _)
      _ = (2 * b * rH : ℝ) * (Λ.card : ℝ) := by push_cast; ring

set_option maxHeartbeats 600000 in
/-- Per-`L` smoothing + grid average + DPP + Bernoulli compactness + Markov extraction for fixed `L`. -/
private lemma one_dim_perL_markov_extraction
    {b r0 : ℕ} (a0 b0 : ℝ) (cl cr : Bool) (M_end : ℕ) (hM : r0 ≤ M_end)
    (H : Symbol 1 b) (hH : symbolRange H ≤ r0) (E : ℂ)
    {L_lip c1 c2 C_vol C_cut δ0 c0 : ℝ}
    (hL_lip_nn : 0 ≤ L_lip) (hc1_pos : 0 < c1) (hc2_pos : 0 < c2)
    (hCvol_pos : 0 < C_vol) (hCcut_pos : 0 < C_cut) (hc0_pos : 0 < c0)
    (hR_lip : ∀ u v : ℝ, |ronkinReal H E (fun _ => v) - ronkinReal H E (fun _ => u)| ≤ L_lip * |v - u|)
    (hR_conv : ConvexOn ℝ Set.univ (fun u : ℝ => ronkinReal H E (fun _ => u)))
    (hR_ge_φ : ∀ u : ℝ, amoebaPotentialReal H E ≤ ronkinReal H E (fun _ => u))
    (hLocalVol : ∀ (L : ℕ), 1 ≤ (intervalCells a0 b0 cl cr L).card →
      ∀ (HR HC : Finset (Orbital (intervalCells a0 b0 cl cr L) b)) (hcard : HR.card = HC.card),
        HR.card ≤ 2 * b * symbolRange H →
        ∀ (u U : ℝ), 1 ≤ U → |u| ≤ U →
          let Λ := intervalCells a0 b0 cl cr L
          let retR : Finset (Orbital Λ b) := Finset.univ \ HR
          let retC : Finset (Orbital Λ b) := Finset.univ \ HC
          let eR : Fin retR.card ≃ {x // x ∈ retR} := (Fintype.equivFinOfCardEq (by simp)).symm
          let eC : Fin retR.card ≃ {x // x ∈ retC} :=
            (Fintype.equivFinOfCardEq (by
              have h1 : retR.card = retC.card := by simp [retR, retC, Finset.card_sdiff, hcard]
              simp [h1])).symm
          let g : Orbital Λ b → ℝ := fun o => ((o.1.1 0 - lo1D a0 cl L : ℤ) : ℝ) * u
          let Du := (subTiltMatrix g (cleanMatrix H Λ - E • (1 : Matrix _ _ ℂ))
            (fun i => (eR i).1) (fun j => (eC j).1)).det
          Du ≠ 0 →
          Real.log ‖Du‖ ≤ (Λ.card : ℝ) * ronkinReal H E (fun _ => u) +
            C_vol * (U + Real.log (2 * ((Λ.card : ℝ) + 1))))
    (hTorusCut : ∀ (L : ℕ), 2 * symbolRange H ≤ (intervalCells a0 b0 cl cr L).card →
      ∀ u : ℝ,
        let Λ := intervalCells a0 b0 cl cr L
        ∃ (HR HC : Finset (Orbital Λ b)) (hcard : HR.card = HC.card),
          (∀ o ∈ HR, o.1.1 0 < lo1D a0 cl L + (symbolRange H : ℤ) ∨ hi1D b0 cr L - (symbolRange H : ℤ) < o.1.1 0) ∧
          (∀ o ∈ HC, o.1.1 0 < lo1D a0 cl L + (symbolRange H : ℤ) ∨ hi1D b0 cr L - (symbolRange H : ℤ) < o.1.1 0) ∧
          (let retR : Finset (Orbital Λ b) := Finset.univ \ HR
           let retC : Finset (Orbital Λ b) := Finset.univ \ HC
           let eR : Fin retR.card ≃ {x // x ∈ retR} := (Fintype.equivFinOfCardEq (by simp)).symm
           let eC : Fin retR.card ≃ {x // x ∈ retC} :=
             (Fintype.equivFinOfCardEq (by
               have h1 : retR.card = retC.card := by simp [retR, retC, Finset.card_sdiff, hcard]
               simp [h1])).symm
           let g : Orbital Λ b → ℝ := fun o => ((o.1.1 0 - lo1D a0 cl L : ℤ) : ℝ) * u
           let Du := (subTiltMatrix g (cleanMatrix H Λ - E • (1 : Matrix _ _ ℂ))
             (fun i => (eR i).1) (fun j => (eC j).1)).det
           0 < ‖Du‖ ∧
           (Λ.card : ℝ) * ronkinReal H E (fun _ => u) - C_cut * (1 + |u|) ≤ Real.log ‖Du‖))
    (hBern : ∀ {k cJ : ℕ} (p : Fin k → ℝ), k ≤ 2 * b * symbolRange H →
      (∀ i, 0 ≤ p i ∧ p i ≤ 1) →
      |(cJ : ℝ) + (∑ i : Fin k, p i) - ((b * symbolRange H : ℕ) : ℝ)| ≤ δ0 →
      ∀ (P : Polynomial ℝ),
        (∀ z : ℝ, P.eval z = z ^ cJ * ∏ i : Fin k, (1 - p i + p i * z)) →
        c0 ≤ P.coeff (b * symbolRange H))
    (L : ℕ) (hL2 : 2 ≤ L)
    (hn_ge4 : 4 * r0 + 4 ≤ (intervalCells a0 b0 cl cr L).card)
    (hc1L : c1 * (L : ℝ) ≤ ((intervalCells a0 b0 cl cr L).card : ℝ))
    (hc2L : ((intervalCells a0 b0 cl cr L).card : ℝ) ≤ c2 * (L : ℝ))
    (F_err err_slope err_M err_D0 : ℝ)
    (hFerr_def : F_err = C_cut * (1 + ((L : ℝ) ^ (1 / 10 : ℝ) + 2)) +
      C_vol * (((L : ℝ) ^ (1 / 10 : ℝ) + 2) + Real.log (2 * (c2 * (L : ℝ) + 1))))
    (herr_slope_def : err_slope = L_lip * (L : ℝ) ^ (-(2 / 10 : ℝ)) +
      4 * L_lip * (L : ℝ) ^ (-(8 / 10 : ℝ)) +
      F_err / (c1 * (L : ℝ) * (L : ℝ) ^ (-(3 / 10 : ℝ))))
    (herr_M_def : err_M = (ronkinReal H E 0 + L_lip - amoebaPotentialReal H E) * (L : ℝ) ^ (-(1 / 10 : ℝ)) + err_slope)
    (herr_D0_def : err_D0 = (L : ℝ) ^ (1 / 10 : ℝ) * err_slope +
      (2 * b * symbolRange H : ℝ) * (L : ℝ) ^ (-(1 / 10 : ℝ)) +
      (2 * L_lip + (2 * b * symbolRange H : ℝ) * Real.log 2 +
        C_cut * (1 + ((L : ℝ) ^ (1 / 10 : ℝ) + 2))) / (c1 * (L : ℝ)))
    (hq_small : 2 * (err_M + (2 * b * symbolRange H ^ 2 : ℝ) / (c1 * (L : ℝ))) ≤ δ0) :
    let Λ := intervalCells a0 b0 cl cr L
    let R : ℝ → ℝ := fun u => ronkinReal H E (fun _ => u)
    let φ := amoebaPotentialReal H E
    let rH := symbolRange H
    ∃ (yL pGL : ℝ),
      c0 ≤ pGL ∧ pGL ≤ 1 ∧
      (∀ t : ℝ,
        R t - (R t - φ) / pGL -
          ((|t| * (2 * b * rH ^ 2 : ℝ) / (c1 * (L : ℝ))) +
            (C_vol * (max 1 |t| + Real.log (2 * (c2 * (L : ℝ) + 1))) / (c1 * (L : ℝ)) +
              err_D0 + |t| * err_M) / c0) ≤ yL) ∧
      (∃ (HR HC : Finset (Orbital Λ b)) (hcard : HR.card = HC.card)
        (eMatch : {u // u ∈ HR} ≃ {v // v ∈ HC}),
        HR.card ≤ 2 * b * r0 ∧
        (∀ u : {u // u ∈ HR},
          ((u.1.1.1, u.1.2), ((eMatch u).1.1.1, (eMatch u).1.2)) ∈
            endPairs1D a0 b0 cl cr b L M_end) ∧
        0 < ‖canonMinorDet1D (cleanMatrix H Λ - E • (1 : Matrix _ _ ℂ)) HR HC hcard‖ ∧
        yL ≤ (Λ.card : ℝ)⁻¹ * Real.log ‖canonMinorDet1D (cleanMatrix H Λ - E • (1 : Matrix _ _ ℂ)) HR HC hcard‖) := by
  intro Λ R φ rH
  have hrH_pos : 1 ≤ rH := by unfold rH symbolRange; omega
  have hrH_le_r0 : rH ≤ r0 := hH
  set n := Λ.card
  have hn_ge4' : 4 * r0 + 4 ≤ n := hn_ge4
  have hn_ge_2rH : 2 * rH ≤ n := by omega
  have hn_ge_1 : 1 ≤ n := by omega
  set lo := lo1D a0 cl L
  set hi := hi1D b0 cr L
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (mul_pos hc1_pos hLpos) hc1L
  have hlo_le_hi : lo ≤ hi := by
    have hne : Λ.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨x, hx⟩
    have hxI := (mem_intervalCells_iff a0 b0 cl cr L x).mp hx
    omega
  have hn_eq : (n : ℤ) = hi + 1 - lo := intervalCells_card_exact a0 b0 cl cr L hlo_le_hi
  obtain ⟨B, -⟩ : ∃ _ : OneDimDPPBundle H E a0 b0 cl cr L, True :=
    ⟨mkOneDimDPPBundle H E a0 b0 cl cr L hn_ge_2rH, trivial⟩
  set F := AdmissibleMinors B.M_dpp B.comp B.forb
  let M_clean := cleanMatrix H Λ - E • (1 : Matrix (Orbital Λ b) (Orbital Λ b) ℂ)
  let D0_of : {S : Finset (Fin (2 * B.m)) // S.card = B.m} → ℂ :=
    fun I => canonMinorDet1D M_clean (B.HR_of I) (B.HC_of I) (B.hI_card_eq I)
  let Mq_of : {S : Finset (Fin (2 * B.m)) // S.card = B.m} → ℝ := fun I =>
    ∑ o : Orbital Λ b, ((o.1.1 0 - lo : ℤ) : ℝ) *
      ((if o ∈ B.HC_of I then (1 : ℝ) else 0) - (if o ∈ B.HR_of I then 1 else 0))
  let qR_of : {S : Finset (Fin (2 * B.m)) // S.card = B.m} → ℝ := fun I =>
    ∑ o : Orbital Λ b, if hi - (rH : ℤ) < o.1.1 0 then
      ((if o ∈ B.HC_of I then (1 : ℝ) else 0) - (if o ∈ B.HR_of I then 1 else 0)) else 0
  have hdip : ∀ I ∈ F, |Mq_of I - ((hi - lo : ℤ) : ℝ) * qR_of I| ≤ (2 * b * rH ^ 2 : ℝ) ∧
      |Mq_of I| ≤ (2 * b * rH : ℝ) * (n : ℝ) := fun I hIF =>
    one_dim_dipole_bounds a0 b0 cl cr L rH hn_ge_2rH hrH_pos (B.HR_of I) (B.HC_of I)
      (B.hI_end I hIF).1 (B.hI_end I hIF).2.1
  have hD0_ne_F : ∀ I ∈ F, D0_of I ≠ 0 := fun I hIF h0 => by
    have hm := (Finset.mem_filter.mp hIF).2.2.2
    have h1 : ‖(B.M_dpp.submatrix id (I.1.orderEmbOfFin I.2)).det‖ = ‖D0_of I‖ := B.hI_det_eq I
    rw [h0, norm_zero] at h1
    exact hm (norm_eq_zero.mp h1)
  have hvol_F : ∀ I ∈ F, ∀ (u U' : ℝ), 1 ≤ U' → |u| ≤ U' →
      Real.log ‖D0_of I‖ + u * Mq_of I ≤ (n : ℝ) * R u + C_vol * (U' + Real.log (2 * ((n : ℝ) + 1))) := by
    intro I hIF u U' hU' hu'
    obtain ⟨hDu_ne, hDu_log⟩ :=
      canonMinorDet1D_subTilt_log M_clean (B.HR_of I) (B.HC_of I) (B.hI_card_eq I) lo u (hD0_ne_F I hIF)
    rw [← hDu_log]
    exact hLocalVol L hn_ge_1 (B.HR_of I) (B.HC_of I) (B.hI_card_eq I) (B.hI_end I hIF).2.2 u U' hU' hu' hDu_ne
  -- Smoothing at V = L^{1/10}, r = L^{-1/10}, h = L^{-3/10}, U = V + 2
  set V : ℝ := (L : ℝ) ^ (1 / 10 : ℝ)
  set r : ℝ := (L : ℝ) ^ (-(1 / 10 : ℝ))
  set h : ℝ := (L : ℝ) ^ (-(3 / 10 : ℝ))
  set U : ℝ := V + 2
  have hV_pos : 0 < V := Real.rpow_pos_of_pos hLpos _
  have hV_ge1 : 1 ≤ V := Real.one_le_rpow hL1 (by norm_num)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hLpos _
  have hr_le1 : r ≤ 1 := by dsimp only [r]; rw [Real.rpow_neg hLpos.le]; exact inv_le_one_of_one_le₀ hV_ge1
  have hh_pos : 0 < h := Real.rpow_pos_of_pos hLpos _
  have hh_le1 : h ≤ 1 := by
    dsimp only [h]; rw [Real.rpow_neg hLpos.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hL1 (by norm_num))
  have hU_ge1 : 1 ≤ U := by linarith only [hV_ge1]
  obtain ⟨v, hv_abs, hv_dot, hv_grad⟩ :=
    smooth1D_ball_minimizer hL_lip_nn hR_lip hR_conv hR_ge_φ hr_pos hV_pos
  have hR0_eq : R 0 = ronkinReal H E 0 := by
    dsimp only [R]; congr 1
  have hgrad_le : |smooth1D' R r v| ≤ (ronkinReal H E 0 + L_lip - φ) * (L : ℝ) ^ (-(1 / 10 : ℝ)) := by
    have h1 : R 0 + L_lip * r - φ ≤ ronkinReal H E 0 + L_lip - φ := by
      rw [hR0_eq]; have := mul_le_mul_of_nonneg_left hr_le1 hL_lip_nn; linarith only [this]
    calc |smooth1D' R r v| ≤ (R 0 + L_lip * r - φ) / V := hv_grad
      _ ≤ (ronkinReal H E 0 + L_lip - φ) / V := div_le_div_of_nonneg_right h1 hV_pos.le
      _ = (ronkinReal H E 0 + L_lip - φ) * (L : ℝ) ^ (-(1 / 10 : ℝ)) := by
          dsimp only [V]; rw [Real.rpow_neg hLpos.le, div_eq_mul_inv]
  -- Grid average over N_g = L + 1 points
  set N_g : ℕ := L + 1
  have hNg_pos : (0 : ℝ) < (N_g : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos L)
  let u_grid : Fin N_g → ℝ := fun k => v - r + 2 * r * ((k.1 : ℝ) + 1 / 2) / (N_g : ℝ)
  have hu_dist : ∀ k : Fin N_g, |u_grid k - v| ≤ r := fun k => by
    have hk_le : (k.1 : ℝ) + 1 ≤ (N_g : ℝ) := by exact_mod_cast k.2
    have h1 : 0 ≤ 2 * r * ((k.1 : ℝ) + 1 / 2) / (N_g : ℝ) := by positivity
    have h2 : 2 * r * ((k.1 : ℝ) + 1 / 2) / (N_g : ℝ) ≤ 2 * r := by
      rw [div_le_iff₀ hNg_pos]
      have := mul_le_mul_of_nonneg_left (show (k.1 : ℝ) + 1 / 2 ≤ (N_g : ℝ) by linarith only [hk_le])
        (show 0 ≤ 2 * r by linarith only [hr_pos])
      linarith only [this]
    rw [abs_le]; dsimp only [u_grid]; constructor <;> linarith only [h1, h2]
  have hu_abs : ∀ k : Fin N_g, |u_grid k| ≤ U ∧ |u_grid k + h| ≤ U ∧ |u_grid k - h| ≤ U := fun k => by
    have hd := hu_dist k
    have h1 : |u_grid k| ≤ V + r := by
      calc |u_grid k| = |(u_grid k - v) + v| := by ring_nf
        _ ≤ |u_grid k - v| + |v| := abs_add_le _ _
        _ ≤ r + V := add_le_add hd hv_abs
        _ = V + r := by ring
    have h2 : |u_grid k + h| ≤ V + r + h := by
      calc |u_grid k + h| ≤ |u_grid k| + |h| := abs_add_le _ _
        _ = |u_grid k| + h := by rw [abs_of_pos hh_pos]
        _ ≤ V + r + h := by linarith only [h1]
    have h3 : |u_grid k - h| ≤ V + r + h := by
      calc |u_grid k - h| ≤ |u_grid k| + |h| := abs_sub _ _
        _ = |u_grid k| + h := by rw [abs_of_pos hh_pos]
        _ ≤ V + r + h := by linarith only [h1]
    exact ⟨by linarith only [h1, hr_le1], by linarith only [h2, hr_le1, hh_le1], by linarith only [h3, hr_le1, hh_le1]⟩
  have hex_minor : ∀ k : Fin N_g, ∃ I ∈ F,
      (n : ℝ) * R (u_grid k) - C_cut * (1 + U) ≤ Real.log ‖D0_of I‖ + u_grid k * Mq_of I := by
    intro k
    obtain ⟨HR, HC, hcard, hHR_e, hHC_e, hDu_pos, hDu_lb⟩ := hTorusCut L hn_ge_2rH (u_grid k)
    have hD0_ne : canonMinorDet1D M_clean HR HC hcard ≠ 0 := by
      intro h0
      let retR : Finset (Orbital Λ b) := Finset.univ \ HR
      let retC : Finset (Orbital Λ b) := Finset.univ \ HC
      have hcard_ret : retR.card = retC.card := by
        rw [Finset.card_sdiff, Finset.card_sdiff,
          Finset.inter_eq_left.2 (Finset.subset_univ _), Finset.inter_eq_left.2 (Finset.subset_univ _), hcard]
      let eR : Fin retR.card ≃ {x // x ∈ retR} := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
      let eC : Fin retR.card ≃ {x // x ∈ retC} :=
        (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans hcard_ret.symm)).symm
      have hsim := tilted_minor_similarity_and_slope_identity.{0, 0, 0}.1
        (fun o : Orbital Λ b => ((o.1.1 0 - lo : ℤ) : ℝ) * u_grid k) M_clean
        (fun i => (eR i).1) (fun j => (eC j).1)
      change (M_clean.submatrix (fun i => (eR i).1) (fun j => (eC j).1)).det = 0 at h0
      rw [h0, mul_zero] at hsim
      have hDu0 : ‖(subTiltMatrix (fun o : Orbital Λ b => ((o.1.1 0 - lo : ℤ) : ℝ) * u_grid k)
          M_clean (fun i => (eR i).1) (fun j => (eC j).1)).det‖ = 0 := by
        rw [hsim, norm_zero]
      exact lt_irrefl 0 (hDu0 ▸ hDu_pos)
    obtain ⟨I, hIF, hHR_dec, hHC_dec⟩ := B.henc HR HC hcard hHR_e hHC_e hD0_ne
    refine ⟨I, hIF, ?_⟩
    have hD0_eq : D0_of I = canonMinorDet1D M_clean HR HC hcard :=
      canonMinorDet1D_congr M_clean hHR_dec hHC_dec (B.hI_card_eq I) hcard
    have hMq_eq : Mq_of I = ∑ o : Orbital Λ b, ((o.1.1 0 - lo : ℤ) : ℝ) *
        ((if o ∈ HC then (1 : ℝ) else 0) - (if o ∈ HR then 1 else 0)) := by
      dsimp only [Mq_of]; rw [hHR_dec, hHC_dec]
    have hlt_eq := (canonMinorDet1D_subTilt_log M_clean HR HC hcard lo (u_grid k) hD0_ne).2
    rw [hD0_eq, hMq_eq, ← hlt_eq]
    have hcut_u : C_cut * (1 + |u_grid k|) ≤ C_cut * (1 + U) :=
      mul_le_mul_of_nonneg_left (by linarith only [(hu_abs k).1]) hCcut_pos.le
    linarith only [hDu_lb, hcut_u]
  choose I_grid hI_grid_mem hI_grid_lb using hex_minor
  let π0 : {S : Finset (Fin (2 * B.m)) // S.card = B.m} → ℝ := fun I =>
    (N_g : ℝ)⁻¹ * ((Finset.univ.filter fun k : Fin N_g => I_grid k = I).card : ℝ)
  have hπ0_nn : ∀ I ∈ F, 0 ≤ π0 I := fun I _ => by dsimp only [π0]; positivity
  have hπ0_exp : ∀ (f : {S : Finset (Fin (2 * B.m)) // S.card = B.m} → ℝ),
      ∑ I ∈ F, π0 I * f I = (N_g : ℝ)⁻¹ * ∑ k : Fin N_g, f (I_grid k) := by
    intro f
    have h1 : ∑ k : Fin N_g, f (I_grid k) =
        ∑ I ∈ F, ∑ k ∈ Finset.univ.filter (fun k : Fin N_g => I_grid k = I), f (I_grid k) :=
      (Finset.sum_fiberwise_of_maps_to (fun k _ => hI_grid_mem k) (fun k => f (I_grid k))).symm
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    have h2 : ∑ k ∈ Finset.univ.filter (fun k : Fin N_g => I_grid k = I), f (I_grid k) =
        ((Finset.univ.filter fun k : Fin N_g => I_grid k = I).card : ℝ) * f I := by
      rw [Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2], Finset.sum_const, nsmul_eq_mul]
    rw [h2]; dsimp only [π0]; ring
  have hπ0_sum : ∑ I ∈ F, π0 I = 1 := by
    have h1 := hπ0_exp (fun _ => (1 : ℝ))
    simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    rw [h1, inv_mul_cancel₀ hNg_pos.ne']
  have hF_ne : F.Nonempty := ⟨I_grid ⟨0, Nat.succ_pos L⟩, hI_grid_mem ⟨0, Nat.succ_pos L⟩⟩
  have hlog2n_le : Real.log (2 * ((n : ℝ) + 1)) ≤ Real.log (2 * (c2 * (L : ℝ) + 1)) :=
    Real.log_le_log (by positivity) (by linarith only [hc2L])
  have hlog2c2_nn : 0 ≤ Real.log (2 * (c2 * (L : ℝ) + 1)) :=
    Real.log_nonneg (by have : 0 < c2 * (L : ℝ) := mul_pos hc2_pos hLpos; linarith only [this])
  have hFerr_nn : 0 ≤ F_err := by
    rw [hFerr_def]; positivity
  have hFerr_ge : C_cut * (1 + U) + C_vol * (U + Real.log (2 * ((n : ℝ) + 1))) ≤ F_err := by
    rw [hFerr_def]
    have := mul_le_mul_of_nonneg_left hlog2n_le hCvol_pos.le
    dsimp only [U, V]; linarith only [this]
  -- Helper inequalities shared by ±h slope bounds
  have hterm1 : (L_lip / r) * h = L_lip * (L : ℝ) ^ (-(2 / 10 : ℝ)) := by
    dsimp only [r, h]; rw [div_mul_eq_mul_div, mul_div_assoc, ← Real.rpow_sub hLpos]; norm_num
  have hterm2 : 4 * L_lip * r / ((N_g : ℝ) * h) ≤ 4 * L_lip * (L : ℝ) ^ (-(8 / 10 : ℝ)) := by
    have hL_le_Ng : (L : ℝ) ≤ (N_g : ℝ) := by exact_mod_cast Nat.le_succ L
    have hpow : r / ((L : ℝ) * h) = (L : ℝ) ^ (-(8 / 10 : ℝ)) := by
      dsimp only [r, h]
      have hden : (L : ℝ) * (L : ℝ) ^ (-(3 / 10 : ℝ)) = (L : ℝ) ^ (7 / 10 : ℝ) := by
        calc (L : ℝ) * (L : ℝ) ^ (-(3 / 10 : ℝ))
            = (L : ℝ) ^ (1 : ℝ) * (L : ℝ) ^ (-(3 / 10 : ℝ)) := by rw [Real.rpow_one]
          _ = (L : ℝ) ^ ((1 : ℝ) + -(3 / 10 : ℝ)) := (Real.rpow_add hLpos _ _).symm
          _ = (L : ℝ) ^ (7 / 10 : ℝ) := by norm_num
      rw [hden, ← Real.rpow_sub hLpos]; norm_num
    calc 4 * L_lip * r / ((N_g : ℝ) * h)
        ≤ 4 * L_lip * r / ((L : ℝ) * h) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_right hL_le_Ng hh_pos.le)
      _ = 4 * L_lip * (r / ((L : ℝ) * h)) := by ring
      _ = 4 * L_lip * (L : ℝ) ^ (-(8 / 10 : ℝ)) := by rw [hpow]
  have hterm3 : F_err / h ≤ (n : ℝ) * (F_err / (c1 * (L : ℝ) * (L : ℝ) ^ (-(3 / 10 : ℝ)))) := by
    have h1 : F_err / (n : ℝ) ≤ F_err / (c1 * (L : ℝ)) :=
      div_le_div_of_nonneg_left hFerr_nn (mul_pos hc1_pos hLpos) hc1L
    have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hh_pos.le)
    have h3 := mul_le_mul_of_nonneg_left h2 hn_pos.le
    have hl : (n : ℝ) * (F_err / (n : ℝ) * h⁻¹) = F_err / h := by field_simp [hn_pos.ne', hh_pos.ne']
    have hr' : (n : ℝ) * (F_err / (c1 * (L : ℝ)) * h⁻¹) =
        (n : ℝ) * (F_err / (c1 * (L : ℝ) * (L : ℝ) ^ (-(3 / 10 : ℝ)))) := by
      dsimp only [h]; field_simp [hc1_pos.ne', hLpos.ne', hh_pos.ne']
    linarith only [h3, hl, hr']
  have hNg_ge1 : 1 ≤ N_g := Nat.succ_pos L
  have hriem_v := smooth1D_riemann_approx hL_lip_nn hR_lip hr_pos v hNg_ge1
  have hEM_plus : ∑ I ∈ F, π0 I * Mq_of I ≤ (n : ℝ) * (smooth1D' R r v + err_slope) := by
    have hpt : ∀ k : Fin N_g, h * Mq_of (I_grid k) ≤ (n : ℝ) * (R (u_grid k + h) - R (u_grid k)) + F_err := fun k => by
      have hlb := hI_grid_lb k
      have hub := hvol_F (I_grid k) (hI_grid_mem k) (u_grid k + h) U hU_ge1 (hu_abs k).2.1
      have hlin : (u_grid k + h) * Mq_of (I_grid k) = u_grid k * Mq_of (I_grid k) + h * Mq_of (I_grid k) := by ring
      linarith only [hlb, hub, hlin, hFerr_ge]
    have havg : h * (∑ I ∈ F, π0 I * Mq_of I) ≤
        (n : ℝ) * ((N_g : ℝ)⁻¹ * ∑ k : Fin N_g, R (u_grid k + h) -
          (N_g : ℝ)⁻¹ * ∑ k : Fin N_g, R (u_grid k)) + F_err := by
      rw [hπ0_exp Mq_of]
      have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hpt k
      have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNg_pos.le)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib] at hmul
      have hrew1 : (N_g : ℝ)⁻¹ * (h * ∑ k : Fin N_g, Mq_of (I_grid k)) =
          h * ((N_g : ℝ)⁻¹ * ∑ k : Fin N_g, Mq_of (I_grid k)) := by ring
      have hrew2 : (N_g : ℝ)⁻¹ * ((n : ℝ) * ((∑ k : Fin N_g, R (u_grid k + h)) - ∑ k : Fin N_g, R (u_grid k)) +
          (N_g : ℝ) * F_err) =
          (n : ℝ) * ((N_g : ℝ)⁻¹ * ∑ k : Fin N_g, R (u_grid k + h) -
            (N_g : ℝ)⁻¹ * ∑ k : Fin N_g, R (u_grid k)) + F_err := by field_simp [hNg_pos.ne']
      linarith only [hmul, hrew1, hrew2]
    have hriem2 := smooth1D_riemann_approx hL_lip_nn hR_lip hr_pos (v + h) hNg_ge1
    have hu_shift : ∀ k : Fin N_g, (v + h) - r + 2 * r * ((k.1 : ℝ) + 1 / 2) / (N_g : ℝ) = u_grid k + h :=
      fun k => by dsimp only [u_grid]; ring
    dsimp only at hriem2
    simp_rw [hu_shift] at hriem2
    have htay := (smooth1D_taylor_le hL_lip_nn hR_lip hr_pos hh_pos v).1
    have hdiff_S : (N_g : ℝ)⁻¹ * ∑ k : Fin N_g, R (u_grid k + h) -
          (N_g : ℝ)⁻¹ * ∑ k : Fin N_g, R (u_grid k) ≤
        h * smooth1D' R r v + (L_lip / r) * h ^ 2 + 4 * L_lip * r / (N_g : ℝ) := by
      have h1 := (abs_le.mp hriem_v).1
      have h2 := (abs_le.mp hriem2).2
      have h4 : L_lip * (2 * r / (N_g : ℝ)) + L_lip * (2 * r / (N_g : ℝ)) = 4 * L_lip * r / (N_g : ℝ) := by ring
      linarith only [h1, h2, htay, h4]
    have hdiv_h : ∑ I ∈ F, π0 I * Mq_of I ≤
        (n : ℝ) * (smooth1D' R r v + (L_lip / r) * h + 4 * L_lip * r / ((N_g : ℝ) * h)) + F_err / h := by
      have h1 := havg.trans (add_le_add (mul_le_mul_of_nonneg_left hdiff_S hn_pos.le) le_rfl)
      rw [← le_div_iff₀' hh_pos] at h1
      have hrhs_eq : ((n : ℝ) * (h * smooth1D' R r v + (L_lip / r) * h ^ 2 + 4 * L_lip * r / (N_g : ℝ)) + F_err) / h =
          (n : ℝ) * (smooth1D' R r v + (L_lip / r) * h + 4 * L_lip * r / ((N_g : ℝ) * h)) + F_err / h := by
        field_simp [hh_pos.ne', hNg_pos.ne']
      linarith only [h1, hrhs_eq]
    have hmul_terms := mul_le_mul_of_nonneg_left (show smooth1D' R r v + (L_lip / r) * h + 4 * L_lip * r / ((N_g : ℝ) * h) ≤
        smooth1D' R r v + L_lip * (L : ℝ) ^ (-(2 / 10 : ℝ)) + 4 * L_lip * (L : ℝ) ^ (-(8 / 10 : ℝ)) by
      linarith only [hterm1, hterm2]) hn_pos.le
    have hsplit : (n : ℝ) * (smooth1D' R r v + err_slope) =
        (n : ℝ) * (smooth1D' R r v + L_lip * (L : ℝ) ^ (-(2 / 10 : ℝ)) + 4 * L_lip * (L : ℝ) ^ (-(8 / 10 : ℝ))) +
        (n : ℝ) * (F_err / (c1 * (L : ℝ) * (L : ℝ) ^ (-(3 / 10 : ℝ)))) := by
      rw [herr_slope_def]; ring
    linarith only [hdiv_h, hmul_terms, hterm3, hsplit]
  have hEM_minus : -(∑ I ∈ F, π0 I * Mq_of I) ≤ (n : ℝ) * (-smooth1D' R r v + err_slope) := by
    have hpt : ∀ k : Fin N_g, -(h * Mq_of (I_grid k)) ≤ (n : ℝ) * (R (u_grid k - h) - R (u_grid k)) + F_err := fun k => by
      have hlb := hI_grid_lb k
      have hub := hvol_F (I_grid k) (hI_grid_mem k) (u_grid k - h) U hU_ge1 (hu_abs k).2.2
      have hlin : (u_grid k - h) * Mq_of (I_grid k) = u_grid k * Mq_of (I_grid k) - h * Mq_of (I_grid k) := by ring
      linarith only [hlb, hub, hlin, hFerr_ge]
    have havg : h * (-(∑ I ∈ F, π0 I * Mq_of I)) ≤
        (n : ℝ) * ((N_g : ℝ)⁻¹ * ∑ k : Fin N_g, R (u_grid k - h) -
          (N_g : ℝ)⁻¹ * ∑ k : Fin N_g, R (u_grid k)) + F_err := by
      rw [hπ0_exp Mq_of]
      have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hpt k
      have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNg_pos.le)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib] at hmul
      have hrew1 : (N_g : ℝ)⁻¹ * -(h * ∑ k : Fin N_g, Mq_of (I_grid k)) =
          h * -((N_g : ℝ)⁻¹ * ∑ k : Fin N_g, Mq_of (I_grid k)) := by ring
      have hrew2 : (N_g : ℝ)⁻¹ * ((n : ℝ) * ((∑ k : Fin N_g, R (u_grid k - h)) - ∑ k : Fin N_g, R (u_grid k)) +
          (N_g : ℝ) * F_err) =
          (n : ℝ) * ((N_g : ℝ)⁻¹ * ∑ k : Fin N_g, R (u_grid k - h) -
            (N_g : ℝ)⁻¹ * ∑ k : Fin N_g, R (u_grid k)) + F_err := by field_simp [hNg_pos.ne']
      linarith only [hmul, hrew1, hrew2]
    have hriem2 := smooth1D_riemann_approx hL_lip_nn hR_lip hr_pos (v - h) hNg_ge1
    have hu_shift : ∀ k : Fin N_g, (v - h) - r + 2 * r * ((k.1 : ℝ) + 1 / 2) / (N_g : ℝ) = u_grid k - h :=
      fun k => by dsimp only [u_grid]; ring
    dsimp only at hriem2
    simp_rw [hu_shift] at hriem2
    have htay := (smooth1D_taylor_le hL_lip_nn hR_lip hr_pos hh_pos v).2
    have hdiff_S : (N_g : ℝ)⁻¹ * ∑ k : Fin N_g, R (u_grid k - h) -
          (N_g : ℝ)⁻¹ * ∑ k : Fin N_g, R (u_grid k) ≤
        -h * smooth1D' R r v + (L_lip / r) * h ^ 2 + 4 * L_lip * r / (N_g : ℝ) := by
      have h1 := (abs_le.mp hriem_v).1
      have h2 := (abs_le.mp hriem2).2
      have h4 : L_lip * (2 * r / (N_g : ℝ)) + L_lip * (2 * r / (N_g : ℝ)) = 4 * L_lip * r / (N_g : ℝ) := by ring
      linarith only [h1, h2, htay, h4]
    have hdiv_h : -(∑ I ∈ F, π0 I * Mq_of I) ≤
        (n : ℝ) * (-smooth1D' R r v + (L_lip / r) * h + 4 * L_lip * r / ((N_g : ℝ) * h)) + F_err / h := by
      have h1 := havg.trans (add_le_add (mul_le_mul_of_nonneg_left hdiff_S hn_pos.le) le_rfl)
      rw [← le_div_iff₀' hh_pos] at h1
      have hrhs_eq : ((n : ℝ) * (-h * smooth1D' R r v + (L_lip / r) * h ^ 2 + 4 * L_lip * r / (N_g : ℝ)) + F_err) / h =
          (n : ℝ) * (-smooth1D' R r v + (L_lip / r) * h + 4 * L_lip * r / ((N_g : ℝ) * h)) + F_err / h := by
        field_simp [hh_pos.ne', hNg_pos.ne']
      linarith only [h1, hrhs_eq]
    have hmul_terms := mul_le_mul_of_nonneg_left (show -smooth1D' R r v + (L_lip / r) * h + 4 * L_lip * r / ((N_g : ℝ) * h) ≤
        -smooth1D' R r v + L_lip * (L : ℝ) ^ (-(2 / 10 : ℝ)) + 4 * L_lip * (L : ℝ) ^ (-(8 / 10 : ℝ)) by
      linarith only [hterm1, hterm2]) hn_pos.le
    have hsplit : (n : ℝ) * (-smooth1D' R r v + err_slope) =
        (n : ℝ) * (-smooth1D' R r v + L_lip * (L : ℝ) ^ (-(2 / 10 : ℝ)) + 4 * L_lip * (L : ℝ) ^ (-(8 / 10 : ℝ))) +
        (n : ℝ) * (F_err / (c1 * (L : ℝ) * (L : ℝ) ^ (-(3 / 10 : ℝ)))) := by
      rw [herr_slope_def]; ring
    linarith only [hdiv_h, hmul_terms, hterm3, hsplit]
  have hEM_abs : |∑ I ∈ F, π0 I * Mq_of I| ≤ (n : ℝ) * err_M := by
    rw [abs_le]
    have h1 := mul_le_mul_of_nonneg_left (show smooth1D' R r v + err_slope ≤ err_M by
      rw [herr_M_def]; linarith only [(abs_le.mp hgrad_le).2]) hn_pos.le
    have h2 := mul_le_mul_of_nonneg_left (show -smooth1D' R r v + err_slope ≤ err_M by
      rw [herr_M_def]; linarith only [(abs_le.mp hgrad_le).1]) hn_pos.le
    exact ⟨by linarith only [hEM_minus, h2], by linarith only [hEM_plus, h1]⟩
  -- Mean log|D0| under π0
  have hes_nn : 0 ≤ err_slope := by rw [herr_slope_def]; positivity
  have hED0_π0 : (n : ℝ) * φ -
      ((n : ℝ) * (V * err_slope) + (n : ℝ) * ((2 * b * rH : ℝ) * r) + 2 * L_lip + C_cut * (1 + U)) ≤
      ∑ I ∈ F, π0 I * Real.log ‖D0_of I‖ := by
    have hpt : ∀ k : Fin N_g,
        (n : ℝ) * R (u_grid k) - C_cut * (1 + U) - v * Mq_of (I_grid k) -
          (2 * b * rH : ℝ) * (n : ℝ) * r ≤ Real.log ‖D0_of (I_grid k)‖ := fun k => by
      have hlb := hI_grid_lb k
      have hdiff : |(u_grid k - v) * Mq_of (I_grid k)| ≤ (2 * b * rH : ℝ) * (n : ℝ) * r := by
        rw [abs_mul]
        calc |u_grid k - v| * |Mq_of (I_grid k)|
            ≤ r * ((2 * b * rH : ℝ) * (n : ℝ)) :=
              mul_le_mul (hu_dist k) (hdip _ (hI_grid_mem k)).2 (abs_nonneg _) hr_pos.le
          _ = (2 * b * rH : ℝ) * (n : ℝ) * r := by ring
      have hsplit : u_grid k * Mq_of (I_grid k) = v * Mq_of (I_grid k) + (u_grid k - v) * Mq_of (I_grid k) := by ring
      linarith only [hlb, hsplit, (abs_le.mp hdiff).2]
    have havg : (n : ℝ) * ((N_g : ℝ)⁻¹ * ∑ k : Fin N_g, R (u_grid k)) - C_cut * (1 + U) -
        v * (∑ I ∈ F, π0 I * Mq_of I) - (2 * b * rH : ℝ) * (n : ℝ) * r ≤
        ∑ I ∈ F, π0 I * Real.log ‖D0_of I‖ := by
      rw [hπ0_exp (fun I => Real.log ‖D0_of I‖), hπ0_exp Mq_of]
      have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hpt k
      have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNg_pos.le)
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum] at hmul
      have hrew : (N_g : ℝ)⁻¹ * ((n : ℝ) * ∑ k : Fin N_g, R (u_grid k) -
            (N_g : ℝ) * (C_cut * (1 + U)) - v * ∑ k : Fin N_g, Mq_of (I_grid k) -
            (N_g : ℝ) * ((2 * b * rH : ℝ) * (n : ℝ) * r)) =
          (n : ℝ) * ((N_g : ℝ)⁻¹ * ∑ k : Fin N_g, R (u_grid k)) - C_cut * (1 + U) -
            v * ((N_g : ℝ)⁻¹ * ∑ k : Fin N_g, Mq_of (I_grid k)) - (2 * b * rH : ℝ) * (n : ℝ) * r := by
        field_simp [hNg_pos.ne']
      linarith only [hmul, hrew]
    have hv_M_bound : -((n : ℝ) * (V * err_slope)) ≤ -(v * (∑ I ∈ F, π0 I * Mq_of I)) := by
      rcases le_total 0 v with hv0 | hv0
      · have h1 := mul_le_mul_of_nonneg_left hEM_plus hv0
        have h2 : v * ((n : ℝ) * smooth1D' R r v) ≤ 0 := by
          have := mul_nonpos_of_nonneg_of_nonpos hn_pos.le hv_dot; linarith only [this]
        have h3 := mul_le_mul_of_nonneg_right (abs_le.mp hv_abs).2 (mul_nonneg hn_pos.le hes_nn)
        have h4 : v * ((n : ℝ) * (smooth1D' R r v + err_slope)) =
            v * ((n : ℝ) * smooth1D' R r v) + v * ((n : ℝ) * err_slope) := by ring
        have h5 : V * ((n : ℝ) * err_slope) = (n : ℝ) * (V * err_slope) := by ring
        linarith only [h1, h2, h3, h4, h5]
      · have hv_ge : -v ≤ V := by linarith only [(abs_le.mp hv_abs).1]
        have h1 := mul_le_mul_of_nonneg_left hEM_minus (show 0 ≤ -v by linarith only [hv0])
        have h2 : (-v) * ((n : ℝ) * (-smooth1D' R r v)) ≤ 0 := by
          have := mul_nonpos_of_nonneg_of_nonpos hn_pos.le hv_dot; linarith only [this]
        have h3 := mul_le_mul_of_nonneg_right hv_ge (mul_nonneg hn_pos.le hes_nn)
        have h4 : (-v) * ((n : ℝ) * (-smooth1D' R r v + err_slope)) =
            (-v) * ((n : ℝ) * (-smooth1D' R r v)) + (-v) * ((n : ℝ) * err_slope) := by ring
        have h5 : (-v) * -(∑ I ∈ F, π0 I * Mq_of I) = v * (∑ I ∈ F, π0 I * Mq_of I) := by ring
        have h6 : V * ((n : ℝ) * err_slope) = (n : ℝ) * (V * err_slope) := by ring
        linarith only [h1, h2, h3, h4, h5, h6]
    have hR_avg_ge : φ ≤ (N_g : ℝ)⁻¹ * ∑ k : Fin N_g, R (u_grid k) := by
      have h1 : (N_g : ℝ) * φ ≤ ∑ k : Fin N_g, R (u_grid k) := by
        calc (N_g : ℝ) * φ = ∑ _k : Fin N_g, φ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ ∑ k : Fin N_g, R (u_grid k) := Finset.sum_le_sum fun k _ => hR_ge_φ (u_grid k)
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hNg_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hNg_pos.ne', one_mul] at h2
    have hR_mul := mul_le_mul_of_nonneg_left hR_avg_ge hn_pos.le
    have hrew : (2 * b * rH : ℝ) * (n : ℝ) * r = (n : ℝ) * ((2 * b * rH : ℝ) * r) := by ring
    linarith only [havg, hv_M_bound, hR_mul, hrew, hL_lip_nn]
  -- Apply projection_dpp_bernoulli_pgf!
  obtain ⟨π, hπ_nn, hπ_sum, hπ_marg, hπ_ent, hπ_pgf⟩ :=
    projection_dpp_bernoulli_pgf B.M_dpp B.comp B.forb π0 hF_ne hπ0_nn hπ0_sum
  have hπ_EM_eq : ∑ I ∈ F, π I * Mq_of I = ∑ I ∈ F, π0 I * Mq_of I :=
    B.hMq_marginal π π0 hπ_sum hπ0_sum hπ_marg
  have hED0_π : (n : ℝ) * φ - (n : ℝ) * err_D0 ≤ ∑ I ∈ F, π I * Real.log ‖D0_of I‖ := by
    have hrew_π : ∑ I ∈ F, π I * Real.log ‖(B.M_dpp.submatrix id (I.1.orderEmbOfFin I.2)).det‖ =
        ∑ I ∈ F, π I * Real.log ‖D0_of I‖ := Finset.sum_congr rfl fun I _ => by rw [B.hI_det_eq I]
    have hrew_π0 : ∑ I ∈ F, π0 I * Real.log ‖(B.M_dpp.submatrix id (I.1.orderEmbOfFin I.2)).det‖ =
        ∑ I ∈ F, π0 I * Real.log ‖D0_of I‖ := Finset.sum_congr rfl fun I _ => by rw [B.hI_det_eq I]
    rw [hrew_π, hrew_π0] at hπ_ent
    have hlogF : (1 / 2 : ℝ) * Real.log (F.card : ℝ) ≤ (2 * b * rH : ℝ) * Real.log 2 := by
      have hF_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hF_ne.card_pos
      have hle : (F.card : ℝ) ≤ (2 : ℝ) ^ (4 * b * rH) := by exact_mod_cast B.hF_card_le
      have hlog := Real.log_le_log hF_pos hle
      rw [Real.log_pow] at hlog; push_cast at hlog; linarith only [hlog]
    have hconst_le : 2 * L_lip + (2 * b * rH : ℝ) * Real.log 2 + C_cut * (1 + U) ≤
        (n : ℝ) * ((2 * L_lip + (2 * b * rH : ℝ) * Real.log 2 + C_cut * (1 + U)) / (c1 * (L : ℝ))) := by
      have hnum_nn : 0 ≤ 2 * L_lip + (2 * b * rH : ℝ) * Real.log 2 + C_cut * (1 + U) := by
        have : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two; positivity
      have hdiv : 1 ≤ (n : ℝ) / (c1 * (L : ℝ)) := (one_le_div (mul_pos hc1_pos hLpos)).mpr hc1L
      have hmul := mul_le_mul_of_nonneg_left hdiv hnum_nn
      have hrew : (2 * L_lip + (2 * b * rH : ℝ) * Real.log 2 + C_cut * (1 + U)) * ((n : ℝ) / (c1 * (L : ℝ))) =
          (n : ℝ) * ((2 * L_lip + (2 * b * rH : ℝ) * Real.log 2 + C_cut * (1 + U)) / (c1 * (L : ℝ))) := by ring
      linarith only [hmul, hrew]
    have herr_eq : (n : ℝ) * err_D0 =
        (n : ℝ) * (V * err_slope) + (n : ℝ) * ((2 * b * rH : ℝ) * r) +
        (n : ℝ) * ((2 * L_lip + (2 * b * rH : ℝ) * Real.log 2 + C_cut * (1 + U)) / (c1 * (L : ℝ))) := by
      rw [herr_D0_def]; dsimp only [U, V, r, rH]; ring
    linarith only [hED0_π0, hπ_ent, hlogF, hconst_le, herr_eq]
  -- Bernoulli compactness on B.J
  have hEqR_abs : |∑ I ∈ F, π I * qR_of I| ≤ δ0 := by
    have h1 : |∑ I ∈ F, π I * (Mq_of I - ((hi - lo : ℤ) : ℝ) * qR_of I)| ≤ (2 * b * rH ^ 2 : ℝ) := by
      calc |∑ I ∈ F, π I * (Mq_of I - ((hi - lo : ℤ) : ℝ) * qR_of I)|
          ≤ ∑ I ∈ F, |π I * (Mq_of I - ((hi - lo : ℤ) : ℝ) * qR_of I)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ I ∈ F, π I * (2 * b * rH ^ 2 : ℝ) := by
            refine Finset.sum_le_sum fun I hIF => ?_
            rw [abs_mul, abs_of_nonneg (hπ_nn I hIF)]
            exact mul_le_mul_of_nonneg_left (hdip I hIF).1 (hπ_nn I hIF)
        _ = (2 * b * rH ^ 2 : ℝ) := by rw [← Finset.sum_mul, hπ_sum, one_mul]
    have hsplit : ∑ I ∈ F, π I * (Mq_of I - ((hi - lo : ℤ) : ℝ) * qR_of I) =
        (∑ I ∈ F, π I * Mq_of I) - ((hi - lo : ℤ) : ℝ) * (∑ I ∈ F, π I * qR_of I) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, show ∀ I, π I * (((hi - lo : ℤ) : ℝ) * qR_of I) =
        ((hi - lo : ℤ) : ℝ) * (π I * qR_of I) by intro I; ring, ← Finset.mul_sum]
    rw [hsplit] at h1
    have hhi_lo_pos : (n : ℝ) / 2 ≤ ((hi - lo : ℤ) : ℝ) := by
      have h1' : ((hi - lo : ℤ) : ℝ) = (n : ℝ) - 1 := by
        have : hi - lo = (n : ℤ) - 1 := by omega
        exact_mod_cast this
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
      linarith only [h1', hn2]
    have hpos_hl : 0 < ((hi - lo : ℤ) : ℝ) := lt_of_lt_of_le (by positivity) hhi_lo_pos
    have hprod_abs : ((hi - lo : ℤ) : ℝ) * |∑ I ∈ F, π I * qR_of I| ≤ (n : ℝ) * err_M + (2 * b * rH ^ 2 : ℝ) := by
      have htri : |((hi - lo : ℤ) : ℝ) * (∑ I ∈ F, π I * qR_of I)| ≤
          |∑ I ∈ F, π I * Mq_of I| + |(∑ I ∈ F, π I * Mq_of I) - ((hi - lo : ℤ) : ℝ) * (∑ I ∈ F, π I * qR_of I)| := by
        calc |((hi - lo : ℤ) : ℝ) * (∑ I ∈ F, π I * qR_of I)|
            = |(∑ I ∈ F, π I * Mq_of I) - ((∑ I ∈ F, π I * Mq_of I) - ((hi - lo : ℤ) : ℝ) * (∑ I ∈ F, π I * qR_of I))| := by ring_nf
          _ ≤ _ := abs_sub _ _
      rw [abs_mul, abs_of_pos hpos_hl, hπ_EM_eq] at htri
      rw [hπ_EM_eq] at h1
      linarith only [htri, hEM_abs, h1]
    have hle_n2 : (n : ℝ) / 2 * |∑ I ∈ F, π I * qR_of I| ≤ (n : ℝ) * err_M + (2 * b * rH ^ 2 : ℝ) :=
      (mul_le_mul_of_nonneg_right hhi_lo_pos (abs_nonneg _)).trans hprod_abs
    have hinv : (2 * b * rH ^ 2 : ℝ) / (n : ℝ) ≤ (2 * b * rH ^ 2 : ℝ) / (c1 * (L : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hc1_pos hLpos) hc1L
    have hstep := mul_le_mul_of_nonneg_left hle_n2 (show 0 ≤ 2 / (n : ℝ) by positivity)
    have hl : (2 / (n : ℝ)) * ((n : ℝ) / 2 * |∑ I ∈ F, π I * qR_of I|) = |∑ I ∈ F, π I * qR_of I| := by
      field_simp [hn_pos.ne']
    have hr' : (2 / (n : ℝ)) * ((n : ℝ) * err_M + (2 * b * rH ^ 2 : ℝ)) =
        2 * (err_M + (2 * b * rH ^ 2 : ℝ) / (n : ℝ)) := by field_simp [hn_pos.ne']
    have hq_small' : 2 * (err_M + (2 * b * rH ^ 2 : ℝ) / (c1 * (L : ℝ))) ≤ δ0 := hq_small
    linarith only [hstep, hl, hr', hinv, hq_small']
  obtain ⟨k_b, p_b, cJ, hk_le, hp_b01, hpgf_J⟩ := hπ_pgf B.J
  change ∀ z : ℝ, ∑ I ∈ F, π I * z ^ (I.1 ∩ B.J).card = z ^ cJ * ∏ i : Fin k_b, (1 - p_b i + p_b i * z) at hpgf_J
  have hmean_J : (cJ : ℝ) + ∑ i : Fin k_b, p_b i = (b * rH : ℝ) - ∑ I ∈ F, π I * qR_of I := by
    rw [← bernoulli_pgf_mean_eq1D F π (fun I => (I.1 ∩ B.J).card) p_b hpgf_J]
    have hIJ' : ∀ I, ((I.1 ∩ B.J).card : ℝ) = (b * rH : ℝ) - qR_of I := B.hIJ_eq
    simp_rw [hIJ', mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hπ_sum, one_mul]
  set G : Finset {S : Finset (Fin (2 * B.m)) // S.card = B.m} := F.filter fun I => (I.1 ∩ B.J).card = b * rH
  set pGL : ℝ := ∑ I ∈ G, π I
  have hpGL_ge : c0 ≤ pGL := by
    let P_poly : Polynomial ℝ := ∑ I ∈ F, Polynomial.C (π I) * Polynomial.X ^ ((I.1 ∩ B.J).card)
    have hP_eval : ∀ z : ℝ, P_poly.eval z = z ^ cJ * ∏ i : Fin k_b, (1 - p_b i + p_b i * z) := fun z => by
      rw [← hpgf_J z]
      simp only [P_poly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
    have hP_coeff : P_poly.coeff (b * rH) = pGL := by
      dsimp only [P_poly, pGL, G]
      rw [Polynomial.finsetSum_coeff, Finset.sum_filter]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [Polynomial.coeff_C_mul_X_pow]
      by_cases h : (I.1 ∩ B.J).card = b * rH
      · simp [h]
      · simp [h, Ne.symm h]
    rw [← hP_coeff]
    have hk_le' : k_b ≤ 2 * b * symbolRange H := by rw [← B.hJ_card]; exact hk_le
    refine hBern p_b hk_le' hp_b01 ?_ P_poly hP_eval
    rw [hmean_J]
    have hsub : ((b * rH : ℝ) - ∑ I ∈ F, π I * qR_of I) - ((b * rH : ℕ) : ℝ) = -(∑ I ∈ F, π I * qR_of I) := by
      push_cast; ring
    rw [hsub, abs_neg]
    exact hEqR_abs
  have hpGL_le1 : pGL ≤ 1 := by
    calc pGL = ∑ I ∈ G, π I := rfl
      _ ≤ ∑ I ∈ F, π I := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun I hI _ => hπ_nn I hI
      _ = 1 := hπ_sum
  have hG_ne : G.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : pGL = 0 := by dsimp only [pGL]; rw [hemp, Finset.sum_empty]
    linarith only [hpGL_ge, hc0_pos, this]
  obtain ⟨I_best, hI_best_G, hI_best_max⟩ := Finset.exists_max_image G (fun I => Real.log ‖D0_of I‖) hG_ne
  have hgrad_nn : 0 ≤ ronkinReal H E 0 + L_lip - φ := by
    have h0 : φ ≤ R 0 := hR_ge_φ 0
    rw [hR0_eq] at h0; linarith only [h0, hL_lip_nn]
  have heM_nn : 0 ≤ err_M := by
    rw [herr_M_def]
    exact add_nonneg (mul_nonneg hgrad_nn (Real.rpow_nonneg hLpos.le _)) hes_nn
  have heD0_nn : 0 ≤ err_D0 := by
    rw [herr_D0_def]
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have hrpow_nn1 : 0 ≤ (L : ℝ) ^ (1 / 10 : ℝ) := Real.rpow_nonneg hLpos.le _
    have hrpow_nn2 : 0 ≤ (L : ℝ) ^ (-(1 / 10 : ℝ)) := Real.rpow_nonneg hLpos.le _
    have hbr_nn : 0 ≤ (2 * b * symbolRange H : ℝ) := by positivity
    have hnum_nn : 0 ≤ 2 * L_lip + (2 * b * symbolRange H : ℝ) * Real.log 2 +
        C_cut * (1 + ((L : ℝ) ^ (1 / 10 : ℝ) + 2)) :=
      add_nonneg (add_nonneg (by linarith only [hL_lip_nn]) (mul_nonneg hbr_nn hlog2_nn))
        (mul_nonneg hCcut_pos.le (by linarith only [hrpow_nn1]))
    exact add_nonneg (add_nonneg (mul_nonneg hrpow_nn1 hes_nn) (mul_nonneg hbr_nn hrpow_nn2))
      (div_nonneg hnum_nn (mul_pos hc1_pos hLpos).le)
  set yL : ℝ := (n : ℝ)⁻¹ * Real.log ‖D0_of I_best‖
  have hmarkov_t : ∀ t : ℝ,
      R t - (R t - φ) / pGL -
        ((|t| * (2 * b * rH ^ 2 : ℝ) / (c1 * (L : ℝ))) +
          (C_vol * (max 1 |t| + Real.log (2 * (c2 * (L : ℝ) + 1))) / (c1 * (L : ℝ)) +
            err_D0 + |t| * err_M) / c0) ≤ yL := by
    intro t
    set Ut : ℝ := max 1 |t|
    have hUt_ge1 : 1 ≤ Ut := le_max_left _ _
    have ht_le_Ut : |t| ≤ Ut := le_max_right _ _
    let w_fn : {S : Finset (Fin (2 * B.m)) // S.card = B.m} → ℝ := fun I => if I ∈ F then π I else 0
    let Z_fn : {S : Finset (Fin (2 * B.m)) // S.card = B.m} → ℝ := fun I =>
      if I ∈ F then
        (n : ℝ) * R t + C_vol * (Ut + Real.log (2 * ((n : ℝ) + 1))) - Real.log ‖D0_of I‖ - t * Mq_of I
      else 0
    have hw_nn : ∀ I, 0 ≤ w_fn I := fun I => by
      dsimp only [w_fn]; split_ifs with hI
      · exact hπ_nn I hI
      · exact le_rfl
    have hZ_nn : ∀ I, 0 ≤ Z_fn I := fun I => by
      dsimp only [Z_fn]; split_ifs with hI
      · linarith only [hvol_F I hI t Ut hUt_ge1 ht_le_Ut]
      · exact le_rfl
    set B_t : ℝ := (n : ℝ) * (R t - φ) +
      C_vol * (Ut + Real.log (2 * (c2 * (L : ℝ) + 1))) + (n : ℝ) * err_D0 + |t| * ((n : ℝ) * err_M)
    have hsum_wZ : ∑ I, w_fn I * Z_fn I ≤ B_t := by
      have hF_sum : ∑ I, w_fn I * Z_fn I = ∑ I ∈ F, π I *
          ((n : ℝ) * R t + C_vol * (Ut + Real.log (2 * ((n : ℝ) + 1))) - Real.log ‖D0_of I‖ - t * Mq_of I) := by
        rw [← Finset.sum_subset (Finset.subset_univ F) fun I _ hI => by simp [w_fn, hI]]
        refine Finset.sum_congr rfl fun I hI => by simp [w_fn, Z_fn, hI]
      rw [hF_sum]
      have hexp_sum : ∑ I ∈ F, π I *
          ((n : ℝ) * R t + C_vol * (Ut + Real.log (2 * ((n : ℝ) + 1))) - Real.log ‖D0_of I‖ - t * Mq_of I) =
          (n : ℝ) * R t + C_vol * (Ut + Real.log (2 * ((n : ℝ) + 1))) -
            (∑ I ∈ F, π I * Real.log ‖D0_of I‖) - t * (∑ I ∈ F, π I * Mq_of I) := by
        set c_t : ℝ := (n : ℝ) * R t + C_vol * (Ut + Real.log (2 * ((n : ℝ) + 1)))
        calc ∑ I ∈ F, π I * (c_t - Real.log ‖D0_of I‖ - t * Mq_of I)
            = (∑ I ∈ F, π I * c_t) - (∑ I ∈ F, π I * Real.log ‖D0_of I‖) -
                ∑ I ∈ F, π I * (t * Mq_of I) := by
              simp_rw [mul_sub, Finset.sum_sub_distrib]
          _ = c_t - (∑ I ∈ F, π I * Real.log ‖D0_of I‖) - t * ∑ I ∈ F, π I * Mq_of I := by
              rw [← Finset.sum_mul, hπ_sum, one_mul, Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun I _ => by ring
      rw [hexp_sum]
      have htM : -(t * (∑ I ∈ F, π I * Mq_of I)) ≤ |t| * ((n : ℝ) * err_M) := by
        calc -(t * (∑ I ∈ F, π I * Mq_of I)) ≤ |t * (∑ I ∈ F, π I * Mq_of I)| := neg_le_abs _
          _ = |t| * |∑ I ∈ F, π I * Mq_of I| := abs_mul _ _
          _ ≤ |t| * ((n : ℝ) * err_M) := by rw [hπ_EM_eq]; exact mul_le_mul_of_nonneg_left hEM_abs (abs_nonneg t)
      have hvol_n : C_vol * (Ut + Real.log (2 * ((n : ℝ) + 1))) ≤
          C_vol * (Ut + Real.log (2 * (c2 * (L : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hlog2n_le) hCvol_pos.le
      have hBt_eq : B_t = (n : ℝ) * R t - (n : ℝ) * φ +
          C_vol * (Ut + Real.log (2 * (c2 * (L : ℝ) + 1))) + (n : ℝ) * err_D0 + |t| * ((n : ℝ) * err_M) := by
        dsimp only [B_t]; ring
      linarith only [hED0_π, htM, hvol_n, hBt_eq]
    have hwG_eq : ∑ I ∈ G, w_fn I = pGL :=
      Finset.sum_congr rfl fun I hIG => by simp [w_fn, (Finset.mem_filter.mp hIG).1]
    have hwG_pos : 0 < ∑ I ∈ G, w_fn I := by rw [hwG_eq]; linarith only [hc0_pos, hpGL_ge]
    obtain ⟨I_good, hI_good_G, hZ_le⟩ :=
      one_dim_balanced_minor_markov_bound.1 w_fn Z_fn G B_t hw_nn hZ_nn hsum_wZ hwG_pos
    rw [hwG_eq] at hZ_le
    have hI_good_F : I_good ∈ F := (Finset.mem_filter.mp hI_good_G).1
    have hqR_zero : qR_of I_good = 0 := by
      have hcardJ : (I_good.1 ∩ B.J).card = b * rH := (Finset.mem_filter.mp hI_good_G).2
      have h1 := B.hIJ_eq I_good
      rw [hcardJ] at h1; push_cast at h1; linarith only [h1]
    have hMq_good : |Mq_of I_good| ≤ (2 * b * rH ^ 2 : ℝ) := by
      have h1 := (hdip I_good hI_good_F).1
      rwa [hqR_zero, mul_zero, sub_zero] at h1
    have hlog_ge_good : Real.log ‖D0_of I_good‖ ≤ Real.log ‖D0_of I_best‖ := hI_best_max I_good hI_good_G
    have hZ_eval : (n : ℝ) * R t + C_vol * (Ut + Real.log (2 * ((n : ℝ) + 1))) -
        Real.log ‖D0_of I_good‖ - t * Mq_of I_good ≤ B_t / pGL := by
      simpa [Z_fn, hI_good_F] using hZ_le
    have hCvol_nn : 0 ≤ C_vol * (Ut + Real.log (2 * ((n : ℝ) + 1))) := by
      have : 0 ≤ Real.log (2 * ((n : ℝ) + 1)) := Real.log_nonneg (by linarith only [hn_pos])
      positivity
    have htM_good : t * Mq_of I_good ≤ |t| * (2 * b * rH ^ 2 : ℝ) := by
      calc t * Mq_of I_good ≤ |t * Mq_of I_good| := le_abs_self _
        _ = |t| * |Mq_of I_good| := abs_mul _ _
        _ ≤ |t| * (2 * b * rH ^ 2 : ℝ) := mul_le_mul_of_nonneg_left hMq_good (abs_nonneg t)
    have hD0_lb : (n : ℝ) * R t - B_t / pGL - |t| * (2 * b * rH ^ 2 : ℝ) ≤ Real.log ‖D0_of I_best‖ := by
      linarith only [hZ_eval, hlog_ge_good, hCvol_nn, htM_good]
    have hdiv_n := mul_le_mul_of_nonneg_left hD0_lb (inv_nonneg.mpr hn_pos.le)
    have hBt_split : (n : ℝ)⁻¹ * (B_t / pGL) =
        (R t - φ) / pGL +
        (C_vol * (Ut + Real.log (2 * (c2 * (L : ℝ) + 1))) / (n : ℝ) + err_D0 + |t| * err_M) / pGL := by
      dsimp only [B_t]
      field_simp [hn_pos.ne', (lt_of_lt_of_le hc0_pos hpGL_ge).ne']
      ring
    have herr_n_le :
        (C_vol * (Ut + Real.log (2 * (c2 * (L : ℝ) + 1))) / (n : ℝ) + err_D0 + |t| * err_M) / pGL ≤
        (C_vol * (Ut + Real.log (2 * (c2 * (L : ℝ) + 1))) / (c1 * (L : ℝ)) + err_D0 + |t| * err_M) / c0 := by
      have h1 : C_vol * (Ut + Real.log (2 * (c2 * (L : ℝ) + 1))) / (n : ℝ) ≤
          C_vol * (Ut + Real.log (2 * (c2 * (L : ℝ) + 1))) / (c1 * (L : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hc1_pos hLpos) hc1L
      have hnum_nn : 0 ≤ C_vol * (Ut + Real.log (2 * (c2 * (L : ℝ) + 1))) / (c1 * (L : ℝ)) + err_D0 + |t| * err_M :=
        add_nonneg (add_nonneg
          (div_nonneg (mul_nonneg hCvol_pos.le (add_nonneg (by linarith only [hUt_ge1]) hlog2c2_nn))
            (mul_pos hc1_pos hLpos).le) heD0_nn)
          (mul_nonneg (abs_nonneg t) heM_nn)
      calc _ ≤ (C_vol * (Ut + Real.log (2 * (c2 * (L : ℝ) + 1))) / (c1 * (L : ℝ)) + err_D0 + |t| * err_M) / pGL :=
            div_le_div_of_nonneg_right (by linarith only [h1]) (lt_of_lt_of_le hc0_pos hpGL_ge).le
        _ ≤ _ := div_le_div_of_nonneg_left hnum_nn hc0_pos hpGL_ge
    have hterm_M_le : (n : ℝ)⁻¹ * (|t| * (2 * b * rH ^ 2 : ℝ)) ≤ |t| * (2 * b * rH ^ 2 : ℝ) / (c1 * (L : ℝ)) := by
      rw [inv_mul_eq_div]
      exact div_le_div_of_nonneg_left (by positivity) (mul_pos hc1_pos hLpos) hc1L
    have hlhs_eq : (n : ℝ)⁻¹ * ((n : ℝ) * R t - B_t / pGL - |t| * (2 * b * rH ^ 2 : ℝ)) =
        R t - (n : ℝ)⁻¹ * (B_t / pGL) - (n : ℝ)⁻¹ * (|t| * (2 * b * rH ^ 2 : ℝ)) := by
      field_simp [hn_pos.ne']
    dsimp only [yL]
    linarith only [hdiv_n, hlhs_eq, hBt_split, herr_n_le, hterm_M_le]
  -- Construct eMatch from I_best ∈ G
  have hI_best_F : I_best ∈ F := (Finset.mem_filter.mp hI_best_G).1
  have hqR_best0 : qR_of I_best = 0 := by
    have hcardJ : (I_best.1 ∩ B.J).card = b * rH := (Finset.mem_filter.mp hI_best_G).2
    have h1 := B.hIJ_eq I_best
    rw [hcardJ] at h1; push_cast at h1; linarith only [h1]
  have hbal_right :
      ((B.HR_of I_best).filter fun o => hi - (rH : ℤ) < o.1.1 0).card =
      ((B.HC_of I_best).filter fun o => hi - (rH : ℤ) < o.1.1 0).card := by
    have hsum_R : qR_of I_best =
        (((B.HC_of I_best).filter fun o => hi - (rH : ℤ) < o.1.1 0).card : ℝ) -
        (((B.HR_of I_best).filter fun o => hi - (rH : ℤ) < o.1.1 0).card : ℝ) := by
      have h1 : (((B.HC_of I_best).filter fun o => hi - (rH : ℤ) < o.1.1 0).card : ℝ) =
          ∑ o : Orbital Λ b, if hi - (rH : ℤ) < o.1.1 0 then (if o ∈ B.HC_of I_best then (1 : ℝ) else 0) else 0 := by
        have heq : (B.HC_of I_best).filter (fun o => hi - (rH : ℤ) < o.1.1 0) =
            Finset.univ.filter fun o => hi - (rH : ℤ) < o.1.1 0 ∧ o ∈ B.HC_of I_best := by
          ext o; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        rw [heq, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun o _ => by
          by_cases h1' : hi - (rH : ℤ) < o.1.1 0 <;> by_cases h2' : o ∈ B.HC_of I_best <;> simp [h1', h2']
      have h2 : (((B.HR_of I_best).filter fun o => hi - (rH : ℤ) < o.1.1 0).card : ℝ) =
          ∑ o : Orbital Λ b, if hi - (rH : ℤ) < o.1.1 0 then (if o ∈ B.HR_of I_best then (1 : ℝ) else 0) else 0 := by
        have heq : (B.HR_of I_best).filter (fun o => hi - (rH : ℤ) < o.1.1 0) =
            Finset.univ.filter fun o => hi - (rH : ℤ) < o.1.1 0 ∧ o ∈ B.HR_of I_best := by
          ext o; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        rw [heq, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun o _ => by
          by_cases h1' : hi - (rH : ℤ) < o.1.1 0 <;> by_cases h2' : o ∈ B.HR_of I_best <;> simp [h1', h2']
      rw [h1, h2, ← Finset.sum_sub_distrib]
      dsimp only [qR_of]
      refine Finset.sum_congr rfl fun o _ => by split_ifs <;> ring
    rw [hsum_R] at hqR_best0
    have : (((B.HC_of I_best).filter fun o => hi - (rH : ℤ) < o.1.1 0).card : ℝ) =
        (((B.HR_of I_best).filter fun o => hi - (rH : ℤ) < o.1.1 0).card : ℝ) := by linarith only [hqR_best0]
    exact_mod_cast this.symm
  obtain ⟨eMatch, heMatch⟩ := one_dim_end_bijection a0 b0 cl cr L rH M_end hrH_pos (hH.trans hM) hn_ge_2rH
    (B.HR_of I_best) (B.HC_of I_best) (B.hI_card_eq I_best)
    (B.hI_end I_best hI_best_F).1 (B.hI_end I_best hI_best_F).2.1 hbal_right
  have hHR_le_r0 : (B.HR_of I_best).card ≤ 2 * b * r0 :=
    (B.hI_end I_best hI_best_F).2.2.trans (Nat.mul_le_mul_left (2 * b) hH)
  have hD0_best_pos : 0 < ‖D0_of I_best‖ := norm_pos_iff.mpr (hD0_ne_F I_best hI_best_F)
  exact ⟨yL, pGL, hpGL_ge, hpGL_le1, hmarkov_t,
    ⟨B.HR_of I_best, B.HC_of I_best, B.hI_card_eq I_best, eMatch, hHR_le_r0, heMatch, hD0_best_pos, le_rfl⟩⟩

/-- **Deterministic 1D balanced large core minor + direct end matching** (Corollary 9.2 core,
shared with Corollary 9.3(b)):
For `b ≥ 1`, `r0 ≥ 1`, `a0 < b0`, `cl cr : Bool`, `M_end ≥ r0`, `H : Symbol 1 b` with
`symbolRange H ≤ r0`, and `E : ℂ` with `0 ∈ conv(supp P_E)`, there exists a vanishing sequence
`err : ℕ → ℝ` (`Tendsto err atTop (nhds 0)`) such that for all sufficiently large `L`, there exist
equal-size orbital subsets `HR HC : Finset (Orbital (intervalCells a0 b0 cl cr L) b)` and a
bijection `eMatch : {u // u ∈ HR} ≃ {v // v ∈ HC}` satisfying:
1. `HR.card ≤ 2 * b * r0` (bounded number of matched edges!),
2. Every matched edge `((u.1.1.1, u.1.2), ((eMatch u).1.1.1, (eMatch u).1.2))` lies in
   `endPairs1D a0 b0 cl cr b L M_end`,
3. Writing `retR := Finset.univ \ HR`, `retC := Finset.univ \ HC` (`k = retR.card`), with
   canonical enumerations `eR : Fin k ≃ {x // x ∈ retR}`, `eC : Fin k ≃ {x // x ∈ retC}`,
   the retained minor `D0 := ((cleanMatrix H (intervalCells a0 b0 cl cr L) - E • 1).submatrix (fun i => (eR i).1) (fun j => (eC j).1)).det`
   is nonzero (`0 < ‖D0‖`) and satisfies
   `((intervalCells a0 b0 cl cr L).card : ℝ) * amoebaPotentialReal H E - err L * ((intervalCells a0 b0 cl cr L).card : ℝ) ≤ Real.log ‖D0‖`. -/
theorem exists_balanced_1d_minor_and_matching
    (b r0 : ℕ) (a0 b0 : ℝ) (cl cr : Bool)
    (hb : 1 ≤ b) (hr0 : 1 ≤ r0) (hab : a0 < b0)
    (M_end : ℕ) (hM : r0 ≤ M_end)
    (H : Symbol 1 b) (hH : symbolRange H ≤ r0)
    (E : ℂ) (S : Finset (Fin 1 → ℤ)) (c : (Fin 1 → ℤ) → ℂ)
    (hS : S.Nonempty) (hc_ne : ∀ k ∈ S, c k ≠ 0)
    (hexp : ∀ u θ : Fin 1 → ℝ,
      charPolySymbol H E u θ =
        ∑ k ∈ S, c k * Complex.exp (∑ j : Fin 1, ((k j : ℤ) : ℂ) * ((u j : ℂ) + Complex.I * (θ j : ℂ))))
    (hzero : (0 : Fin 1 → ℝ) ∈ convexHull ℝ ((S.image siteToReal : Finset (Fin 1 → ℝ)) : Set (Fin 1 → ℝ))) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (nhds 0) ∧
      ∀ᶠ L : ℕ in atTop,
        let Λ := intervalCells a0 b0 cl cr L
        ∃ (HR HC : Finset (Orbital Λ b)) (hcard : HR.card = HC.card)
          (eMatch : {u // u ∈ HR} ≃ {v // v ∈ HC}),
          HR.card ≤ 2 * b * r0 ∧
          (∀ u : {u // u ∈ HR},
            ((u.1.1.1, u.1.2), ((eMatch u).1.1.1, (eMatch u).1.2)) ∈
              endPairs1D a0 b0 cl cr b L M_end) ∧
          (let retR : Finset (Orbital Λ b) := Finset.univ \ HR
           let retC : Finset (Orbital Λ b) := Finset.univ \ HC
           let eR : Fin retR.card ≃ {x // x ∈ retR} := (Fintype.equivFinOfCardEq (by simp)).symm
           let eC : Fin retR.card ≃ {x // x ∈ retC} :=
             (Fintype.equivFinOfCardEq (by
               have h1 : retR.card = retC.card := by
                 simp [retR, retC, Finset.card_sdiff, hcard]
               simp [h1])).symm
           let D0 := ((cleanMatrix H Λ - E • (1 : Matrix _ _ ℂ)).submatrix
             (fun i => (eR i).1) (fun j => (eC j).1)).det
           0 < ‖D0‖ ∧
           (Λ.card : ℝ) * amoebaPotentialReal H E - err L * (Λ.card : ℝ) ≤ Real.log ‖D0‖) := by
  have _ := hr0
  set rH := symbolRange H
  have hrH_pos : 1 ≤ rH := by unfold rH symbolRange; omega
  set φ := amoebaPotentialReal H E
  set R : ℝ → ℝ := fun u => ronkinReal H E (fun _ => u)
  obtain ⟨⟨C_tail, β_exp, hCt_pos, hβ_pos, htail⟩, hint, hbdd, hR_conv_vec, hR_lip_vec⟩ :=
    lemma_2_1_ronkin_properties H E S c hS hc_ne hexp hzero
  set L_lip : ℝ := (S.image siteToReal).sup' (hS.image siteToReal) euclidNorm
  have hL_lip_nn : 0 ≤ L_lip := by
    rcases hS with ⟨k0, hk0⟩
    exact (Real.sqrt_nonneg _).trans (Finset.le_sup' euclidNorm (Finset.mem_image_of_mem _ hk0))
  have hR_lip : ∀ u v : ℝ, |R v - R u| ≤ L_lip * |v - u| := by
    intro u v
    have h1 := hR_lip_vec (fun _ => u) (fun _ => v)
    have hnorm : euclidNorm ((fun _ : Fin 1 => v) - (fun _ : Fin 1 => u)) = |v - u| := by
      unfold euclidNorm; simp [Real.sqrt_sq_eq_abs]
    simpa [R, L_lip, hnorm] using h1
  have hR_conv : ConvexOn ℝ Set.univ R := by
    refine ⟨convex_univ, fun x _ y _ a b' ha hb' hab' => ?_⟩
    have h1 := hR_conv_vec.2 (Set.mem_univ (fun _ : Fin 1 => x)) (Set.mem_univ (fun _ : Fin 1 => y)) ha hb' hab'
    have heq : a • (fun _ : Fin 1 => x) + b' • (fun _ : Fin 1 => y) = fun _ : Fin 1 => a * x + b' * y := by
      ext j; simp [smul_eq_mul]
    rw [heq] at h1; simpa [R, smul_eq_mul] using h1
  have hR_ge_φ : ∀ u : ℝ, φ ≤ R u := fun u => csInf_le hbdd ⟨fun _ => u, rfl⟩
  have hR_inf : ∀ ε > 0, ∃ t : ℝ, R t ≤ φ + ε := by
    intro ε hε
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := Real.lt_sInf_add_pos (Set.range_nonempty (ronkinReal H E)) hε
    have hu_eq : (fun _ : Fin 1 => u 0) = u := funext fun j => by rw [Subsingleton.elim j 0]
    exact ⟨u 0, by rw [show R (u 0) = ronkinReal H E u by simp [R, hu_eq]]; exact hu.le⟩
  obtain ⟨⟨c1, c2, hc1_pos, hc2_pos, hvol_ev⟩, _⟩ := intervalCells_volume_and_folner a0 b0 cl cr hab
  obtain ⟨C_vol, hCvol_pos, hLocalVol⟩ :=
    one_dim_local_volume_upper hb H E hCt_pos hβ_pos hL_lip_nn htail hint hR_lip_vec
  obtain ⟨C_cut, hCcut_pos, hTorusCut⟩ :=
    one_dim_torus_cutting_lower hb H E hCt_pos hβ_pos htail hint hbdd
  obtain ⟨δ0, c0, hδ0_pos, hc0_pos, hBern⟩ := bernoulli_sum_target_prob_lower (2 * b * rH) (b * rH)
  set C_grad : ℝ := ronkinReal H E 0 + L_lip - φ
  let F_err : ℕ → ℝ := fun L =>
    C_cut * (1 + ((L : ℝ) ^ (1 / 10 : ℝ) + 2)) +
    C_vol * (((L : ℝ) ^ (1 / 10 : ℝ) + 2) + Real.log (2 * (c2 * (L : ℝ) + 1)))
  let err_slope : ℕ → ℝ := fun L =>
    L_lip * (L : ℝ) ^ (-(2 / 10 : ℝ)) +
    4 * L_lip * (L : ℝ) ^ (-(8 / 10 : ℝ)) +
    F_err L / (c1 * (L : ℝ) * (L : ℝ) ^ (-(3 / 10 : ℝ)))
  let err_M : ℕ → ℝ := fun L => C_grad * (L : ℝ) ^ (-(1 / 10 : ℝ)) + err_slope L
  let err_D0 : ℕ → ℝ := fun L =>
    (L : ℝ) ^ (1 / 10 : ℝ) * err_slope L +
    (2 * b * rH : ℝ) * (L : ℝ) ^ (-(1 / 10 : ℝ)) +
    (2 * L_lip + (2 * b * rH : ℝ) * Real.log 2 + C_cut * (1 + ((L : ℝ) ^ (1 / 10 : ℝ) + 2))) /
      (c1 * (L : ℝ))
  have hFerr_div_tend : Tendsto (fun L : ℕ => F_err L / (c1 * (L : ℝ) * (L : ℝ) ^ (-(4 / 10 : ℝ))))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun L : ℕ => (C_cut * 3 + C_vol * 2) / c1 * (L : ℝ) ^ (-(6 / 10 : ℝ))) atTop (nhds 0) := by
      simpa using (tendsto_nat_rpow_neg1D (by norm_num : (0 : ℝ) < 6 / 10)).const_mul ((C_cut * 3 + C_vol * 2) / c1)
    have h2 : Tendsto (fun L : ℕ => (C_cut + C_vol) / c1 * (L : ℝ) ^ (-(5 / 10 : ℝ))) atTop (nhds 0) := by
      simpa using (tendsto_nat_rpow_neg1D (by norm_num : (0 : ℝ) < 5 / 10)).const_mul ((C_cut + C_vol) / c1)
    have h3 : Tendsto (fun L : ℕ => (C_vol / c1) * (Real.log (2 * (c2 + 1) * ((L : ℝ) + 1)) / (L : ℝ) ^ (6 / 10 : ℝ)))
        atTop (nhds 0) := by
      have ht1 : Tendsto (fun L : ℕ => Real.log (c2 + 1) * (L : ℝ) ^ (-(6 / 10 : ℝ))) atTop (nhds 0) := by
        have h0 := (tendsto_nat_rpow_neg1D (by norm_num : (0 : ℝ) < 6 / 10)).const_mul (Real.log (c2 + 1))
        rwa [mul_zero] at h0
      have ht2 := tendsto_log_div_rpow1D (by norm_num : (0 : ℝ) < 6 / 10)
      have ht_sum : Tendsto (fun L : ℕ => (C_vol / c1) *
          (Real.log (c2 + 1) * (L : ℝ) ^ (-(6 / 10 : ℝ)) +
            Real.log (2 * ((L : ℝ) + 1)) / (L : ℝ) ^ (6 / 10 : ℝ))) atTop (nhds 0) := by
        simpa using (ht1.add ht2).const_mul (C_vol / c1)
      refine ht_sum.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with L hL
      have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
      have hlog : Real.log ((c2 + 1) * (2 * ((L : ℝ) + 1))) =
          Real.log (c2 + 1) + Real.log (2 * ((L : ℝ) + 1)) :=
        Real.log_mul (by positivity) (by positivity)
      rw [show 2 * (c2 + 1) * ((L : ℝ) + 1) = (c2 + 1) * (2 * ((L : ℝ) + 1)) by ring,
        hlog, add_div, Real.rpow_neg hLpos.le, div_eq_mul_inv]; ring
    have hsum := (h1.add h2).add h3
    simp only [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with L hL
      have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
      have : 0 ≤ Real.log (2 * (c2 * (L : ℝ) + 1)) := Real.log_nonneg (by nlinarith [hc2_pos, hLpos])
      exact div_nonneg (by dsimp only [F_err]; positivity) (by positivity)
    · filter_upwards [eventually_ge_atTop 1] with L hL
      have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
      have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      have hden : (L : ℝ) * (L : ℝ) ^ (-(4 / 10 : ℝ)) = (L : ℝ) ^ (6 / 10 : ℝ) := by
        calc (L : ℝ) * (L : ℝ) ^ (-(4 / 10 : ℝ))
            = (L : ℝ) ^ (1 : ℝ) * (L : ℝ) ^ (-(4 / 10 : ℝ)) := by rw [Real.rpow_one]
          _ = (L : ℝ) ^ ((1 : ℝ) + -(4 / 10 : ℝ)) := (Real.rpow_add hLpos _ _).symm
          _ = (L : ℝ) ^ (6 / 10 : ℝ) := by norm_num
      have hrat : (L : ℝ) ^ (1 / 10 : ℝ) / (L : ℝ) ^ (6 / 10 : ℝ) = (L : ℝ) ^ (-(5 / 10 : ℝ)) := by
        rw [← Real.rpow_sub hLpos]; norm_num
      have hlog_le : Real.log (2 * (c2 * (L : ℝ) + 1)) ≤ Real.log (2 * (c2 + 1) * ((L : ℝ) + 1)) :=
        Real.log_le_log (by positivity) (by nlinarith [hc2_pos, hL1])
      have hF_le : F_err L ≤ (C_cut * 3 + C_vol * 2) + (C_cut + C_vol) * (L : ℝ) ^ (1 / 10 : ℝ) +
          C_vol * Real.log (2 * (c2 + 1) * ((L : ℝ) + 1)) := by
        dsimp only [F_err]; nlinarith [hlog_le, hCvol_pos]
      have hden_pos : 0 < c1 * (L : ℝ) ^ (6 / 10 : ℝ) := by positivity
      calc F_err L / (c1 * (L : ℝ) * (L : ℝ) ^ (-(4 / 10 : ℝ)))
          = F_err L / (c1 * (L : ℝ) ^ (6 / 10 : ℝ)) := by rw [mul_assoc, hden]
        _ ≤ ((C_cut * 3 + C_vol * 2) + (C_cut + C_vol) * (L : ℝ) ^ (1 / 10 : ℝ) +
              C_vol * Real.log (2 * (c2 + 1) * ((L : ℝ) + 1))) / (c1 * (L : ℝ) ^ (6 / 10 : ℝ)) :=
            div_le_div_of_nonneg_right hF_le hden_pos.le
        _ = (C_cut * 3 + C_vol * 2) / c1 * (L : ℝ) ^ (-(6 / 10 : ℝ)) +
            (C_cut + C_vol) / c1 * (L : ℝ) ^ (-(5 / 10 : ℝ)) +
            (C_vol / c1) * (Real.log (2 * (c2 + 1) * ((L : ℝ) + 1)) / (L : ℝ) ^ (6 / 10 : ℝ)) := by
            rw [Real.rpow_neg hLpos.le, ← hrat]
            have h6 : (L : ℝ) ^ (6 / 10 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hLpos _).ne'
            field_simp [hc1_pos.ne', h6]
  have hV_err_slope_tend : Tendsto (fun L : ℕ => (L : ℝ) ^ (1 / 10 : ℝ) * err_slope L) atTop (nhds 0) := by
    have h1 : Tendsto (fun L : ℕ => L_lip * (L : ℝ) ^ (-(1 / 10 : ℝ))) atTop (nhds 0) := by
      simpa using (tendsto_nat_rpow_neg1D (by norm_num : (0 : ℝ) < 1 / 10)).const_mul L_lip
    have h2 : Tendsto (fun L : ℕ => 4 * L_lip * (L : ℝ) ^ (-(7 / 10 : ℝ))) atTop (nhds 0) := by
      simpa using (tendsto_nat_rpow_neg1D (by norm_num : (0 : ℝ) < 7 / 10)).const_mul (4 * L_lip)
    have hsum := (h1.add h2).add hFerr_div_tend
    simp only [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    dsimp only [err_slope]
    have ha : (L : ℝ) ^ (1 / 10 : ℝ) * (L : ℝ) ^ (-(2 / 10 : ℝ)) = (L : ℝ) ^ (-(1 / 10 : ℝ)) := by
      rw [← Real.rpow_add hLpos]; norm_num
    have hb' : (L : ℝ) ^ (1 / 10 : ℝ) * (L : ℝ) ^ (-(8 / 10 : ℝ)) = (L : ℝ) ^ (-(7 / 10 : ℝ)) := by
      rw [← Real.rpow_add hLpos]; norm_num
    have hc : (L : ℝ) ^ (1 / 10 : ℝ) * (F_err L / (c1 * (L : ℝ) * (L : ℝ) ^ (-(3 / 10 : ℝ)))) =
        F_err L / (c1 * (L : ℝ) * (L : ℝ) ^ (-(4 / 10 : ℝ))) := by
      have hpow : (L : ℝ) ^ (-(3 / 10 : ℝ)) = (L : ℝ) ^ (1 / 10 : ℝ) * (L : ℝ) ^ (-(4 / 10 : ℝ)) := by
        rw [← Real.rpow_add hLpos]; norm_num
      have h10 : (L : ℝ) ^ (1 / 10 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hLpos _).ne'
      rw [hpow]; field_simp [h10]
    calc L_lip * (L : ℝ) ^ (-(1 / 10 : ℝ)) + 4 * L_lip * (L : ℝ) ^ (-(7 / 10 : ℝ)) +
          F_err L / (c1 * (L : ℝ) * (L : ℝ) ^ (-(4 / 10 : ℝ)))
        = (L : ℝ) ^ (1 / 10 : ℝ) * (L_lip * (L : ℝ) ^ (-(2 / 10 : ℝ))) +
          (L : ℝ) ^ (1 / 10 : ℝ) * (4 * L_lip * (L : ℝ) ^ (-(8 / 10 : ℝ))) +
          (L : ℝ) ^ (1 / 10 : ℝ) * (F_err L / (c1 * (L : ℝ) * (L : ℝ) ^ (-(3 / 10 : ℝ)))) := by
          rw [← ha, ← hb', ← hc]; ring
      _ = _ := by ring
  have herr_M_tend : Tendsto err_M atTop (nhds 0) := by
    have h1 : Tendsto (fun L : ℕ => C_grad * (L : ℝ) ^ (-(1 / 10 : ℝ))) atTop (nhds 0) := by
      simpa using (tendsto_nat_rpow_neg1D (by norm_num : (0 : ℝ) < 1 / 10)).const_mul C_grad
    have h2 : Tendsto err_slope atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hV_err_slope_tend ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with L hL
        have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
        have : 0 ≤ Real.log (2 * (c2 * (L : ℝ) + 1)) := Real.log_nonneg (by nlinarith [hc2_pos, hLpos])
        have : 0 ≤ F_err L := by dsimp only [F_err]; positivity
        dsimp only [err_slope]; positivity
      · filter_upwards [eventually_ge_atTop 1] with L hL
        have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        have hV1 : 1 ≤ (L : ℝ) ^ (1 / 10 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
        have : 0 ≤ Real.log (2 * (c2 * (L : ℝ) + 1)) := Real.log_nonneg (by nlinarith [hc2_pos, hL1])
        have : 0 ≤ F_err L := by dsimp only [F_err]; positivity
        have : 0 ≤ err_slope L := by dsimp only [err_slope]; positivity
        nlinarith
    simpa [err_M] using h1.add h2
  have herr_D0_tend : Tendsto err_D0 atTop (nhds 0) := by
    have h2 : Tendsto (fun L : ℕ => (2 * b * rH : ℝ) * (L : ℝ) ^ (-(1 / 10 : ℝ))) atTop (nhds 0) := by
      simpa using (tendsto_nat_rpow_neg1D (by norm_num : (0 : ℝ) < 1 / 10)).const_mul (2 * b * rH : ℝ)
    have h3 : Tendsto (fun L : ℕ =>
        (2 * L_lip + (2 * b * rH : ℝ) * Real.log 2 + C_cut * (1 + ((L : ℝ) ^ (1 / 10 : ℝ) + 2))) /
          (c1 * (L : ℝ))) atTop (nhds 0) := by
      have ha : Tendsto (fun L : ℕ =>
          ((2 * L_lip + (2 * b * rH : ℝ) * Real.log 2 + 3 * C_cut) / c1) * (L : ℝ) ^ (-(1 : ℝ))) atTop (nhds 0) := by
        simpa using (tendsto_nat_rpow_neg1D zero_lt_one).const_mul
          ((2 * L_lip + (2 * b * rH : ℝ) * Real.log 2 + 3 * C_cut) / c1)
      have hb' : Tendsto (fun L : ℕ => (C_cut / c1) * (L : ℝ) ^ (-(9 / 10 : ℝ))) atTop (nhds 0) := by
        simpa using (tendsto_nat_rpow_neg1D (by norm_num : (0 : ℝ) < 9 / 10)).const_mul (C_cut / c1)
      have hsum := ha.add hb'
      simp only [add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with L hL
      have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
      have h9 : (L : ℝ) ^ (1 / 10 : ℝ) / (L : ℝ) = (L : ℝ) ^ (-(9 / 10 : ℝ)) := by
        calc (L : ℝ) ^ (1 / 10 : ℝ) / (L : ℝ)
            = (L : ℝ) ^ (1 / 10 : ℝ) / (L : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (L : ℝ) ^ ((1 / 10 : ℝ) - (1 : ℝ)) := (Real.rpow_sub hLpos _ _).symm
          _ = (L : ℝ) ^ (-(9 / 10 : ℝ)) := by norm_num
      rw [Real.rpow_neg_one, ← h9]
      field_simp [hc1_pos.ne', hLpos.ne']; ring
    simpa [err_D0] using (hV_err_slope_tend.add h2).add h3
  have hL_good_ev : ∀ᶠ L : ℕ in atTop,
      2 ≤ L ∧
      4 * r0 + 4 ≤ (intervalCells a0 b0 cl cr L).card ∧
      c1 * (L : ℝ) ≤ ((intervalCells a0 b0 cl cr L).card : ℝ) ∧
      ((intervalCells a0 b0 cl cr L).card : ℝ) ≤ c2 * (L : ℝ) ∧
      2 * (err_M L + (2 * b * rH ^ 2 : ℝ) / (c1 * (L : ℝ))) ≤ δ0 := by
    have hq_tend : Tendsto (fun L : ℕ => 2 * (err_M L + (2 * b * rH ^ 2 : ℝ) / (c1 * (L : ℝ)))) atTop (nhds 0) := by
      have hinv : Tendsto (fun L : ℕ => (2 * b * rH ^ 2 : ℝ) / (c1 * (L : ℝ))) atTop (nhds 0) := by
        have h1 : (fun L : ℕ => (2 * b * rH ^ 2 : ℝ) / (c1 * (L : ℝ))) =
            fun L : ℕ => ((2 * b * rH ^ 2 : ℝ) / c1) * (L : ℝ)⁻¹ := by ext L; ring
        rw [h1]
        simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul ((2 * b * rH ^ 2 : ℝ) / c1)
      simpa using (herr_M_tend.add hinv).const_mul 2
    have hq_ev : ∀ᶠ L : ℕ in atTop, 2 * (err_M L + (2 * b * rH ^ 2 : ℝ) / (c1 * (L : ℝ))) ≤ δ0 :=
      (hq_tend.eventually (gt_mem_nhds hδ0_pos)).mono fun _ h => h.le
    have hcard_ev : ∀ᶠ L : ℕ in atTop, 4 * r0 + 4 ≤ (intervalCells a0 b0 cl cr L).card := by
      filter_upwards [hvol_ev, eventually_ge_atTop (Nat.ceil (((4 * r0 + 4 : ℕ) : ℝ) / c1) + 1)] with L hL hLb
      have h1 : ((4 * r0 + 4 : ℕ) : ℝ) / c1 ≤ (L : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (((4 * r0 + 4 : ℕ) : ℝ) / c1) ≤ L))
      have h2 : ((4 * r0 + 4 : ℕ) : ℝ) ≤ c1 * (L : ℝ) := by
        have := mul_le_mul_of_nonneg_left h1 hc1_pos.le
        rwa [mul_div_cancel₀ _ hc1_pos.ne'] at this
      exact_mod_cast h2.trans hL.1
    filter_upwards [eventually_ge_atTop 2, hcard_ev, hvol_ev, hq_ev] with L h1 h2 h3 h4
    exact ⟨h1, h2, h3.1, h3.2, h4⟩
  obtain ⟨L_start, hL_start⟩ := eventually_atTop.mp hL_good_ev
  have hperL : ∀ L : ℕ, L_start ≤ L →
      let Λ := intervalCells a0 b0 cl cr L
      ∃ (yL pGL : ℝ),
        c0 ≤ pGL ∧ pGL ≤ 1 ∧
        (∀ t : ℝ,
          R t - (R t - φ) / pGL -
            ((|t| * (2 * b * rH ^ 2 : ℝ) / (c1 * (L : ℝ))) +
              (C_vol * (max 1 |t| + Real.log (2 * (c2 * (L : ℝ) + 1))) / (c1 * (L : ℝ)) +
                err_D0 L + |t| * err_M L) / c0) ≤ yL) ∧
        (∃ (HR HC : Finset (Orbital Λ b)) (hcard : HR.card = HC.card)
          (eMatch : {u // u ∈ HR} ≃ {v // v ∈ HC}),
          HR.card ≤ 2 * b * r0 ∧
          (∀ u : {u // u ∈ HR},
            ((u.1.1.1, u.1.2), ((eMatch u).1.1.1, (eMatch u).1.2)) ∈
              endPairs1D a0 b0 cl cr b L M_end) ∧
          0 < ‖canonMinorDet1D (cleanMatrix H Λ - E • (1 : Matrix _ _ ℂ)) HR HC hcard‖ ∧
          yL ≤ (Λ.card : ℝ)⁻¹ * Real.log ‖canonMinorDet1D (cleanMatrix H Λ - E • (1 : Matrix _ _ ℂ)) HR HC hcard‖) := by
    intro L hL
    obtain ⟨hL2, hn_ge4, hc1L, hc2L, hq_small⟩ := hL_start L hL
    exact one_dim_perL_markov_extraction a0 b0 cl cr M_end hM H hH E
      hL_lip_nn hc1_pos hc2_pos hCvol_pos hCcut_pos hc0_pos hR_lip hR_conv hR_ge_φ
      (fun L' => hLocalVol a0 b0 cl cr L')
      (fun L' h2 u => by
        obtain ⟨HR, HC, hcard, hHR_e, hHC_e, hpos, hlb⟩ := hTorusCut a0 b0 cl cr L' h2 u
        exact ⟨HR, HC, hcard, fun o ho => (Finset.mem_filter.mp (hHR_e o ho)).2,
          fun o ho => (Finset.mem_filter.mp (hHC_e o ho)).2, hpos, hlb⟩)
      hBern L hL2 hn_ge4 hc1L hc2L (F_err L) (err_slope L) (err_M L) (err_D0 L)
      rfl rfl rfl rfl hq_small
  let y_seq : ℕ → ℝ := fun L => if h : L_start ≤ L then (hperL L h).choose else 0
  let pG_seq : ℕ → ℝ := fun L => if h : L_start ≤ L then (hperL L h).choose_spec.choose else c0
  have hpG_bounds : ∀ L, c0 ≤ pG_seq L ∧ pG_seq L ≤ 1 := fun L => by
    dsimp only [pG_seq]; split_ifs with h
    · exact ⟨(hperL L h).choose_spec.choose_spec.1, (hperL L h).choose_spec.choose_spec.2.1⟩
    · refine ⟨le_rfl, ?_⟩
      have hspec := (hperL L_start le_rfl).choose_spec.choose_spec
      exact hspec.1.trans hspec.2.1
  let errTilt : ℝ → ℕ → ℝ := fun t L =>
    if L_start ≤ L then
      (|t| * (2 * b * rH ^ 2 : ℝ) / (c1 * (L : ℝ))) +
        (C_vol * (max 1 |t| + Real.log (2 * (c2 * (L : ℝ) + 1))) / (c1 * (L : ℝ)) +
          err_D0 L + |t| * err_M L) / c0
    else |R t| + |R t - φ| / c0 + |y_seq L| + 1
  have herrTilt_tend : ∀ t : ℝ, Tendsto (errTilt t) atTop (nhds 0) := by
    intro t
    have h1 : Tendsto (fun L : ℕ => |t| * (2 * b * rH ^ 2 : ℝ) / (c1 * (L : ℝ))) atTop (nhds 0) := by
      have heq : (fun L : ℕ => |t| * (2 * b * rH ^ 2 : ℝ) / (c1 * (L : ℝ))) =
          fun L : ℕ => (|t| * (2 * b * rH ^ 2 : ℝ) / c1) * (L : ℝ)⁻¹ := by ext L; ring
      rw [heq]
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (|t| * (2 * b * rH ^ 2 : ℝ) / c1)
    have h2 : Tendsto (fun L : ℕ => C_vol * (max 1 |t| + Real.log (2 * (c2 * (L : ℝ) + 1))) / (c1 * (L : ℝ)))
        atTop (nhds 0) := by
      have ha : Tendsto (fun L : ℕ => (C_vol * (max 1 |t| + Real.log (c2 + 1)) / c1) * (L : ℝ)⁻¹) atTop (nhds 0) := by
        simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
          (C_vol * (max 1 |t| + Real.log (c2 + 1)) / c1)
      have hb' : Tendsto (fun L : ℕ => (C_vol / c1) * (Real.log (2 * ((L : ℝ) + 1)) / (L : ℝ) ^ (1 : ℝ)))
          atTop (nhds 0) := by
        simpa using (tendsto_log_div_rpow1D zero_lt_one).const_mul (C_vol / c1)
      have hsum := ha.add hb'
      simp only [add_zero] at hsum
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with L hL
        have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
        have : 0 ≤ Real.log (2 * (c2 * (L : ℝ) + 1)) := Real.log_nonneg (by nlinarith [hc2_pos, hLpos])
        have : 0 ≤ max 1 |t| := by linarith [le_max_left (1 : ℝ) |t|]
        positivity
      · filter_upwards [eventually_ge_atTop 1] with L hL
        have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
        have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        have hlog_le : Real.log (2 * (c2 * (L : ℝ) + 1)) ≤ Real.log (c2 + 1) + Real.log (2 * ((L : ℝ) + 1)) := by
          rw [← Real.log_mul (by positivity) (by positivity)]
          exact Real.log_le_log (by positivity) (by nlinarith [hc2_pos, hL1])
        rw [Real.rpow_one]
        have hnum : C_vol * (max 1 |t| + Real.log (2 * (c2 * (L : ℝ) + 1))) ≤
            C_vol * (max 1 |t| + Real.log (c2 + 1)) + C_vol * Real.log (2 * ((L : ℝ) + 1)) := by
          nlinarith [hCvol_pos, hlog_le]
        have hdiv := div_le_div_of_nonneg_right hnum (mul_pos hc1_pos hLpos).le
        have hrhs : (C_vol * (max 1 |t| + Real.log (c2 + 1)) + C_vol * Real.log (2 * ((L : ℝ) + 1))) / (c1 * (L : ℝ)) =
            C_vol * (max 1 |t| + Real.log (c2 + 1)) / c1 * (L : ℝ)⁻¹ +
            C_vol / c1 * (Real.log (2 * ((L : ℝ) + 1)) / (L : ℝ)) := by
          field_simp [hc1_pos.ne', hLpos.ne']
        linarith
    have h3 : Tendsto (fun L : ℕ =>
        (|t| * (2 * b * rH ^ 2 : ℝ) / (c1 * (L : ℝ))) +
          (C_vol * (max 1 |t| + Real.log (2 * (c2 * (L : ℝ) + 1))) / (c1 * (L : ℝ)) +
            err_D0 L + |t| * err_M L) / c0) atTop (nhds 0) := by
      have hm := herr_M_tend.const_mul |t|
      simp only [mul_zero] at hm
      have hnum := (h2.add herr_D0_tend).add hm
      simp only [add_zero] at hnum
      have hdiv := hnum.div_const c0
      simp only [zero_div] at hdiv
      simpa using h1.add hdiv
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop L_start] with L hL
    simp [errTilt, hL]
  have hy_bound : ∀ t L, R t - (R t - φ) / pG_seq L - errTilt t L ≤ y_seq L := by
    intro t L
    by_cases h : L_start ≤ L
    · simp only [y_seq, pG_seq, errTilt, h, ↓reduceDIte, ↓reduceIte]
      exact (hperL L h).choose_spec.choose_spec.2.2.1 t
    · simp only [errTilt, pG_seq, h, ↓reduceIte, ↓reduceDIte]
      have h1 : R t ≤ |R t| := le_abs_self _
      have h2 : -((R t - φ) / c0) ≤ |R t - φ| / c0 := by
        rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_le_abs _) hc0_pos.le
      have h3 : -y_seq L ≤ |y_seq L| := neg_le_abs _
      linarith only [h1, h2, h3]
  have hy_liminf : ∀ ε > 0, ∀ᶠ L in atTop, φ - ε ≤ y_seq L :=
    one_dim_balanced_minor_markov_bound.{0}.2 φ c0 R pG_seq y_seq errTilt hc0_pos hR_inf hpG_bounds
      herrTilt_tend hy_bound
  refine ⟨fun L => max 0 (φ - y_seq L), ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hy_liminf (ε / 2) (half_pos hε))
    refine ⟨N0, fun L hL => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_left _ _)]
    have h1 := hN0 L hL
    exact max_lt hε (by linarith only [h1, hε])
  · filter_upwards [eventually_ge_atTop L_start, hL_good_ev] with L hL ⟨_, hn_ge4, _, _, _⟩
    have hn_pos : (0 : ℝ) < ((intervalCells a0 b0 cl cr L).card : ℝ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨HR, HC, hcard, eMatch, hHR_le, heMatch, hD0_pos, hD0_lb⟩ :=
      (hperL L hL).choose_spec.choose_spec.2.2.2
    refine ⟨HR, HC, hcard, eMatch, hHR_le, heMatch, hD0_pos, ?_⟩
    have hy_eq : y_seq L = (hperL L hL).choose := by dsimp only [y_seq]; simp only [hL, ↓reduceDIte]
    have h1 : φ - max 0 (φ - y_seq L) ≤ y_seq L := by
      have : φ - y_seq L ≤ max 0 (φ - y_seq L) := le_max_right _ _
      linarith only [this]
    have h2 : φ - max 0 (φ - y_seq L) ≤
        ((intervalCells a0 b0 cl cr L).card : ℝ)⁻¹ *
          Real.log ‖canonMinorDet1D (cleanMatrix H (intervalCells a0 b0 cl cr L) - E • (1 : Matrix _ _ ℂ)) HR HC hcard‖ :=
      h1.trans (hy_eq ▸ hD0_lb)
    have h3 := mul_le_mul_of_nonneg_left h2 hn_pos.le
    have hlhs : ((intervalCells a0 b0 cl cr L).card : ℝ) * (φ - max 0 (φ - y_seq L)) =
        ((intervalCells a0 b0 cl cr L).card : ℝ) * φ - max 0 (φ - y_seq L) * ((intervalCells a0 b0 cl cr L).card : ℝ) := by
      ring
    have hrhs : ((intervalCells a0 b0 cl cr L).card : ℝ) *
        (((intervalCells a0 b0 cl cr L).card : ℝ)⁻¹ *
          Real.log ‖canonMinorDet1D (cleanMatrix H (intervalCells a0 b0 cl cr L) - E • (1 : Matrix _ _ ℂ)) HR HC hcard‖) =
        Real.log ‖canonMinorDet1D (cleanMatrix H (intervalCells a0 b0 cl cr L) - E • (1 : Matrix _ _ ℂ)) HR HC hcard‖ := by
      rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
    change _ ≤ Real.log ‖canonMinorDet1D (cleanMatrix H (intervalCells a0 b0 cl cr L) - E • (1 : Matrix _ _ ℂ)) HR HC hcard‖
    linarith only [h3, hlhs, hrhs]

/-! ## Section 5: 1D Uniform Upper Bound, Matching Extraction, Fixed-Energy Convergence, and Corollary 9.2 -/

private lemma endPairs1D_mem_and_range (a0 b0 : ℝ) (cl cr : Bool) (b L M_end : ℕ) :
    (∀ p ∈ endPairs1D a0 b0 cl cr b L M_end,
      p.1.1 ∈ intervalCells a0 b0 cl cr L ∧
      p.2.1 ∈ intervalCells a0 b0 cl cr L ∧
      maxDistInt p.1.1 p.2.1 ≤ M_end) ∧
    ((((endPairs1D a0 b0 cl cr b L M_end).image (fun p => p.1.1)) ∪
      ((endPairs1D a0 b0 cl cr b L M_end).image (fun p => p.2.1))).card ≤ 2 * M_end) := by
  set Λ := intervalCells a0 b0 cl cr L
  set lo := lo1D a0 cl L
  set hi := hi1D b0 cr L
  set leftEnd : Finset (Fin 1 → ℤ) := Λ.filter fun x => x 0 < lo + (M_end : ℤ)
  set rightEnd : Finset (Fin 1 → ℤ) := Λ.filter fun x => hi - (M_end : ℤ) < x 0
  have hend_eq : endPairs1D a0 b0 cl cr b L M_end =
      ((leftEnd ×ˢ (Finset.univ : Finset (Fin b))) ×ˢ (leftEnd ×ˢ (Finset.univ : Finset (Fin b)))) ∪
      ((rightEnd ×ˢ (Finset.univ : Finset (Fin b))) ×ˢ (rightEnd ×ˢ (Finset.univ : Finset (Fin b)))) := rfl
  constructor
  · intro p hp
    rw [hend_eq, Finset.mem_union] at hp
    rcases hp with hL | hR
    · have h1 := (Finset.mem_product.mp (Finset.mem_product.mp hL).1).1
      have h2 := (Finset.mem_product.mp (Finset.mem_product.mp hL).2).1
      have h1Λ : p.1.1 ∈ Λ := (Finset.mem_filter.mp h1).1
      have h2Λ : p.2.1 ∈ Λ := (Finset.mem_filter.mp h2).1
      have h1I := (mem_intervalCells_iff a0 b0 cl cr L p.1.1).mp h1Λ
      have h2I := (mem_intervalCells_iff a0 b0 cl cr L p.2.1).mp h2Λ
      have h1lt : p.1.1 0 < lo + (M_end : ℤ) := (Finset.mem_filter.mp h1).2
      have h2lt : p.2.1 0 < lo + (M_end : ℤ) := (Finset.mem_filter.mp h2).2
      refine ⟨h1Λ, h2Λ, ?_⟩
      unfold maxDistInt
      refine Finset.sup_le fun i _ => ?_
      rw [Subsingleton.elim i 0]; omega
    · have h1 := (Finset.mem_product.mp (Finset.mem_product.mp hR).1).1
      have h2 := (Finset.mem_product.mp (Finset.mem_product.mp hR).2).1
      have h1Λ : p.1.1 ∈ Λ := (Finset.mem_filter.mp h1).1
      have h2Λ : p.2.1 ∈ Λ := (Finset.mem_filter.mp h2).1
      have h1I := (mem_intervalCells_iff a0 b0 cl cr L p.1.1).mp h1Λ
      have h2I := (mem_intervalCells_iff a0 b0 cl cr L p.2.1).mp h2Λ
      have h1gt : hi - (M_end : ℤ) < p.1.1 0 := (Finset.mem_filter.mp h1).2
      have h2gt : hi - (M_end : ℤ) < p.2.1 0 := (Finset.mem_filter.mp h2).2
      refine ⟨h1Λ, h2Λ, ?_⟩
      unfold maxDistInt
      refine Finset.sup_le fun i _ => ?_
      rw [Subsingleton.elim i 0]; omega
  · have hsub : ((endPairs1D a0 b0 cl cr b L M_end).image (fun p => p.1.1)) ∪
        ((endPairs1D a0 b0 cl cr b L M_end).image (fun p => p.2.1)) ⊆ leftEnd ∪ rightEnd := by
      intro x hx
      rw [Finset.mem_union] at hx
      rcases hx with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨p, hp, rfl⟩
        rw [hend_eq, Finset.mem_union] at hp
        rcases hp with hL | hR
        · exact Finset.mem_union_left _ (Finset.mem_product.mp (Finset.mem_product.mp hL).1).1
        · exact Finset.mem_union_right _ (Finset.mem_product.mp (Finset.mem_product.mp hR).1).1
      · rcases Finset.mem_image.mp h2 with ⟨p, hp, rfl⟩
        rw [hend_eq, Finset.mem_union] at hp
        rcases hp with hL | hR
        · exact Finset.mem_union_left _ (Finset.mem_product.mp (Finset.mem_product.mp hL).2).1
        · exact Finset.mem_union_right _ (Finset.mem_product.mp (Finset.mem_product.mp hR).2).1
    have hL_card : leftEnd.card ≤ M_end := by
      have hinj : Set.InjOn (fun x : Fin 1 → ℤ => x 0) (leftEnd : Set _) :=
        fun x _ y _ hxy => funext fun i => by rw [Subsingleton.elim i 0]; exact hxy
      have hsubI : leftEnd.image (fun x => x 0) ⊆ Finset.Ico lo (lo + (M_end : ℤ)) := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
        exact Finset.mem_Ico.mpr ⟨((mem_intervalCells_iff a0 b0 cl cr L x).mp (Finset.mem_filter.mp hx).1).1,
          (Finset.mem_filter.mp hx).2⟩
      calc leftEnd.card = (leftEnd.image fun x => x 0).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Ico lo (lo + (M_end : ℤ))).card := Finset.card_le_card hsubI
        _ = M_end := by rw [Int.card_Ico]; omega
    have hR_card : rightEnd.card ≤ M_end := by
      have hinj : Set.InjOn (fun x : Fin 1 → ℤ => x 0) (rightEnd : Set _) :=
        fun x _ y _ hxy => funext fun i => by rw [Subsingleton.elim i 0]; exact hxy
      have hsubI : rightEnd.image (fun x => x 0) ⊆ Finset.Ioc (hi - (M_end : ℤ)) hi := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
        exact Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp hx).2,
          ((mem_intervalCells_iff a0 b0 cl cr L x).mp (Finset.mem_filter.mp hx).1).2⟩
      calc rightEnd.card = (rightEnd.image fun x => x 0).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Ioc (hi - (M_end : ℤ)) hi).card := Finset.card_le_card hsubI
        _ = M_end := by rw [Int.card_Ioc]; omega
    calc _ ≤ (leftEnd ∪ rightEnd).card := Finset.card_le_card hsub
      _ ≤ leftEnd.card + rightEnd.card := Finset.card_union_le _ _
      _ ≤ 2 * M_end := by omega

private lemma uniform_upper_bound_at_phi_1D
    {b : ℕ} (hb : 1 ≤ b) (a0 b0 : ℝ) (cl cr : Bool) (hab : a0 < b0)
    (H : Symbol 1 b) (E : ℂ) (S : Finset (Fin 1 → ℤ)) (c : (Fin 1 → ℤ) → ℂ)
    (hS : S.Nonempty) (hc_ne : ∀ k ∈ S, c k ≠ 0)
    (hexp : ∀ u θ : Fin 1 → ℝ,
      charPolySymbol H E u θ =
        ∑ k ∈ S, c k * Complex.exp (∑ j : Fin 1, ((k j : ℤ) : ℂ) * ((u j : ℂ) + Complex.I * (θ j : ℂ))))
    (hzero : (0 : Fin 1 → ℝ) ∈ convexHull ℝ ((S.image siteToReal : Finset (Fin 1 → ℝ)) : Set (Fin 1 → ℝ)))
    (K_eff : ℕ)
    (activePairs : ℕ → Finset (((Fin 1 → ℤ) × Fin b) × ((Fin 1 → ℤ) × Fin b)))
    (hactive_range : ∀ L p, p ∈ activePairs L →
      p.1.1 ∈ intervalCells a0 b0 cl cr L ∧ p.2.1 ∈ intervalCells a0 b0 cl cr L ∧ maxDistInt p.1.1 p.2.1 ≤ K_eff)
    (isBulk : Bool) (B0 : ℝ) (hB0 : 1 ≤ B0) (ε : ℕ → ℝ) (hε_pos : ∀ L, 0 < ε L)
    (hpert_small :
      if isBulk then Tendsto (fun L => ε L * B0) atTop (nhds 0)
      else (∃ C : ℝ, ∀ L, ε L ≤ C) ∧
        Tendsto (fun L =>
          ((((activePairs L).image (fun p => p.1.1) ∪ (activePairs L).image (fun p => p.2.1)).card : ℝ) /
            ((intervalCells a0 b0 cl cr L).card : ℝ)) * (1 + Real.log (1 + B0))) atTop (nhds 0)) :
    ∃ errUp : ℕ → ℝ, Tendsto errUp atTop (nhds 0) ∧
      ∀ᶠ L : ℕ in atTop,
        ∀ z : ((Fin 1 → ℤ) × Fin b) × ((Fin 1 → ℤ) × Fin b) → ℂ,
          (∀ e ∈ activePairs L, ‖z e‖ ≤ B0) →
          let D := (perturbedMatrix H (intervalCells a0 b0 cl cr L) (activePairs L) (ε L) z -
            E • (1 : Matrix _ _ ℂ)).det
          D ≠ 0 →
          ((intervalCells a0 b0 cl cr L).card : ℝ)⁻¹ * Real.log ‖D‖ ≤ amoebaPotentialReal H E + errUp L := by
  obtain ⟨⟨C_tail, β, hCt_pos, hβ_pos, htail⟩, hint, _, _, _⟩ :=
    lemma_2_1_ronkin_properties H E S c hS hc_ne hexp hzero
  obtain ⟨⟨c1, _, hc1_pos, _, hvol_ev⟩, hfolner⟩ := intervalCells_volume_and_folner a0 b0 cl cr hab
  have hcells_pos : ∀ᶠ L : ℕ in atTop, 1 ≤ (intervalCells a0 b0 cl cr L).card := by
    filter_upwards [hvol_ev, eventually_ge_atTop (Nat.ceil c1⁻¹ + 1)] with L hL hLb
    have h1 : c1⁻¹ ≤ (L : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil c1⁻¹ ≤ L))
    have h2 : (1 : ℝ) ≤ c1 * (L : ℝ) := by
      have := mul_le_mul_of_nonneg_left h1 hc1_pos.le
      rwa [mul_inv_cancel₀ hc1_pos.ne'] at this
    exact_mod_cast h2.trans hL.1
  have hae_ne : ∀ u : Fin 1 → ℝ, ∀ᵐ θ ∂(torusProbMeasure 1), charPolySymbol H E u θ ≠ 0 := by
    intro u
    rw [ae_iff]
    by_contra hne
    set δ := (torusProbMeasure 1 {θ | ¬ charPolySymbol H E u θ ≠ 0}).toReal
    have : IsProbabilityMeasure (torusProbMeasure 1) := torusProbMeasure_isProbability 1
    have hδ_pos : 0 < δ := ENNReal.toReal_pos hne (measure_ne_top _ _)
    have h2β : (1 : ℝ) < (2 : ℝ) ^ β := Real.one_lt_rpow one_lt_two hβ_pos
    have htend : Tendsto (fun k : ℕ => C_tail * (((2 : ℝ) ^ β)⁻¹) ^ k) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ h2β)).const_mul C_tail
    obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hδ_pos)).exists
    set s : ℝ := ((2 : ℝ) ^ k)⁻¹
    have hs_pos : 0 < s := by positivity
    have hs_le : s ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
    have hle : torusProbMeasure 1 {θ | ¬ charPolySymbol H E u θ ≠ 0} ≤ ENNReal.ofReal (C_tail * s ^ β) := by
      refine (measure_mono fun θ hθ => ?_).trans (htail u s hs_pos hs_le)
      change ‖charPolySymbol H E u θ‖ < s
      rw [not_not.mp hθ, norm_zero]; exact hs_pos
    have hpow : s ^ β = (((2 : ℝ) ^ β)⁻¹) ^ k := by
      dsimp only [s]; rw [Real.inv_rpow (by positivity), inv_pow, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), mul_comm (k : ℝ) β, Real.rpow_mul (by positivity), Real.rpow_natCast]
    rw [hpow] at hle
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal (by positivity)] at htr
    linarith
  refine exists_vanishing_error_prop
    (fun L δ =>
      ∀ z : ((Fin 1 → ℤ) × Fin b) × ((Fin 1 → ℤ) × Fin b) → ℂ,
        (∀ e ∈ activePairs L, ‖z e‖ ≤ B0) →
        let D := (perturbedMatrix H (intervalCells a0 b0 cl cr L) (activePairs L) (ε L) z -
          E • (1 : Matrix _ _ ℂ)).det
        D ≠ 0 →
        ((intervalCells a0 b0 cl cr L).card : ℝ)⁻¹ * Real.log ‖D‖ ≤ amoebaPotentialReal H E + δ) ?_
  intro k
  set δ : ℝ := ((k + 1 : ℕ) : ℝ)⁻¹
  have hδ : 0 < δ := by positivity
  obtain ⟨_, ⟨u, rfl⟩, hu_lt⟩ := Real.lt_sInf_add_pos (Set.range_nonempty (ronkinReal H E)) (show 0 < δ / 3 by positivity)
  have hu_lt' : ronkinReal H E u < amoebaPotentialReal H E + δ / 3 := hu_lt
  have hclip_tend := tendsto_clipped_singularValues_integral_to_ronkin hb H E u (hint u) (hae_ne u)
  obtain ⟨n0, hn0⟩ := (hclip_tend.eventually (gt_mem_nhds (by linarith only [hu_lt', hδ] : ronkinReal H E u < amoebaPotentialReal H E + 2 * δ / 3))).exists
  obtain ⟨err71, herr71_tend, herr71_ev⟩ :=
    lemma_7_1_clipped_trace_upper (d := 1) le_rfl hb H E K_eff (intervalCells a0 b0 cl cr)
      hcells_pos hfolner activePairs hactive_range isBulk ε (fun _ => B0) hε_pos (fun _ => hB0)
      hpert_small u ((n0 + 1 : ℕ) : ℝ) (by positivity)
  have herr_small : ∀ᶠ L : ℕ in atTop, err71 L < δ / 3 :=
    herr71_tend.eventually (gt_mem_nhds (by positivity))
  filter_upwards [herr71_ev, herr_small] with L h71 herrL z hz
  intro D hD
  have h1 := h71 z hz hD
  linarith only [h1, hn0, herrL, hδ]

private lemma det_single_entry_affine1D {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M0 : Matrix ι ι ℂ) (r0 c0 : ι) (α : ℂ) :
    ∃ A0 B1 : ℂ, ∀ t : ℂ,
      (Matrix.of fun r c => M0 r c + if r = r0 ∧ c = c0 then α * t else 0).det = A0 + B1 * t := by
  let M : ℂ → Matrix ι ι ℂ := fun t =>
    Matrix.of fun r c => M0 r c + if r = r0 ∧ c = c0 then α * t else 0
  let A_row : ι → ℂ := fun c => M0 r0 c
  let B_row : ι → ℂ := fun c => if c = c0 then α else 0
  have hupd : ∀ t : ℂ, M t = M0.updateRow r0 (A_row + t • B_row) := by
    intro t; ext r c
    by_cases hr : r = r0
    · subst hr
      simp only [M, Matrix.of_apply, Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, A_row, B_row, true_and]
      split_ifs <;> ring
    · simp [M, hr]
  refine ⟨(M0.updateRow r0 A_row).det, (M0.updateRow r0 B_row).det, fun t => ?_⟩
  change (M t).det = _
  rw [hupd t, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
  ring

private lemma multiaffine_diag_poly1D :
    ∀ {m : ℕ} (f : (Fin m → ℂ) → ℂ), IsMultiaffine f →
      ∃ p : Polynomial ℂ, p.natDegree ≤ m ∧ (∀ t : ℂ, p.eval t = f (fun _ => t)) ∧
        p.coeff m = ∑ s : Finset (Fin m), ((-1 : ℂ) ^ (m - s.card)) * f (fun i => if i ∈ s then 1 else 0) := by
  intro m
  induction m with
  | zero =>
    intro f _
    refine ⟨Polynomial.C (f (fun i => i.elim0)), by simp, fun t => ?_, ?_⟩
    · simp [show (fun _ : Fin 0 => t) = fun i => i.elim0 from funext fun i => i.elim0]
    · rw [Polynomial.coeff_C_zero, Fintype.sum_unique]
      have hdef : (default : Finset (Fin 0)) = ∅ := Subsingleton.elim _ _
      rw [hdef, Finset.card_empty, Nat.sub_zero, pow_zero, one_mul]
      congr 1; ext i; exact i.elim0
  | succ m ih =>
    intro f hf
    let f0 : (Fin m → ℂ) → ℂ := fun y => f (Fin.cons (α := fun _ => ℂ) 0 y)
    let f1 : (Fin m → ℂ) → ℂ := fun y => f (Fin.cons (α := fun _ => ℂ) 1 y) - f (Fin.cons (α := fun _ => ℂ) 0 y)
    have hsplit : ∀ (t : ℂ) (y : Fin m → ℂ), f (Fin.cons (α := fun _ => ℂ) t y) = f0 y + t * f1 y := by
      intro t y
      obtain ⟨A0, B1, hAB⟩ := hf 0 (Fin.cons (α := fun _ => ℂ) 0 y)
      have hupd : ∀ s : ℂ, Function.update (Fin.cons (α := fun _ => ℂ) 0 y) 0 s = Fin.cons (α := fun _ => ℂ) s y := fun s => by
        ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
      have h0 : f0 y = A0 := by dsimp only [f0]; rw [← hupd 0, hAB 0]; ring
      have h1 : f1 y = B1 := by dsimp only [f1]; rw [← hupd 1, hAB 1, ← hupd 0, hAB 0]; ring
      rw [← hupd t, hAB t, h0, h1]; ring
    have hf0_ma : IsMultiaffine f0 := by
      intro j y
      obtain ⟨A0, B1, hAB⟩ := hf j.succ (Fin.cons (α := fun _ => ℂ) 0 y)
      refine ⟨A0, B1, fun t => ?_⟩
      have hupd : Fin.cons (α := fun _ => ℂ) 0 (Function.update y j t) =
          Function.update (Fin.cons (α := fun _ => ℂ) 0 y) j.succ t := by
        ext i; refine Fin.cases ?_ (fun k => ?_) i
        · simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
        · by_cases hk : k = j
          · subst hk; simp
          · simp [hk]
      dsimp only [f0]; rw [hupd]; exact hAB t
    have hf1_ma : IsMultiaffine f1 := by
      intro j y
      obtain ⟨A1, B1, h1⟩ := hf j.succ (Fin.cons (α := fun _ => ℂ) 1 y)
      obtain ⟨A0, B0, h0⟩ := hf j.succ (Fin.cons (α := fun _ => ℂ) 0 y)
      refine ⟨A1 - A0, B1 - B0, fun t => ?_⟩
      have hupd : ∀ c : ℂ, Fin.cons (α := fun _ => ℂ) c (Function.update y j t) =
          Function.update (Fin.cons (α := fun _ => ℂ) c y) j.succ t := fun c => by
        ext i; refine Fin.cases ?_ (fun k => ?_) i
        · simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
        · by_cases hk : k = j
          · subst hk; simp
          · simp [hk]
      dsimp only [f1]; rw [hupd 1, hupd 0, h1 t, h0 t]; ring
    obtain ⟨p0, hp0_deg, hp0_eval, _⟩ := ih f0 hf0_ma
    obtain ⟨p1, hp1_deg, hp1_eval, hp1_coeff⟩ := ih f1 hf1_ma
    refine ⟨p0 + Polynomial.X * p1, ?_, ?_, ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by omega) ?_)
      refine (Polynomial.natDegree_mul_le).trans ?_
      simp [Polynomial.natDegree_X]; omega
    · intro t
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, hp0_eval t, hp1_eval t]
      have hcons : (fun _ : Fin (m + 1) => t) = Fin.cons t (fun _ : Fin m => t) := by
        ext i; refine Fin.cases rfl (fun _ => rfl) i
      rw [hcons, hsplit t]
    · rw [Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p0.natDegree < m + 1),
        zero_add, hp1_coeff]
      dsimp only [f1]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      let eSplit : Finset (Fin (m + 1)) ≃ Bool × Finset (Fin m) :=
        { toFun := fun s => (decide ((0 : Fin (m + 1)) ∈ s), Finset.univ.filter fun j : Fin m => j.succ ∈ s)
          invFun := fun p =>
            let base := p.2.image Fin.succ
            if p.1 then insert 0 base else base
          left_inv := fun s => by
            ext i; refine Fin.cases ?_ (fun j => ?_) i
            · by_cases h0 : (0 : Fin (m + 1)) ∈ s <;> simp [h0]
            · by_cases h0 : (0 : Fin (m + 1)) ∈ s <;> simp [h0, Fin.succ_ne_zero]
          right_inv := fun ⟨b, t⟩ => by
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, decide_eq_false_iff_not]
              refine ⟨by simp [Fin.succ_ne_zero], ?_⟩
              ext j; simp
            · simp only [↓reduceIte, Prod.mk.injEq, decide_eq_true_eq]
              refine ⟨Finset.mem_insert_self _ _, ?_⟩
              ext j; simp [Fin.succ_ne_zero] }
      symm
      rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type, Fintype.sum_bool]
      have htrue : ∀ t : Finset (Fin m),
          ((-1 : ℂ) ^ (m + 1 - (eSplit.symm (true, t)).card)) *
            f (fun i => if i ∈ eSplit.symm (true, t) then 1 else 0) =
          ((-1 : ℂ) ^ (m - t.card)) * f (Fin.cons 1 fun j => if j ∈ t then 1 else 0) := by
        intro t
        have hnot0 : (0 : Fin (m + 1)) ∉ t.image Fin.succ := by simp [Fin.succ_ne_zero]
        have hcard : (eSplit.symm (true, t)).card = t.card + 1 := by
          simp [eSplit, Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injective _ (Fin.succ_injective m)]
        have hvec : (fun i : Fin (m + 1) => if i ∈ eSplit.symm (true, t) then (1 : ℂ) else 0) =
            Fin.cons 1 (fun j => if j ∈ t then 1 else 0) := by
          ext i; refine Fin.cases ?_ (fun j => ?_) i
          · simp [eSplit]
          · simp [eSplit, Fin.succ_ne_zero]
        rw [hcard, hvec]; congr 2; omega
      have hfalse : ∀ t : Finset (Fin m),
          ((-1 : ℂ) ^ (m + 1 - (eSplit.symm (false, t)).card)) *
            f (fun i => if i ∈ eSplit.symm (false, t) then 1 else 0) =
          - (((-1 : ℂ) ^ (m - t.card)) * f (Fin.cons 0 fun j => if j ∈ t then 1 else 0)) := by
        intro t
        have hcard : (eSplit.symm (false, t)).card = t.card := by
          simp [eSplit, Finset.card_image_of_injective _ (Fin.succ_injective m)]
        have hle : t.card ≤ m := (Finset.card_le_univ t).trans (by simp)
        have hvec : (fun i : Fin (m + 1) => if i ∈ eSplit.symm (false, t) then (1 : ℂ) else 0) =
            Fin.cons 0 (fun j => if j ∈ t then 1 else 0) := by
          ext i; refine Fin.cases ?_ (fun j => ?_) i
          · simp [eSplit, Fin.succ_ne_zero]
          · simp [eSplit]
        rw [hcard, hvec, show m + 1 - t.card = (m - t.card) + 1 by omega, pow_succ]
        ring
      simp_rw [htrue, hfalse, Finset.sum_neg_distrib]
      ring

/-- 1D matching coefficient extraction (`Q_0` lower bound directly from `HR, HC, eMatch`). -/
private lemma matching_coeff_extraction_1D {b : ℕ} (H : Symbol 1 b) (E : ℂ)
    (Λ : Finset (Fin 1 → ℤ))
    (activePairs : Finset (((Fin 1 → ℤ) × Fin b) × ((Fin 1 → ℤ) × Fin b)))
    (HR HC : Finset (Orbital Λ b)) (hcard : HR.card = HC.card)
    (eMatch : {u // u ∈ HR} ≃ {v // v ∈ HC})
    (hMatch_active : ∀ u : {u // u ∈ HR},
      ((u.1.1.1, u.1.2), ((eMatch u).1.1.1, (eMatch u).1.2)) ∈ activePairs)
    (ε : ℝ) :
    let matchedEdges : Finset (((Fin 1 → ℤ) × Fin b) × ((Fin 1 → ℤ) × Fin b)) :=
      Finset.univ.image fun u : {u // u ∈ HR} =>
        ((u.1.1.1, u.1.2), ((eMatch u).1.1.1, (eMatch u).1.2))
    let unmatchedEdges := activePairs \ matchedEdges
    let eM : Fin matchedEdges.card ≃ {e // e ∈ matchedEdges} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
    let eU : Fin unmatchedEdges.card ≃ {e // e ∈ unmatchedEdges} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
    let evalMat : (Fin matchedEdges.card ⊕ Fin unmatchedEdges.card → ℂ) →
        Matrix (Orbital Λ b) (Orbital Λ b) ℂ :=
      fun z =>
        perturbedMatrix H Λ activePairs ε (fun edge =>
          if hm : edge ∈ matchedEdges then z (Sum.inl (eM.symm ⟨edge, hm⟩))
          else if hu : edge ∈ unmatchedEdges then z (Sum.inr (eU.symm ⟨edge, hu⟩))
          else 0)
    let Ppoly : (Fin matchedEdges.card ⊕ Fin unmatchedEdges.card → ℂ) → ℂ :=
      fun z => (evalMat z - E • (1 : Matrix _ _ ℂ)).det
    let Qpoly : (Fin unmatchedEdges.card → ℂ) → ℂ := fun u =>
      ∑ s : Finset (Fin matchedEdges.card),
        ((-1 : ℂ) ^ (matchedEdges.card - s.card)) *
          Ppoly (Sum.elim (fun i => if i ∈ s then (1 : ℂ) else 0) u)
    matchedEdges.card = HR.card ∧
    (∀ (j : Fin matchedEdges.card ⊕ Fin unmatchedEdges.card)
       (z : Fin matchedEdges.card ⊕ Fin unmatchedEdges.card → ℂ),
      ∃ (A0 B1 : ℂ), ∀ t : ℂ, Ppoly (Function.update z j t) = A0 + B1 * t) ∧
    IsMultiaffine Qpoly ∧
    ‖Qpoly 0‖ = |ε| ^ matchedEdges.card *
      ‖canonMinorDet1D (cleanMatrix H Λ - E • (1 : Matrix _ _ ℂ)) HR HC hcard‖ := by
  intro matchedEdges unmatchedEdges eM eU evalMat Ppoly Qpoly
  let edgeOf : {u // u ∈ HR} → ((Fin 1 → ℤ) × Fin b) × ((Fin 1 → ℤ) × Fin b) :=
    fun u => ((u.1.1.1, u.1.2), ((eMatch u).1.1.1, (eMatch u).1.2))
  have hedgeOf_inj : Function.Injective edgeOf := fun u1 u2 h => by
    rcases Prod.mk.inj (Prod.mk.inj h).1 with ⟨h1, h2⟩
    exact Subtype.ext (Prod.ext (Subtype.ext h1) h2)
  have hcard_matched : matchedEdges.card = HR.card := by
    change (Finset.univ.image edgeOf).card = HR.card
    rw [Finset.card_image_of_injective _ hedgeOf_inj, Finset.card_univ, Fintype.card_coe]
  have hPpoly_ma :
      ∀ (j : Fin matchedEdges.card ⊕ Fin unmatchedEdges.card)
        (z : Fin matchedEdges.card ⊕ Fin unmatchedEdges.card → ℂ),
        ∃ (A0 B1 : ℂ), ∀ t : ℂ, Ppoly (Function.update z j t) = A0 + B1 * t := by
    intro j z
    let targetEdge : ((Fin 1 → ℤ) × Fin b) × ((Fin 1 → ℤ) × Fin b) :=
      match j with | Sum.inl i => (eM i).1 | Sum.inr i => (eU i).1
    let orbPair : Orbital Λ b × Orbital Λ b → ((Fin 1 → ℤ) × Fin b) × ((Fin 1 → ℤ) × Fin b) :=
      fun p => ((p.1.1.1, p.1.2), (p.2.1.1, p.2.2))
    have horbPair_inj : Function.Injective orbPair := fun p1 p2 h => by
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      rcases Prod.mk.inj h1 with ⟨h1a, h1b⟩
      rcases Prod.mk.inj h2 with ⟨h2a, h2b⟩
      exact Prod.ext (Prod.ext (Subtype.ext h1a) h1b) (Prod.ext (Subtype.ext h2a) h2b)
    let M0 : Matrix (Orbital Λ b) (Orbital Λ b) ℂ :=
      evalMat (Function.update z j 0) - E • (1 : Matrix (Orbital Λ b) (Orbital Λ b) ℂ)
    have hcoeff : ∀ (r c : Orbital Λ b) (t : ℂ),
        (evalMat (Function.update z j t) - E • (1 : Matrix (Orbital Λ b) (Orbital Λ b) ℂ)) r c =
          M0 r c + if orbPair (r, c) = targetEdge then (ε : ℂ) * t else 0 := by
      intro r c t
      set e := orbPair (r, c)
      have he_eq : ((r.1.1, r.2), (c.1.1, c.2)) = e := rfl
      have hact_target : targetEdge ∈ activePairs := by
        cases j with
        | inl i =>
          rcases Finset.mem_image.mp (eM i).2 with ⟨u, _, hu⟩
          dsimp only [targetEdge]; rw [← hu]; exact hMatch_active u
        | inr i => exact (Finset.mem_sdiff.mp (eU i).2).1
      by_cases he : e = targetEdge
      · have hact : e ∈ activePairs := he ▸ hact_target
        cases j with
        | inl i =>
          have hm : e ∈ matchedEdges := he ▸ (eM i).2
          have hsymm : eM.symm ⟨e, hm⟩ = i := (eM.symm_apply_eq).mpr (Subtype.ext he)
          have hif : (if orbPair (r, c) = targetEdge then (ε : ℂ) * t else 0) = (ε : ℂ) * t := by
            change (if e = targetEdge then (ε : ℂ) * t else 0) = (ε : ℂ) * t
            simp only [he, ↓reduceIte]
          rw [hif]
          simp only [M0, evalMat, perturbedMatrix, Matrix.sub_apply, Matrix.of_apply, he_eq,
            hact, hm, ↓reduceIte, ↓reduceDIte, hsymm, Function.update_self]
          ring
        | inr i =>
          have hu : e ∈ unmatchedEdges := he ▸ (eU i).2
          have hnotm : e ∉ matchedEdges := (Finset.mem_sdiff.mp hu).2
          have hsymm : eU.symm ⟨e, hu⟩ = i := (eU.symm_apply_eq).mpr (Subtype.ext he)
          have hif : (if orbPair (r, c) = targetEdge then (ε : ℂ) * t else 0) = (ε : ℂ) * t := by
            change (if e = targetEdge then (ε : ℂ) * t else 0) = (ε : ℂ) * t
            simp only [he, ↓reduceIte]
          rw [hif]
          simp only [M0, evalMat, perturbedMatrix, Matrix.sub_apply, Matrix.of_apply, he_eq,
            hact, hu, hnotm, ↓reduceIte, ↓reduceDIte, hsymm, Function.update_self]
          ring
      · simp only [he, ↓reduceIte, add_zero, M0, evalMat, perturbedMatrix, Matrix.sub_apply,
          Matrix.of_apply, he_eq]
        congr 1; congr 1
        by_cases hact : e ∈ activePairs
        · simp only [hact, ↓reduceIte]; congr 1
          by_cases hm : e ∈ matchedEdges
          · simp only [hm, ↓reduceDIte]
            have hne_idx : Sum.inl (eM.symm ⟨e, hm⟩) ≠ j := by
              intro h; cases j with
              | inl i =>
                have h1 : eM.symm ⟨e, hm⟩ = i := Sum.inl.inj h
                exact he (congrArg Subtype.val ((eM.symm_apply_eq).mp h1))
              | inr _ => cases h
            simp [Function.update_of_ne hne_idx]
          · by_cases hu : e ∈ unmatchedEdges
            · simp only [hm, hu, ↓reduceDIte]
              have hne_idx : Sum.inr (eU.symm ⟨e, hu⟩) ≠ j := by
                intro h; cases j with
                | inl _ => cases h
                | inr i =>
                  have h1 : eU.symm ⟨e, hu⟩ = i := Sum.inr.inj h
                  exact he (congrArg Subtype.val ((eU.symm_apply_eq).mp h1))
              simp [Function.update_of_ne hne_idx]
            · simp [hm, hu]
        · simp [hact]
    by_cases hex : ∃ rc : Orbital Λ b × Orbital Λ b, orbPair rc = targetEdge
    · rcases hex with ⟨⟨r0, c0⟩, hrc0⟩
      obtain ⟨A0, B1, hAB⟩ := det_single_entry_affine1D M0 r0 c0 (ε : ℂ)
      refine ⟨A0, B1, fun t => ?_⟩
      dsimp only [Ppoly]
      rw [← hAB t]
      congr 1; ext r c
      rw [hcoeff r c t]
      have hiff : orbPair (r, c) = targetEdge ↔ r = r0 ∧ c = c0 := by
        rw [← hrc0, horbPair_inj.eq_iff, Prod.mk.injEq]
      simp [hiff]
    · push Not at hex
      refine ⟨M0.det, 0, fun t => ?_⟩
      have hmat : evalMat (Function.update z j t) - E • (1 : Matrix _ _ ℂ) = M0 := by
        ext r c; rw [hcoeff r c t]; simp [hex (r, c)]
      simp [Ppoly, hmat]
  have hQpoly_ma : IsMultiaffine Qpoly := by
    intro j u
    have hterm : ∀ s : Finset (Fin matchedEdges.card),
        ∃ A0 B1 : ℂ, ∀ t : ℂ,
          ((-1 : ℂ) ^ (matchedEdges.card - s.card)) *
            Ppoly (Sum.elim (fun i => if i ∈ s then (1 : ℂ) else 0) (Function.update u j t)) =
          A0 + B1 * t := by
      intro s
      obtain ⟨A0, B1, hAB⟩ := hPpoly_ma (Sum.inr j) (Sum.elim (fun i => if i ∈ s then (1 : ℂ) else 0) u)
      refine ⟨((-1 : ℂ) ^ (matchedEdges.card - s.card)) * A0, ((-1 : ℂ) ^ (matchedEdges.card - s.card)) * B1, fun t => ?_⟩
      have hupd : Sum.elim (fun i => if i ∈ s then (1 : ℂ) else 0) (Function.update u j t) =
          Function.update (Sum.elim (fun i => if i ∈ s then (1 : ℂ) else 0) u) (Sum.inr j) t := by
        ext x; cases x with
        | inl i => simp
        | inr k => by_cases hk : k = j <;> simp [hk]
      rw [hupd, hAB t]; ring
    choose A B hAB using hterm
    refine ⟨∑ s, A s, ∑ s, B s, fun t => ?_⟩
    simp only [Qpoly]
    rw [Finset.sum_congr rfl fun s _ => hAB s t, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hQ0 : ‖Qpoly 0‖ = |ε| ^ matchedEdges.card *
      ‖canonMinorDet1D (cleanMatrix H Λ - E • (1 : Matrix _ _ ℂ)) HR HC hcard‖ := by
    let m := matchedEdges.card
    let retR : Finset (Orbital Λ b) := Finset.univ \ HR
    let retC : Finset (Orbital Λ b) := Finset.univ \ HC
    let k := retR.card
    have hcard_ret : retR.card = retC.card := by
      rw [Finset.card_sdiff, Finset.card_sdiff,
        Finset.inter_eq_left.2 (Finset.subset_univ _), Finset.inter_eq_left.2 (Finset.subset_univ _), hcard]
    let eR_ret : Fin k ≃ {x // x ∈ retR} := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
    let eC_ret : Fin k ≃ {x // x ∈ retC} := (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans hcard_ret.symm)).symm
    let eHR_m : Fin m ≃ {u // u ∈ HR} :=
      (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans hcard_matched.symm)).symm
    let eHC_m : Fin m ≃ {v // v ∈ HC} := eHR_m.trans eMatch
    let eNotR : {x // x ∈ retR} ≃ {u : Orbital Λ b // ¬ u ∈ HR} :=
      { toFun := fun x => ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩
        invFun := fun u => ⟨u.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, u.2⟩⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
    let eNotC : {x // x ∈ retC} ≃ {v : Orbital Λ b // ¬ v ∈ HC} :=
      { toFun := fun x => ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩
        invFun := fun v => ⟨v.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, v.2⟩⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
    let N := Fintype.card (Orbital Λ b)
    let eOrb : Fin N ≃ Orbital Λ b := (Fintype.equivFin (Orbital Λ b)).symm
    let eR : Fin k ⊕ Fin m ≃ Fin N :=
      ((eR_ret.trans eNotR).sumCongr eHR_m).trans
        (((Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ HR))).trans eOrb.symm)
    let eC : Fin k ⊕ Fin m ≃ Fin N :=
      ((eC_ret.trans eNotC).sumCongr eHC_m).trans
        (((Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ HC))).trans eOrb.symm)
    let A : Matrix (Fin N) (Fin N) ℂ := (cleanMatrix H Λ - E • (1 : Matrix _ _ ℂ)).submatrix eOrb eOrb
    let f : (Fin m → ℂ) → ℂ := fun x => Ppoly (Sum.elim x 0)
    have hf_ma : IsMultiaffine f := by
      intro j x
      obtain ⟨A0, B1, hAB⟩ := hPpoly_ma (Sum.inl j) (Sum.elim x (0 : Fin unmatchedEdges.card → ℂ))
      refine ⟨A0, B1, fun t => ?_⟩
      have hupd : Sum.elim (Function.update x j t) (0 : Fin unmatchedEdges.card → ℂ) =
          Function.update (Sum.elim x (0 : Fin unmatchedEdges.card → ℂ)) (Sum.inl j) t := by
        ext i; cases i with
        | inl r => by_cases hr : r = j <;> simp [hr]
        | inr _ => simp
      simp only [f, hupd]; exact hAB t
    obtain ⟨p, _, hp_eval, hp_coeff⟩ := multiaffine_diag_poly1D f hf_ma
    let q : Polynomial ℂ := (matchedPerturbPolyMatrix A (ε : ℂ) eR eC).det
    have hq_eval : ∀ t : ℂ, q.eval t = f (fun _ => t) := by
      intro t
      have h1 : q.eval t = ((matchedPerturbPolyMatrix A (ε : ℂ) eR eC).map (Polynomial.evalRingHom t)).det := by
        simp only [q, ← Polynomial.coe_evalRingHom, RingHom.map_det]; rfl
      rw [h1]
      have hmat_eq : (matchedPerturbPolyMatrix A (ε : ℂ) eR eC).map (Polynomial.evalRingHom t) =
          (evalMat (Sum.elim (fun _ => t) 0) - E • (1 : Matrix _ _ ℂ)).submatrix eOrb eOrb := by
        ext i j
        simp only [Matrix.map_apply, matchedPerturbPolyMatrix, Matrix.of_apply,
          Polynomial.coe_evalRingHom, Matrix.submatrix_apply, Matrix.sub_apply,
          evalMat, perturbedMatrix, cleanMatrix, A]
        set edge := (((eOrb i).1.1, (eOrb i).2), ((eOrb j).1.1, (eOrb j).2))
        have hiff : (∃ a : Fin m, eR.symm i = Sum.inr a ∧ eC.symm j = Sum.inr a) ↔ edge ∈ matchedEdges := by
          constructor
          · rintro ⟨a, haR, haC⟩
            have hi : eOrb i = (eHR_m a).1 := by
              have h := congrArg eR haR; rw [Equiv.apply_symm_apply] at h; rw [h]; simp [eR]
            have hj : eOrb j = (eMatch (eHR_m a)).1 := by
              have h := congrArg eC haC; rw [Equiv.apply_symm_apply] at h; rw [h]; simp [eC, eHC_m]
            change edge ∈ Finset.univ.image edgeOf
            refine Finset.mem_image.mpr ⟨eHR_m a, Finset.mem_univ _, ?_⟩
            simp [edge, edgeOf, hi, hj]
          · intro hmem
            rcases Finset.mem_image.mp hmem with ⟨u, _, hu⟩
            refine ⟨eHR_m.symm u, ?_, ?_⟩
            · rw [Equiv.symm_apply_eq]
              have hi : eOrb i = u.1 := by
                rcases Prod.mk.inj (Prod.mk.inj hu).1 with ⟨h1, h2⟩
                exact Prod.ext (Subtype.ext h1.symm) h2.symm
              apply eOrb.injective; simp [eR, hi]
            · rw [Equiv.symm_apply_eq]
              have hj : eOrb j = (eMatch u).1 := by
                rcases Prod.mk.inj (Prod.mk.inj hu).2 with ⟨h1, h2⟩
                exact Prod.ext (Subtype.ext h1.symm) h2.symm
              apply eOrb.injective; simp [eC, eHC_m, hj]
        have hadd_eq :
            (Polynomial.eval t
              (match eR.symm i, eC.symm j with
               | Sum.inr a, Sum.inr b => if a = b then Polynomial.C (ε : ℂ) * Polynomial.X else 0
               | _, _ => 0)) =
            (if edge ∈ activePairs then
               (ε : ℂ) *
                 (if hm : edge ∈ matchedEdges then
                    (Sum.elim (fun _ : Fin m => t) (0 : Fin unmatchedEdges.card → ℂ)) (Sum.inl (eM.symm ⟨edge, hm⟩))
                  else if hu : edge ∈ unmatchedEdges then
                    (Sum.elim (fun _ : Fin m => t) (0 : Fin unmatchedEdges.card → ℂ)) (Sum.inr (eU.symm ⟨edge, hu⟩))
                  else 0)
             else 0) := by
          by_cases hm : edge ∈ matchedEdges
          · have hact : edge ∈ activePairs := by
              rcases Finset.mem_image.mp hm with ⟨u, _, hu⟩; rw [← hu]; exact hMatch_active u
            obtain ⟨a, haR, haC⟩ := hiff.mpr hm
            simp [haR, haC, hact, hm]
          · have hnot : ¬ ∃ a : Fin m, eR.symm i = Sum.inr a ∧ eC.symm j = Sum.inr a := mt hiff.mp hm
            have hlhs : Polynomial.eval t
                (match eR.symm i, eC.symm j with
                 | Sum.inr a, Sum.inr b => if a = b then Polynomial.C (ε : ℂ) * Polynomial.X else 0
                 | _, _ => 0) = 0 := by
              cases hR : eR.symm i with
              | inl _ => simp
              | inr a => cases hC : eC.symm j with
                | inl _ => simp
                | inr b => have hne : a ≠ b := fun h => hnot ⟨a, hR, h ▸ hC⟩; simp [hne]
            rw [hlhs]; simp [hm]
        rw [Polynomial.eval_add, Polynomial.eval_C]
        have hstep : ∀ a b c d : ℂ, c = d → a - b + c = (a + d) - b := fun a b c d h => by rw [h]; ring
        refine hstep _ _ _ _ ?_
        convert hadd_eq
        cases eR.symm i <;> cases eC.symm j <;> simp
      rw [hmat_eq]
      exact Matrix.det_submatrix_equiv_self eOrb _
    have hqp : q = p := Polynomial.funext fun t => by rw [hq_eval t, hp_eval t]
    have hQ_eq : Qpoly 0 = q.coeff m := by rw [hqp, hp_coeff]
    rw [hQ_eq, AmoebaRonkin.multiaffine_matched_coefficient_extraction.{0}.2 A (ε : ℂ) eR eC, Complex.norm_real]
    congr 1
    unfold canonMinorDet1D
    refine congrArg (fun M : Matrix (Fin k) (Fin k) ℂ => ‖M.det‖) (Matrix.ext fun i j => ?_)
    have hi : eOrb (eR (Sum.inl i)) = (eR_ret i).1 := by simp [eR, eNotR]
    have hj : eOrb (eC (Sum.inl j)) = (eC_ret j).1 := by simp [eC, eNotC]
    simp only [Matrix.submatrix_apply, Function.comp_apply, A, hi, hj]
    rfl
  exact ⟨hcard_matched, hPpoly_ma, hQpoly_ma, hQ0⟩

private lemma fixed_energy_prob_assembly1D
    {Ω : Type*} [MeasurableSpace Ω] (Pmeas : Measure Ω) [IsProbabilityMeasure Pmeas]
    {Mm Mu N : ℕ} (hN1 : 1 ≤ N)
    {B0 C0 α C_deg C_int s0 C_doob φ errUpL errLowL matchBound : ℝ}
    {ω_rot : ℝ → ℝ}
    (hB0 : 1 ≤ B0) (hC0 : 1 ≤ C0) (hα : 0 < α) (hCint_nn : 0 ≤ C_int) (hCdoob_pos : 0 < C_doob)
    (Ppoly : (Fin Mm ⊕ Fin Mu → ℂ) → ℂ)
    (Qpoly : (Fin Mu → ℂ) → ℂ)
    (hP_ma : ∀ (j : Fin Mm ⊕ Fin Mu) (z : Fin Mm ⊕ Fin Mu → ℂ),
      ∃ (A0 B1 : ℂ), ∀ t : ℂ, Ppoly (Function.update z j t) = A0 + B1 * t)
    (hQ_ma : IsMultiaffine Qpoly)
    (hQ_def : ∀ u : Fin Mu → ℂ,
      Qpoly u = ∑ s : Finset (Fin Mm),
        ((-1 : ℂ) ^ (Mm - s.card)) *
          Ppoly (Sum.elim (fun i => if i ∈ s then (1 : ℂ) else 0) u))
    (hQ0_ne : Qpoly 0 ≠ 0)
    (ξ_split : Fin Mm ⊕ Fin Mu → Ω → ℂ)
    (hind_split : iIndepFun ξ_split Pmeas)
    (hadm_split : ∀ i, IsAdmissibleEntry Pmeas B0 C0 α (ξ_split i))
    (detFn : Ω → ℂ)
    (hP_eval_eq : ∀ sample : Ω, Ppoly (fun i => ξ_split i sample) = detFn sample)
    (hMunm_le : (Mu : ℝ) ≤ C_deg * (N : ℝ))
    (hMtot_le : ((Mm + Mu : ℕ) : ℝ) ≤ C_deg * (N : ℝ))
    (hmatch_ratio : (Mm : ℝ) / (N : ℝ) ≤ matchBound)
    (hP_ub : ∀ z : Fin Mm ⊕ Fin Mu → ℂ, (∀ i, ‖z i‖ ≤ B0) →
      Ppoly z ≠ 0 → (N : ℝ)⁻¹ * Real.log ‖Ppoly z‖ ≤ φ + errUpL)
    (hQ0_lb : φ - errLowL ≤ (N : ℝ)⁻¹ * Real.log ‖Qpoly 0‖)
    (hL73 : ∀ (P : (Fin Mm ⊕ Fin Mu → ℂ) → ℂ) (Q : (Fin Mu → ℂ) → ℂ)
      (ξ : Fin Mm ⊕ Fin Mu → Ω → ℂ),
      1 ≤ N → (Mu : ℝ) ≤ C_deg * (N : ℝ) →
      (∀ (j : Fin Mm ⊕ Fin Mu) (z : Fin Mm ⊕ Fin Mu → ℂ),
        ∃ (A0 B1 : ℂ), ∀ t : ℂ, P (Function.update z j t) = A0 + B1 * t) →
      IsMultiaffine Q →
      (∀ u : Fin Mu → ℂ,
        Q u = ∑ s : Finset (Fin Mm),
          ((-1 : ℂ) ^ (Mm - s.card)) *
            P (Sum.elim (fun i => if i ∈ s then (1 : ℂ) else 0) u)) →
      Q 0 ≠ 0 →
      iIndepFun ξ Pmeas →
      (∀ i, IsAdmissibleEntry Pmeas B0 C0 α (ξ i)) →
      ∀ U_Q : ℝ, (∀ u : Fin Mu → ℂ, (∀ j, ‖u j‖ ≤ B0) → Q u ≠ 0 → Real.log ‖Q u‖ ≤ U_Q) →
      let f : ℝ → ℝ := fun τ =>
        (N : ℝ)⁻¹ * ∫ sample,
          Real.log ‖Q (fun j => Complex.exp (Complex.I * (τ : ℂ)) * ξ (Sum.inr j) sample)‖ ∂Pmeas
      (∫ sample, Real.log ‖Q (fun j => ξ (Sum.inr j) sample)‖ ∂Pmeas) - C_int * (Mm : ℝ) ≤
        (∫ sample, Real.log ‖P (fun i => ξ i sample)‖ ∂Pmeas) ∧
      IntervalIntegrable f MeasureTheory.volume 0 (2 * Real.pi) ∧
      (N : ℝ)⁻¹ * Real.log ‖Q 0‖ ≤ (∫ τ in (0 : ℝ)..(2 * Real.pi), f τ) / (2 * Real.pi) ∧
      (∀ τ : ℝ, f τ ≤ (N : ℝ)⁻¹ * U_Q) ∧
      (∀ τ : ℝ, |f τ - f 0| ≤ ω_rot |τ|))
    (hL74 : ∀ {M : ℕ} (P : (Fin M → ℂ) → ℂ), IsMultiaffine P → (∃ z, P z ≠ 0) →
      ∀ (ξ : Fin M → Ω → ℂ), iIndepFun ξ Pmeas → (∀ i, IsAdmissibleEntry Pmeas B0 C0 α (ξ i)) →
      ∀ (t_cut s : ℝ), 0 < s → s ≤ s0 / 4 →
        Pmeas {sample | Real.log ‖P (fun i => ξ i sample)‖ < t_cut} ≤
          ENNReal.ofReal (Real.exp
            (-s * ((∫ sample, Real.log ‖P (fun i => ξ i sample)‖ ∂Pmeas) - t_cut) +
              C_doob * (M : ℝ) * s ^ 2))) :
    (∀ᵐ sample ∂Pmeas, detFn sample ≠ 0) ∧
    Integrable (fun sample => Real.log ‖detFn sample‖) Pmeas ∧
    (∃ fL : ℝ → ℝ,
      fL 0 - C_int * matchBound ≤ (N : ℝ)⁻¹ * (∫ sample, Real.log ‖detFn sample‖ ∂Pmeas) ∧
      IntervalIntegrable fL MeasureTheory.volume 0 (2 * Real.pi) ∧
      φ - errLowL ≤ (∫ τ in (0 : ℝ)..(2 * Real.pi), fL τ) / (2 * Real.pi) ∧
      (∀ τ : ℝ, fL τ ≤ φ + errUpL) ∧
      (∀ τ : ℝ, |fL τ - fL 0| ≤ ω_rot |τ|)) ∧
    (N : ℝ)⁻¹ * (∫ sample, Real.log ‖detFn sample‖ ∂Pmeas) ≤ φ + errUpL ∧
    (∀ (t_cut s : ℝ), 0 < s → s ≤ s0 / 4 →
      Pmeas {sample | Real.log ‖detFn sample‖ < t_cut} ≤
        ENNReal.ofReal (Real.exp
          (-s * ((∫ sample, Real.log ‖detFn sample‖ ∂Pmeas) - t_cut) +
            C_doob * C_deg * s ^ 2 * (N : ℝ)))) := by
  have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hP_ne : ∃ z, Ppoly z ≠ 0 := by
    by_contra hall; push Not at hall
    exact hQ0_ne (by rw [hQ_def 0]; exact Finset.sum_eq_zero fun s _ => by rw [hall _, mul_zero])
  let M_tot := Mm + Mu
  let eFin : Fin M_tot ≃ Fin Mm ⊕ Fin Mu := finSumFinEquiv.symm
  let Pfin : (Fin M_tot → ℂ) → ℂ := fun w => Ppoly (w ∘ eFin.symm)
  have hPfin_ma : IsMultiaffine Pfin := by
    intro j w
    obtain ⟨A0, B1, hAB⟩ := hP_ma (eFin j) (w ∘ eFin.symm)
    refine ⟨A0, B1, fun t => ?_⟩
    have hupd : Function.update w j t ∘ eFin.symm = Function.update (w ∘ eFin.symm) (eFin j) t := by
      ext k; by_cases hk : k = eFin j
      · subst hk; simp
      · have hne : eFin.symm k ≠ j := fun h => hk (by rw [← h, Equiv.apply_symm_apply])
        simp [Function.comp_apply, Function.update_of_ne hne, Function.update_of_ne hk]
    dsimp only [Pfin]; rw [hupd]; exact hAB t
  have hPfin_ne : ∃ w, Pfin w ≠ 0 := by
    rcases hP_ne with ⟨z, hz⟩
    refine ⟨z ∘ eFin, ?_⟩
    have : (z ∘ eFin) ∘ eFin.symm = z := funext fun k => by simp
    simpa [Pfin, this] using hz
  let ξ_fin : Fin M_tot → Ω → ℂ := fun i => ξ_split (eFin i)
  have hind_fin : iIndepFun ξ_fin Pmeas := hind_split.precomp eFin.injective
  have hadm_fin : ∀ i, IsAdmissibleEntry Pmeas B0 C0 α (ξ_fin i) := fun i => hadm_split (eFin i)
  have hPfin_eq : ∀ sample, Pfin (fun i => ξ_fin i sample) = detFn sample := fun sample => by
    rw [← hP_eval_eq sample]
    exact congrArg Ppoly (funext fun k => by simp [ξ_fin, Function.comp_apply])
  obtain ⟨hae_nz, hint_log⟩ :=
    multiaffine_ae_ne_zero_and_integrable_log Pmeas B0 C0 α hB0 hC0 hα Pfin hPfin_ma hPfin_ne
      ξ_fin hind_fin hadm_fin
  simp_rw [hPfin_eq] at hae_nz hint_log
  let U_Q : ℝ := (N : ℝ) * (φ + errUpL)
  have hQ_ub : ∀ u : Fin Mu → ℂ, (∀ j, ‖u j‖ ≤ B0) → Qpoly u ≠ 0 → Real.log ‖Qpoly u‖ ≤ U_Q := by
    intro u hu hQne
    have hP_norm_ub : ∀ z : Fin Mm ⊕ Fin Mu → ℂ, (∀ i, ‖z i‖ ≤ B0) → ‖Ppoly z‖ ≤ Real.exp U_Q := by
      intro z hz
      by_cases hPz : Ppoly z = 0
      · rw [hPz, norm_zero]; exact (Real.exp_pos _).le
      · have hlog_le : Real.log ‖Ppoly z‖ ≤ U_Q := by
          dsimp only [U_Q]; exact (inv_mul_le_iff₀ hNposR).mp (hP_ub z hz hPz)
        have := Real.exp_le_exp.mpr hlog_le
        rwa [Real.exp_log (norm_pos_iff.mpr hPz)] at this
    have hQn : ‖Qpoly u‖ ≤ Real.exp U_Q := by
      rw [hQ_def u]
      exact fourier_matched_coeff_norm_le Ppoly hP_ma B0 hB0 (Real.exp U_Q) (Real.exp_pos _).le hP_norm_ub u hu
    have hlog := Real.log_le_log (norm_pos_iff.mpr hQne) hQn
    rwa [Real.log_exp] at hlog
  obtain ⟨h73_1, h73_int, h73_jens, h73_ub, h73_cont⟩ :=
    hL73 Ppoly Qpoly ξ_split hN1 hMunm_le hP_ma hQ_ma hQ_def hQ0_ne hind_split hadm_split U_Q hQ_ub
  let fL : ℝ → ℝ := fun τ =>
    (N : ℝ)⁻¹ * ∫ sample,
      Real.log ‖Qpoly (fun j => Complex.exp (Complex.I * (τ : ℂ)) * ξ_split (Sum.inr j) sample)‖ ∂Pmeas
  simp_rw [hP_eval_eq] at h73_1
  have hfL0_lb : fL 0 - C_int * matchBound ≤ (N : ℝ)⁻¹ * (∫ sample, Real.log ‖detFn sample‖ ∂Pmeas) := by
    have h1 := mul_le_mul_of_nonneg_left h73_1 (inv_nonneg.mpr hNposR.le)
    have hf0_eq : fL 0 = (N : ℝ)⁻¹ * ∫ sample, Real.log ‖Qpoly (fun j => ξ_split (Sum.inr j) sample)‖ ∂Pmeas := by
      simp [fL]
    have hmul_sub : (N : ℝ)⁻¹ * ((∫ sample, Real.log ‖Qpoly (fun j => ξ_split (Sum.inr j) sample)‖ ∂Pmeas) -
        C_int * (Mm : ℝ)) = fL 0 - C_int * ((Mm : ℝ) / (N : ℝ)) := by rw [hf0_eq]; ring
    rw [hmul_sub] at h1
    have h2 : C_int * ((Mm : ℝ) / (N : ℝ)) ≤ C_int * matchBound :=
      mul_le_mul_of_nonneg_left hmatch_ratio hCint_nn
    linarith
  have hE_ub : (N : ℝ)⁻¹ * (∫ sample, Real.log ‖detFn sample‖ ∂Pmeas) ≤ φ + errUpL := by
    have hae_le : ∀ᵐ sample ∂Pmeas, Real.log ‖detFn sample‖ ≤ (N : ℝ) * (φ + errUpL) := by
      filter_upwards [hae_nz] with sample hnz
      have hPz : Ppoly (fun i => ξ_split i sample) ≠ 0 := by rwa [hP_eval_eq sample]
      have hle := hP_ub (fun i => ξ_split i sample) (fun i => (hadm_split i).2.1 sample) hPz
      rw [hP_eval_eq sample] at hle
      rwa [inv_mul_le_iff₀ hNposR] at hle
    have hint_le := integral_mono_ae hint_log (integrable_const _) hae_le
    simp only [integral_const, probReal_univ, one_smul] at hint_le
    rwa [inv_mul_le_iff₀ hNposR]
  have h73_ub' : ∀ τ : ℝ, fL τ ≤ φ + errUpL := fun τ => by
    have := h73_ub τ; dsimp only [U_Q] at this
    have hrew : (N : ℝ)⁻¹ * ((N : ℝ) * (φ + errUpL)) = φ + errUpL := by field_simp [hNposR.ne']
    linarith
  refine ⟨hae_nz, hint_log, ⟨fL, hfL0_lb, h73_int, hQ0_lb.trans h73_jens, h73_ub', h73_cont⟩,
    hE_ub, fun t_cut s hs_pos hs_le => ?_⟩
  have h74 := hL74 Pfin hPfin_ma hPfin_ne ξ_fin hind_fin hadm_fin t_cut s hs_pos hs_le
  simp_rw [hPfin_eq] at h74
  refine h74.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  have hmul : C_doob * (M_tot : ℝ) * s ^ 2 ≤ C_doob * C_deg * s ^ 2 * (N : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hMtot_le hCdoob_pos.le
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg s)
    linarith
  linarith

private lemma borel_cantelli_as_limit1D
    {Ω : Type*} [MeasurableSpace Ω] (Pmeas : Measure Ω) [IsProbabilityMeasure Pmeas]
    (N : ℕ → ℕ) (detFn : ℕ → Ω → ℂ)
    (φ c1 C_int C_doob C_deg s0 : ℝ) (ω_rot : ℝ → ℝ)
    (errUp errLow matchRatio : ℕ → ℝ) (L0 : ℕ)
    (hc1_pos : 0 < c1) (hCdoob_pos : 0 < C_doob) (hCdeg_pos : 0 < C_deg) (hs0_pos : 0 < s0)
    (hω_tend : Tendsto ω_rot (nhds 0) (nhds 0))
    (herrUp_tend : Tendsto errUp atTop (nhds 0))
    (herrLow_tend : Tendsto errLow atTop (nhds 0))
    (hmatch_tend : Tendsto matchRatio atTop (nhds 0))
    (hN_ge : ∀ L : ℕ, L0 ≤ L → 1 ≤ N L ∧ c1 * (L : ℝ) ≤ (N L : ℝ))
    (hUp_as : ∀ sample : Ω, ∀ L : ℕ, L0 ≤ L → detFn L sample ≠ 0 →
      (N L : ℝ)⁻¹ * Real.log ‖detFn L sample‖ ≤ φ + errUp L)
    (hperL : ∀ L : ℕ, L0 ≤ L →
      (∀ᵐ sample ∂Pmeas, detFn L sample ≠ 0) ∧
      Integrable (fun sample => Real.log ‖detFn L sample‖) Pmeas ∧
      (∃ fL : ℝ → ℝ,
        fL 0 - C_int * matchRatio L ≤ (N L : ℝ)⁻¹ * (∫ sample, Real.log ‖detFn L sample‖ ∂Pmeas) ∧
        IntervalIntegrable fL MeasureTheory.volume 0 (2 * Real.pi) ∧
        φ - errLow L ≤ (∫ τ in (0 : ℝ)..(2 * Real.pi), fL τ) / (2 * Real.pi) ∧
        (∀ τ : ℝ, fL τ ≤ φ + errUp L) ∧
        (∀ τ : ℝ, |fL τ - fL 0| ≤ ω_rot |τ|)) ∧
      (N L : ℝ)⁻¹ * (∫ sample, Real.log ‖detFn L sample‖ ∂Pmeas) ≤ φ + errUp L ∧
      (∀ (t_cut s : ℝ), 0 < s → s ≤ s0 / 4 →
        Pmeas {sample | Real.log ‖detFn L sample‖ < t_cut} ≤
          ENNReal.ofReal (Real.exp
            (-s * ((∫ sample, Real.log ‖detFn L sample‖ ∂Pmeas) - t_cut) +
              C_doob * C_deg * s ^ 2 * (N L : ℝ))))) :
    ∀ᵐ sample ∂Pmeas,
      (∀ᶠ L : ℕ in atTop, detFn L sample ≠ 0) ∧
      Tendsto (fun L : ℕ => (N L : ℝ)⁻¹ * Real.log ‖detFn L sample‖) atTop (nhds φ) := by
  have hae_ev_nz : ∀ᵐ sample ∂Pmeas, ∀ᶠ L : ℕ in atTop, detFn L sample ≠ 0 := by
    have hall : ∀ᵐ sample ∂Pmeas, ∀ L : ℕ, L0 ≤ L → detFn L sample ≠ 0 := by
      rw [ae_all_iff]; intro L
      by_cases hL : L0 ≤ L
      · filter_upwards [(hperL L hL).1] with sample hs _; exact hs
      · exact Eventually.of_forall fun _ h => absurd h hL
    filter_upwards [hall] with sample hs
    exact Filter.eventually_atTop.mpr ⟨L0, hs⟩
  let fSeq : ℕ → ℝ → ℝ := fun L =>
    if hL : L0 ≤ L then Classical.choose (hperL L hL).2.2.1 else fun _ => φ
  let errLow' : ℕ → ℝ := fun L => if L0 ≤ L then errLow L else 0
  let errUp' : ℕ → ℝ := fun L => if L0 ≤ L then errUp L else 0
  have hf0_tend : Tendsto (fun L => fSeq L 0) atTop (nhds φ) := by
    refine jensen_poly_lower_and_equicontinuity_limit.2 φ fSeq errLow' errUp' ω_rot ?_ ?_ hω_tend
      ?_ ?_ ?_ ?_
    · refine herrLow_tend.congr' ?_
      filter_upwards [eventually_ge_atTop L0] with L hL; simp [errLow', hL]
    · refine herrUp_tend.congr' ?_
      filter_upwards [eventually_ge_atTop L0] with L hL; simp [errUp', hL]
    · intro L; by_cases hL : L0 ≤ L
      · simp only [fSeq, hL, ↓reduceDIte]; exact (Classical.choose_spec (hperL L hL).2.2.1).2.1
      · simp only [fSeq, hL, ↓reduceDIte]; exact intervalIntegrable_const
    · intro L τ; by_cases hL : L0 ≤ L
      · simp only [fSeq, errUp', hL, ↓reduceDIte, ↓reduceIte]
        exact (Classical.choose_spec (hperL L hL).2.2.1).2.2.2.1 τ
      · simp [fSeq, errUp', hL]
    · intro L; by_cases hL : L0 ≤ L
      · simp only [fSeq, errLow', hL, ↓reduceDIte, ↓reduceIte]
        exact (Classical.choose_spec (hperL L hL).2.2.1).2.2.1
      · simp only [fSeq, errLow', hL, ↓reduceDIte, ↓reduceIte, sub_zero,
          intervalIntegral.integral_const, smul_eq_mul]
        have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        rw [mul_div_cancel_left₀ φ h2pi]
    · intro L τ; by_cases hL : L0 ≤ L
      · simp only [fSeq, hL, ↓reduceDIte]
        exact (Classical.choose_spec (hperL L hL).2.2.1).2.2.2.2 τ
      · simp only [fSeq, hL, ↓reduceDIte, sub_self, abs_zero]
        exact (abs_nonneg _).trans ((Classical.choose_spec (hperL L0 le_rfl).2.2.1).2.2.2.2 τ)
  let ELogP : ℕ → ℝ := fun L => ∫ sample, Real.log ‖detFn L sample‖ ∂Pmeas
  have hELogP_tend : Tendsto (fun L : ℕ => ELogP L / (N L : ℝ)) atTop (nhds φ) := by
    have hlow_tend : Tendsto (fun L => fSeq L 0 - C_int * matchRatio L) atTop (nhds φ) := by
      have h0 : Tendsto (fun L => C_int * matchRatio L) atTop (nhds 0) := by
        simpa using hmatch_tend.const_mul C_int
      simpa using hf0_tend.sub h0
    have hhigh_tend : Tendsto (fun L => φ + errUp L) atTop (nhds φ) := by
      simpa using tendsto_const_nhds.add herrUp_tend
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend hhigh_tend ?_ ?_
    · filter_upwards [eventually_ge_atTop L0] with L hL
      have hspec := (Classical.choose_spec (hperL L hL).2.2.1).1
      simp only [fSeq, hL, ↓reduceDIte, ELogP]
      exact hspec.trans_eq (div_eq_inv_mul _ _).symm
    · filter_upwards [eventually_ge_atTop L0] with L hL
      simpa [ELogP, div_eq_inv_mul] using (hperL L hL).2.2.2.1
  have hae_lower : ∀ k : ℕ, ∀ᵐ sample ∂Pmeas, ∀ᶠ L : ℕ in atTop,
      φ - ((k + 1 : ℕ) : ℝ)⁻¹ ≤ (N L : ℝ)⁻¹ * Real.log ‖detFn L sample‖ := by
    intro k
    let δ : ℝ := ((k + 1 : ℕ) : ℝ)⁻¹
    have hδ : 0 < δ := by positivity
    let Nseq : ℕ → ℕ := fun L => max 1 (N L)
    let Eseq : ℕ → ℝ := fun L => if L0 ≤ L then ELogP L else (Nseq L : ℝ) * φ
    let pFail : ℕ → ℝ → ℝ := fun L δ' =>
      if L0 ≤ L then (Pmeas {sample | Real.log ‖detFn L sample‖ < (N L : ℝ) * (φ - δ')}).toReal else 0
    have hEseq_tend : Tendsto (fun L => Eseq L / (Nseq L : ℝ)) atTop (nhds φ) := by
      refine hELogP_tend.congr' ?_
      filter_upwards [eventually_ge_atTop L0] with L hL
      simp [Eseq, Nseq, hL, Nat.max_eq_right (hN_ge L hL).1]
    have hpFail_bound : ∀ (L : ℕ) (s : ℝ), 0 < s → s ≤ s0 / 4 →
        pFail L δ ≤ Real.exp (-s * (Eseq L - (Nseq L : ℝ) * (φ - δ)) +
          C_doob * C_deg * s ^ 2 * (Nseq L : ℝ)) := by
      intro L s hs_pos hs_le
      by_cases hL : L0 ≤ L
      · have hN1 := (hN_ge L hL).1
        have hdoob := (hperL L hL).2.2.2.2 ((N L : ℝ) * (φ - δ)) s hs_pos hs_le
        have htoReal : (Pmeas {sample | Real.log ‖detFn L sample‖ < (N L : ℝ) * (φ - δ)}).toReal ≤
            Real.exp (-s * (ELogP L - (N L : ℝ) * (φ - δ)) +
              C_doob * C_deg * s ^ 2 * (N L : ℝ)) := by
          have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdoob
          rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at h1
        simpa [pFail, Eseq, Nseq, hL, Nat.max_eq_right hN1] using htoReal
      · simp only [pFail, hL, ↓reduceIte]; exact (Real.exp_pos _).le
    obtain ⟨c_δ, hcδ_pos, hcδ_ev⟩ :=
      subexponential_martingale_tail_optimization.2 φ s0 C_doob C_deg δ Nseq Eseq pFail
        hs0_pos hCdoob_pos hCdeg_pos hδ (fun L => le_max_left 1 _) hEseq_tend hpFail_bound
    let A : ℕ → Set Ω := fun L => {sample | Real.log ‖detFn L sample‖ < (N L : ℝ) * (φ - δ)}
    have hsum_ne_top : ∑' L : ℕ, Pmeas (A L) ≠ ∞ := by
      let r : ℝ := Real.exp (-(c_δ * c1))
      have hr_nn : 0 ≤ r := (Real.exp_pos _).le
      have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      have hle_ev : ∀ᶠ L : ℕ in atTop, Pmeas (A L) ≤ ENNReal.ofReal (r ^ L) := by
        filter_upwards [eventually_ge_atTop L0, hcδ_ev] with L hL htail_L
        have ⟨hN1, hN_lin⟩ := hN_ge L hL
        have hP_le : Pmeas (A L) ≤ ENNReal.ofReal (Real.exp (-c_δ * (Nseq L : ℝ))) := by
          have hfin : Pmeas (A L) ≠ ∞ := measure_ne_top Pmeas _
          rw [← ENNReal.ofReal_toReal hfin]
          exact ENNReal.ofReal_le_ofReal (by simpa [pFail, hL, A] using htail_L)
        refine hP_le.trans (ENNReal.ofReal_le_ofReal ?_)
        rw [show r ^ L = Real.exp (-(c_δ * c1) * (L : ℝ)) by rw [← Real.exp_nat_mul]; ring_nf]
        refine Real.exp_le_exp.mpr ?_
        have hN_eq : (Nseq L : ℝ) = (N L : ℝ) := by simp [Nseq, Nat.max_eq_right hN1]
        rw [hN_eq]; nlinarith
      obtain ⟨L1, hL1⟩ := Filter.eventually_atTop.mp hle_ev
      let g : ℕ → ℝ := fun L => if L < L1 then 1 else r ^ L
      have hg_nn : ∀ L, 0 ≤ g L := fun L => by dsimp only [g]; split_ifs <;> [exact zero_le_one; exact pow_nonneg hr_nn L]
      have hg_sum : Summable g := by
        have hbase : Summable (fun L : ℕ => r ^ L) := summable_geometric_of_lt_one hr_nn hr_lt
        have hdiff : Summable (fun L : ℕ => g L - r ^ L) :=
          summable_of_ne_finset_zero (s := Finset.range L1) fun L hL => by
            rw [Finset.mem_range, not_lt] at hL
            simp [g, not_lt.mpr hL]
        simpa using hbase.add hdiff
      have hle_all : ∀ L : ℕ, Pmeas (A L) ≤ ENNReal.ofReal (g L) := fun L => by
        dsimp only [g]; split_ifs with hlt
        · rw [ENNReal.ofReal_one]; exact prob_le_one
        · exact hL1 L (not_lt.mp hlt)
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle_all)
      rw [← ENNReal.ofReal_tsum_of_nonneg hg_nn hg_sum]
      exact ENNReal.ofReal_ne_top
    have hbc := MeasureTheory.ae_eventually_notMem hsum_ne_top
    filter_upwards [hbc] with sample hs
    filter_upwards [hs, eventually_ge_atTop L0] with L hnotA hL
    have hNpos : (0 : ℝ) < (N L : ℝ) := Nat.cast_pos.mpr (by have := (hN_ge L hL).1; omega)
    have hge : (N L : ℝ) * (φ - δ) ≤ Real.log ‖detFn L sample‖ := not_lt.mp hnotA
    have hmul := mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr hNpos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul] at hmul
  have hae_all_lower : ∀ᵐ sample ∂Pmeas, ∀ k : ℕ, ∀ᶠ L : ℕ in atTop,
      φ - ((k + 1 : ℕ) : ℝ)⁻¹ ≤ (N L : ℝ)⁻¹ * Real.log ‖detFn L sample‖ := ae_all_iff.mpr hae_lower
  filter_upwards [hae_ev_nz, hae_all_lower] with sample hnz hlow
  refine ⟨hnz, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have hk_lt : ((k + 1 : ℕ) : ℝ)⁻¹ < ε := by simpa [one_div] using hk
  have hup_ev : ∀ᶠ L : ℕ in atTop, errUp L < ε := herrUp_tend.eventually (gt_mem_nhds hε)
  have hev : ∀ᶠ L : ℕ in atTop,
      |(N L : ℝ)⁻¹ * Real.log ‖detFn L sample‖ - φ| < ε := by
    filter_upwards [hnz, hlow k, hup_ev, eventually_ge_atTop L0] with L hnzL hlowL hupL hL
    have hup := hUp_as sample L hL hnzL
    rw [abs_lt]; constructor <;> linarith
  obtain ⟨L_end, hL_end⟩ := eventually_atTop.mp hev
  exact ⟨L_end, fun L hL => by rw [Real.dist_eq]; exact hL_end L hL⟩

set_option maxHeartbeats 600000 in
private lemma fixed_energy_as_convergence_1D_convexHull
    (b r0 : ℕ) (a0 b0 : ℝ) (cl cr : Bool)
    (hb : 1 ≤ b) (hr0 : 1 ≤ r0) (hab : a0 < b0)
    (M_end : ℕ) (hM : r0 ≤ M_end)
    (H : Symbol 1 b) (hH : symbolRange H ≤ r0)
    (isBulk : Bool) (K : ℕ)
    (activePairs : ℕ → Finset (((Fin 1 → ℤ) × Fin b) × ((Fin 1 → ℤ) × Fin b)))
    (hactive_mode : if isBulk then
        ∀ L : ℕ, endPairs1D a0 b0 cl cr b L M_end ⊆ activePairs L ∧
          activePairs L ⊆ activeOrbitalPairs (intervalCells a0 b0 cl cr L) b K
      else ∀ L : ℕ, activePairs L = endPairs1D a0 b0 cl cr b L M_end)
    (ε : ℕ → ℝ) (hε_pos : ∀ L : ℕ, 0 < ε L)
    (hε_mode : if isBulk then Tendsto ε atTop (nhds 0) else ∃ C : ℝ, ∀ L : ℕ, ε L ≤ C)
    (hAmp : Tendsto (fun L : ℕ => |Real.log (ε L)| / (L : ℝ)) atTop (nhds 0))
    {Ω : Type*} [MeasurableSpace Ω] (Pmeas : Measure Ω) [IsProbabilityMeasure Pmeas]
    (ξ : ℕ → ((Fin 1 → ℤ) × Fin b) × ((Fin 1 → ℤ) × Fin b) → Ω → ℂ)
    (hdis : IsBoundedDisorderEnsemble Pmeas activePairs ξ)
    (E : ℂ) (S : Finset (Fin 1 → ℤ)) (c : (Fin 1 → ℤ) → ℂ)
    (hS : S.Nonempty) (hc_ne : ∀ k ∈ S, c k ≠ 0)
    (hexp : ∀ u θ : Fin 1 → ℝ,
      charPolySymbol H E u θ =
        ∑ k ∈ S, c k * Complex.exp (∑ j : Fin 1, ((k j : ℤ) : ℂ) * ((u j : ℂ) + Complex.I * (θ j : ℂ))))
    (hzero : (0 : Fin 1 → ℝ) ∈ convexHull ℝ ((S.image siteToReal : Finset (Fin 1 → ℝ)) : Set (Fin 1 → ℝ))) :
    let X : (L : ℕ) → Ω → Matrix (Orbital (intervalCells a0 b0 cl cr L) b) (Orbital (intervalCells a0 b0 cl cr L) b) ℂ :=
      fun L sample => perturbedMatrix H (intervalCells a0 b0 cl cr L) (activePairs L) (ε L) (fun e => ξ L e sample)
    ∀ᵐ sample ∂Pmeas,
      (∀ᶠ L : ℕ in atTop, (X L sample - E • (1 : Matrix _ _ ℂ)).det ≠ 0) ∧
      Tendsto (fun L : ℕ => ((intervalCells a0 b0 cl cr L).card : ℝ)⁻¹ * Real.log ‖(X L sample - E • (1 : Matrix _ _ ℂ)).det‖)
        atTop (nhds (amoebaPotentialReal H E)) := by
  intro X
  set φ := amoebaPotentialReal H E
  set K_eff : ℕ := max K M_end
  rcases hdis with ⟨B0, C0, α, hB0, hC0, hα, hmeas, hind, hbound, hanti⟩
  obtain ⟨⟨c1, c2, hc1_pos, hc2_pos, hvol_ev⟩, _⟩ := intervalCells_volume_and_folner a0 b0 cl cr hab
  have hactive_range : ∀ L p, p ∈ activePairs L →
      p.1.1 ∈ intervalCells a0 b0 cl cr L ∧ p.2.1 ∈ intervalCells a0 b0 cl cr L ∧ maxDistInt p.1.1 p.2.1 ≤ K_eff := by
    intro L p hp
    cases isBulk
    · simp only [Bool.false_eq_true, ↓reduceIte] at hactive_mode
      rw [hactive_mode L] at hp
      have h1 := (endPairs1D_mem_and_range a0 b0 cl cr b L M_end).1 p hp
      exact ⟨h1.1, h1.2.1, h1.2.2.trans (le_max_right K M_end)⟩
    · simp only [↓reduceIte] at hactive_mode
      have h1 := (hactive_mode L).2 hp
      simp only [activeOrbitalPairs, Finset.mem_filter, Finset.mem_product] at h1
      exact ⟨h1.1.1.1, h1.1.2.1, h1.2.trans (le_max_left K M_end)⟩
  have hactive_sub_end : ∀ L, endPairs1D a0 b0 cl cr b L M_end ⊆ activePairs L := by
    intro L; cases isBulk
    · simp only [Bool.false_eq_true, ↓reduceIte] at hactive_mode; rw [hactive_mode L]
    · simp only [↓reduceIte] at hactive_mode; exact (hactive_mode L).1
  have hpert_small :
      if isBulk then Tendsto (fun L => ε L * B0) atTop (nhds 0)
      else (∃ C : ℝ, ∀ L, ε L ≤ C) ∧
        Tendsto (fun L =>
          ((((activePairs L).image (fun p => p.1.1) ∪ (activePairs L).image (fun p => p.2.1)).card : ℝ) /
            ((intervalCells a0 b0 cl cr L).card : ℝ)) * (1 + Real.log (1 + B0))) atTop (nhds 0) := by
    cases isBulk
    · simp only [Bool.false_eq_true, ↓reduceIte] at hε_mode hactive_mode ⊢
      refine ⟨hε_mode, ?_⟩
      have hconst_tend : Tendsto (fun L : ℕ => ((2 * M_end : ℝ) * (1 + Real.log (1 + B0)) / c1) * (L : ℝ)⁻¹)
          atTop (nhds 0) := by
        simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul
          ((2 * M_end : ℝ) * (1 + Real.log (1 + B0)) / c1)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hconst_tend
        (Eventually.of_forall fun L => by
          have : 0 ≤ Real.log (1 + B0) := Real.log_nonneg (by linarith)
          positivity) ?_
      filter_upwards [hvol_ev, eventually_ge_atTop 1] with L hL hL1
      have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL1
      have hcard_sites : ((((activePairs L).image (fun p => p.1.1) ∪ (activePairs L).image (fun p => p.2.1)).card : ℝ)) ≤
          (2 * M_end : ℝ) := by
        rw [hactive_mode L]
        exact_mod_cast (endPairs1D_mem_and_range a0 b0 cl cr b L M_end).2
      have hlog_nn : 0 ≤ 1 + Real.log (1 + B0) := by have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + B0); linarith
      have hdiv := div_le_div₀ (by positivity) hcard_sites (mul_pos hc1_pos hLpos) hL.1
      have hmul := mul_le_mul_of_nonneg_right hdiv hlog_nn
      have hrhs : (2 * M_end : ℝ) / (c1 * (L : ℝ)) * (1 + Real.log (1 + B0)) =
          (2 * M_end : ℝ) * (1 + Real.log (1 + B0)) / c1 * (L : ℝ)⁻¹ := by ring
      linarith
    · simp only [↓reduceIte] at hε_mode ⊢
      simpa using hε_mode.mul_const B0
  obtain ⟨errUp, herrUp_tend, herrUp_ev⟩ :=
    uniform_upper_bound_at_phi_1D hb a0 b0 cl cr hab H E S c hS hc_ne hexp hzero
      K_eff activePairs hactive_range isBulk B0 hB0 ε hε_pos hpert_small
  obtain ⟨err5, herr5_tend, hminor_ev⟩ :=
    exists_balanced_1d_minor_and_matching b r0 a0 b0 cl cr hb hr0 hab M_end hM H hH E S c hS hc_ne hexp hzero
  let C_deg : ℝ := (b : ℝ) ^ 2 * ((2 * K_eff + 1 : ℕ) : ℝ) ^ 1 + 1
  have hCdeg_pos : 0 < C_deg := by positivity
  obtain ⟨C_int, ω_rot, hCint_nn, hω_tend, hL73⟩ :=
    lemma_7_3_common_phase_rotation B0 C0 α C_deg hB0 hC0 hα hCdeg_pos
  obtain ⟨s0, C_doob, hs0_pos, hCdoob_pos, hL74⟩ :=
    lemma_7_4_doob_concentration B0 C0 α hB0 hC0 hα
  let matchRatio : ℕ → ℝ := fun L => ((2 * b * r0 : ℕ) : ℝ) / (c1 * (L : ℝ))
  let errLow : ℕ → ℝ := fun L => err5 L + (((2 * b * r0 : ℕ) : ℝ) / c1) * (|Real.log (ε L)| / (L : ℝ))
  have hmatch_tend : Tendsto matchRatio atTop (nhds 0) := by
    have heq : matchRatio = fun L : ℕ => (((2 * b * r0 : ℕ) : ℝ) / c1) * (L : ℝ)⁻¹ := by ext L; dsimp only [matchRatio]; ring
    rw [heq]
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul
      (((2 * b * r0 : ℕ) : ℝ) / c1)
  have herrLow_tend : Tendsto errLow atTop (nhds 0) := by
    have h2 : Tendsto (fun L : ℕ => (((2 * b * r0 : ℕ) : ℝ) / c1) * (|Real.log (ε L)| / (L : ℝ))) atTop (nhds 0) := by
      simpa using hAmp.const_mul (((2 * b * r0 : ℕ) : ℝ) / c1)
    simpa [errLow] using herr5_tend.add h2
  have hL0_ev : ∀ᶠ L : ℕ in atTop,
      1 ≤ L ∧ 1 ≤ (intervalCells a0 b0 cl cr L).card ∧
      c1 * (L : ℝ) ≤ ((intervalCells a0 b0 cl cr L).card : ℝ) ∧
      (∀ z : ((Fin 1 → ℤ) × Fin b) × ((Fin 1 → ℤ) × Fin b) → ℂ,
        (∀ e ∈ activePairs L, ‖z e‖ ≤ B0) →
        let D := (perturbedMatrix H (intervalCells a0 b0 cl cr L) (activePairs L) (ε L) z - E • (1 : Matrix _ _ ℂ)).det
        D ≠ 0 → ((intervalCells a0 b0 cl cr L).card : ℝ)⁻¹ * Real.log ‖D‖ ≤ φ + errUp L) ∧
      (∃ (HR HC : Finset (Orbital (intervalCells a0 b0 cl cr L) b)) (hcard : HR.card = HC.card)
        (eMatch : {u // u ∈ HR} ≃ {v // v ∈ HC}),
        HR.card ≤ 2 * b * r0 ∧
        (∀ u : {u // u ∈ HR},
          ((u.1.1.1, u.1.2), ((eMatch u).1.1.1, (eMatch u).1.2)) ∈ endPairs1D a0 b0 cl cr b L M_end) ∧
        0 < ‖canonMinorDet1D (cleanMatrix H (intervalCells a0 b0 cl cr L) - E • (1 : Matrix _ _ ℂ)) HR HC hcard‖ ∧
        ((intervalCells a0 b0 cl cr L).card : ℝ) * φ - err5 L * ((intervalCells a0 b0 cl cr L).card : ℝ) ≤
          Real.log ‖canonMinorDet1D (cleanMatrix H (intervalCells a0 b0 cl cr L) - E • (1 : Matrix _ _ ℂ)) HR HC hcard‖) := by
    have hN1_ev : ∀ᶠ L : ℕ in atTop, 1 ≤ (intervalCells a0 b0 cl cr L).card := by
      filter_upwards [hvol_ev, eventually_ge_atTop (Nat.ceil c1⁻¹ + 1)] with L hL hLb
      have h1 : c1⁻¹ ≤ (L : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil c1⁻¹ ≤ L))
      have h2 : (1 : ℝ) ≤ c1 * (L : ℝ) := by
        have := mul_le_mul_of_nonneg_left h1 hc1_pos.le; rwa [mul_inv_cancel₀ hc1_pos.ne'] at this
      exact_mod_cast h2.trans hL.1
    filter_upwards [eventually_ge_atTop 1, hN1_ev, hvol_ev, herrUp_ev, hminor_ev] with L hL1 hN1 hvol hUp hmin
    exact ⟨hL1, hN1, hvol.1, hUp, hmin⟩
  obtain ⟨L0, hL0⟩ := eventually_atTop.mp hL0_ev
  have hperL_prob : ∀ L : ℕ, L0 ≤ L →
      (∀ᵐ sample ∂Pmeas, (X L sample - E • (1 : Matrix _ _ ℂ)).det ≠ 0) ∧
      Integrable (fun sample => Real.log ‖(X L sample - E • (1 : Matrix _ _ ℂ)).det‖) Pmeas ∧
      (∃ fL : ℝ → ℝ,
        fL 0 - C_int * matchRatio L ≤ ((intervalCells a0 b0 cl cr L).card : ℝ)⁻¹ *
          (∫ sample, Real.log ‖(X L sample - E • (1 : Matrix _ _ ℂ)).det‖ ∂Pmeas) ∧
        IntervalIntegrable fL MeasureTheory.volume 0 (2 * Real.pi) ∧
        φ - errLow L ≤ (∫ τ in (0 : ℝ)..(2 * Real.pi), fL τ) / (2 * Real.pi) ∧
        (∀ τ : ℝ, fL τ ≤ φ + errUp L) ∧
        (∀ τ : ℝ, |fL τ - fL 0| ≤ ω_rot |τ|)) ∧
      ((intervalCells a0 b0 cl cr L).card : ℝ)⁻¹ *
        (∫ sample, Real.log ‖(X L sample - E • (1 : Matrix _ _ ℂ)).det‖ ∂Pmeas) ≤ φ + errUp L ∧
      (∀ (t_cut s : ℝ), 0 < s → s ≤ s0 / 4 →
        Pmeas {sample | Real.log ‖(X L sample - E • (1 : Matrix _ _ ℂ)).det‖ < t_cut} ≤
          ENNReal.ofReal (Real.exp
            (-s * ((∫ sample, Real.log ‖(X L sample - E • (1 : Matrix _ _ ℂ)).det‖ ∂Pmeas) - t_cut) +
              C_doob * C_deg * s ^ 2 * ((intervalCells a0 b0 cl cr L).card : ℝ)))) := by
    intro L hL
    set Λ := intervalCells a0 b0 cl cr L
    rcases hL0 L hL with ⟨hL1, hN1, hc1L, hUpL, ⟨HR, HC, hcard, eMatch, hHR_le, heMatch_end, hD0_pos, hD0_lb⟩⟩
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hL1)
    have hNpos : (0 : ℝ) < (Λ.card : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN1)
    have hMatch_act : ∀ u : {u // u ∈ HR},
        ((u.1.1.1, u.1.2), ((eMatch u).1.1.1, (eMatch u).1.2)) ∈ activePairs L :=
      fun u => hactive_sub_end L (heMatch_end u)
    have hactive_le : ((activePairs L).card : ℝ) ≤ C_deg * (Λ.card : ℝ) := by
      have hsub : activePairs L ⊆ activeOrbitalPairs Λ b K_eff := fun p hp => by
        have h1 := hactive_range L p hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨h1.1, Finset.mem_univ _⟩,
          Finset.mem_product.mpr ⟨h1.2.1, Finset.mem_univ _⟩⟩, h1.2.2⟩
      have h1 : ((activePairs L).card : ℝ) ≤ ((activeOrbitalPairs Λ b K_eff).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      have h2 := card_activeOrbitalPairs_le (b := b) Λ K_eff
      have h3 : (b : ℝ) ^ 2 * ((2 * K_eff + 1 : ℕ) : ℝ) ^ 1 * (Λ.card : ℝ) ≤ C_deg * (Λ.card : ℝ) := by
        dsimp only [C_deg]; nlinarith [hNpos]
      exact h1.trans (h2.trans h3)
    obtain ⟨hcard_m, hPpoly_ma, hQpoly_ma, hQ0_eq⟩ :=
      matching_coeff_extraction_1D H E Λ (activePairs L) HR HC hcard eMatch hMatch_act (ε L)
    set matchedEdges := Finset.univ.image fun u : {u // u ∈ HR} =>
      ((u.1.1.1, u.1.2), ((eMatch u).1.1.1, (eMatch u).1.2))
    set unmatchedEdges := activePairs L \ matchedEdges
    have hm_sub : matchedEdges ⊆ activePairs L := fun e he => by
      rcases Finset.mem_image.mp he with ⟨u, _, rfl⟩; exact hMatch_act u
    let eM : Fin matchedEdges.card ≃ {e // e ∈ matchedEdges} := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
    let eU : Fin unmatchedEdges.card ≃ {e // e ∈ unmatchedEdges} := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
    let evalMat : (Fin matchedEdges.card ⊕ Fin unmatchedEdges.card → ℂ) → Matrix (Orbital Λ b) (Orbital Λ b) ℂ :=
      fun z => perturbedMatrix H Λ (activePairs L) (ε L) (fun edge =>
        if hm : edge ∈ matchedEdges then z (Sum.inl (eM.symm ⟨edge, hm⟩))
        else if hu : edge ∈ unmatchedEdges then z (Sum.inr (eU.symm ⟨edge, hu⟩))
        else 0)
    let Ppoly : (Fin matchedEdges.card ⊕ Fin unmatchedEdges.card → ℂ) → ℂ := fun z => (evalMat z - E • (1 : Matrix _ _ ℂ)).det
    let Qpoly : (Fin unmatchedEdges.card → ℂ) → ℂ := fun u =>
      ∑ s : Finset (Fin matchedEdges.card),
        ((-1 : ℂ) ^ (matchedEdges.card - s.card)) * Ppoly (Sum.elim (fun i => if i ∈ s then (1 : ℂ) else 0) u)
    let eSplit : Fin matchedEdges.card ⊕ Fin unmatchedEdges.card ≃ {e // e ∈ activePairs L} :=
      { toFun := Sum.elim (fun i => ⟨(eM i).1, hm_sub (eM i).2⟩) (fun j => ⟨(eU j).1, (Finset.mem_sdiff.mp (eU j).2).1⟩)
        invFun := fun e =>
          if hm : e.1 ∈ matchedEdges then Sum.inl (eM.symm ⟨e.1, hm⟩)
          else Sum.inr (eU.symm ⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, hm⟩⟩)
        left_inv := fun x => by
          cases x with
          | inl i => simp [(eM i).2]
          | inr j =>
            have hnot : (eU j).1 ∉ matchedEdges := (Finset.mem_sdiff.mp (eU j).2).2
            simp [hnot]
        right_inv := fun e => by by_cases hm : e.1 ∈ matchedEdges <;> simp [hm] }
    let ξ_split : Fin matchedEdges.card ⊕ Fin unmatchedEdges.card → Ω → ℂ := fun i => ξ L (eSplit i).1
    have hind_split : iIndepFun ξ_split Pmeas := (hind L).precomp eSplit.injective
    have hadm_split : ∀ i, IsAdmissibleEntry Pmeas B0 C0 α (ξ_split i) := fun i =>
      ⟨hmeas L (eSplit i).1 (eSplit i).2, fun s => hbound L (eSplit i).1 (eSplit i).2 s,
        fun z t ht1 ht2 => hanti L (eSplit i).1 (eSplit i).2 z t ht1 ht2⟩
    have hP_eval_eq : ∀ sample, Ppoly (fun i => ξ_split i sample) = (X L sample - E • (1 : Matrix _ _ ℂ)).det := by
      intro sample
      dsimp only [Ppoly]
      refine congrArg Matrix.det (congrArg (· - E • (1 : Matrix (Orbital Λ b) (Orbital Λ b) ℂ)) (Matrix.ext fun u v => ?_))
      simp only [evalMat, X, perturbedMatrix, Matrix.of_apply]
      congr 1
      by_cases hact : ((u.1.1, u.2), (v.1.1, v.2)) ∈ activePairs L
      · simp only [hact, ↓reduceIte]; congr 1
        by_cases hm : ((u.1.1, u.2), (v.1.1, v.2)) ∈ matchedEdges
        · simp [hm, ξ_split, eSplit]
        · have hu : ((u.1.1, u.2), (v.1.1, v.2)) ∈ unmatchedEdges := Finset.mem_sdiff.mpr ⟨hact, hm⟩
          simp [hm, hu, ξ_split, eSplit]
      · simp [hact]
    have htot_card : matchedEdges.card + unmatchedEdges.card = (activePairs L).card := by
      rw [add_comm]; exact Finset.card_sdiff_add_card_eq_card hm_sub
    have hMunm_le : (unmatchedEdges.card : ℝ) ≤ C_deg * (Λ.card : ℝ) :=
      (Nat.cast_le.mpr (by omega : unmatchedEdges.card ≤ (activePairs L).card)).trans hactive_le
    have hMtot_le : ((matchedEdges.card + unmatchedEdges.card : ℕ) : ℝ) ≤ C_deg * (Λ.card : ℝ) := by
      rw [htot_card]; exact hactive_le
    have hmatch_ratio : (matchedEdges.card : ℝ) / (Λ.card : ℝ) ≤ matchRatio L := by
      rw [hcard_m]
      exact div_le_div₀ (by positivity) (by exact_mod_cast hHR_le) (mul_pos hc1_pos hLpos) hc1L
    have hQ0_pos : 0 < ‖Qpoly 0‖ := by
      rw [hQ0_eq]
      exact mul_pos (pow_pos (abs_pos.mpr (hε_pos L).ne') _) hD0_pos
    have hQ0_ne : Qpoly 0 ≠ 0 := norm_pos_iff.mp hQ0_pos
    have hQ0_lb : φ - errLow L ≤ (Λ.card : ℝ)⁻¹ * Real.log ‖Qpoly 0‖ := by
      rw [hQ0_eq, Real.log_mul (pow_pos (abs_pos.mpr (hε_pos L).ne') _).ne' hD0_pos.ne',
        Real.log_pow, abs_of_pos (hε_pos L)]
      have h1 : -(((2 * b * r0 : ℕ) : ℝ) * |Real.log (ε L)|) ≤ (matchedEdges.card : ℝ) * Real.log (ε L) := by
        have hle1 : (matchedEdges.card : ℝ) ≤ ((2 * b * r0 : ℕ) : ℝ) := by rw [hcard_m]; exact_mod_cast hHR_le
        have hle2 : -|Real.log (ε L)| ≤ Real.log (ε L) := neg_abs_le _
        have h1' : -((matchedEdges.card : ℝ) * |Real.log (ε L)|) ≤ (matchedEdges.card : ℝ) * Real.log (ε L) := by
          have := mul_le_mul_of_nonneg_left hle2 (Nat.cast_nonneg matchedEdges.card); linarith
        have h2' : (matchedEdges.card : ℝ) * |Real.log (ε L)| ≤ ((2 * b * r0 : ℕ) : ℝ) * |Real.log (ε L)| :=
          mul_le_mul_of_nonneg_right hle1 (abs_nonneg _)
        linarith
      have h2 : (Λ.card : ℝ) * φ - err5 L * (Λ.card : ℝ) - ((2 * b * r0 : ℕ) : ℝ) * |Real.log (ε L)| ≤
          (matchedEdges.card : ℝ) * Real.log (ε L) + Real.log ‖canonMinorDet1D (cleanMatrix H Λ - E • (1 : Matrix _ _ ℂ)) HR HC hcard‖ := by
        linarith only [h1, hD0_lb]
      have hmul := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hNpos.le)
      have hdiv : (Λ.card : ℝ)⁻¹ * (((2 * b * r0 : ℕ) : ℝ) * |Real.log (ε L)|) ≤
          (((2 * b * r0 : ℕ) : ℝ) / c1) * (|Real.log (ε L)| / (L : ℝ)) := by
        rw [inv_mul_eq_div]
        calc (((2 * b * r0 : ℕ) : ℝ) * |Real.log (ε L)|) / (Λ.card : ℝ)
            ≤ (((2 * b * r0 : ℕ) : ℝ) * |Real.log (ε L)|) / (c1 * (L : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) (mul_pos hc1_pos hLpos) hc1L
          _ = (((2 * b * r0 : ℕ) : ℝ) / c1) * (|Real.log (ε L)| / (L : ℝ)) := by ring
      have hlhs : (Λ.card : ℝ)⁻¹ * ((Λ.card : ℝ) * φ - err5 L * (Λ.card : ℝ) - ((2 * b * r0 : ℕ) : ℝ) * |Real.log (ε L)|) =
          φ - err5 L - (Λ.card : ℝ)⁻¹ * (((2 * b * r0 : ℕ) : ℝ) * |Real.log (ε L)|) := by
        rw [mul_sub, mul_sub, ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul,
          mul_comm (err5 L) (Λ.card : ℝ), ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
      dsimp only [errLow]
      linarith only [hmul, hlhs, hdiv]
    have hP_ub : ∀ z : Fin matchedEdges.card ⊕ Fin unmatchedEdges.card → ℂ,
        (∀ i, ‖z i‖ ≤ B0) → Ppoly z ≠ 0 → (Λ.card : ℝ)⁻¹ * Real.log ‖Ppoly z‖ ≤ φ + errUp L := by
      intro z hz hPz
      exact hUpL (fun edge =>
        if hm : edge ∈ matchedEdges then z (Sum.inl (eM.symm ⟨edge, hm⟩))
        else if hu : edge ∈ unmatchedEdges then z (Sum.inr (eU.symm ⟨edge, hu⟩))
        else 0) (fun edge hedge => by
          by_cases hm : edge ∈ matchedEdges
          · simp only [hm, ↓reduceDIte]; exact hz _
          · have hu : edge ∈ unmatchedEdges := Finset.mem_sdiff.mpr ⟨hedge, hm⟩
            simp only [hm, hu, ↓reduceDIte]; exact hz _) hPz
    exact fixed_energy_prob_assembly1D Pmeas hN1 hB0 hC0 hα hCint_nn hCdoob_pos
      Ppoly Qpoly hPpoly_ma hQpoly_ma (fun _ => rfl) hQ0_ne ξ_split hind_split hadm_split
      (fun sample => (X L sample - E • (1 : Matrix _ _ ℂ)).det) hP_eval_eq hMunm_le hMtot_le
      hmatch_ratio hP_ub hQ0_lb (hL73 Pmeas) (hL74 Pmeas)
  exact borel_cantelli_as_limit1D Pmeas (fun L => (intervalCells a0 b0 cl cr L).card)
    (fun L sample => (X L sample - E • (1 : Matrix _ _ ℂ)).det)
    φ c1 C_int C_doob C_deg s0 ω_rot errUp errLow matchRatio L0
    hc1_pos hCdoob_pos hCdeg_pos hs0_pos hω_tend herrUp_tend herrLow_tend hmatch_tend
    (fun L hL => ⟨(hL0 L hL).2.1, (hL0 L hL).2.2.1⟩)
    (fun sample L hL hnz => (hL0 L hL).2.2.2.1 (fun e => ξ L e sample) (fun e he => hbound L e he sample) hnz)
    hperL_prob

/-- **Complete proof of Corollary 9.2** (`cor_9_2_one_dim_fixed_width_ends`). -/
theorem cor_9_2_proof
    (b r0 : ℕ) (a0 b0 : ℝ) (cl cr : Bool)
    (hb : 1 ≤ b) (hr0 : 1 ≤ r0) (hab : a0 < b0) :
    ∃ Mstar : ℕ,
      ∀ (M_end : ℕ), Mstar ≤ M_end →
      ∀ (H : Symbol 1 b), symbolRange H ≤ r0 →
      ∀ (isBulk : Bool) (K : ℕ), (isBulk = true → M_end ≤ K + 1) →
      ∀ (activePairs : ℕ → Finset (((Fin 1 → ℤ) × Fin b) × ((Fin 1 → ℤ) × Fin b))),
        (if isBulk then
            ∀ L : ℕ, endPairs1D a0 b0 cl cr b L M_end ⊆ activePairs L ∧
              activePairs L ⊆ activeOrbitalPairs (intervalCells a0 b0 cl cr L) b K
          else
            ∀ L : ℕ, activePairs L = endPairs1D a0 b0 cl cr b L M_end) →
      ∀ (ε : ℕ → ℝ),
        (∀ L : ℕ, 0 < ε L) →
        (if isBulk then Tendsto ε atTop (nhds 0) else ∃ C : ℝ, ∀ L : ℕ, ε L ≤ C) →
        Tendsto (fun L : ℕ => |Real.log (ε L)| / (L : ℝ)) atTop (nhds 0) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (Pmeas : Measure Ω) [IsProbabilityMeasure Pmeas]
        (ξ : ℕ → ((Fin 1 → ℤ) × Fin b) × ((Fin 1 → ℤ) × Fin b) → Ω → ℂ),
        IsBoundedDisorderEnsemble Pmeas activePairs ξ →
        let X : (L : ℕ) → Ω →
            Matrix (Orbital (intervalCells a0 b0 cl cr L) b)
              (Orbital (intervalCells a0 b0 cl cr L) b) ℂ :=
          fun L sample =>
            perturbedMatrix H (intervalCells a0 b0 cl cr L) (activePairs L) (ε L) (fun e => ξ L e sample)
        (∀ E : ℂ, ∀ᵐ sample ∂Pmeas,
          Tendsto (fun L : ℕ =>
            (((intervalCells a0 b0 cl cr L).card : ℝ)⁻¹ : EReal) *
              logAbsDetEReal (X L sample - E • (1 : Matrix _ _ ℂ)).det)
            atTop (nhds (amoebaPotentialEReal H E))) ∧
        (∀ᵐ sample ∂Pmeas, ∀ᵐ E : ℂ ∂(volume : Measure ℂ),
          Tendsto (fun L : ℕ =>
            ((intervalCells a0 b0 cl cr L).card : ℝ)⁻¹ *
              Real.log ‖(X L sample - E • (1 : Matrix _ _ ℂ)).det‖)
            atTop (nhds (amoebaPotentialReal H E))) ∧
        (∃ μ_lim : Measure ℂ,
          IsProbabilityMeasure μ_lim ∧
          IsDistributionalLaplacianPotential b (amoebaPotentialReal H) μ_lim ∧
          ∀ᵐ sample ∂Pmeas, WeaklyConvergesTo (fun L => empiricalSpectralMeasure (X L sample)) μ_lim) := by
  refine ⟨r0, ?_⟩
  intro M_end hM H hH isBulk K _hK activePairs hactive_mode ε hε_pos hε_mode hAmp Ω _ Pmeas _ ξ hdis X
  set K_eff : ℕ := max K M_end
  obtain ⟨⟨c1, _, hc1_pos, _, hvol_ev⟩, hfolner⟩ := intervalCells_volume_and_folner a0 b0 cl cr hab
  have hN_pos : ∀ᶠ L : ℕ in atTop, 1 ≤ (intervalCells a0 b0 cl cr L).card := by
    filter_upwards [hvol_ev, eventually_ge_atTop (Nat.ceil c1⁻¹ + 1)] with L hL hLb
    have h1 : c1⁻¹ ≤ (L : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil c1⁻¹ ≤ L))
    have h2 : (1 : ℝ) ≤ c1 * (L : ℝ) := by
      have := mul_le_mul_of_nonneg_left h1 hc1_pos.le; rwa [mul_inv_cancel₀ hc1_pos.ne'] at this
    exact_mod_cast h2.trans hL.1
  have hactive_range : ∀ L p, p ∈ activePairs L →
      p.1.1 ∈ intervalCells a0 b0 cl cr L ∧ p.2.1 ∈ intervalCells a0 b0 cl cr L ∧ maxDistInt p.1.1 p.2.1 ≤ K_eff := by
    intro L p hp
    cases isBulk
    · simp only [Bool.false_eq_true, ↓reduceIte] at hactive_mode
      rw [hactive_mode L] at hp
      have h1 := (endPairs1D_mem_and_range a0 b0 cl cr b L M_end).1 p hp
      exact ⟨h1.1, h1.2.1, h1.2.2.trans (le_max_right K M_end)⟩
    · simp only [↓reduceIte] at hactive_mode
      have h1 := (hactive_mode L).2 hp
      simp only [activeOrbitalPairs, Finset.mem_filter, Finset.mem_product] at h1
      exact ⟨h1.1.1.1, h1.1.2.1, h1.2.trans (le_max_left K M_end)⟩
  -- 1. Every fixed energy E : ℂ (EReal dichotomy)
  have hEveryE : ∀ E : ℂ, ∀ᵐ sample ∂Pmeas,
      Tendsto (fun L : ℕ =>
        (((intervalCells a0 b0 cl cr L).card : ℝ)⁻¹ : EReal) *
          logAbsDetEReal (X L sample - E • (1 : Matrix _ _ ℂ)).det)
        atTop (nhds (amoebaPotentialEReal H E)) := by
    intro E
    obtain ⟨S, c, hc_ne, _, _, hexp⟩ := charPolySymbol_laurent_expansion H E
    by_cases hcase : S.Nonempty ∧ (0 : Fin 1 → ℝ) ∈ convexHull ℝ ((S.image siteToReal : Finset (Fin 1 → ℝ)) : Set (Fin 1 → ℝ))
    · have hreal := fixed_energy_as_convergence_1D_convexHull b r0 a0 b0 cl cr hb hr0 hab M_end hM H hH
        isBulk K activePairs hactive_mode ε hε_pos hε_mode hAmp Pmeas ξ hdis E S c hcase.1 hc_ne hexp hcase.2
      rw [amoebaPotentialEReal_eq_coe_of_convexHull H E S c hcase.1 hc_ne hexp hcase.2]
      filter_upwards [hreal] with sample ⟨hnz, htend⟩
      exact tendsto_ereal_of_tendsto_real (fun L => (intervalCells a0 b0 cl cr L).card)
        (fun L => (X L sample - E • (1 : Matrix _ _ ℂ)).det) (amoebaPotentialReal H E) hnz htend
    · have hbot_case : S = ∅ ∨ (0 : Fin 1 → ℝ) ∉ convexHull ℝ ((S.image siteToReal : Finset (Fin 1 → ℝ)) : Set (Fin 1 → ℝ)) := by
        by_cases hSe : S = ∅
        · exact Or.inl hSe
        · exact Or.inr fun h0 => hcase ⟨Finset.nonempty_iff_ne_empty.mpr hSe, h0⟩
      rcases hdis with ⟨B0, _, _, hB0, _, _, _, _, hbound, _⟩
      have hpert_small :
          if isBulk then Tendsto (fun L => ε L * B0) atTop (nhds 0)
          else (∃ C : ℝ, ∀ L, ε L ≤ C) ∧
            Tendsto (fun L =>
              ((((activePairs L).image (fun p => p.1.1) ∪ (activePairs L).image (fun p => p.2.1)).card : ℝ) /
                ((intervalCells a0 b0 cl cr L).card : ℝ)) * (1 + Real.log (1 + B0))) atTop (nhds 0) := by
        cases isBulk
        · simp only [Bool.false_eq_true, ↓reduceIte] at hε_mode hactive_mode ⊢
          refine ⟨hε_mode, ?_⟩
          have hconst_tend : Tendsto (fun L : ℕ => ((2 * M_end : ℝ) * (1 + Real.log (1 + B0)) / c1) * (L : ℝ)⁻¹)
              atTop (nhds 0) := by
            simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul
              ((2 * M_end : ℝ) * (1 + Real.log (1 + B0)) / c1)
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hconst_tend
            (Eventually.of_forall fun L => by
              have : 0 ≤ Real.log (1 + B0) := Real.log_nonneg (by linarith)
              positivity) ?_
          filter_upwards [hvol_ev, eventually_ge_atTop 1] with L hL hL1
          have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL1
          have hcard_sites : ((((activePairs L).image (fun p => p.1.1) ∪ (activePairs L).image (fun p => p.2.1)).card : ℝ)) ≤
              (2 * M_end : ℝ) := by
            rw [hactive_mode L]; exact_mod_cast (endPairs1D_mem_and_range a0 b0 cl cr b L M_end).2
          have hlog_nn : 0 ≤ 1 + Real.log (1 + B0) := by have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + B0); linarith
          have hdiv := div_le_div₀ (by positivity) hcard_sites (mul_pos hc1_pos hLpos) hL.1
          have hmul := mul_le_mul_of_nonneg_right hdiv hlog_nn
          have hrhs : (2 * M_end : ℝ) / (c1 * (L : ℝ)) * (1 + Real.log (1 + B0)) =
              (2 * M_end : ℝ) * (1 + Real.log (1 + B0)) / c1 * (L : ℝ)⁻¹ := by ring
          linarith
        · simp only [↓reduceIte] at hε_mode ⊢
          simpa using hε_mode.mul_const B0
      refine Eventually.of_forall fun sample => ?_
      exact tendsto_neg_infty_of_empty_or_not_convexHull (d := 1) le_rfl hb H E K_eff S c hc_ne hexp hbot_case
        (intervalCells a0 b0 cl cr) hN_pos hfolner activePairs hactive_range isBulk ε (fun _ => B0)
        hε_pos (fun _ => hB0) hpert_small (fun L e => ξ L e sample)
        (Eventually.of_forall fun L e he => hbound L e he sample)
  -- 2. Planar-a.e. E real convergence via Fubini
  have hFixedReal : ∀ E : ℂ, constCoeffCharPoly H E ≠ 0 →
      ∀ᵐ sample ∂Pmeas,
        Tendsto (fun L : ℕ =>
          ((intervalCells a0 b0 cl cr L).card : ℝ)⁻¹ * Real.log ‖(X L sample - E • (1 : Matrix _ _ ℂ)).det‖)
          atTop (nhds (amoebaPotentialReal H E)) := by
    intro E hE
    obtain ⟨S, c, hc_ne, hc_out, hc0, hexp⟩ := charPolySymbol_laurent_expansion H E
    have h0S : (0 : Fin 1 → ℤ) ∈ S := by
      by_contra hnot; exact hE (hc0 ▸ hc_out 0 hnot)
    have hS : S.Nonempty := ⟨0, h0S⟩
    have hzero : (0 : Fin 1 → ℝ) ∈ convexHull ℝ ((S.image siteToReal : Finset (Fin 1 → ℝ)) : Set (Fin 1 → ℝ)) := by
      apply subset_convexHull
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨0, h0S, ?_⟩)
      ext j; simp [siteToReal]
    filter_upwards [fixed_energy_as_convergence_1D_convexHull b r0 a0 b0 cl cr hb hr0 hab M_end hM H hH
      isBulk K activePairs hactive_mode ε hε_pos hε_mode hAmp Pmeas ξ hdis E S c hS hc_ne hexp hzero] with sample hs
    exact hs.2
  have hPlanar : ∀ᵐ sample ∂Pmeas, ∀ᵐ E : ℂ ∂(volume : Measure ℂ),
      Tendsto (fun L : ℕ =>
        ((intervalCells a0 b0 cl cr L).card : ℝ)⁻¹ * Real.log ‖(X L sample - E • (1 : Matrix _ _ ℂ)).det‖)
        atTop (nhds (amoebaPotentialReal H E)) := by
    have hae_E : ∀ᵐ E : ℂ ∂(volume : Measure ℂ), constCoeffCharPoly H E ≠ 0 := by
      have hmeas0 : (volume : Measure ℂ) {E : ℂ | constCoeffCharPoly H E = 0} = 0 :=
        (constCoeffCharPoly_zeros_finite H).measure_zero volume
      exact ae_iff.mpr (by simpa using hmeas0)
    have hX_meas : ∀ L i j, Measurable (fun sample => X L sample i j) := by
      intro L i j
      rcases hdis with ⟨_, _, _, _, _, _, hmeas, _, _, _⟩
      unfold X perturbedMatrix; simp only [Matrix.of_apply]
      by_cases hmem : ((i.1.1, i.2), (j.1.1, j.2)) ∈ activePairs L
      · simp only [hmem, ↓reduceIte]; exact measurable_const.add (measurable_const.mul (hmeas L _ hmem))
      · simp only [hmem, ↓reduceIte, add_zero]; exact measurable_const
    refine fubini_fixedE_to_ae_omega_ae_E Pmeas (fun L => (intervalCells a0 b0 cl cr L).card) X hX_meas
      (amoebaPotentialReal H) (measurable_amoebaPotentialReal H) ?_
    filter_upwards [hae_E] with E hE
    exact hFixedReal E hE
  refine ⟨hEveryE, hPlanar, ?_⟩
  -- 3. Weak spectral law and distributional Laplacian limit μ_lim
  rcases hdis with ⟨B0, _, _, hB0, _, _, _, _, hbound, _⟩
  have hε_bdd : ∃ C_ε : ℝ, 0 ≤ C_ε ∧ ∀ L : ℕ, ε L ≤ C_ε := by
    cases isBulk
    · rcases hε_mode with ⟨C, hC⟩
      exact ⟨max 0 C, le_max_left _ _, fun L => (hC L).trans (le_max_right _ _)⟩
    · rcases hε_mode.bddAbove_range with ⟨C, hC⟩
      exact ⟨max 0 C, le_max_left _ _, fun L => (hC ⟨L, rfl⟩).trans (le_max_right _ _)⟩
  rcases hε_bdd with ⟨C_ε, hCε_nn, hCε⟩
  obtain ⟨R_spec, _, hR_bound⟩ := perturbedMatrix_eigenvalue_bound H K_eff B0 C_ε (by linarith) hCε_nn
  have hmoment : ∀ sample : Ω, ∃ C2 : ℝ, ∀ᶠ L : ℕ in atTop,
      ((b * (intervalCells a0 b0 cl cr L).card : ℕ) : ℝ)⁻¹ *
        ((X L sample).charpoly.roots.map (fun z : ℂ => ‖z‖ ^ 2)).sum ≤ C2 := by
    intro sample
    refine ⟨R_spec ^ 2, ?_⟩
    filter_upwards [hN_pos] with L hNL
    have hroots_le : ∀ z ∈ (X L sample).charpoly.roots, ‖z‖ ^ 2 ≤ R_spec ^ 2 := fun z hz =>
      pow_le_pow_left₀ (norm_nonneg z) (hR_bound (intervalCells a0 b0 cl cr L) (activePairs L) (ε L)
        (fun e => ξ L e sample) (fun p hp => (hactive_range L p hp).2.2) (hε_pos L).le (hCε L)
        (fun p hp => hbound L p hp sample) z hz) 2
    have hsum_le : ((X L sample).charpoly.roots.map (fun z : ℂ => ‖z‖ ^ 2)).sum ≤
        ((X L sample).charpoly.roots.card : ℝ) * R_spec ^ 2 := by
      have hgen : ∀ (m : Multiset ℂ), (∀ z ∈ m, ‖z‖ ^ 2 ≤ R_spec ^ 2) →
          (m.map (fun z : ℂ => ‖z‖ ^ 2)).sum ≤ (m.card : ℝ) * R_spec ^ 2 := by
        intro m
        induction m using Multiset.induction_on with
        | empty => intro _; simp
        | cons a s ih =>
          intro hm
          simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
          have ha := hm a (Multiset.mem_cons_self a s)
          have hs := ih (fun z hz => hm z (Multiset.mem_cons_of_mem hz))
          linarith
      exact hgen _ hroots_le
    have hcard_le : (X L sample).charpoly.roots.card ≤ b * (intervalCells a0 b0 cl cr L).card := by
      have hdeg := Polynomial.card_roots' (X L sample).charpoly
      have hcp_deg : (X L sample).charpoly.natDegree = Fintype.card (Orbital (intervalCells a0 b0 cl cr L) b) :=
        Matrix.charpoly_natDegree_eq_dim (X L sample)
      have hdim : Fintype.card (Orbital (intervalCells a0 b0 cl cr L) b) = b * (intervalCells a0 b0 cl cr L).card := by
        simp [Orbital, mul_comm]
      omega
    have hpos_bN : (0 : ℝ) < ((b * (intervalCells a0 b0 cl cr L).card : ℕ) : ℝ) := by
      have : 0 < b * (intervalCells a0 b0 cl cr L).card := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this
    rw [inv_mul_le_iff₀ hpos_bN]
    have hcard_cast : ((X L sample).charpoly.roots.card : ℝ) ≤ ((b * (intervalCells a0 b0 cl cr L).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr hcard_le
    nlinarith [sq_nonneg R_spec]
  have hne : ∃ sample0 : Ω, ∀ᵐ E : ℂ ∂(volume : Measure ℂ),
      Tendsto (fun L : ℕ =>
        ((intervalCells a0 b0 cl cr L).card : ℝ)⁻¹ * Real.log ‖(X L sample0 - E • (1 : Matrix _ _ ℂ)).det‖)
        atTop (nhds (amoebaPotentialReal H E)) := by
    by_contra hall
    have hsub : (Set.univ : Set Ω) ⊆ {sample | ¬ ∀ᵐ E : ℂ ∂(volume : Measure ℂ),
        Tendsto (fun L : ℕ =>
          ((intervalCells a0 b0 cl cr L).card : ℝ)⁻¹ * Real.log ‖(X L sample - E • (1 : Matrix _ _ ℂ)).det‖)
          atTop (nhds (amoebaPotentialReal H E))} := fun s _ hs => hall ⟨s, hs⟩
    have h0 : Pmeas Set.univ = 0 := le_antisymm ((measure_mono hsub).trans (ae_iff.mp hPlanar).le) bot_le
    rw [measure_univ] at h0; exact one_ne_zero h0
  obtain ⟨sample0, hsample0⟩ := hne
  have hcard : ∀ L, Fintype.card (Orbital (intervalCells a0 b0 cl cr L) b) = b * (intervalCells a0 b0 cl cr L).card := by
    intro L; simp [Orbital, mul_comm]
  obtain ⟨μ_lim, hμ_prob, hμ_lap, _⟩ :=
    deterministic_potential_to_weak_spectral_law hb (fun L => (intervalCells a0 b0 cl cr L).card) hcard hN_pos
      (fun L => X L sample0) (amoebaPotentialReal H) (measurable_amoebaPotentialReal H)
      (hmoment sample0) hsample0
  refine ⟨μ_lim, hμ_prob, hμ_lap, ?_⟩
  filter_upwards [hPlanar] with sample hsample
  obtain ⟨μ_s, hμs_prob, hμs_lap, hμs_weak⟩ :=
    deterministic_potential_to_weak_spectral_law hb (fun L => (intervalCells a0 b0 cl cr L).card) hcard hN_pos
      (fun L => X L sample) (amoebaPotentialReal H) (measurable_amoebaPotentialReal H)
      (hmoment sample) hsample
  have heq : μ_s = μ_lim :=
    @unique_measure_of_distributionalLaplacian b (amoebaPotentialReal H) μ_s μ_lim hμs_prob hμ_prob
      hμs_lap hμ_lap
  rwa [← heq]

end AmoebaRonkin.Pipeline.WP10b_Cor92
end
