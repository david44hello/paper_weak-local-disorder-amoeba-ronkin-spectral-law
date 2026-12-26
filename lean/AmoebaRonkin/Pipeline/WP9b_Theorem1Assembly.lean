/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Mathlib.Probability.BorelCantelli
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecificLimits.Normed
public import AmoebaRonkin.Defs.Model
public import AmoebaRonkin.Paper.Statements
public import AmoebaRonkin.Foundations.WeylSingularValues
public import AmoebaRonkin.Pipeline.WP1_Ronkin
public import AmoebaRonkin.Pipeline.WP3_LocalVolume
public import AmoebaRonkin.Pipeline.WP4_TorusCutting
public import AmoebaRonkin.Pipeline.WP5_MeanCharge
public import AmoebaRonkin.Pipeline.WP7_CollarMatching
public import AmoebaRonkin.Pipeline.WP8a_EntrywiseAndRotation
public import AmoebaRonkin.Pipeline.WP8b_UpperBoundAndMatching
public import AmoebaRonkin.Pipeline.WP9a_DistributionalWeakConv

/-! # WP9b: Theorem 1 Assembly

Assembles `WP1_Ronkin`, `WP3_LocalVolume`, `WP4_TorusCutting`, `WP5_MeanCharge`,
`WP7_CollarMatching`, `WP8a_EntrywiseAndRotation`, `WP8b_UpperBoundAndMatching`, and
`WP9a_DistributionalWeakConv` into a complete proof of
`thm_1_universal_amoeba_ronkin_spectral_law` (Theorem 1), plus the helper lemmas
for fixed-energy upper/lower bounds shared with Corollary 9.1. -/

@[expose] public section
noncomputable section

namespace AmoebaRonkin.Pipeline.WP9b_Theorem1Assembly

open Matrix Finset Filter MeasureTheory ProbabilityTheory BigOperators
open scoped Topology ENNReal InnerProductSpace
open AmoebaRonkin.Foundations.WeylSingularValues
open AmoebaRonkin.Pipeline.WP1_Ronkin
open AmoebaRonkin.Pipeline.WP3_LocalVolume
open AmoebaRonkin.Pipeline.WP4_TorusCutting
open AmoebaRonkin.Pipeline.WP5_MeanCharge
open AmoebaRonkin.Pipeline.WP7_CollarMatching
open AmoebaRonkin.Pipeline.WP8a_EntrywiseAndRotation
open AmoebaRonkin.Pipeline.WP8b_UpperBoundAndMatching
open AmoebaRonkin.Pipeline.WP9a_DistributionalWeakConv

/-- Monotonicity of `collarRangeThreshold` in `r0`: `r0₁ ≤ r0₂ → K_*(r0₁) ≤ K_*(r0₂)`. -/
lemma collarRangeThreshold_mono_r0 {d b r0₁ r0₂ : ℕ} {m M D : ℝ}
    (_hm : 0 < m) (_hM : m ≤ M) (_hD : 0 ≤ D) (hr : r0₁ ≤ r0₂) :
    collarRangeThreshold d b r0₁ m M D ≤ collarRangeThreshold d b r0₂ m M D := by
  unfold collarRangeThreshold collarPortConst collarCellConst biLipConst
  set CF : ℝ := max 1 (max (3 * M + 2 * D) (3 / m + 2 * D / m ^ 2)) + 1
  have hCF_ge : 1 ≤ CF := by
    have : 1 ≤ max 1 (max (3 * M + 2 * D) (3 / m + 2 * D / m ^ 2)) := le_max_left _ _
    linarith
  have hr_cast : (r0₁ : ℝ) ≤ (r0₂ : ℝ) := Nat.cast_le.mpr hr
  have hcS_pos : 0 < ((16 * CF) ^ d)⁻¹ := by positivity
  have hCH_le :
      (b : ℝ) * (20 * CF) ^ d * (1 + CF * (r0₁ : ℝ)) ^ d ≤
      (b : ℝ) * (20 * CF) ^ d * (1 + CF * (r0₂ : ℝ)) ^ d := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) d
  have hk_le :
      Nat.ceil (100 * ((d : ℝ) + 1) * ((b : ℝ) * (20 * CF) ^ d * (1 + CF * (r0₁ : ℝ)) ^ d + 1) /
        ((16 * CF) ^ d)⁻¹) ≤
      Nat.ceil (100 * ((d : ℝ) + 1) * ((b : ℝ) * (20 * CF) ^ d * (1 + CF * (r0₂ : ℝ)) ^ d + 1) /
        ((16 * CF) ^ d)⁻¹) := by
    refine Nat.ceil_mono ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      hcS_pos.le
  refine Nat.ceil_mono ?_
  have hk_cast : ((Nat.ceil (100 * ((d : ℝ) + 1) * ((b : ℝ) * (20 * CF) ^ d *
      (1 + CF * (r0₁ : ℝ)) ^ d + 1) / ((16 * CF) ^ d)⁻¹) : ℕ) : ℝ) ≤
      ((Nat.ceil (100 * ((d : ℝ) + 1) * ((b : ℝ) * (20 * CF) ^ d *
      (1 + CF * (r0₂ : ℝ)) ^ d + 1) / ((16 * CF) ^ d)⁻¹) : ℕ) : ℝ) := Nat.cast_le.mpr hk_le
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  nlinarith

/-- Collar width ratio `w L / L → 0` for both default (`d ≥ 2`) and planar (`d = 2`) schedules. -/
lemma collarWidth_div_tendsto_zero {d : ℕ} (hd : 2 ≤ d) (w : ℕ → ℝ)
    (hw : w = defaultCollarWidth d ∨ (d = 2 ∧ w = planarCollarWidth)) :
    Tendsto (fun L : ℕ => w L / (L : ℝ)) atTop (nhds 0) := by
  rcases hw with rfl | ⟨rfl, rfl⟩
  · have ha_pos : 0 < 1 / (2 * ((d : ℝ) + 10)) := by positivity
    have hrpow : Tendsto (fun L : ℕ => (L : ℝ) ^ (-(1 / (2 * ((d : ℝ) + 10))))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop ha_pos).comp tendsto_natCast_atTop_atTop
    refine hrpow.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    unfold defaultCollarWidth
    have hsub := (Real.rpow_sub hLpos (1 - 1 / (2 * ((d : ℝ) + 10))) 1).symm
    rw [Real.rpow_one] at hsub
    rw [hsub]
    congr 1; ring
  · have ha_pos : (0 : ℝ) < 1 / 8 := by norm_num
    have hrpow : Tendsto (fun L : ℕ => (L : ℝ) ^ (-(1 / 8 : ℝ))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop ha_pos).comp tendsto_natCast_atTop_atTop
    refine hrpow.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    unfold planarCollarWidth
    have hsub := (Real.rpow_sub hLpos ((7 : ℝ) / 8) 1).symm
    rw [Real.rpow_one] at hsub
    rw [hsub]
    congr 1; ring

/-- Collar width `w L ≥ 1` eventually (in fact for all `L ≥ 1`). -/
lemma collarWidth_ge_one {d : ℕ} (w : ℕ → ℝ)
    (hw : w = defaultCollarWidth d ∨ (d = 2 ∧ w = planarCollarWidth)) :
    ∀ L : ℕ, 1 ≤ L → 1 ≤ w L := by
  intro L hL
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := Nat.one_le_cast.mpr hL
  rcases hw with rfl | ⟨rfl, rfl⟩
  · unfold defaultCollarWidth
    refine Real.one_le_rpow hL1 ?_
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hden : (1 : ℝ) ≤ 2 * ((d : ℝ) + 10) := by linarith
    have : 1 / (2 * ((d : ℝ) + 10)) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact hden
    linarith
  · unfold planarCollarWidth
    exact Real.one_le_rpow hL1 (by norm_num)

/-- Følner boundary decay for `latticeCells P L` (follows from `radial_bijection_bilipschitz`
and the volume/collar tube bounds of `WP3_LocalVolume`). -/
lemma latticeCells_folner {d : ℕ} (hd : 2 ≤ d) (P : RadialProfile d) (r : ℕ) :
    Tendsto (fun L : ℕ =>
      (((latticeCells P L).filter fun x =>
          ∃ δ ∈ Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(r : ℤ)) (r : ℤ)),
            x + δ ∉ latticeCells P L).card : ℝ) / ((latticeCells P L).card : ℝ))
      atTop (nhds 0) := by
  let w := defaultCollarWidth d
  have hw : w = defaultCollarWidth d ∨ (d = 2 ∧ w = planarCollarWidth) := Or.inl rfl
  obtain ⟨⟨c1, _, hc1_pos, _, hc1_ev⟩, ⟨C_B, hCB_pos, hCB_ev⟩, _, _⟩ :=
    latticeCells_volume_and_collar_bounds hd (max 1 r) (le_max_left 1 r) P w hw
  have hw_ratio : Tendsto (fun L : ℕ => C_B * (w L / (L : ℝ)) / c1) atTop (nhds 0) := by
    simpa using ((collarWidth_div_tendsto_zero hd w hw).const_mul C_B).div_const c1
  refine squeeze_zero' ?_ ?_ hw_ratio
  · filter_upwards with L; positivity
  · filter_upwards [hc1_ev, hCB_ev, eventually_gt_atTop 0] with L hL hB hLpos
    have hsub :
        ((latticeCells P L).filter fun x =>
          ∃ δ ∈ Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(r : ℤ)) (r : ℤ)),
            x + δ ∉ latticeCells P L) ⊆
        collarCells P (max 1 r) w L := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rcases hx with ⟨hxΛ, δ, hδ, hxδ⟩
      unfold collarCells
      rw [Finset.mem_filter]
      refine ⟨hxΛ, ?_⟩
      by_cases hxA : x ∈ coreCells P w L
      · right
        refine ⟨δ, ?_, ?_⟩
        · rw [Fintype.mem_piFinset] at hδ ⊢
          intro i
          have hi := Finset.mem_Icc.mp (hδ i)
          rw [Finset.mem_Icc]
          have hr_le : (r : ℤ) ≤ (2 * max 1 r : ℕ) := by omega
          exact ⟨by omega, by omega⟩
        · intro hmem
          exact hxδ (Finset.mem_filter.mp hmem).1
      · left; exact hxA
    have hcard_le : (((latticeCells P L).filter fun x =>
          ∃ δ ∈ Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(r : ℤ)) (r : ℤ)),
            x + δ ∉ latticeCells P L).card : ℝ) ≤ C_B * w L * (L : ℝ) ^ (d - 1) :=
      (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hB
    have hLposR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hLpos
    have hden_pos : 0 < c1 * (L : ℝ) ^ d := mul_pos hc1_pos (pow_pos hLposR d)
    have hLd : (L : ℝ) ^ d = (L : ℝ) * (L : ℝ) ^ (d - 1) := by
      have hd1 : d = (d - 1) + 1 := by omega
      conv_lhs => rw [hd1, pow_succ']
    have hw_nn : 0 ≤ w L := by unfold w defaultCollarWidth; positivity
    calc
      (((latticeCells P L).filter _).card : ℝ) / ((latticeCells P L).card : ℝ)
          ≤ (C_B * w L * (L : ℝ) ^ (d - 1)) / (c1 * (L : ℝ) ^ d) :=
            div_le_div₀ (by positivity) hcard_le hden_pos hL.1
      _ = C_B * (w L / (L : ℝ)) / c1 := by
            rw [hLd]
            have h1 : (L : ℝ) ^ (d - 1) ≠ 0 := (pow_pos hLposR (d - 1)).ne'
            have h2 : (L : ℝ) ≠ 0 := hLposR.ne'
            have h3 : c1 ≠ 0 := hc1_pos.ne'
            field_simp [h1, h2, h3]

private def monotoneMajorant (N0 : ℕ → ℕ) : ℕ → ℕ
  | 0 => N0 0
  | k + 1 => max (monotoneMajorant N0 k + 1) (N0 (k + 1))

/-- Diagonal extraction helper for arbitrary predicates `P L err`: if for every `k : ℕ`,
eventually `P L ((k + 1)⁻¹)` holds, then there exists `err → 0` with `P L (err L)` eventually. -/
lemma exists_vanishing_error_prop (P : ℕ → ℝ → Prop)
    (h : ∀ k : ℕ, ∀ᶠ L : ℕ in atTop, P L (((k + 1 : ℕ) : ℝ)⁻¹)) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (nhds 0) ∧
      ∀ᶠ L : ℕ in atTop, P L (err L) := by
  choose N0 hN0 using fun k : ℕ => Filter.eventually_atTop.mp (h k)
  let M : ℕ → ℕ := monotoneMajorant N0
  have hM_mono : StrictMono M := strictMono_nat_of_lt_succ fun k => by
    change monotoneMajorant N0 k < max (monotoneMajorant N0 k + 1) (N0 (k + 1))
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hM_ge : ∀ k : ℕ, N0 k ≤ M k := by
    intro k
    cases k with
    | zero => exact le_rfl
    | succ m =>
      change N0 (m + 1) ≤ max (monotoneMajorant N0 m + 1) (N0 (m + 1))
      exact le_max_right _ _
  let S : ℕ → Finset ℕ := fun L => (Finset.range (L + 1)).filter (fun k : ℕ => M k ≤ L)
  let kOf : ℕ → ℕ := fun L => (S L).card
  have hkOf_tend : Tendsto kOf atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro K
    refine ⟨M K, fun L hL => ?_⟩
    have hsub : Finset.range (K + 1) ⊆ S L := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_filter, Finset.mem_range]
      have hMk : M k ≤ M K := hM_mono.monotone (Nat.le_of_lt_succ hk)
      have hk_le_M : k ≤ M k := hM_mono.id_le k
      exact ⟨by omega, hMk.trans hL⟩
    have hcard : (Finset.range (K + 1)).card ≤ (S L).card := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    change K ≤ (S L).card
    omega
  let err : ℕ → ℝ := fun L => if kOf L = 0 then 1 else ((kOf L : ℕ) : ℝ)⁻¹
  refine ⟨err, ?_, ?_⟩
  · have hinv : Tendsto (fun L : ℕ => ((kOf L : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hkOf_tend)
    refine hinv.congr' ?_
    filter_upwards [hkOf_tend.eventually_gt_atTop 0] with L hL
    simp [err, Nat.ne_of_gt hL]
  · filter_upwards [eventually_ge_atTop (M 0)] with L hL
    have h0_mem : 0 ∈ S L := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.succ_pos L, hL⟩
    have hk_pos : 0 < kOf L := Finset.card_pos.mpr ⟨0, h0_mem⟩
    have hmem_pred : kOf L - 1 ∈ S L := by
      by_contra hnot
      have hM_gt : L < M (kOf L - 1) := by
        by_contra hle
        push Not at hle
        have hlt : kOf L - 1 < L + 1 := by
          have : kOf L ≤ (Finset.range (L + 1)).card := Finset.card_filter_le _ _
          rw [Finset.card_range] at this
          omega
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hle⟩)
      have hsub : S L ⊆ Finset.range (kOf L - 1) := by
        intro k hk
        rw [Finset.mem_filter] at hk
        rw [Finset.mem_range]
        by_contra hge
        push Not at hge
        have := hM_mono.monotone hge
        omega
      have hc : (S L).card ≤ (Finset.range (kOf L - 1)).card := Finset.card_le_card hsub
      rw [Finset.card_range] at hc
      change kOf L ≤ kOf L - 1 at hc
      omega
    have hML : M (kOf L - 1) ≤ L := (Finset.mem_filter.mp hmem_pred).2
    have hgoal := hN0 (kOf L - 1) L ((hM_ge (kOf L - 1)).trans hML)
    have herr_eq : err L = (((kOf L - 1) + 1 : ℕ) : ℝ)⁻¹ := by
      simp only [err, Nat.ne_of_gt hk_pos, ↓reduceIte, Nat.sub_add_cancel hk_pos]
    rwa [herr_eq]

private lemma clipLog_eq_log_max (Q x : ℝ) :
    clipLog Q x = Real.log (max (Real.exp (-Q)) x) := by
  unfold clipLog
  by_cases hx : x ≤ 0
  · have hlt : x ≤ Real.exp (-Q) := hx.trans (Real.exp_pos _).le
    simp only [hx, ↓reduceIte, max_eq_left hlt, Real.log_exp]
  · push Not at hx
    simp only [not_le_of_gt hx, ↓reduceIte]
    by_cases hcmp : Real.exp (-Q) ≤ x
    · rw [max_eq_right hcmp, max_eq_right]
      have := Real.log_le_log (Real.exp_pos _) hcmp
      rwa [Real.log_exp] at this
    · push Not at hcmp
      rw [max_eq_left hcmp.le, Real.log_exp, max_eq_left]
      have := Real.log_le_log hx hcmp.le
      rwa [Real.log_exp] at this

private lemma continuous_clipLog (Q : ℝ) : Continuous (clipLog Q) := by
  have heq : clipLog Q = fun x => Real.log (max (Real.exp (-Q)) x) :=
    funext (clipLog_eq_log_max Q)
  rw [heq]
  refine Continuous.log (continuous_const.max continuous_id) fun x => ?_
  exact ne_of_gt (lt_of_lt_of_le (Real.exp_pos (-Q)) (le_max_left _ _))

private lemma toEuclideanLin_norm_le_sum {b : ℕ} (Z : Matrix (Fin b) (Fin b) ℂ)
    (x : EuclideanSpace ℂ (Fin b)) :
    ‖Matrix.toEuclideanLin Z x‖ ≤ (∑ α : Fin b, ∑ β : Fin b, ‖Z α β‖) * ‖x‖ := by
  have hx_coord : ∀ β : Fin b, ‖x.ofLp β‖ ≤ ‖x‖ := fun β => PiLp.norm_apply_le x β
  have hcoord : ∀ α : Fin b, ‖(Matrix.toEuclideanLin Z x).ofLp α‖ ≤
      (∑ β : Fin b, ‖Z α β‖) * ‖x‖ := fun α => by
    change ‖∑ β : Fin b, Z α β * x.ofLp β‖ ≤ (∑ β : Fin b, ‖Z α β‖) * ‖x‖
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hx_coord β) (norm_nonneg _)
  have hsum_sq : ‖Matrix.toEuclideanLin Z x‖ ≤ ∑ α : Fin b, ‖(Matrix.toEuclideanLin Z x).ofLp α‖ := by
    rw [EuclideanSpace.norm_eq]
    have hsq : ∑ α : Fin b, ‖(Matrix.toEuclideanLin Z x).ofLp α‖ ^ 2 ≤
        (∑ α : Fin b, ‖(Matrix.toEuclideanLin Z x).ofLp α‖) ^ 2 := by
      have hnn : ∀ α : Fin b, 0 ≤ ‖(Matrix.toEuclideanLin Z x).ofLp α‖ := fun _ => norm_nonneg _
      calc
        ∑ α : Fin b, ‖(Matrix.toEuclideanLin Z x).ofLp α‖ ^ 2
            ≤ ∑ α : Fin b, ‖(Matrix.toEuclideanLin Z x).ofLp α‖ *
                (∑ β : Fin b, ‖(Matrix.toEuclideanLin Z x).ofLp β‖) :=
              Finset.sum_le_sum fun α _ => by
                rw [sq]
                exact mul_le_mul_of_nonneg_left
                  (Finset.single_le_sum (fun β _ => hnn β) (Finset.mem_univ α)) (hnn α)
        _ = (∑ α : Fin b, ‖(Matrix.toEuclideanLin Z x).ofLp α‖) ^ 2 := by rw [← Finset.sum_mul, sq]
    exact (Real.sqrt_le_sqrt hsq).trans_eq
      (Real.sqrt_sq (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  calc
    ‖Matrix.toEuclideanLin Z x‖
        ≤ ∑ α : Fin b, ‖(Matrix.toEuclideanLin Z x).ofLp α‖ := hsum_sq
    _ ≤ ∑ α : Fin b, (∑ β : Fin b, ‖Z α β‖) * ‖x‖ := Finset.sum_le_sum fun α _ => hcoord α
    _ = (∑ α : Fin b, ∑ β : Fin b, ‖Z α β‖) * ‖x‖ := (Finset.sum_mul _ _ _).symm

private lemma singularValues_sub_le_entrySum_one_side {b : ℕ}
    (A B : Matrix (Fin b) (Fin b) ℂ) (i : ℕ) :
    (Matrix.toEuclideanLin A).singularValues i ≤
      (Matrix.toEuclideanLin B).singularValues i + ∑ α : Fin b, ∑ β : Fin b, ‖(A - B) α β‖ := by
  let TA := Matrix.toEuclideanLin A
  let TB := Matrix.toEuclideanLin B
  have hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin b)) = b := by simp [finrank_euclideanSpace]
  by_cases hi : b ≤ i
  · rw [TA.singularValues_of_finrank_le (by omega)]
    exact add_nonneg (TB.singularValues_nonneg i)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
  push Not at hi
  let eB := TB.isSymmetric_adjoint_comp_self.eigenvectorBasis hn
  let S_B : Finset (Fin b) := Finset.univ.filter fun j : Fin b => j.1 < i
  let W0 : Submodule ℂ (EuclideanSpace ℂ (Fin b)) :=
    Submodule.span ℂ (Set.range (fun j : {j : Fin b // j ∈ S_B} => eB j.1))
  let W : Submodule ℂ (EuclideanSpace ℂ (Fin b)) := W0ᗮ
  have hW0_dim : Module.finrank ℂ W0 ≤ i := by
    have hlinB : LinearIndependent ℂ (fun j : {j : Fin b // j ∈ S_B} => eB j.1) :=
      eB.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
    rw [finrank_span_eq_card hlinB, Fintype.card_coe]
    have hsub : S_B.image Fin.val ⊆ Finset.range i := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    calc
      S_B.card = (S_B.image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ (Finset.range i).card := Finset.card_le_card hsub
      _ = i := Finset.card_range i
  have hW_dim : b - i ≤ Module.finrank ℂ W := by
    have horth := Submodule.finrank_add_finrank_orthogonal W0
    change b - i ≤ Module.finrank ℂ W0ᗮ
    omega
  let eA := TA.isSymmetric_adjoint_comp_self.eigenvectorBasis hn
  let S_A : Finset (Fin b) := Finset.univ.filter fun j : Fin b => j.1 ≤ i
  let U : Submodule ℂ (EuclideanSpace ℂ (Fin b)) := Submodule.span ℂ (eA '' (S_A : Set (Fin b)))
  have hU_dim : i + 1 ≤ Module.finrank ℂ U := by
    have hlinA : LinearIndependent ℂ (fun j : {j : Fin b // j ∈ S_A} => eA j.1) :=
      eA.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
    have hspan_eq : Submodule.span ℂ (Set.range (fun j : {j : Fin b // j ∈ S_A} => eA j.1)) = U := by
      congr 1; ext x; simp
    rw [← hspan_eq, finrank_span_eq_card hlinA, Fintype.card_coe]
    have himg : S_A.image Fin.val = Finset.range (i + 1) := by
      ext a
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range, S_A]
      constructor
      · rintro ⟨j, hj, rfl⟩; omega
      · intro ha; exact ⟨⟨a, by omega⟩, by simp; omega, rfl⟩
    rw [← Finset.card_image_of_injective S_A Fin.val_injective, himg, Finset.card_range]
  have hUW_dim : 1 ≤ Module.finrank ℂ (U ⊓ W : Submodule ℂ (EuclideanSpace ℂ (Fin b))) := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq U W
    have hle : Module.finrank ℂ (U ⊔ W : Submodule ℂ (EuclideanSpace ℂ (Fin b))) ≤ b :=
      (Submodule.finrank_le _).trans_eq hn
    omega
  have hne_bot : (U ⊓ W : Submodule ℂ (EuclideanSpace ℂ (Fin b))) ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hUW_dim; omega
  obtain ⟨x, ⟨hxU, hxW⟩, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hnorm_sq : ∀ (T : EuclideanSpace ℂ (Fin b) →ₗ[ℂ] EuclideanSpace ℂ (Fin b))
      (y : EuclideanSpace ℂ (Fin b)),
      let eb := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn
      ‖T y‖ ^ 2 = ∑ j : Fin b, (T.singularValues j ^ 2) * ‖⟪eb j, y⟫_ℂ‖ ^ 2 := by
    intro T y eb
    have hy_repr : y = ∑ j : Fin b, ⟪eb j, y⟫_ℂ • eb j := (eb.sum_repr' y).symm
    have hnorm_inner : ((‖T y‖ ^ 2 : ℝ) : ℂ) = ⟪y, (LinearMap.adjoint T ∘ₗ T) y⟫_ℂ := by
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]; simp
    have hTy : (LinearMap.adjoint T ∘ₗ T) y =
        ∑ j : Fin b, (⟪eb j, y⟫_ℂ * ((T.singularValues j ^ 2 : ℝ) : ℂ)) • eb j := by
      conv_lhs => rw [hy_repr]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul]
      change ⟪eb j, y⟫_ℂ • ((LinearMap.adjoint T ∘ₗ T) (T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn j)) = _
      rw [T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis hn j, ← T.sq_singularValues_fin hn j,
        smul_smul]
      rfl
    have hinner : ⟪y, (LinearMap.adjoint T ∘ₗ T) y⟫_ℂ =
        ((∑ j : Fin b, (T.singularValues j ^ 2) * ‖⟪eb j, y⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [hTy, inner_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_right, ← inner_conj_symm y (eb j)]
      have hmul : ⟪eb j, y⟫_ℂ * starRingEnd ℂ ⟪eb j, y⟫_ℂ = ((‖⟪eb j, y⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc
        ⟪eb j, y⟫_ℂ * ((T.singularValues j ^ 2 : ℝ) : ℂ) * starRingEnd ℂ ⟪eb j, y⟫_ℂ
            = ((T.singularValues j ^ 2 : ℝ) : ℂ) * (⟪eb j, y⟫_ℂ * starRingEnd ℂ ⟪eb j, y⟫_ℂ) := by ring
        _ = ((T.singularValues j ^ 2 : ℝ) : ℂ) * ((‖⟪eb j, y⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by rw [hmul]
        _ = (((T.singularValues j ^ 2) * ‖⟪eb j, y⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    exact Complex.ofReal_injective (hnorm_inner.trans hinner)
  have hTA_lb : TA.singularValues i * ‖x‖ ≤ ‖TA x‖ := by
    have hsqA := hnorm_sq TA x
    dsimp only at hsqA
    have hlb : (TA.singularValues i * ‖x‖) ^ 2 ≤ ‖TA x‖ ^ 2 := by
      rw [mul_pow, hsqA]
      have hx_norm : ‖x‖ ^ 2 = ∑ j : Fin b, ‖⟪eA j, x⟫_ℂ‖ ^ 2 := by
        simpa [eA] using (eA.sum_sq_norm_inner_right x).symm
      rw [hx_norm, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      change TA.singularValues i ^ 2 * ‖⟪eA j, x⟫_ℂ‖ ^ 2 ≤ TA.singularValues j ^ 2 * ‖⟪eA j, x⟫_ℂ‖ ^ 2
      by_cases hji : j.1 ≤ i
      · exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (TA.singularValues_nonneg _) (TA.singularValues_antitone hji) 2)
          (sq_nonneg _)
      · have hinner0 : ⟪eA j, x⟫_ℂ = 0 := by
          have horth : eA j ∈ Uᗮ := by
            rw [Submodule.mem_orthogonal]
            intro y hy
            refine Submodule.span_induction ?_ (by simp)
              (fun a b _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
              (fun c a _ ha => by rw [inner_smul_left, ha, mul_zero]) hy
            rintro z ⟨k, hk, rfl⟩
            exact eA.orthonormal.2 (fun h => hji (h ▸ (Finset.mem_filter.mp hk).2))
          exact inner_eq_zero_symm.mp (Submodule.inner_right_of_mem_orthogonal hxU horth)
        simp [hinner0]
    nlinarith [TA.singularValues_nonneg i, norm_nonneg x, norm_nonneg (TA x)]
  have hTB_ub : ‖TB x‖ ≤ TB.singularValues i * ‖x‖ := by
    have hsqB := hnorm_sq TB x
    dsimp only at hsqB
    have hub : ‖TB x‖ ^ 2 ≤ (TB.singularValues i * ‖x‖) ^ 2 := by
      rw [mul_pow, hsqB]
      have hx_norm : ‖x‖ ^ 2 = ∑ j : Fin b, ‖⟪eB j, x⟫_ℂ‖ ^ 2 := by
        simpa [eB] using (eB.sum_sq_norm_inner_right x).symm
      rw [hx_norm, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      change TB.singularValues j ^ 2 * ‖⟪eB j, x⟫_ℂ‖ ^ 2 ≤ TB.singularValues i ^ 2 * ‖⟪eB j, x⟫_ℂ‖ ^ 2
      by_cases hji : j.1 < i
      · have hjW0 : eB j ∈ W0 := Submodule.subset_span
          ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩⟩, rfl⟩
        have hinner0 : ⟪eB j, x⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal hjW0 hxW
        simp [hinner0]
      · exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (TB.singularValues_nonneg _) (TB.singularValues_antitone (Nat.le_of_not_lt hji)) 2)
          (sq_nonneg _)
    nlinarith [TB.singularValues_nonneg i, norm_nonneg x, norm_nonneg (TB x),
      mul_nonneg (TB.singularValues_nonneg i) (norm_nonneg x)]
  have htri : ‖TA x‖ ≤ ‖TB x‖ + ‖Matrix.toEuclideanLin (A - B) x‖ := by
    have hsplit : TA x = TB x + Matrix.toEuclideanLin (A - B) x := by
      have : A = B + (A - B) := (add_sub_cancel B A).symm
      calc
        TA x = Matrix.toEuclideanLin (B + (A - B)) x := by rw [← this]
        _ = TB x + Matrix.toEuclideanLin (A - B) x := by rw [map_add, LinearMap.add_apply]
    rw [hsplit]
    exact norm_add_le _ _
  have hdiff := toEuclideanLin_norm_le_sum (A - B) x
  have htot : TA.singularValues i * ‖x‖ ≤
      (TB.singularValues i + ∑ α : Fin b, ∑ β : Fin b, ‖(A - B) α β‖) * ‖x‖ := by
    linarith
  exact le_of_mul_le_mul_right htot (norm_pos_iff.mpr hx_ne)

private lemma continuous_evalSymbol_singularValues {d b : ℕ} (H : Symbol d b) (E : ℂ)
    (u : Fin d → ℝ) (i : ℕ) :
    Continuous (fun θ : Fin d → ℝ =>
      (Matrix.toEuclideanLin (evalSymbolExp H u θ - E • (1 : Matrix (Fin b) (Fin b) ℂ))).singularValues i) := by
  let Z : (Fin d → ℝ) → Matrix (Fin b) (Fin b) ℂ :=
    fun θ => evalSymbolExp H u θ - E • (1 : Matrix (Fin b) (Fin b) ℂ)
  have hZ_cont : ∀ α β : Fin b, Continuous (fun θ : Fin d → ℝ => Z θ α β) := by
    intro α β
    simp only [Z, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, evalSymbolExp,
      Matrix.sum_apply, Matrix.smul_apply]
    refine Continuous.sub ?_ continuous_const
    refine continuous_finsetSum _ fun k _ => Continuous.mul ?_ continuous_const
    refine Complex.continuous_exp.comp ?_
    refine continuous_finsetSum _ fun j _ => Continuous.mul continuous_const ?_
    exact continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply j)))
  rw [Metric.continuous_iff]
  intro θ ε hε
  have hsum_cont : Continuous (fun θ' : Fin d → ℝ => ∑ α : Fin b, ∑ β : Fin b, ‖Z θ' α β - Z θ α β‖) :=
    continuous_finsetSum _ fun α _ => continuous_finsetSum _ fun β _ =>
      ((hZ_cont α β).sub continuous_const).norm
  have h0 : (∑ α : Fin b, ∑ β : Fin b, ‖Z θ α β - Z θ α β‖) = 0 := by simp
  have hmem := (Metric.continuous_iff.mp hsum_cont) θ ε hε
  rcases hmem with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, fun θ' hdist => ?_⟩
  have hlt := hball θ' hdist
  rw [h0, Real.dist_eq, sub_zero, abs_of_nonneg
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)] at hlt
  have h1 := singularValues_sub_le_entrySum_one_side (Z θ') (Z θ) i
  have h2 := singularValues_sub_le_entrySum_one_side (Z θ) (Z θ') i
  have hsym : (∑ α : Fin b, ∑ β : Fin b, ‖(Z θ - Z θ') α β‖) =
      ∑ α : Fin b, ∑ β : Fin b, ‖Z θ' α β - Z θ α β‖ := by
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    simp only [Matrix.sub_apply]
    exact norm_sub_rev _ _
  have h1' : (Matrix.toEuclideanLin (Z θ')).singularValues i -
      (Matrix.toEuclideanLin (Z θ)).singularValues i ≤
      ∑ α : Fin b, ∑ β : Fin b, ‖Z θ' α β - Z θ α β‖ := by
    simpa [Matrix.sub_apply] using sub_le_iff_le_add'.mpr h1
  have h2' : (Matrix.toEuclideanLin (Z θ)).singularValues i -
      (Matrix.toEuclideanLin (Z θ')).singularValues i ≤
      ∑ α : Fin b, ∑ β : Fin b, ‖Z θ' α β - Z θ α β‖ := by
    rw [← hsym]
    exact sub_le_iff_le_add'.mpr h2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

lemma continuous_clipLog_evalSymbol {d b : ℕ} (H : Symbol d b) (E : ℂ) (u : Fin d → ℝ) (Q' : ℝ) :
    Continuous (fun θ : Fin d → ℝ =>
      ∑ i : Fin b,
        clipLog Q' ((Matrix.toEuclideanLin (evalSymbolExp H u θ - E • (1 : Matrix (Fin b) (Fin b) ℂ))).singularValues i)) :=
  continuous_finsetSum Finset.univ fun i _ =>
    (continuous_clipLog Q').comp (continuous_evalSymbol_singularValues H E u i)

/-- Clipped singular-value sum converges to `ronkinReal H E u` as `Q' → ∞` whenever `log ‖P_E‖` is
integrable on `𝕋^d` (`0 ∈ conv(supp P_E)`). -/
lemma tendsto_clipped_singularValues_integral_to_ronkin
    {d b : ℕ} (_hb : 1 ≤ b) (H : Symbol d b) (E : ℂ) (u : Fin d → ℝ)
    (hint : Integrable (fun θ => Real.log ‖charPolySymbol H E u θ‖) (torusProbMeasure d))
    (hae_ne : ∀ᵐ θ ∂(torusProbMeasure d), charPolySymbol H E u θ ≠ 0) :
    Tendsto (fun n : ℕ =>
      ∫ θ, (∑ i : Fin b,
        clipLog ((n + 1 : ℕ) : ℝ)
          ((Matrix.toEuclideanLin (evalSymbolExp H u θ - E • (1 : Matrix (Fin b) (Fin b) ℂ))).singularValues i))
        ∂(torusProbMeasure d))
      atTop (nhds (ronkinReal H E u)) := by
  have : IsProbabilityMeasure (torusProbMeasure d) := torusProbMeasure_isProbability d
  let Z : (Fin d → ℝ) → Matrix (Fin b) (Fin b) ℂ :=
    fun θ => evalSymbolExp H u θ - E • (1 : Matrix (Fin b) (Fin b) ℂ)
  let M_u : ℝ := 1 + (b : ℝ) * ‖E‖ + ∑ k ∈ H.support,
    Real.exp (∑ j : Fin d, |(k j : ℝ) * u j|) * (∑ α : Fin b, ∑ β : Fin b, ‖H k α β‖)
  have hMu_ge : 1 ≤ M_u := by
    have hsum : 0 ≤ ∑ k ∈ H.support,
        Real.exp (∑ j : Fin d, |(k j : ℝ) * u j|) * (∑ α : Fin b, ∑ β : Fin b, ‖H k α β‖) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (Real.exp_pos _).le
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    have hbE : 0 ≤ (b : ℝ) * ‖E‖ := mul_nonneg (Nat.cast_nonneg b) (norm_nonneg E)
    linarith
  have hsv_le : ∀ (θ : Fin d → ℝ) (i : ℕ),
      (Matrix.toEuclideanLin (Z θ)).singularValues i ≤ M_u := by
    intro θ i
    have hσ_le : (Matrix.toEuclideanLin (Z θ)).singularValues i ≤
        ∑ α : Fin b, ∑ β : Fin b, ‖Z θ α β‖ := by
      have h0 := singularValues_sub_le_entrySum_one_side (Z θ) 0 i
      have hzero : (Matrix.toEuclideanLin (0 : Matrix (Fin b) (Fin b) ℂ)).singularValues i = 0 := by
        let T0 := Matrix.toEuclideanLin (0 : Matrix (Fin b) (Fin b) ℂ)
        have hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin b)) = b := by simp [finrank_euclideanSpace]
        by_cases hi : b ≤ i
        · exact T0.singularValues_of_finrank_le (by omega)
        · push Not at hi
          have hsq : T0.singularValues i ^ 2 = 0 := by
            have hev := T0.sq_singularValues_fin hn ⟨i, hi⟩
            have h1 : (LinearMap.adjoint T0 ∘ₗ T0)
                (T0.isSymmetric_adjoint_comp_self.eigenvectorBasis hn ⟨i, hi⟩) = 0 := by
              rw [LinearMap.comp_apply]; simp [T0]
            rw [T0.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis hn ⟨i, hi⟩] at h1
            have hne := (T0.isSymmetric_adjoint_comp_self.eigenvectorBasis hn).toBasis.ne_zero ⟨i, hi⟩
            have hsc : ((T0.isSymmetric_adjoint_comp_self.eigenvalues hn ⟨i, hi⟩ : ℝ) : ℂ) = 0 := by
              rcases smul_eq_zero.mp h1 with h | h
              · exact h
              · exact absurd h hne
            have hre := Complex.ofReal_eq_zero.mp hsc
            linarith [hev]
          exact sq_eq_zero_iff.mp hsq
      simpa [hzero, sub_zero] using h0
    have hsum_Z : ∑ α : Fin b, ∑ β : Fin b, ‖Z θ α β‖ ≤
        (b : ℝ) * ‖E‖ + ∑ k ∈ H.support, Real.exp (∑ j : Fin d, |(k j : ℝ) * u j|) *
          (∑ α : Fin b, ∑ β : Fin b, ‖H k α β‖) := by
      have h1 : ∀ α : Fin b, ∑ β : Fin b, ‖Z θ α β‖ ≤
          ‖E‖ + ∑ β : Fin b, ∑ k ∈ H.support, Real.exp (∑ j : Fin d, |(k j : ℝ) * u j|) * ‖H k α β‖ := by
        intro α
        have : ∑ β : Fin b, ‖Z θ α β‖ ≤
            (∑ β : Fin b, ‖E * (1 : Matrix (Fin b) (Fin b) ℂ) α β‖) +
            ∑ β : Fin b, ∑ k ∈ H.support, Real.exp (∑ j : Fin d, |(k j : ℝ) * u j|) * ‖H k α β‖ := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun β _ => ?_
          have hsub : ‖Z θ α β‖ ≤ ‖(evalSymbolExp H u θ) α β‖ + ‖E * (1 : Matrix (Fin b) (Fin b) ℂ) α β‖ :=
            norm_sub_le _ _
          have hev : ‖(evalSymbolExp H u θ) α β‖ ≤
              ∑ k ∈ H.support, Real.exp (∑ j : Fin d, |(k j : ℝ) * u j|) * ‖H k α β‖ := by
            simp only [evalSymbolExp, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            rw [norm_mul, Complex.norm_exp]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            apply Real.exp_le_exp.mpr
            rw [Complex.re_sum]
            refine Finset.sum_le_sum fun j _ => ?_
            simp only [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, Complex.add_re,
              Complex.ofReal_re, Complex.I_re, zero_mul, Complex.I_im,
              Complex.ofReal_im, mul_zero, sub_zero, add_zero]
            exact le_abs_self _
          linarith
        have hdiag : ∑ β : Fin b, ‖E * (1 : Matrix (Fin b) (Fin b) ℂ) α β‖ = ‖E‖ := by
          rw [Finset.sum_eq_single α]
          · simp
          · intro β _ hne; simp [Matrix.one_apply_ne hne.symm]
          · intro h; exact absurd (Finset.mem_univ α) h
        linarith
      calc
        ∑ α : Fin b, ∑ β : Fin b, ‖Z θ α β‖
            ≤ ∑ α : Fin b, (‖E‖ + ∑ β : Fin b, ∑ k ∈ H.support,
                Real.exp (∑ j : Fin d, |(k j : ℝ) * u j|) * ‖H k α β‖) :=
              Finset.sum_le_sum fun α _ => h1 α
        _ = (b : ℝ) * ‖E‖ + ∑ k ∈ H.support, Real.exp (∑ j : Fin d, |(k j : ℝ) * u j|) *
              (∑ α : Fin b, ∑ β : Fin b, ‖H k α β‖) := by
            rw [Finset.sum_add_distrib]
            congr 1
            · simp
            · calc
                ∑ α : Fin b, ∑ β : Fin b, ∑ k ∈ H.support,
                    Real.exp (∑ j : Fin d, |(k j : ℝ) * u j|) * ‖H k α β‖
                    = ∑ α : Fin b, ∑ k ∈ H.support, ∑ β : Fin b,
                        Real.exp (∑ j : Fin d, |(k j : ℝ) * u j|) * ‖H k α β‖ :=
                      Finset.sum_congr rfl fun α _ => Finset.sum_comm
                _ = ∑ k ∈ H.support, ∑ α : Fin b, ∑ β : Fin b,
                      Real.exp (∑ j : Fin d, |(k j : ℝ) * u j|) * ‖H k α β‖ :=
                    Finset.sum_comm
                _ = ∑ k ∈ H.support, Real.exp (∑ j : Fin d, |(k j : ℝ) * u j|) *
                      (∑ α : Fin b, ∑ β : Fin b, ‖H k α β‖) := by
                    refine Finset.sum_congr rfl fun k _ => ?_
                    simp_rw [← Finset.mul_sum]
    linarith [hσ_le, hsum_Z]
  let F : ℕ → (Fin d → ℝ) → ℝ := fun n θ =>
    ∑ i : Fin b, clipLog ((n + 1 : ℕ) : ℝ) ((Matrix.toEuclideanLin (Z θ)).singularValues i)
  let bound : (Fin d → ℝ) → ℝ := fun θ =>
    |Real.log ‖charPolySymbol H E u θ‖| + (b : ℝ) * Real.log M_u
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (torusProbMeasure d) := fun n => by
    have hcont : Continuous (F n) :=
      continuous_finsetSum Finset.univ fun i _ =>
        (continuous_clipLog ((n + 1 : ℕ) : ℝ)).comp
          (continuous_evalSymbol_singularValues H E u i)
    exact hcont.aestronglyMeasurable
  have hbound_int : Integrable bound (torusProbMeasure d) :=
    hint.abs.add (integrable_const _)
  have hdom : ∀ n : ℕ, ∀ᵐ θ ∂(torusProbMeasure d), ‖F n θ‖ ≤ bound θ := by
    intro n
    filter_upwards [hae_ne] with θ hθ
    have hdet_eq : ‖charPolySymbol H E u θ‖ =
        ∏ i : Fin b, (Matrix.toEuclideanLin (Z θ)).singularValues i := by
      have h1 := norm_det_eq_prod_singularValues (Z θ)
      simpa [charPolySymbol, Z, Fin.prod_univ_eq_prod_range] using h1
    have hdet_pos : 0 < ‖charPolySymbol H E u θ‖ := norm_pos_iff.mpr hθ
    have hsv_pos : ∀ i : Fin b, 0 < (Matrix.toEuclideanLin (Z θ)).singularValues i := by
      intro i
      by_contra hle
      have h0 : (Matrix.toEuclideanLin (Z θ)).singularValues i = 0 :=
        le_antisymm (le_of_not_gt hle) ((Matrix.toEuclideanLin (Z θ)).singularValues_nonneg i)
      have hprod0 : ∏ j : Fin b, (Matrix.toEuclideanLin (Z θ)).singularValues j = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) h0
      linarith [hdet_eq, hdet_pos]
    have hlog_eq : Real.log ‖charPolySymbol H E u θ‖ =
        ∑ i : Fin b, Real.log ((Matrix.toEuclideanLin (Z θ)).singularValues i) := by
      rw [hdet_eq, Real.log_prod fun i _ => (hsv_pos i).ne']
    have hlow : Real.log ‖charPolySymbol H E u θ‖ ≤ F n θ := by
      rw [hlog_eq]
      refine Finset.sum_le_sum fun i _ => ?_
      unfold clipLog
      simp only [not_le_of_gt (hsv_pos i), ↓reduceIte]
      exact le_max_right _ _
    have hhigh : F n θ ≤ (b : ℝ) * Real.log M_u := by
      calc
        F n θ ≤ ∑ _i : Fin b, Real.log M_u :=
          Finset.sum_le_sum fun i _ => clipLog_le_log (by positivity) hMu_ge (hsv_le θ i)
        _ = (b : ℝ) * Real.log M_u := by simp
    have hbM_nn : 0 ≤ (b : ℝ) * Real.log M_u :=
      mul_nonneg (Nat.cast_nonneg b) (Real.log_nonneg hMu_ge)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le (Real.log ‖charPolySymbol H E u θ‖)],
      by linarith [abs_nonneg (Real.log ‖charPolySymbol H E u θ‖)]⟩
  have hlim : ∀ᵐ θ ∂(torusProbMeasure d),
      Tendsto (fun n : ℕ => F n θ) atTop (nhds (Real.log ‖charPolySymbol H E u θ‖)) := by
    filter_upwards [hae_ne] with θ hθ
    have hdet_eq : ‖charPolySymbol H E u θ‖ =
        ∏ i : Fin b, (Matrix.toEuclideanLin (Z θ)).singularValues i := by
      have h1 := norm_det_eq_prod_singularValues (Z θ)
      simpa [charPolySymbol, Z, Fin.prod_univ_eq_prod_range] using h1
    have hdet_pos : 0 < ‖charPolySymbol H E u θ‖ := norm_pos_iff.mpr hθ
    have hsv_pos : ∀ i : Fin b, 0 < (Matrix.toEuclideanLin (Z θ)).singularValues i := by
      intro i
      by_contra hle
      have h0 : (Matrix.toEuclideanLin (Z θ)).singularValues i = 0 :=
        le_antisymm (le_of_not_gt hle) ((Matrix.toEuclideanLin (Z θ)).singularValues_nonneg i)
      have hprod0 : ∏ j : Fin b, (Matrix.toEuclideanLin (Z θ)).singularValues j = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) h0
      linarith [hdet_eq, hdet_pos]
    have hlog_eq : Real.log ‖charPolySymbol H E u θ‖ =
        ∑ i : Fin b, Real.log ((Matrix.toEuclideanLin (Z θ)).singularValues i) := by
      rw [hdet_eq, Real.log_prod fun i _ => (hsv_pos i).ne']
    let N0 : ℕ := ∑ i : Fin b, Nat.ceil (|Real.log ((Matrix.toEuclideanLin (Z θ)).singularValues i)|)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N0] with n hn
    rw [hlog_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold clipLog
    simp only [not_le_of_gt (hsv_pos i), ↓reduceIte]
    rw [max_eq_right]
    have hi_le : Nat.ceil (|Real.log ((Matrix.toEuclideanLin (Z θ)).singularValues i)|) ≤ N0 :=
      Finset.single_le_sum
        (f := fun j : Fin b => Nat.ceil (|Real.log ((Matrix.toEuclideanLin (Z θ)).singularValues j)|))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hle1 : |Real.log ((Matrix.toEuclideanLin (Z θ)).singularValues i)| ≤ (N0 : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hi_le)
    have hle2 : (N0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    linarith [neg_abs_le (Real.log ((Matrix.toEuclideanLin (Z θ)).singularValues i))]
  simpa [ronkinReal, F, Z] using
    MeasureTheory.tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hdom hlim

/-- Uniform upper bound at a fixed energy `E` with `0 ∈ conv(supp P_E)` (derived from
`lemma_7_1_clipped_trace_upper` by taking `Q' → ∞` via dominated convergence and then a diagonal
sequence in `u` approaching `amoebaPotentialReal H E`). -/
theorem uniform_upper_bound_at_phi
    {d b : ℕ} (hd : 2 ≤ d) (hb : 1 ≤ b)
    (H : Symbol d b) (E : ℂ)
    (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (hS : S.Nonempty) (hc_ne : ∀ k ∈ S, c k ≠ 0)
    (hexp : ∀ u θ : Fin d → ℝ,
      charPolySymbol H E u θ =
        ∑ k ∈ S, c k * Complex.exp (∑ j : Fin d, ((k j : ℤ) : ℂ) * ((u j : ℂ) + Complex.I * (θ j : ℂ))))
    (hzero : (0 : Fin d → ℝ) ∈ convexHull ℝ ((S.image siteToReal : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)))
    (P : RadialProfile d) (w : ℕ → ℝ)
    (hw : w = defaultCollarWidth d ∨ (d = 2 ∧ w = planarCollarWidth))
    (isBulk : Bool) (K : ℕ) (B0 : ℝ) (hB0 : 1 ≤ B0)
    (ε : ℕ → ℝ) (hε_pos : ∀ L, 0 < ε L)
    (hε_mode : if isBulk then Tendsto ε atTop (nhds 0) else ∃ C : ℝ, ∀ L, ε L ≤ C) :
    let activePairs : ℕ → Finset (((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b)) :=
      fun L =>
        if isBulk then activeOrbitalPairs (latticeCells P L) b K
        else activeOrbitalPairs (collarCells P (symbolRange H) w L) b K
    ∃ errUp : ℕ → ℝ, Tendsto errUp atTop (nhds 0) ∧
      ∀ᶠ L : ℕ in atTop,
        ∀ z : ((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b) → ℂ,
          (∀ e ∈ activePairs L, ‖z e‖ ≤ B0) →
          let D := (perturbedMatrix H (latticeCells P L) (activePairs L) (ε L) z -
            E • (1 : Matrix _ _ ℂ)).det
          D ≠ 0 →
          ((latticeCells P L).card : ℝ)⁻¹ * Real.log ‖D‖ ≤
            amoebaPotentialReal H E + errUp L := by
  intro activePairs
  obtain ⟨⟨C_tail, β, hCt_pos, hβ_pos, htail⟩, hint, hbdd, _, _⟩ :=
    lemma_2_1_ronkin_properties H E S c hS hc_ne hexp hzero
  have hae_ne : ∀ u : Fin d → ℝ, ∀ᵐ θ ∂(torusProbMeasure d), charPolySymbol H E u θ ≠ 0 := by
    intro u
    rw [ae_iff]
    have hzero_le : ∀ n : ℕ,
        torusProbMeasure d {θ : Fin d → ℝ | ¬ charPolySymbol H E u θ ≠ 0} ≤
          ENNReal.ofReal (C_tail * (((n + 1 : ℕ) : ℝ)⁻¹) ^ β) := by
      intro n
      have hsub : {θ : Fin d → ℝ | ¬ charPolySymbol H E u θ ≠ 0} ⊆
          {θ : Fin d → ℝ | ‖charPolySymbol H E u θ‖ < ((n + 1 : ℕ) : ℝ)⁻¹} := by
        intro θ hθ
        simp only [Set.mem_ofPred_eq, not_not] at hθ ⊢
        rw [hθ, norm_zero]
        positivity
      have hs_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
      have hs_le : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := by
        rw [inv_le_one₀ (by positivity)]
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      exact (measure_mono hsub).trans (htail u _ hs_pos hs_le)
    have htend0 : Tendsto (fun n : ℕ => ENNReal.ofReal (C_tail * (((n + 1 : ℕ) : ℝ)⁻¹) ^ β))
        atTop (nhds 0) := by
      have hreal : Tendsto (fun n : ℕ => C_tail * (((n + 1 : ℕ) : ℝ)⁻¹) ^ β) atTop (nhds 0) := by
        have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
        have h2 : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ)⁻¹) ^ β) atTop (nhds 0) := by
          have hc := (Real.continuousAt_rpow_const 0 β (Or.inr hβ_pos.le)).tendsto.comp h1
          simpa [Function.comp_def, Real.zero_rpow hβ_pos.ne'] using hc
        simpa using h2.const_mul C_tail
      have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp hreal
      simpa [Function.comp_def] using hcomp
    exact le_antisymm (ge_of_tendsto' htend0 hzero_le) bot_le
  obtain ⟨⟨c1, _, hc1_pos, _, hc1_ev⟩, ⟨C_B, hCB_pos, hCB_ev⟩, _, _⟩ :=
    latticeCells_volume_and_collar_bounds hd (symbolRange H) (by unfold symbolRange; omega) P w hw
  have hcells_pos : ∀ᶠ L : ℕ in atTop, 1 ≤ (latticeCells P L).card := by
    filter_upwards [hc1_ev, eventually_gt_atTop (Nat.ceil (c1⁻¹) + 1)] with L hL hLbig
    have hL1 : (1 : ℝ) ≤ c1 * (L : ℝ) ^ d := by
      have hLge : c1⁻¹ < (L : ℝ) := lt_of_le_of_lt (Nat.le_ceil _)
        (by exact_mod_cast (by omega : Nat.ceil (c1⁻¹) < L))
      have h1 : 1 < c1 * (L : ℝ) := by
        have := mul_lt_mul_of_pos_left hLge hc1_pos
        rwa [mul_inv_cancel₀ hc1_pos.ne'] at this
      have hpow : (L : ℝ) ≤ (L : ℝ) ^ d := by
        calc (L : ℝ) = (L : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (L : ℝ) ^ d := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ L)) (by omega)
      nlinarith
    exact_mod_cast (hL1.trans hL.1)
  have hactive_range : ∀ L p, p ∈ activePairs L →
      p.1.1 ∈ latticeCells P L ∧ p.2.1 ∈ latticeCells P L ∧ maxDistInt p.1.1 p.2.1 ≤ K := by
    intro L p hp
    cases isBulk
    · simp only [activePairs, Bool.false_eq_true, ↓reduceIte, activeOrbitalPairs,
        Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨(Finset.mem_filter.mp hp.1.1.1).1, (Finset.mem_filter.mp hp.1.2.1).1, hp.2⟩
    · simp only [activePairs, ↓reduceIte, activeOrbitalPairs, Finset.mem_filter,
        Finset.mem_product] at hp
      exact ⟨hp.1.1.1, hp.1.2.1, hp.2⟩
  have hpert_small :
      if isBulk then
        Tendsto (fun L => ε L * B0) atTop (nhds 0)
      else
        (∃ C : ℝ, ∀ L, ε L ≤ C) ∧
        Tendsto (fun L =>
          ((((activePairs L).image (fun p => p.1.1) ∪ (activePairs L).image (fun p => p.2.1)).card : ℝ) /
            ((latticeCells P L).card : ℝ)) * (1 + Real.log (1 + B0)))
          atTop (nhds 0) := by
    cases isBulk
    · simp only [Bool.false_eq_true, ↓reduceIte] at hε_mode ⊢
      refine ⟨hε_mode, ?_⟩
      have hdom : Tendsto (fun L : ℕ =>
          (C_B / c1) * (w L / (L : ℝ)) * (1 + Real.log (1 + B0))) atTop (nhds 0) := by
        simpa using (((collarWidth_div_tendsto_zero hd w hw).const_mul (C_B / c1)).mul_const
          (1 + Real.log (1 + B0)))
      refine squeeze_zero' ?_ ?_ hdom
      · filter_upwards with L
        have hlog : 0 ≤ Real.log (1 + B0) := Real.log_nonneg (by linarith)
        positivity
      · filter_upwards [hc1_ev, hCB_ev, eventually_gt_atTop 0] with L hL hB hLpos
        have hsub : (activePairs L).image (fun p => p.1.1) ∪ (activePairs L).image (fun p => p.2.1) ⊆
            collarCells P (symbolRange H) w L := by
          intro x hx
          simp only [Finset.mem_union, Finset.mem_image, activePairs, Bool.false_eq_true,
            ↓reduceIte, activeOrbitalPairs, Finset.mem_filter, Finset.mem_product] at hx
          rcases hx with ⟨p, ⟨⟨hp1, _⟩, _⟩, rfl⟩ | ⟨p, ⟨⟨_, hp2⟩, _⟩, rfl⟩
          · exact hp1.1
          · exact hp2.1
        have hcard_le : (((activePairs L).image (fun p => p.1.1) ∪
            (activePairs L).image (fun p => p.2.1)).card : ℝ) ≤ C_B * w L * (L : ℝ) ^ (d - 1) :=
          (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hB
        have hLposR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hLpos
        have hden_pos : 0 < c1 * (L : ℝ) ^ d := mul_pos hc1_pos (pow_pos hLposR d)
        have hLd : (L : ℝ) ^ d = (L : ℝ) * (L : ℝ) ^ (d - 1) := by
          have hd1 : d = (d - 1) + 1 := by omega
          conv_lhs => rw [hd1, pow_succ']
        have hw_nn : 0 ≤ w L := by
          rcases hw with rfl | ⟨rfl, rfl⟩
          · unfold defaultCollarWidth; positivity
          · unfold planarCollarWidth; positivity
        have hratio :
            (((activePairs L).image (fun p => p.1.1) ∪
              (activePairs L).image (fun p => p.2.1)).card : ℝ) / ((latticeCells P L).card : ℝ) ≤
            (C_B / c1) * (w L / (L : ℝ)) := by
          calc
            _ ≤ (C_B * w L * (L : ℝ) ^ (d - 1)) / (c1 * (L : ℝ) ^ d) :=
              div_le_div₀ (by positivity) hcard_le hden_pos hL.1
            _ = (C_B / c1) * (w L / (L : ℝ)) := by
              rw [hLd]
              have h1 : (L : ℝ) ^ (d - 1) ≠ 0 := (pow_pos hLposR (d - 1)).ne'
              have h2 : (L : ℝ) ≠ 0 := hLposR.ne'
              have h3 : c1 ≠ 0 := hc1_pos.ne'
              field_simp [h1, h2, h3]
        have hlog : 0 ≤ 1 + Real.log (1 + B0) := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + B0)]
        exact mul_le_mul_of_nonneg_right hratio hlog
    · simp only [↓reduceIte] at hε_mode ⊢
      simpa using hε_mode.mul_const B0
  refine exists_vanishing_error_prop
    (fun L η => ∀ z : ((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b) → ℂ,
      (∀ e ∈ activePairs L, ‖z e‖ ≤ B0) →
      let D := (perturbedMatrix H (latticeCells P L) (activePairs L) (ε L) z -
        E • (1 : Matrix _ _ ℂ)).det
      D ≠ 0 →
      ((latticeCells P L).card : ℝ)⁻¹ * Real.log ‖D‖ ≤ amoebaPotentialReal H E + η) ?_
  intro k
  let η : ℝ := ((k + 1 : ℕ) : ℝ)⁻¹
  have hη : 0 < η := by positivity
  have hne_range : (Set.range (ronkinReal H E)).Nonempty := ⟨ronkinReal H E 0, 0, rfl⟩
  obtain ⟨_, ⟨u, rfl⟩, hu_lt⟩ := Real.lt_sInf_add_pos hne_range (show 0 < η / 3 by positivity)
  have htend_Q := tendsto_clipped_singularValues_integral_to_ronkin hb H E u (hint u) (hae_ne u)
  obtain ⟨n, hn⟩ := (htend_Q.eventually (gt_mem_nhds (by linarith : ronkinReal H E u < ronkinReal H E u + η / 3))).exists
  let Q' : ℝ := ((n + 1 : ℕ) : ℝ)
  have hQ' : 0 < Q' := by positivity
  obtain ⟨err, herr_tend, herr_ev⟩ :=
    lemma_7_1_clipped_trace_upper (by omega : 1 ≤ d) hb H E K (latticeCells P)
      hcells_pos (latticeCells_folner hd P) activePairs hactive_range isBulk ε (fun _ => B0)
      hε_pos (fun _ => hB0) hpert_small u Q' hQ'
  have herr_small : ∀ᶠ L : ℕ in atTop, err L < η / 3 :=
    herr_tend.eventually (gt_mem_nhds (show (0 : ℝ) < η / 3 by positivity))
  filter_upwards [herr_ev, herr_small] with L hL herrL z hz D hD
  have hstep := hL z hz hD
  have hphi_eq : amoebaPotentialReal H E = sInf (Set.range (ronkinReal H E)) := rfl
  dsimp only [D] at hstep ⊢
  linarith

/-- Cardinality bound on `activeOrbitalPairs cells b K`: at most `b^2 * (2K+1)^d * cells.card`. -/
lemma card_activeOrbitalPairs_le {d b : ℕ} (cells : Finset (Fin d → ℤ)) (K : ℕ) :
    ((activeOrbitalPairs cells b K).card : ℝ) ≤
      ((b : ℝ) ^ 2 * ((2 * K + 1 : ℕ) : ℝ) ^ d) * (cells.card : ℝ) := by
  let box : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d => Finset.Icc (-(K : ℤ)) (K : ℤ)
  have hbox_card : box.card = (2 * K + 1) ^ d := by
    simp only [box, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    congr 1; omega
  let target : Finset (((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b)) :=
    (cells ×ˢ (Finset.univ : Finset (Fin b))).biUnion fun p =>
      (box ×ˢ (Finset.univ : Finset (Fin b))).image fun q => (p, (p.1 + q.1, q.2))
  have hsub : activeOrbitalPairs cells b K ⊆ target := by
    intro e he
    simp only [activeOrbitalPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      and_true] at he
    simp only [target, Finset.mem_biUnion, Finset.mem_product, Finset.mem_univ, and_true,
      Finset.mem_image]
    refine ⟨e.1, he.1.1, (e.2.1 - e.1.1, e.2.2), ?_, ?_⟩
    · simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
      intro j
      have hj : (Int.natAbs (e.1.1 j - e.2.1 j) : ℕ) ≤ K := by
        have h1 : Int.natAbs (e.1.1 j - e.2.1 j) ≤ maxDistInt e.1.1 e.2.1 := by
          unfold maxDistInt
          exact Finset.le_sup (f := fun i => Int.natAbs (e.1.1 i - e.2.1 i)) (Finset.mem_univ j)
        exact h1.trans he.2
      have hneg : Int.natAbs (e.2.1 j - e.1.1 j) ≤ K := by
        rw [← Int.natAbs_neg, neg_sub]
        exact hj
      change -(K : ℤ) ≤ e.2.1 j - e.1.1 j ∧ e.2.1 j - e.1.1 j ≤ (K : ℤ)
      omega
    · ext <;> simp
  have hcard : (activeOrbitalPairs cells b K).card ≤ cells.card * b * ((2 * K + 1) ^ d * b) := by
    calc
      (activeOrbitalPairs cells b K).card ≤ target.card := Finset.card_le_card hsub
      _ ≤ ∑ p ∈ cells ×ˢ (Finset.univ : Finset (Fin b)),
            ((box ×ˢ (Finset.univ : Finset (Fin b))).image fun q => (p, (p.1 + q.1, q.2))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ cells ×ˢ (Finset.univ : Finset (Fin b)), (box ×ˢ (Finset.univ : Finset (Fin b))).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = (cells ×ˢ (Finset.univ : Finset (Fin b))).card * (box ×ˢ (Finset.univ : Finset (Fin b))).card := by
          simp
      _ = cells.card * b * ((2 * K + 1) ^ d * b) := by
          simp [Finset.card_product, hbox_card]
  have hcast : ((activeOrbitalPairs cells b K).card : ℝ) ≤
      (cells.card : ℝ) * (b : ℝ) * (((2 * K + 1 : ℕ) : ℝ) ^ d * (b : ℝ)) := by
    exact_mod_cast hcard
  linarith

/-- Helper equivalence splitting a finite set `A` into a subset `M ⊆ A` and its complement `A \ M`. -/
private def finsetSplitEquiv {α : Type*} [DecidableEq α] {A M : Finset α} (hsub : M ⊆ A)
    (eM : Fin M.card ≃ {e // e ∈ M}) (eU : Fin (A \ M).card ≃ {e // e ∈ A \ M}) :
    Fin M.card ⊕ Fin (A \ M).card ≃ {e // e ∈ A} where
  toFun := fun i => match i with
    | Sum.inl i => ⟨(eM i).1, hsub (eM i).2⟩
    | Sum.inr j => ⟨(eU j).1, (Finset.mem_sdiff.mp (eU j).2).1⟩
  invFun := fun e =>
    if hm : e.1 ∈ M then Sum.inl (eM.symm ⟨e.1, hm⟩)
    else Sum.inr (eU.symm ⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, hm⟩⟩)
  left_inv := fun i => by
    cases i with
    | inl i =>
      have hm : (eM i).1 ∈ M := (eM i).2
      simp [hm]
    | inr j =>
      have hnm : (eU j).1 ∉ M := (Finset.mem_sdiff.mp (eU j).2).2
      simp [hnm]
  right_inv := fun e => by
    by_cases hm : e.1 ∈ M
    · exact Subtype.ext (by simp [hm])
    · exact Subtype.ext (by simp [hm])

private lemma finsetSplitEquiv_inl_val {α : Type*} [DecidableEq α] {A M : Finset α} (hsub : M ⊆ A)
    (eM : Fin M.card ≃ {e // e ∈ M}) (eU : Fin (A \ M).card ≃ {e // e ∈ A \ M}) (i : Fin M.card) :
    (finsetSplitEquiv hsub eM eU (Sum.inl i)).1 = (eM i).1 := rfl

private lemma finsetSplitEquiv_inr_val {α : Type*} [DecidableEq α] {A M : Finset α} (hsub : M ⊆ A)
    (eM : Fin M.card ≃ {e // e ∈ M}) (eU : Fin (A \ M).card ≃ {e // e ∈ A \ M}) (j : Fin (A \ M).card) :
    (finsetSplitEquiv hsub eM eU (Sum.inr j)).1 = (eU j).1 := rfl

private lemma finsetSplit_reconstruct {α : Type*} [DecidableEq α] {A M : Finset α} (hsub : M ⊆ A)
    (eM : Fin M.card ≃ {e // e ∈ M}) (eU : Fin (A \ M).card ≃ {e // e ∈ A \ M})
    (g : α → ℂ) (edge : α) (hmem : edge ∈ A) :
    (if hm : edge ∈ M then g (finsetSplitEquiv hsub eM eU (Sum.inl (eM.symm ⟨edge, hm⟩))).1
     else if hu : edge ∈ A \ M then g (finsetSplitEquiv hsub eM eU (Sum.inr (eU.symm ⟨edge, hu⟩))).1
     else 0) = g edge := by
  by_cases hm : edge ∈ M
  · simp only [hm, ↓reduceDIte, finsetSplitEquiv_inl_val, Equiv.apply_symm_apply]
  · have hu : edge ∈ A \ M := Finset.mem_sdiff.mpr ⟨hmem, hm⟩
    simp only [hm, hu, ↓reduceDIte, finsetSplitEquiv_inr_val, Equiv.apply_symm_apply]

private lemma perturbedMatrix_congr_on_active {d b : ℕ} (H : Symbol d b)
    (cells : Finset (Fin d → ℤ))
    (activePairs : Finset (((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b)))
    (ε : ℝ) (z1 z2 : ((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b) → ℂ)
    (h : ∀ e ∈ activePairs, z1 e = z2 e) :
    perturbedMatrix H cells activePairs ε z1 = perturbedMatrix H cells activePairs ε z2 := by
  ext p q
  simp only [perturbedMatrix, Matrix.of_apply]
  by_cases hmem : ((p.1.1, p.2), (q.1.1, q.2)) ∈ activePairs
  · simp only [hmem, ↓reduceIte, h _ hmem]
  · simp only [hmem, ↓reduceIte]

/-- Abstract per-`L` probabilistic assembly (takes `Ppoly, Qpoly` as opaque parameters so Lean never
unfolds the determinant/matching definitions during Lemma 7.3 / 7.4 assembly). -/
private lemma fixed_energy_prob_assembly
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
      (∫ sample, Real.log ‖Q (fun j => ξ (Sum.inr j) sample)‖ ∂Pmeas) -
        C_int * (Mm : ℝ) ≤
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
    by_contra hall
    push Not at hall
    have h0 : Qpoly 0 = 0 := by
      rw [hQ_def 0]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [hall _, mul_zero]
    exact hQ0_ne h0
  let M_tot := Mm + Mu
  let eFin : Fin M_tot ≃ Fin Mm ⊕ Fin Mu := finSumFinEquiv.symm
  let Pfin : (Fin M_tot → ℂ) → ℂ := fun z => Ppoly (z ∘ eFin.symm)
  let ξ_fin : Fin M_tot → Ω → ℂ := fun i => ξ_split (eFin i)
  have hPfin_ma : IsMultiaffine Pfin := by
    intro j z
    obtain ⟨A0, B1, hAB⟩ := hP_ma (eFin j) (z ∘ eFin.symm)
    refine ⟨A0, B1, fun t => ?_⟩
    have hcomp : Function.update z j t ∘ eFin.symm = Function.update (z ∘ eFin.symm) (eFin j) t := by
      ext k
      simp only [Function.comp_apply, Function.update]
      by_cases hk : k = eFin j
      · subst hk; simp
      · have hk' : eFin.symm k ≠ j := fun h => hk (by rw [← h, Equiv.apply_symm_apply])
        simp [hk, hk']
    simp only [Pfin, hcomp]
    exact hAB t
  have hPfin_ne : ∃ z, Pfin z ≠ 0 := by
    rcases hP_ne with ⟨z, hz⟩
    refine ⟨z ∘ eFin, ?_⟩
    have hEq : Pfin (z ∘ eFin) = Ppoly z :=
      congrArg Ppoly (funext fun k => by simp [Function.comp_apply])
    rwa [hEq]
  have hind_fin : iIndepFun ξ_fin Pmeas := hind_split.precomp eFin.injective
  have hadm_fin : ∀ i, IsAdmissibleEntry Pmeas B0 C0 α (ξ_fin i) := fun i => hadm_split (eFin i)
  have hPfin_eq : ∀ sample, Pfin (fun i => ξ_fin i sample) = detFn sample := by
    intro sample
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
      · have hlog_le := hP_ub z hz hPz
        have hlog_le' : Real.log ‖Ppoly z‖ ≤ U_Q := by
          dsimp only [U_Q]; rwa [inv_mul_le_iff₀ hNposR] at hlog_le
        have hexp_le := Real.exp_le_exp.mpr hlog_le'
        rwa [Real.exp_log (norm_pos_iff.mpr hPz)] at hexp_le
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
        C_int * (Mm : ℝ)) = fL 0 - C_int * ((Mm : ℝ) / (N : ℝ)) := by
      rw [hf0_eq]; ring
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
    have := h73_ub τ
    dsimp only [U_Q] at this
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

/-- Abstract Borel–Cantelli + equicontinuity assembly from per-`L` rotation & Doob bounds
to almost-sure convergence `N_L⁻¹ log ‖detFn L sample‖ → φ`. -/
private lemma borel_cantelli_as_limit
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
      rw [ae_all_iff]
      intro L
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
    · intro L
      by_cases hL : L0 ≤ L
      · simp only [fSeq, hL, ↓reduceDIte]
        exact (Classical.choose_spec (hperL L hL).2.2.1).2.1
      · simp only [fSeq, hL, ↓reduceDIte]
        exact intervalIntegrable_const
    · intro L τ
      by_cases hL : L0 ≤ L
      · simp only [fSeq, errUp', hL, ↓reduceDIte, ↓reduceIte]
        exact (Classical.choose_spec (hperL L hL).2.2.1).2.2.2.1 τ
      · simp [fSeq, errUp', hL]
    · intro L
      by_cases hL : L0 ≤ L
      · simp only [fSeq, errLow', hL, ↓reduceDIte, ↓reduceIte]
        exact (Classical.choose_spec (hperL L hL).2.2.1).2.2.1
      · simp only [fSeq, errLow', hL, ↓reduceDIte, ↓reduceIte, sub_zero,
          intervalIntegral.integral_const, smul_eq_mul]
        have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        rw [mul_div_cancel_left₀ φ h2pi]
    · intro L τ
      by_cases hL : L0 ≤ L
      · simp only [fSeq, hL, ↓reduceDIte]
        exact (Classical.choose_spec (hperL L hL).2.2.1).2.2.2.2 τ
      · simp only [fSeq, hL, ↓reduceDIte, sub_self, abs_zero]
        have hspec := (Classical.choose_spec (hperL L0 le_rfl).2.2.1).2.2.2.2 τ
        exact (abs_nonneg _).trans hspec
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
      if L0 ≤ L then (Pmeas {sample | Real.log ‖detFn L sample‖ < (N L : ℝ) * (φ - δ')}).toReal
      else 0
    have hEseq_tend : Tendsto (fun L => Eseq L / (Nseq L : ℝ)) atTop (nhds φ) := by
      refine hELogP_tend.congr' ?_
      filter_upwards [eventually_ge_atTop L0] with L hL
      have hN1 := (hN_ge L hL).1
      simp [Eseq, Nseq, hL, Nat.max_eq_right hN1]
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
      · simp only [pFail, hL, ↓reduceIte]
        exact (Real.exp_pos _).le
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
          refine ENNReal.ofReal_le_ofReal ?_
          simpa [pFail, hL, A] using htail_L
        refine hP_le.trans (ENNReal.ofReal_le_ofReal ?_)
        rw [show r ^ L = Real.exp (-(c_δ * c1) * (L : ℝ)) by
          rw [← Real.exp_nat_mul]; ring_nf]
        refine Real.exp_le_exp.mpr ?_
        have hN_eq : (Nseq L : ℝ) = (N L : ℝ) := by simp [Nseq, Nat.max_eq_right hN1]
        rw [hN_eq]
        nlinarith
      obtain ⟨L1, hL1⟩ := Filter.eventually_atTop.mp hle_ev
      let g : ℕ → ℝ := fun L => if L < L1 then 1 else r ^ L
      have hg_nn : ∀ L, 0 ≤ g L := fun L => by
        dsimp only [g]
        split_ifs
        · exact zero_le_one
        · exact pow_nonneg hr_nn L
      have hg_sum : Summable g := by
        have hbase : Summable (fun L : ℕ => r ^ L) := summable_geometric_of_lt_one hr_nn hr_lt
        have hfin : Summable (fun L : ℕ => if L < L1 then (1 : ℝ) else 0) :=
          summable_of_ne_finset_zero (s := Finset.range L1) fun L hL => by
            simp only [Finset.mem_range, not_lt] at hL
            simp [not_lt.mpr hL]
        refine (hbase.add hfin).of_nonneg_of_le hg_nn fun L => ?_
        dsimp only [g]
        split_ifs
        · linarith [pow_nonneg hr_nn L]
        · linarith
      have hle_all : ∀ L : ℕ, Pmeas (A L) ≤ ENNReal.ofReal (g L) := fun L => by
        dsimp only [g]
        split_ifs with hlt
        · rw [ENNReal.ofReal_one]; exact prob_le_one
        · exact hL1 L (Nat.le_of_not_lt hlt)
      have htsum_lt : ∑' L : ℕ, Pmeas (A L) < ∞ := by
        calc
          ∑' L : ℕ, Pmeas (A L) ≤ ∑' L : ℕ, ENNReal.ofReal (g L) := ENNReal.tsum_le_tsum hle_all
          _ = ENNReal.ofReal (∑' L : ℕ, g L) := (ENNReal.ofReal_tsum_of_nonneg hg_nn hg_sum).symm
          _ < ∞ := ENNReal.ofReal_lt_top
      exact htsum_lt.ne
    have hbc := MeasureTheory.measure_limsup_atTop_eq_zero hsum_ne_top
    have hae_not_in : ∀ᵐ sample ∂Pmeas, ∀ᶠ L : ℕ in atTop, sample ∉ A L := by
      have h1 : ∀ᵐ sample ∂Pmeas, sample ∉ Filter.limsup A atTop := by
        rw [ae_iff]; simpa using hbc
      filter_upwards [h1] with sample hs
      simpa [Filter.limsup_eq_iInf_iSup_of_nat] using hs
    filter_upwards [hae_not_in] with sample hs
    filter_upwards [hs, eventually_ge_atTop L0] with L hnotA hL
    have hN1 := (hN_ge L hL).1
    have hNpos : (0 : ℝ) < (N L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hge : (N L : ℝ) * (φ - δ) ≤ Real.log ‖detFn L sample‖ := not_lt.mp hnotA
    rwa [le_inv_mul_iff₀ hNpos]
  have hae_all_lower : ∀ᵐ sample ∂Pmeas, ∀ k : ℕ, ∀ᶠ L : ℕ in atTop,
      φ - ((k + 1 : ℕ) : ℝ)⁻¹ ≤ (N L : ℝ)⁻¹ * Real.log ‖detFn L sample‖ :=
    ae_all_iff.mpr hae_lower
  filter_upwards [hae_ev_nz, hae_all_lower] with sample hnz hlow
  refine ⟨hnz, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε0 hε0
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε0
  have hlow_k := hlow k
  have hup_small : ∀ᶠ L : ℕ in atTop, errUp L < ε0 :=
    herrUp_tend.eventually (gt_mem_nhds hε0)
  have hev_all : ∀ᶠ L : ℕ in atTop,
      dist ((N L : ℝ)⁻¹ * Real.log ‖detFn L sample‖) φ < ε0 := by
    filter_upwards [hnz, hlow_k, eventually_ge_atTop L0, hup_small] with L hnzL hlowL hL herrL
    have hup_val := hUp_as sample L hL hnzL
    rw [Real.dist_eq, abs_lt]
    have hinv : ((k + 1 : ℕ) : ℝ)⁻¹ < ε0 := by simpa [one_div] using hk
    exact ⟨by linarith, by linarith⟩
  exact Filter.eventually_atTop.mp hev_all

set_option maxHeartbeats 400000 in
/-- **Fixed-energy almost-sure convergence** for any `E` with `0 ∈ conv(supp P_E)`
(covers both Theorem 1 nonexceptional energies and the finite-potential branch of Corollary 9.1). -/
theorem fixed_energy_as_convergence_of_convexHull
    (d b r0 : ℕ) (m M D : ℝ)
    (hd : 2 ≤ d) (hb : 1 ≤ b) (_hr0 : 1 ≤ r0)
    (hm : 0 < m) (hM : m ≤ M) (hD : 0 ≤ D)
    (K : ℕ) (hK : collarRangeThreshold d b r0 m M D ≤ K)
    (H : Symbol d b) (hH : symbolRange H ≤ r0)
    (P : RadialProfile d) (hPm : P.m = m) (hPM : P.M = M) (hPD : P.D = D)
    (w : ℕ → ℝ) (hw : w = defaultCollarWidth d ∨ (d = 2 ∧ w = planarCollarWidth))
    (isBulk : Bool) (ε : ℕ → ℝ)
    (hε_pos : ∀ L : ℕ, 0 < ε L)
    (hε_mode : if isBulk then Tendsto ε atTop (nhds 0) else ∃ C : ℝ, ∀ L : ℕ, ε L ≤ C)
    (hAmp : Tendsto (fun L : ℕ => (w L / (L : ℝ)) * |Real.log (ε L)|) atTop (nhds 0))
    {Ω : Type*} [MeasurableSpace Ω] (Pmeas : Measure Ω) [IsProbabilityMeasure Pmeas]
    (ξ : ℕ → ((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b) → Ω → ℂ)
    (hdis : IsBoundedDisorderEnsemble Pmeas
      (fun L => if isBulk then activeOrbitalPairs (latticeCells P L) b K
        else activeOrbitalPairs (collarCells P (symbolRange H) w L) b K) ξ)
    (E : ℂ) (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (hS : S.Nonempty) (hc_ne : ∀ k ∈ S, c k ≠ 0)
    (hexp : ∀ u θ : Fin d → ℝ,
      charPolySymbol H E u θ =
        ∑ k ∈ S, c k * Complex.exp (∑ j : Fin d, ((k j : ℤ) : ℂ) * ((u j : ℂ) + Complex.I * (θ j : ℂ))))
    (hzero : (0 : Fin d → ℝ) ∈ convexHull ℝ ((S.image siteToReal : Finset (Fin d → ℝ)) : Set (Fin d → ℝ))) :
    let activePairs : ℕ → Finset (((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b)) :=
      fun L =>
        if isBulk then activeOrbitalPairs (latticeCells P L) b K
        else activeOrbitalPairs (collarCells P (symbolRange H) w L) b K
    let X : (L : ℕ) → Ω →
        Matrix (Orbital (latticeCells P L) b) (Orbital (latticeCells P L) b) ℂ :=
      fun L sample => perturbedMatrix H (latticeCells P L) (activePairs L) (ε L) (fun e => ξ L e sample)
    ∀ᵐ sample ∂Pmeas,
      (∀ᶠ L : ℕ in atTop, (X L sample - E • (1 : Matrix _ _ ℂ)).det ≠ 0) ∧
      Tendsto (fun L : ℕ =>
        ((latticeCells P L).card : ℝ)⁻¹ *
          Real.log ‖(X L sample - E • (1 : Matrix _ _ ℂ)).det‖)
        atTop (nhds (amoebaPotentialReal H E)) := by
  intro activePairs X
  set φ : ℝ := amoebaPotentialReal H E
  rcases hdis with ⟨B0, C0, α, hB0, hC0, hα, hmeas, hind, hbound, hanti⟩
  -- 1. Volume, shell, and holeStrip bounds
  obtain ⟨⟨c1, c2, hc1_pos, hc2_pos, hc1_ev⟩, ⟨C_B, hCB_pos, hCB_ev⟩,
    ⟨C_S, hCS_pos, hCS_ev⟩, ⟨C_strip, hCstrip_pos, hCstrip_ev⟩⟩ :=
    latticeCells_volume_and_collar_bounds hd (symbolRange H) (by unfold symbolRange; omega) P w hw
  have hw_ratio : Tendsto (fun L : ℕ => w L / (L : ℝ)) atTop (nhds 0) :=
    collarWidth_div_tendsto_zero hd w hw
  -- 2. Uniform upper bound `errUp → 0`
  obtain ⟨errUp, herrUp_tend, herrUp_ev⟩ :=
    uniform_upper_bound_at_phi hd hb H E S c hS hc_ne hexp hzero P w hw isBulk K B0 hB0 ε hε_pos hε_mode
  -- 3. Combine WP5 (balanced core minor) + WP7 (range-K_* collar matching) for both `w` schedules
  have hminor_match :
      ∃ err5 : ℕ → ℝ, Tendsto err5 atTop (nhds 0) ∧
        ∀ᶠ L : ℕ in atTop,
          ∃ (I : AllowedCoreMinor P (symbolRange H) w L b),
            0 < minorDetNorm H E I 0 ∧
            ((coreCells P w L).card : ℝ) * φ - err5 L * ((latticeCells P L).card : ℝ) ≤
              Real.log (minorDetNorm H E I 0) ∧
            let UR : Finset (Orbital (latticeCells P L) b) :=
              Finset.univ.filter fun u =>
                u.1.1 ∉ coreCells P w L ∨ ∃ h : u.1.1 ∈ coreCells P w L, (⟨u.1.1, h⟩, u.2) ∈ I.HR
            let UC : Finset (Orbital (latticeCells P L) b) :=
              Finset.univ.filter fun v =>
                v.1.1 ∉ coreCells P w L ∨ ∃ h : v.1.1 ∈ coreCells P w L, (⟨v.1.1, h⟩, v.2) ∈ I.HC
            ∃ eMatch : {u // u ∈ UR} ≃ {v // v ∈ UC},
              ∀ u : {u // u ∈ UR},
                ((u.1.1.1, u.1.2), ((eMatch u).1.1.1, (eMatch u).1.2)) ∈ activePairs L := by
    have hK_H : collarRangeThreshold d b (symbolRange H) P.m P.M P.D ≤ K := by
      rw [hPm, hPM, hPD]
      exact (collarRangeThreshold_mono_r0 hm hM hD hH).trans hK
    have hpair_mem : ∀ (L : ℕ) (x y : Fin d → ℤ) (α1 α2 : Fin b),
        x ∈ collarCells P (symbolRange H) w L →
        y ∈ collarCells P (symbolRange H) w L →
        maxDistInt x y ≤ collarRangeThreshold d b (symbolRange H) P.m P.M P.D →
        ((x, α1), (y, α2)) ∈ activePairs L := by
      intro L x y α1 α2 hx hy hdist
      have hdistK : maxDistInt x y ≤ K := hdist.trans hK_H
      cases isBulk
      · simp only [activePairs, Bool.false_eq_true, ↓reduceIte, activeOrbitalPairs,
          Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
        exact ⟨⟨hx, hy⟩, hdistK⟩
      · simp only [activePairs, ↓reduceIte, activeOrbitalPairs,
          Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
        exact ⟨⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hy).1⟩, hdistK⟩
    rcases hw with rfl | ⟨rfl, rfl⟩
    · obtain ⟨C_patch, err5, hCp_pos, herr5_tend, h5_ev⟩ :=
        exists_balanced_large_core_minor hd hb H E S c hS hc_ne hexp hzero P
      have hrH : 1 ≤ symbolRange H := by unfold symbolRange; omega
      have h7_ev := lemma_6_1_bounded_range_matching (r0 := symbolRange H) hd hb hrH P C_patch hCp_pos
      refine ⟨err5, herr5_tend, ?_⟩
      filter_upwards [h5_ev, h7_ev] with L h5 h7
      rcases h5 with ⟨I, hdet_pos, hlog_lb, hpatch⟩
      rcases h7 I hpatch with ⟨eMatch, hmatch⟩
      exact ⟨I, hdet_pos, hlog_lb, eMatch, fun u =>
        hpair_mem L u.1.1.1 (eMatch u).1.1.1 u.1.2 (eMatch u).1.2
          (hmatch u).1 (hmatch u).2.1 (hmatch u).2.2⟩
    · obtain ⟨C_patch, err5, hCp_pos, herr5_tend, h5_ev⟩ :=
        exists_balanced_large_core_minor_planar hb H E S c hS hc_ne hexp hzero P
      have hrH : 1 ≤ symbolRange H := by unfold symbolRange; omega
      have h7_ev := lemma_6_1_planar_matching (r0 := symbolRange H) hb hrH P C_patch hCp_pos
      refine ⟨err5, herr5_tend, ?_⟩
      filter_upwards [h5_ev, h7_ev] with L h5 h7
      rcases h5 with ⟨I, hdet_pos, hlog_lb, hpatch⟩
      rcases h7 I hpatch with ⟨eMatch, hmatch⟩
      exact ⟨I, hdet_pos, hlog_lb, eMatch, fun u =>
        hpair_mem L u.1.1.1 (eMatch u).1.1.1 u.1.2 (eMatch u).1.2
          (hmatch u).1 (hmatch u).2.1 (hmatch u).2.2⟩
  obtain ⟨err5, herr5_tend, hminor_ev⟩ := hminor_match
  -- 4. Universal probabilistic constants from Lemmas 7.3 and 7.4
  let C_deg : ℝ := (b : ℝ) ^ 2 * ((2 * K + 1 : ℕ) : ℝ) ^ d + 1
  have hCdeg_pos : 0 < C_deg := by positivity
  obtain ⟨C_int, ω_rot, hCint_nn, hω_tend, hL73⟩ :=
    lemma_7_3_common_phase_rotation B0 C0 α C_deg hB0 hC0 hα hCdeg_pos
  obtain ⟨s0, C_doob, hs0_pos, hCdoob_pos, hL74⟩ :=
    lemma_7_4_doob_concentration B0 C0 α hB0 hC0 hα
  -- 5. Combine eventual conditions into a single threshold `L0`
  have hN_ge_one : ∀ᶠ L : ℕ in atTop, 1 ≤ (latticeCells P L).card := by
    filter_upwards [hc1_ev, eventually_gt_atTop (Nat.ceil (c1⁻¹) + 1)] with L hL hLbig
    have hL1 : (1 : ℝ) ≤ c1 * (L : ℝ) ^ d := by
      have hLge : c1⁻¹ < (L : ℝ) := lt_of_le_of_lt (Nat.le_ceil _)
        (by exact_mod_cast (by omega : Nat.ceil (c1⁻¹) < L))
      have h1 : 1 < c1 * (L : ℝ) := by
        have := mul_lt_mul_of_pos_left hLge hc1_pos
        rwa [mul_inv_cancel₀ hc1_pos.ne'] at this
      have hpow : (L : ℝ) ≤ (L : ℝ) ^ d := by
        calc (L : ℝ) = (L : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (L : ℝ) ^ d := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ L)) (by omega)
      nlinarith
    exact_mod_cast (hL1.trans hL.1)
  have hgood_ev : ∀ᶠ L : ℕ in atTop,
      1 ≤ L ∧
      1 ≤ (latticeCells P L).card ∧
      c1 * (L : ℝ) ^ d ≤ ((latticeCells P L).card : ℝ) ∧
      (((latticeCells P L) \ (coreCells P w L)).card : ℝ) ≤ C_S * w L * (L : ℝ) ^ (d - 1) ∧
      ((holeStrip P (symbolRange H) w L).card : ℝ) ≤ C_strip * (L : ℝ) ^ (d - 1) ∧
      (∀ z : ((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b) → ℂ,
        (∀ e ∈ activePairs L, ‖z e‖ ≤ B0) →
        let D := (perturbedMatrix H (latticeCells P L) (activePairs L) (ε L) z -
          E • (1 : Matrix _ _ ℂ)).det
        D ≠ 0 →
        ((latticeCells P L).card : ℝ)⁻¹ * Real.log ‖D‖ ≤ φ + errUp L) ∧
      (∃ (I : AllowedCoreMinor P (symbolRange H) w L b),
        0 < minorDetNorm H E I 0 ∧
        ((coreCells P w L).card : ℝ) * φ - err5 L * ((latticeCells P L).card : ℝ) ≤
          Real.log (minorDetNorm H E I 0) ∧
        let UR : Finset (Orbital (latticeCells P L) b) :=
          Finset.univ.filter fun u =>
            u.1.1 ∉ coreCells P w L ∨ ∃ h : u.1.1 ∈ coreCells P w L, (⟨u.1.1, h⟩, u.2) ∈ I.HR
        let UC : Finset (Orbital (latticeCells P L) b) :=
          Finset.univ.filter fun v =>
            v.1.1 ∉ coreCells P w L ∨ ∃ h : v.1.1 ∈ coreCells P w L, (⟨v.1.1, h⟩, v.2) ∈ I.HC
        ∃ eMatch : {u // u ∈ UR} ≃ {v // v ∈ UC},
          ∀ u : {u // u ∈ UR},
            ((u.1.1.1, u.1.2), ((eMatch u).1.1.1, (eMatch u).1.2)) ∈ activePairs L) := by
    filter_upwards [eventually_ge_atTop 1, hN_ge_one, hc1_ev, hCS_ev, hCstrip_ev, herrUp_ev,
      hminor_ev] with L hL1 hN1 hc1 hCS hCst hUp hMin
    exact ⟨hL1, hN1, hc1.1, hCS, hCst, hUp, hMin⟩
  obtain ⟨L0, hL0⟩ := Filter.eventually_atTop.mp hgood_ev
  -- 6. For each `L ≥ L0`, extract the rotation function `f L`, a.s. nonvanishing, expectation bounds, and Doob tail
  let C_match_ratio : ℝ := (b : ℝ) * (C_S + C_strip) / c1
  have hCmr_nn : 0 ≤ C_match_ratio := by positivity
  let errLow_seq : ℕ → ℝ := fun L =>
    C_match_ratio * (w L / (L : ℝ)) * |Real.log (ε L)| +
      (C_S / c1) * (w L / (L : ℝ)) * |φ| + |err5 L|
  have herrLow_tend : Tendsto errLow_seq atTop (nhds 0) := by
    have h1 : Tendsto (fun L => C_match_ratio * (w L / (L : ℝ)) * |Real.log (ε L)|) atTop (nhds 0) := by
      simpa [mul_assoc] using hAmp.const_mul C_match_ratio
    have h2 : Tendsto (fun L => (C_S / c1) * (w L / (L : ℝ)) * |φ|) atTop (nhds 0) := by
      simpa [mul_assoc] using ((hw_ratio.const_mul (C_S / c1)).mul_const |φ|)
    have h3 : Tendsto (fun L => |err5 L|) atTop (nhds 0) := by
      simpa using herr5_tend.abs
    simpa [errLow_seq] using (h1.add h2).add h3
  have hperL : ∀ L : ℕ, L0 ≤ L →
      (∀ᵐ sample ∂Pmeas, (X L sample - E • (1 : Matrix _ _ ℂ)).det ≠ 0) ∧
      Integrable (fun sample => Real.log ‖(X L sample - E • (1 : Matrix _ _ ℂ)).det‖) Pmeas ∧
      (∃ fL : ℝ → ℝ,
        fL 0 - C_int * (C_match_ratio * (w L / (L : ℝ))) ≤
          ((latticeCells P L).card : ℝ)⁻¹ *
            (∫ sample, Real.log ‖(X L sample - E • (1 : Matrix _ _ ℂ)).det‖ ∂Pmeas) ∧
        IntervalIntegrable fL MeasureTheory.volume 0 (2 * Real.pi) ∧
        φ - errLow_seq L ≤ (∫ τ in (0 : ℝ)..(2 * Real.pi), fL τ) / (2 * Real.pi) ∧
        (∀ τ : ℝ, fL τ ≤ φ + errUp L) ∧
        (∀ τ : ℝ, |fL τ - fL 0| ≤ ω_rot |τ|)) ∧
      ((latticeCells P L).card : ℝ)⁻¹ *
          (∫ sample, Real.log ‖(X L sample - E • (1 : Matrix _ _ ℂ)).det‖ ∂Pmeas) ≤
        φ + errUp L ∧
      (∀ (t_cut s : ℝ), 0 < s → s ≤ s0 / 4 →
        Pmeas {sample | Real.log ‖(X L sample - E • (1 : Matrix _ _ ℂ)).det‖ < t_cut} ≤
          ENNReal.ofReal (Real.exp
            (-s * ((∫ sample, Real.log ‖(X L sample - E • (1 : Matrix _ _ ℂ)).det‖ ∂Pmeas) - t_cut) +
              C_doob * C_deg * s ^ 2 * ((latticeCells P L).card : ℝ)))) := by
    intro L hL
    rcases hL0 L hL with ⟨hL1, hN1, hc1L, hCSL, hCstL, hUpL, ⟨I, hdet_pos, hlog_lb, eMatch, hMatch_act⟩⟩
    let UR : Finset (Orbital (latticeCells P L) b) :=
      Finset.univ.filter fun u =>
        u.1.1 ∉ coreCells P w L ∨ ∃ h : u.1.1 ∈ coreCells P w L, (⟨u.1.1, h⟩, u.2) ∈ I.HR
    let UC : Finset (Orbital (latticeCells P L) b) :=
      Finset.univ.filter fun v =>
        v.1.1 ∉ coreCells P w L ∨ ∃ h : v.1.1 ∈ coreCells P w L, (⟨v.1.1, h⟩, v.2) ∈ I.HC
    -- Step 6a: All geometric cardinality bounds BEFORE touching `matching_coeff_extraction_Q0`!
    have hactive_le : ((activePairs L).card : ℝ) ≤ C_deg * ((latticeCells P L).card : ℝ) := by
      have hsub_act : activePairs L ⊆ activeOrbitalPairs (latticeCells P L) b K := by
        cases isBulk
        · intro p hp
          simp only [activePairs, Bool.false_eq_true, ↓reduceIte, activeOrbitalPairs,
            Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨⟨⟨(Finset.mem_filter.mp hp.1.1.1).1, hp.1.1.2⟩,
            ⟨(Finset.mem_filter.mp hp.1.2.1).1, hp.1.2.2⟩⟩, hp.2⟩
        · exact Finset.Subset.rfl
      have h1 : ((activePairs L).card : ℝ) ≤ ((activeOrbitalPairs (latticeCells P L) b K).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub_act)
      have h2 := card_activeOrbitalPairs_le (b := b) (latticeCells P L) K
      have hN_nn : (0 : ℝ) ≤ ((latticeCells P L).card : ℝ) := Nat.cast_nonneg _
      have : ((b : ℝ) ^ 2 * ((2 * K + 1 : ℕ) : ℝ) ^ d) * ((latticeCells P L).card : ℝ) ≤
          C_deg * ((latticeCells P L).card : ℝ) := by
        dsimp only [C_deg]; nlinarith
      exact h1.trans (h2.trans this)
    have hUR_card_le : (UR.card : ℝ) ≤ (b : ℝ) * (C_S + C_strip) * w L * (L : ℝ) ^ (d - 1) := by
      let S_sites : Finset (Fin d → ℤ) :=
        ((latticeCells P L) \ (coreCells P w L)) ∪ holeStrip P (symbolRange H) w L
      have hUR_sub : UR ⊆ (Finset.univ.filter fun u : Orbital (latticeCells P L) b => u.1.1 ∈ S_sites) := by
        intro u hu
        rw [Finset.mem_filter] at hu ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases hu.2 with hnotA | ⟨hA, hHR⟩
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨u.1.2, hnotA⟩)
        · exact Finset.mem_union_right _ (I.hHR_strip _ hHR)
      have hcard_sites : (Finset.univ.filter fun u : Orbital (latticeCells P L) b => u.1.1 ∈ S_sites).card ≤
          S_sites.card * b := by
        let emb : {u : Orbital (latticeCells P L) b // u.1.1 ∈ S_sites} → (Fin d → ℤ) × Fin b :=
          fun u => (u.1.1.1, u.1.2)
        have hinj : Function.Injective emb := by
          intro x y hxy
          have h1 : x.1.1.1 = y.1.1.1 := congrArg (Prod.fst : (Fin d → ℤ) × Fin b → Fin d → ℤ) hxy
          have h2 : x.1.2 = y.1.2 := congrArg (Prod.snd : (Fin d → ℤ) × Fin b → Fin b) hxy
          exact Subtype.ext (Prod.ext (Subtype.ext h1) h2)
        have h1 : (Finset.univ.filter fun u : Orbital (latticeCells P L) b => u.1.1 ∈ S_sites).card =
            Fintype.card {u : Orbital (latticeCells P L) b // u.1.1 ∈ S_sites} := by
          rw [Fintype.card_subtype]
        rw [h1]
        have hsub_img : Finset.univ.image emb ⊆ S_sites ×ˢ (Finset.univ : Finset (Fin b)) := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨u, _, rfl⟩
          exact Finset.mem_product.mpr ⟨u.2, Finset.mem_univ _⟩
        calc
          Fintype.card {u : Orbital (latticeCells P L) b // u.1.1 ∈ S_sites}
              = (Finset.univ.image emb).card := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
          _ ≤ (S_sites ×ˢ (Finset.univ : Finset (Fin b))).card := Finset.card_le_card hsub_img
          _ = S_sites.card * b := by simp [Finset.card_product]
      have hS_le : (S_sites.card : ℝ) ≤ (C_S + C_strip) * w L * (L : ℝ) ^ (d - 1) := by
        have h1 : S_sites.card ≤ ((latticeCells P L) \ (coreCells P w L)).card +
            (holeStrip P (symbolRange H) w L).card := Finset.card_union_le _ _
        have h2 : (S_sites.card : ℝ) ≤ C_S * w L * (L : ℝ) ^ (d - 1) + C_strip * (L : ℝ) ^ (d - 1) := by
          have : (S_sites.card : ℝ) ≤ (((latticeCells P L) \ (coreCells P w L)).card : ℝ) +
              ((holeStrip P (symbolRange H) w L).card : ℝ) := by exact_mod_cast h1
          linarith
        have hw1 : 1 ≤ w L := collarWidth_ge_one w hw L hL1
        have h3 : C_strip * (L : ℝ) ^ (d - 1) ≤ C_strip * w L * (L : ℝ) ^ (d - 1) := by
          nlinarith [hCstrip_pos, pow_nonneg (Nat.cast_nonneg L : (0 : ℝ) ≤ (L : ℝ)) (d - 1)]
        linarith
      have hcard_UR : (UR.card : ℝ) ≤ (S_sites.card : ℝ) * (b : ℝ) := by
        have : UR.card ≤ S_sites.card * b := (Finset.card_le_card hUR_sub).trans hcard_sites
        exact_mod_cast this
      have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
      nlinarith
    have hLposR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hNposR : (0 : ℝ) < ((latticeCells P L).card : ℝ) := Nat.cast_pos.mpr (by omega)
    have hLd : (L : ℝ) ^ d = (L : ℝ) * (L : ℝ) ^ (d - 1) := by
      have hd1 : d = (d - 1) + 1 := by omega
      conv_lhs => rw [hd1, pow_succ']
    have hw_nn : 0 ≤ w L := zero_le_one.trans (collarWidth_ge_one w hw L hL1)
    have hUR_ratio : (UR.card : ℝ) / ((latticeCells P L).card : ℝ) ≤ C_match_ratio * (w L / (L : ℝ)) := by
      have hden_pos : 0 < c1 * (L : ℝ) ^ d := mul_pos hc1_pos (pow_pos hLposR d)
      calc
        (UR.card : ℝ) / ((latticeCells P L).card : ℝ)
            ≤ ((b : ℝ) * (C_S + C_strip) * w L * (L : ℝ) ^ (d - 1)) / (c1 * (L : ℝ) ^ d) :=
              div_le_div₀ (by positivity) hUR_card_le hden_pos hc1L
        _ = C_match_ratio * (w L / (L : ℝ)) := by
              dsimp only [C_match_ratio]; rw [hLd]
              have h1 : (L : ℝ) ^ (d - 1) ≠ 0 := (pow_pos hLposR (d - 1)).ne'
              calc
                ((b : ℝ) * (C_S + C_strip) * w L * (L : ℝ) ^ (d - 1)) / (c1 * ((L : ℝ) * (L : ℝ) ^ (d - 1)))
                    = (((b : ℝ) * (C_S + C_strip) * w L) * (L : ℝ) ^ (d - 1)) / ((c1 * (L : ℝ)) * (L : ℝ) ^ (d - 1)) := by ring
                _ = ((b : ℝ) * (C_S + C_strip) * w L) / (c1 * (L : ℝ)) := mul_div_mul_right _ _ h1
                _ = (b : ℝ) * (C_S + C_strip) / c1 * (w L / (L : ℝ)) := by ring
    have hlogD0_lb : φ - errLow_seq L ≤
        ((latticeCells P L).card : ℝ)⁻¹ * ((UR.card : ℝ) * Real.log (ε L) + Real.log (minorDetNorm H E I 0)) := by
      have hcore_sub : coreCells P w L ⊆ latticeCells P L := fun x hx => (Finset.mem_filter.mp hx).1
      have hcard_split : ((coreCells P w L).card : ℝ) =
          ((latticeCells P L).card : ℝ) - (((latticeCells P L) \ (coreCells P w L)).card : ℝ) := by
        have := Finset.card_sdiff_add_card_eq_card hcore_sub
        have hcast : (((latticeCells P L) \ (coreCells P w L)).card : ℝ) +
            ((coreCells P w L).card : ℝ) = ((latticeCells P L).card : ℝ) := by exact_mod_cast this
        linarith
      have hshell_ratio :
          (((latticeCells P L) \ (coreCells P w L)).card : ℝ) / ((latticeCells P L).card : ℝ) ≤
            (C_S / c1) * (w L / (L : ℝ)) := by
        have hden_pos : 0 < c1 * (L : ℝ) ^ d := mul_pos hc1_pos (pow_pos hLposR d)
        calc
          (((latticeCells P L) \ (coreCells P w L)).card : ℝ) / ((latticeCells P L).card : ℝ)
              ≤ (C_S * w L * (L : ℝ) ^ (d - 1)) / (c1 * (L : ℝ) ^ d) :=
                div_le_div₀ (by positivity) hCSL hden_pos hc1L
          _ = (C_S / c1) * (w L / (L : ℝ)) := by
                rw [hLd]
                have h1 : (L : ℝ) ^ (d - 1) ≠ 0 := (pow_pos hLposR (d - 1)).ne'
                calc
                  (C_S * w L * (L : ℝ) ^ (d - 1)) / (c1 * ((L : ℝ) * (L : ℝ) ^ (d - 1)))
                      = ((C_S * w L) * (L : ℝ) ^ (d - 1)) / ((c1 * (L : ℝ)) * (L : ℝ) ^ (d - 1)) := by ring
                  _ = (C_S * w L) / (c1 * (L : ℝ)) := mul_div_mul_right _ _ h1
                  _ = C_S / c1 * (w L / (L : ℝ)) := by ring
      have h1 : ((latticeCells P L).card : ℝ)⁻¹ * Real.log (minorDetNorm H E I 0) ≥
          φ - (C_S / c1) * (w L / (L : ℝ)) * |φ| - |err5 L| := by
        have hdiv : ((coreCells P w L).card : ℝ) / ((latticeCells P L).card : ℝ) * φ - err5 L ≤
            ((latticeCells P L).card : ℝ)⁻¹ * Real.log (minorDetNorm H E I 0) := by
          have := mul_le_mul_of_nonneg_left hlog_lb (inv_nonneg.mpr hNposR.le)
          have hrew : ((latticeCells P L).card : ℝ)⁻¹ *
              (((coreCells P w L).card : ℝ) * φ - err5 L * ((latticeCells P L).card : ℝ)) =
              ((coreCells P w L).card : ℝ) / ((latticeCells P L).card : ℝ) * φ - err5 L := by
            rw [mul_sub, div_eq_inv_mul]
            have hcancel : ((latticeCells P L).card : ℝ)⁻¹ * (err5 L * ((latticeCells P L).card : ℝ)) = err5 L := by
              rw [mul_comm (err5 L), ← mul_assoc, inv_mul_cancel₀ hNposR.ne', one_mul]
            rw [hcancel]; ring
          linarith
        have hcr : ((coreCells P w L).card : ℝ) / ((latticeCells P L).card : ℝ) =
            1 - (((latticeCells P L) \ (coreCells P w L)).card : ℝ) / ((latticeCells P L).card : ℝ) := by
          rw [hcard_split, sub_div, div_self hNposR.ne']
        rw [hcr] at hdiv
        have hphi_err : -((((latticeCells P L) \ (coreCells P w L)).card : ℝ) / ((latticeCells P L).card : ℝ)) * φ ≥
            -((C_S / c1) * (w L / (L : ℝ)) * |φ|) := by
          have hle1 : (((latticeCells P L) \ (coreCells P w L)).card : ℝ) / ((latticeCells P L).card : ℝ) * φ ≤
              (((latticeCells P L) \ (coreCells P w L)).card : ℝ) / ((latticeCells P L).card : ℝ) * |φ| :=
            mul_le_mul_of_nonneg_left (le_abs_self φ) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          have hle2 : (((latticeCells P L) \ (coreCells P w L)).card : ℝ) / ((latticeCells P L).card : ℝ) * |φ| ≤
              (C_S / c1) * (w L / (L : ℝ)) * |φ| :=
            mul_le_mul_of_nonneg_right hshell_ratio (abs_nonneg φ)
          linarith
        have herr5_le : err5 L ≤ |err5 L| := le_abs_self _
        linarith
      have h2 : ((latticeCells P L).card : ℝ)⁻¹ * ((UR.card : ℝ) * Real.log (ε L)) ≥
          -C_match_ratio * (w L / (L : ℝ)) * |Real.log (ε L)| := by
        have hrew : ((latticeCells P L).card : ℝ)⁻¹ * ((UR.card : ℝ) * Real.log (ε L)) =
            ((UR.card : ℝ) / ((latticeCells P L).card : ℝ)) * Real.log (ε L) := by ring
        rw [hrew]
        have ha : -|Real.log (ε L)| ≤ Real.log (ε L) := neg_abs_le _
        have hb1 : ((UR.card : ℝ) / ((latticeCells P L).card : ℝ)) * (-|Real.log (ε L)|) ≤
            ((UR.card : ℝ) / ((latticeCells P L).card : ℝ)) * Real.log (ε L) :=
          mul_le_mul_of_nonneg_left ha (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        have hc1' : ((UR.card : ℝ) / ((latticeCells P L).card : ℝ)) * |Real.log (ε L)| ≤
            C_match_ratio * (w L / (L : ℝ)) * |Real.log (ε L)| :=
          mul_le_mul_of_nonneg_right hUR_ratio (abs_nonneg _)
        linarith
      rw [mul_add]; dsimp only [errLow_seq]; linarith
    -- Step 6b: Extract `Ppoly, Qpoly` and pass straight into opaque `fixed_energy_prob_assembly`
    have hExt := matching_coeff_extraction_Q0 H E P (symbolRange H) w L (activePairs L)
      I UR UC rfl rfl eMatch hMatch_act (ε L)
    let matchedEdges : Finset (((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b)) :=
      Finset.univ.image fun u : {u // u ∈ UR} =>
        ((u.1.1.1, u.1.2), ((eMatch u).1.1.1, (eMatch u).1.2))
    let unmatchedEdges := activePairs L \ matchedEdges
    let eM : Fin matchedEdges.card ≃ {e // e ∈ matchedEdges} :=
      (Fintype.equivFinOfCardEq (by simp)).symm
    let eU : Fin unmatchedEdges.card ≃ {e // e ∈ unmatchedEdges} :=
      (Fintype.equivFinOfCardEq (by simp)).symm
    let evalMat : (Fin matchedEdges.card ⊕ Fin unmatchedEdges.card → ℂ) →
        Matrix (Orbital (latticeCells P L) b) (Orbital (latticeCells P L) b) ℂ :=
      fun z =>
        perturbedMatrix H (latticeCells P L) (activePairs L) (ε L) (fun edge =>
          if hm : edge ∈ matchedEdges then z (Sum.inl (eM.symm ⟨edge, hm⟩))
          else if hu : edge ∈ unmatchedEdges then z (Sum.inr (eU.symm ⟨edge, hu⟩))
          else 0)
    let Ppoly : (Fin matchedEdges.card ⊕ Fin unmatchedEdges.card → ℂ) → ℂ :=
      fun z => (evalMat z - E • (1 : Matrix _ _ ℂ)).det
    let Qpoly : (Fin unmatchedEdges.card → ℂ) → ℂ := fun u =>
      ∑ s : Finset (Fin matchedEdges.card),
        ((-1 : ℂ) ^ (matchedEdges.card - s.card)) *
          Ppoly (Sum.elim (fun i => if i ∈ s then (1 : ℂ) else 0) u)
    rcases hExt with ⟨hm_card, hP_ma, hQ_ma, hQ0_norm⟩
    have hmatch_sub : matchedEdges ⊆ activePairs L := by
      intro edge hedge
      rcases Finset.mem_image.mp hedge with ⟨u, _, rfl⟩
      exact hMatch_act u
    let eSplit : Fin matchedEdges.card ⊕ Fin unmatchedEdges.card ≃ {e // e ∈ activePairs L} :=
      finsetSplitEquiv hmatch_sub eM eU
    let ξ_split : Fin matchedEdges.card ⊕ Fin unmatchedEdges.card → Ω → ℂ :=
      fun i sample => ξ L (eSplit i).1 sample
    have hind_split : iIndepFun ξ_split Pmeas := (hind L).precomp eSplit.injective
    have hadm_split : ∀ i, IsAdmissibleEntry Pmeas B0 C0 α (ξ_split i) := fun i =>
      ⟨hmeas L (eSplit i).1 (eSplit i).2, hbound L (eSplit i).1 (eSplit i).2,
        hanti L (eSplit i).1 (eSplit i).2⟩
    have hP_eval_eq : ∀ sample : Ω,
        Ppoly (fun i => ξ_split i sample) = (X L sample - E • (1 : Matrix _ _ ℂ)).det := fun sample =>
      congrArg (fun M => (M - E • (1 : Matrix _ _ ℂ)).det)
        (perturbedMatrix_congr_on_active H (latticeCells P L) (activePairs L) (ε L) _ _
          (fun edge hmem => finsetSplit_reconstruct hmatch_sub eM eU (fun e => ξ L e sample) edge hmem))
    have hQ0_ne : Qpoly 0 ≠ 0 := by
      have hpos : 0 < ‖Qpoly 0‖ := by
        rw [hQ0_norm]
        exact mul_pos (pow_pos (abs_pos.mpr (hε_pos L).ne') _) hdet_pos
      exact norm_pos_iff.mp hpos
    have hMtot_le : ((matchedEdges.card + unmatchedEdges.card : ℕ) : ℝ) ≤
        C_deg * ((latticeCells P L).card : ℝ) := by
      have h1 := Finset.card_sdiff_add_card_eq_card hmatch_sub
      have heq : matchedEdges.card + unmatchedEdges.card = (activePairs L).card := by
        dsimp only [unmatchedEdges]; omega
      rw [heq]; exact hactive_le
    have hMunm_le : (unmatchedEdges.card : ℝ) ≤ C_deg * ((latticeCells P L).card : ℝ) :=
      (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans hactive_le
    have hmatch_ratio : (matchedEdges.card : ℝ) / ((latticeCells P L).card : ℝ) ≤
        C_match_ratio * (w L / (L : ℝ)) := by
      rw [hm_card]; exact hUR_ratio
    have hQ0_lb : φ - errLow_seq L ≤ ((latticeCells P L).card : ℝ)⁻¹ * Real.log ‖Qpoly 0‖ := by
      have hlogQ0 : Real.log ‖Qpoly 0‖ =
          (UR.card : ℝ) * Real.log (ε L) + Real.log (minorDetNorm H E I 0) := by
        rw [hQ0_norm, hm_card,
          Real.log_mul (pow_ne_zero _ (abs_ne_zero.mpr (hε_pos L).ne')) hdet_pos.ne',
          Real.log_pow, abs_of_pos (hε_pos L)]
      rw [hlogQ0]; exact hlogD0_lb
    have hP_ub : ∀ z : Fin matchedEdges.card ⊕ Fin unmatchedEdges.card → ℂ,
        (∀ i, ‖z i‖ ≤ B0) → Ppoly z ≠ 0 →
        ((latticeCells P L).card : ℝ)⁻¹ * Real.log ‖Ppoly z‖ ≤ φ + errUp L := by
      intro z hz hPz
      let zEdge : ((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b) → ℂ := fun edge =>
        if hm : edge ∈ matchedEdges then z (Sum.inl (eM.symm ⟨edge, hm⟩))
        else if hu' : edge ∈ unmatchedEdges then z (Sum.inr (eU.symm ⟨edge, hu'⟩))
        else 0
      have hzEdge : ∀ edge ∈ activePairs L, ‖zEdge edge‖ ≤ B0 := by
        intro edge hedge
        by_cases hm : edge ∈ matchedEdges
        · simp only [zEdge, hm, ↓reduceDIte]; exact hz _
        · have hu' : edge ∈ unmatchedEdges := Finset.mem_sdiff.mpr ⟨hedge, hm⟩
          simp only [zEdge, hm, hu', ↓reduceDIte]; exact hz _
      exact hUpL zEdge hzEdge hPz
    exact fixed_energy_prob_assembly Pmeas hN1 hB0 hC0 hα hCint_nn hCdoob_pos
      Ppoly Qpoly hP_ma hQ_ma (fun _ => rfl) hQ0_ne ξ_split hind_split hadm_split
      (fun sample => (X L sample - E • (1 : Matrix _ _ ℂ)).det) hP_eval_eq
      hMunm_le hMtot_le hmatch_ratio hP_ub hQ0_lb
      (fun P' Q' ξ' => hL73 Pmeas P' Q' ξ')
      (fun P' hP' hPne' ξ' h1 h2 => hL74 Pmeas P' hP' hPne' ξ' h1 h2)
  -- 7. Invoke `borel_cantelli_as_limit`
  refine borel_cantelli_as_limit Pmeas (fun L => (latticeCells P L).card)
    (fun L sample => (X L sample - E • (1 : Matrix _ _ ℂ)).det)
    φ c1 C_int C_doob C_deg s0 ω_rot errUp errLow_seq (fun L => C_match_ratio * (w L / (L : ℝ))) L0
    hc1_pos hCdoob_pos hCdeg_pos hs0_pos hω_tend herrUp_tend herrLow_tend
    (by simpa using hw_ratio.const_mul C_match_ratio) ?_ ?_ hperL
  · intro L hL
    have ⟨hL1, hN1, hc1L, _, _, _, _⟩ := hL0 L hL
    refine ⟨hN1, ?_⟩
    have hL_le_Ld : (L : ℝ) ≤ (L : ℝ) ^ d := by
      calc (L : ℝ) = (L : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (L : ℝ) ^ d := pow_le_pow_right₀ (Nat.one_le_cast.mpr hL1) (by omega)
    nlinarith [hc1_pos]
  · intro sample L hL hnz
    exact (hL0 L hL).2.2.2.2.2.1 (fun e => ξ L e sample) (fun e he => hbound L e he sample) hnz

/-- **Complete proof of Theorem 1** (`thm_1_universal_amoeba_ronkin_spectral_law`). -/
theorem thm_1_proof
    (d b r0 : ℕ) (m M D : ℝ)
    (hd : 2 ≤ d) (hb : 1 ≤ b) (hr0 : 1 ≤ r0)
    (hm : 0 < m) (hM : m ≤ M) (hD : 0 ≤ D) :
    ∃ Kstar : ℕ,
      ∀ (K : ℕ), Kstar ≤ K →
      ∀ (H : Symbol d b), symbolRange H ≤ r0 →
      ∀ (P : RadialProfile d), P.m = m → P.M = M → P.D = D →
      ∀ (w : ℕ → ℝ), (w = defaultCollarWidth d ∨ (d = 2 ∧ w = planarCollarWidth)) →
      ∀ (isBulk : Bool) (ε : ℕ → ℝ),
        (∀ L : ℕ, 0 < ε L) →
        (if isBulk then Tendsto ε atTop (nhds 0) else ∃ C : ℝ, ∀ L : ℕ, ε L ≤ C) →
        Tendsto (fun L : ℕ => (w L / (L : ℝ)) * |Real.log (ε L)|) atTop (nhds 0) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (Pmeas : Measure Ω) [IsProbabilityMeasure Pmeas]
        (ξ : ℕ → ((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b) → Ω → ℂ),
        let activePairs : ℕ → Finset (((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b)) :=
          fun L =>
            if isBulk then activeOrbitalPairs (latticeCells P L) b K
            else activeOrbitalPairs (collarCells P (symbolRange H) w L) b K
        IsBoundedDisorderEnsemble Pmeas activePairs ξ →
        let X : (L : ℕ) → Ω →
            Matrix (Orbital (latticeCells P L) b) (Orbital (latticeCells P L) b) ℂ :=
          fun L sample => perturbedMatrix H (latticeCells P L) (activePairs L) (ε L) (fun e => ξ L e sample)
        (∀ E : ℂ, constCoeffCharPoly H E ≠ 0 →
          ∀ᵐ sample ∂Pmeas,
            (∀ᶠ L : ℕ in atTop, (X L sample - E • (1 : Matrix _ _ ℂ)).det ≠ 0) ∧
            Tendsto (fun L : ℕ =>
              ((latticeCells P L).card : ℝ)⁻¹ *
                Real.log ‖(X L sample - E • (1 : Matrix _ _ ℂ)).det‖)
              atTop (nhds (amoebaPotentialReal H E))) ∧
        (∀ᵐ sample ∂Pmeas, ∀ᵐ E : ℂ ∂(volume : Measure ℂ),
          Tendsto (fun L : ℕ =>
            ((latticeCells P L).card : ℝ)⁻¹ *
              Real.log ‖(X L sample - E • (1 : Matrix _ _ ℂ)).det‖)
            atTop (nhds (amoebaPotentialReal H E))) ∧
        (∃ μ_lim : Measure ℂ,
          IsProbabilityMeasure μ_lim ∧
          IsDistributionalLaplacianPotential b (amoebaPotentialReal H) μ_lim ∧
          ∀ᵐ sample ∂Pmeas, WeaklyConvergesTo (fun L => empiricalSpectralMeasure (X L sample)) μ_lim) := by
  refine ⟨collarRangeThreshold d b r0 m M D, ?_⟩
  intro K hK H hH P hPm hPM hPD w hw isBulk ε hε_pos hε_mode hAmp Ω _ Pmeas _ ξ activePairs hdis X
  have hFixed : ∀ E : ℂ, constCoeffCharPoly H E ≠ 0 →
      ∀ᵐ sample ∂Pmeas,
        (∀ᶠ L : ℕ in atTop, (X L sample - E • (1 : Matrix _ _ ℂ)).det ≠ 0) ∧
        Tendsto (fun L : ℕ =>
          ((latticeCells P L).card : ℝ)⁻¹ *
            Real.log ‖(X L sample - E • (1 : Matrix _ _ ℂ)).det‖)
          atTop (nhds (amoebaPotentialReal H E)) := by
    intro E hE
    obtain ⟨S, c, hc_ne, hc_out, hc0, hexp⟩ := charPolySymbol_laurent_expansion H E
    have h0S : (0 : Fin d → ℤ) ∈ S := by
      by_contra hnot
      exact hE (hc0 ▸ hc_out 0 hnot)
    have hS : S.Nonempty := ⟨0, h0S⟩
    have hzero : (0 : Fin d → ℝ) ∈ convexHull ℝ ((S.image siteToReal : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
      apply subset_convexHull
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨0, h0S, ?_⟩)
      ext j; simp [siteToReal]
    exact fixed_energy_as_convergence_of_convexHull d b r0 m M D hd hb hr0 hm hM hD
      K hK H hH P hPm hPM hPD w hw isBulk ε hε_pos hε_mode hAmp Pmeas ξ hdis E S c hS hc_ne hexp hzero
  have hPlanar : ∀ᵐ sample ∂Pmeas, ∀ᵐ E : ℂ ∂(volume : Measure ℂ),
      Tendsto (fun L : ℕ =>
        ((latticeCells P L).card : ℝ)⁻¹ *
          Real.log ‖(X L sample - E • (1 : Matrix _ _ ℂ)).det‖)
        atTop (nhds (amoebaPotentialReal H E)) := by
    have hfin := constCoeffCharPoly_zeros_finite H
    have hae_E : ∀ᵐ E : ℂ ∂(volume : Measure ℂ), constCoeffCharPoly H E ≠ 0 := by
      have hmeas0 : (volume : Measure ℂ) {E : ℂ | constCoeffCharPoly H E = 0} = 0 :=
        hfin.measure_zero volume
      exact ae_iff.mpr (by simpa using hmeas0)
    have hX_meas : ∀ L i j, Measurable (fun sample => X L sample i j) := by
      intro L i j
      rcases hdis with ⟨B0, C0, α, _, _, _, hmeas, _, _, _⟩
      unfold X perturbedMatrix
      simp only [Matrix.of_apply]
      by_cases hmem : ((i.1.1, i.2), (j.1.1, j.2)) ∈ activePairs L
      · simp only [hmem, ↓reduceIte]
        exact measurable_const.add (measurable_const.mul (hmeas L _ hmem))
      · simp only [hmem, ↓reduceIte, add_zero]
        exact measurable_const
    refine fubini_fixedE_to_ae_omega_ae_E Pmeas (fun L => (latticeCells P L).card) X hX_meas
      (amoebaPotentialReal H) (measurable_amoebaPotentialReal H) ?_
    filter_upwards [hae_E] with E hE
    filter_upwards [hFixed E hE] with sample hs
    exact hs.2
  refine ⟨hFixed, hPlanar, ?_⟩
  rcases hdis with ⟨B0, C0, α, hB0, _, _, _, _, hbound, _⟩
  have hε_bdd : ∃ C_ε : ℝ, 0 ≤ C_ε ∧ ∀ L : ℕ, ε L ≤ C_ε := by
    cases isBulk
    · rcases hε_mode with ⟨C, hC⟩
      exact ⟨max 0 C, le_max_left _ _, fun L => (hC L).trans (le_max_right _ _)⟩
    · have hbd := hε_mode.bddAbove_range
      rcases hbd with ⟨C, hC⟩
      exact ⟨max 0 C, le_max_left _ _, fun L => (hC ⟨L, rfl⟩).trans (le_max_right _ _)⟩
  rcases hε_bdd with ⟨C_ε, hCε_nn, hCε⟩
  obtain ⟨R_spec, hR_pos, hR_bound⟩ := perturbedMatrix_eigenvalue_bound H K B0 C_ε (by linarith) hCε_nn
  obtain ⟨c1, _, hc1_pos, _, hc1_ev⟩ :=
    (latticeCells_volume_and_collar_bounds hd (symbolRange H) (by unfold symbolRange; omega) P w hw).1
  have hN_pos : ∀ᶠ L : ℕ in atTop, 1 ≤ (latticeCells P L).card := by
    filter_upwards [hc1_ev, eventually_gt_atTop (Nat.ceil (c1⁻¹) + 1)] with L hL hLbig
    have hL1 : (1 : ℝ) ≤ c1 * (L : ℝ) ^ d := by
      have hLge : c1⁻¹ < (L : ℝ) := by
        have : (Nat.ceil (c1⁻¹) : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : Nat.ceil (c1⁻¹) < L)
        exact lt_of_le_of_lt (Nat.le_ceil _) this
      have h1 : 1 < c1 * (L : ℝ) := by
        have := mul_lt_mul_of_pos_left hLge hc1_pos
        rwa [mul_inv_cancel₀ hc1_pos.ne'] at this
      have hLge1 : (1 : ℝ) ≤ (L : ℝ) := by
        have : 1 ≤ L := by omega
        exact_mod_cast this
      have hpow : (L : ℝ) ≤ (L : ℝ) ^ d := by
        calc (L : ℝ) = (L : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (L : ℝ) ^ d := pow_le_pow_right₀ hLge1 (by omega)
      nlinarith
    have hcard : (1 : ℝ) ≤ ((latticeCells P L).card : ℝ) := hL1.trans hL.1
    exact_mod_cast hcard
  have hmoment : ∀ sample : Ω, ∃ C2 : ℝ, ∀ᶠ L : ℕ in atTop,
      ((b * (latticeCells P L).card : ℕ) : ℝ)⁻¹ *
        ((X L sample).charpoly.roots.map (fun z : ℂ => ‖z‖ ^ 2)).sum ≤ C2 := by
    intro sample
    refine ⟨R_spec ^ 2, ?_⟩
    filter_upwards [hN_pos] with L hNL
    have hactive_K : ∀ p ∈ activePairs L, maxDistInt p.1.1 p.2.1 ≤ K := by
      intro p hp
      cases isBulk
      · simp only [activePairs, Bool.false_eq_true, ↓reduceIte, activeOrbitalPairs,
          Finset.mem_filter] at hp
        exact hp.2
      · simp only [activePairs, ↓reduceIte, activeOrbitalPairs, Finset.mem_filter] at hp
        exact hp.2
    have hroots_le : ∀ z ∈ (X L sample).charpoly.roots, ‖z‖ ^ 2 ≤ R_spec ^ 2 := fun z hz => by
      have hle := hR_bound (latticeCells P L) (activePairs L) (ε L) (fun e => ξ L e sample)
        hactive_K (hε_pos L).le (hCε L) (fun p hp => hbound L p hp sample) z hz
      exact pow_le_pow_left₀ (norm_nonneg z) hle 2
    have hsum_le : ((X L sample).charpoly.roots.map (fun z : ℂ => ‖z‖ ^ 2)).sum ≤
        ((X L sample).charpoly.roots.card : ℝ) * R_spec ^ 2 := by
      have hgen : ∀ (m : Multiset ℂ), (∀ z ∈ m, ‖z‖ ^ 2 ≤ R_spec ^ 2) →
          (m.map (fun z : ℂ => ‖z‖ ^ 2)).sum ≤ (m.card : ℝ) * R_spec ^ 2 := by
        intro m
        induction m using Multiset.induction_on with
        | empty => intro _; simp
        | cons a s ih =>
          intro hm
          simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
            Nat.cast_one]
          have ha : ‖a‖ ^ 2 ≤ R_spec ^ 2 := hm a (Multiset.mem_cons_self a s)
          have hs := ih (fun z hz => hm z (Multiset.mem_cons_of_mem hz))
          linarith
      exact hgen _ hroots_le
    have hcard_le : (X L sample).charpoly.roots.card ≤ b * (latticeCells P L).card := by
      have hdeg := Polynomial.card_roots' (X L sample).charpoly
      have hcp_deg : (X L sample).charpoly.natDegree = Fintype.card (Orbital (latticeCells P L) b) :=
        Matrix.charpoly_natDegree_eq_dim (X L sample)
      have hdim : Fintype.card (Orbital (latticeCells P L) b) = b * (latticeCells P L).card := by
        simp [Orbital, mul_comm]
      omega
    have hpos_bN : (0 : ℝ) < ((b * (latticeCells P L).card : ℕ) : ℝ) := by
      have : 0 < b * (latticeCells P L).card := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this
    rw [inv_mul_le_iff₀ hpos_bN]
    have hcard_cast : ((X L sample).charpoly.roots.card : ℝ) ≤ ((b * (latticeCells P L).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr hcard_le
    nlinarith [sq_nonneg R_spec]
  have hne : ∃ sample0 : Ω, ∀ᵐ E : ℂ ∂(volume : Measure ℂ),
      Tendsto (fun L : ℕ =>
        ((latticeCells P L).card : ℝ)⁻¹ *
          Real.log ‖(X L sample0 - E • (1 : Matrix _ _ ℂ)).det‖)
        atTop (nhds (amoebaPotentialReal H E)) := by
    by_contra hall
    have hsub : (Set.univ : Set Ω) ⊆ {sample | ¬ ∀ᵐ E : ℂ ∂(volume : Measure ℂ),
        Tendsto (fun L : ℕ =>
          ((latticeCells P L).card : ℝ)⁻¹ *
            Real.log ‖(X L sample - E • (1 : Matrix _ _ ℂ)).det‖)
          atTop (nhds (amoebaPotentialReal H E))} := fun s _ hs => hall ⟨s, hs⟩
    have h0 : Pmeas Set.univ = 0 :=
      le_antisymm ((measure_mono hsub).trans (ae_iff.mp hPlanar).le) bot_le
    have h1 : Pmeas Set.univ = 1 := measure_univ
    rw [h1] at h0
    exact one_ne_zero h0
  obtain ⟨sample0, hsample0⟩ := hne
  have hcard : ∀ L, Fintype.card (Orbital (latticeCells P L) b) = b * (latticeCells P L).card := by
    intro L; simp [Orbital, mul_comm]
  obtain ⟨μ_lim, hμ_prob, hμ_lap, _⟩ :=
    deterministic_potential_to_weak_spectral_law hb (fun L => (latticeCells P L).card) hcard hN_pos
      (fun L => X L sample0) (amoebaPotentialReal H) (measurable_amoebaPotentialReal H)
      (hmoment sample0) hsample0
  refine ⟨μ_lim, hμ_prob, hμ_lap, ?_⟩
  filter_upwards [hPlanar] with sample hsample
  obtain ⟨μ_s, hμs_prob, hμs_lap, hμs_weak⟩ :=
    deterministic_potential_to_weak_spectral_law hb (fun L => (latticeCells P L).card) hcard hN_pos
      (fun L => X L sample) (amoebaPotentialReal H) (measurable_amoebaPotentialReal H)
      (hmoment sample) hsample
  have heq : μ_s = μ_lim :=
    @unique_measure_of_distributionalLaplacian b (amoebaPotentialReal H) μ_s μ_lim hμs_prob hμ_prob
      hμs_lap hμ_lap
  rwa [← heq]

end AmoebaRonkin.Pipeline.WP9b_Theorem1Assembly
end
