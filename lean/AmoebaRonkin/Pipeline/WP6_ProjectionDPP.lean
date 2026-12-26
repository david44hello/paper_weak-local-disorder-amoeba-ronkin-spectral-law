/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Compactness.Compact
public import AmoebaRonkin.Foundations.CauchyBinet
public import AmoebaRonkin.Paper.Statements
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Sequences
import Mathlib.Topology.MetricSpace.Basic

/-! # WP6: Lemma 5.1 (Projection Determinantal Point Process Concentration)

Self-contained finite-dimensional core of Section 5 (Lemma 5.1) and the Bernoulli-sum PGF
machinery also used in Corollary 9.2 (`d = 1`). Given a finite `m × N` complex matrix `M`,
compulsory/forbidden column sets, and an initial probability law `π_0` on admissible nonzero
`m`-column minors, constructs the maximum-entropy projection DPP limit with the same column
marginals, proves its subset-count PGF equals `∏ (1 - λ_i + λ_i z)` with `λ_i ∈ [0, 1]`,
derives Hoeffding concentration on every patch `W`, and extracts a single admissible minor
satisfying both the large log-determinant bound and simultaneous small patch imbalances. -/

@[expose] public section
noncomputable section

namespace AmoebaRonkin.Pipeline.WP6_ProjectionDPP

open Matrix Finset BigOperators Filter
open scoped Matrix Topology ComplexOrder

/-- Admissible `m`-column subset `I ⊆ Fin N`: contains all compulsory columns `comp` and no
forbidden columns `forb`, and has nonzero determinant `M[:, I]`. -/
def AdmissibleMinors {m N : ℕ} (M : Matrix (Fin m) (Fin N) ℂ)
    (comp forb : Finset (Fin N)) : Finset {I : Finset (Fin N) // I.card = m} :=
  Finset.univ.filter fun I =>
    comp ⊆ I.1 ∧ Disjoint forb I.1 ∧ (M.submatrix id (I.1.orderEmbOfFin I.2)).det ≠ 0

/-! ### Part 1: Shannon Entropy, Feasible Polytope Maximization, and KKT Multipliers -/

private lemma entropy_upper_bound {α : Type*} [Fintype α] [Nonempty α]
    (q : α → ℝ) (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∑ x : α, q x = 1) :
    ∑ x : α, Real.negMulLog (q x) ≤ Real.log (Fintype.card α : ℝ) := by
  set C : ℝ := (Fintype.card α : ℝ)
  have hC_pos : 0 < C := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ x : α,
      q x * Real.negMulLog C + C * Real.negMulLog (q x) ≤ 1 - C * q x := by
    intro x
    rw [← Real.negMulLog_mul C (q x)]
    exact Real.negMulLog_le_one_sub_self (mul_nonneg (le_of_lt hC_pos) (hq0 x))
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset α)) (fun x _ => hterm x)
  have hL : ∑ x : α, (q x * Real.negMulLog C + C * Real.negMulLog (q x)) =
      Real.negMulLog C + C * ∑ x : α, Real.negMulLog (q x) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hq1, one_mul]
  have hR : ∑ x : α, (1 - C * q x) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, hq1]
    simp [C]
  rw [hL, hR] at hsum
  have hnegC : Real.negMulLog C = -C * Real.log C := rfl
  rw [hnegC] at hsum
  have hmul : C * (∑ x : α, Real.negMulLog (q x)) ≤ C * Real.log C := by linarith
  exact le_of_mul_le_mul_left hmul hC_pos

private lemma orthogonal_row_span_of_ker_annihilator {α : Type*} [Fintype α] {N : ℕ}
    (A : Fin N → α → ℝ) (g : α → ℝ)
    (hann : ∀ v : α → ℝ,
      (∑ x : α, v x = 0) →
      (∀ j : Fin N, ∑ x : α, v x * A j x = 0) →
      ∑ x : α, g x * v x = 0) :
    ∃ (lam0 : ℝ) (lam : Fin N → ℝ), ∀ x : α, g x = lam0 + ∑ j : Fin N, lam j * A j x := by
  classical
  let E := EuclideanSpace ℝ α
  let L_map : (ℝ × (Fin N → ℝ)) →ₗ[ℝ] E :=
    { toFun := fun p => WithLp.toLp 2 (fun x => p.1 + ∑ j : Fin N, p.2 j * A j x)
      map_add' := fun p q => by
        ext x
        change (p.1 + q.1) + ∑ j : Fin N, (p.2 j + q.2 j) * A j x =
          (p.1 + ∑ j : Fin N, p.2 j * A j x) + (q.1 + ∑ j : Fin N, q.2 j * A j x)
        simp only [add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := fun c p => by
        ext x
        change c * p.1 + ∑ j : Fin N, (c * p.2 j) * A j x =
          c * (p.1 + ∑ j : Fin N, p.2 j * A j x)
        simp only [mul_add, Finset.mul_sum, mul_assoc] }
  let W : Submodule ℝ E := LinearMap.range L_map
  have hg_mem : WithLp.toLp 2 g ∈ W := by
    rw [← Submodule.orthogonal_orthogonal W, Submodule.mem_orthogonal]
    intro v hv
    have hv_orth : ∀ p : ℝ × (Fin N → ℝ), inner ℝ (L_map p) v = 0 := fun p =>
      (Submodule.mem_orthogonal W v).mp hv (L_map p) ⟨p, rfl⟩
    have hv_sum : ∑ x : α, v.ofLp x = 0 := by
      have h1 := hv_orth (1, 0)
      rw [PiLp.inner_apply] at h1
      simpa [L_map] using h1
    have hv_A : ∀ j : Fin N, ∑ x : α, v.ofLp x * A j x = 0 := by
      intro j
      have hj := hv_orth (0, Pi.single j 1)
      rw [PiLp.inner_apply] at hj
      simpa [L_map, Pi.single_apply] using hj
    have hg_v := hann v.ofLp hv_sum hv_A
    rw [PiLp.inner_apply]
    simpa [mul_comm] using hg_v
  rcases hg_mem with ⟨⟨lam0, lam⟩, hlam⟩
  refine ⟨lam0, lam, fun x => ?_⟩
  have hx := congr_fun (congr_arg WithLp.ofLp hlam) x
  simpa [L_map] using hx.symm

private lemma max_entropy_fixed_delta {m N : ℕ} (M : Matrix (Fin m) (Fin N) ℂ)
    (comp forb : Finset (Fin N))
    (π0 : {I : Finset (Fin N) // I.card = m} → ℝ)
    (hF : (AdmissibleMinors M comp forb).Nonempty)
    (hπ0_nn : ∀ I ∈ AdmissibleMinors M comp forb, 0 ≤ π0 I)
    (hπ0_sum : ∑ I ∈ AdmissibleMinors M comp forb, π0 I = 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let F := AdmissibleMinors M comp forb
    let π_δ : {I : Finset (Fin N) // I.card = m} → ℝ :=
      fun I => if I ∈ F then (1 - δ) * π0 I + δ / (F.card : ℝ) else 0
    ∃ (π_star : {I : Finset (Fin N) // I.card = m} → ℝ) (C_δ : ℝ) (w : Fin N → ℝ),
      (∀ I ∉ F, π_star I = 0) ∧
      (∀ I ∈ F, 0 < π_star I) ∧
      (∑ I ∈ F, π_star I = 1) ∧
      (∀ j : Fin N,
        ∑ I ∈ F, π_star I * (if j ∈ I.1 then (1 : ℝ) else 0) =
        ∑ I ∈ F, π_δ I * (if j ∈ I.1 then (1 : ℝ) else 0)) ∧
      (∑ I ∈ F, π_δ I * Real.log ‖(M.submatrix id (I.1.orderEmbOfFin I.2)).det‖ -
        (1 / 2 : ℝ) * Real.log (F.card : ℝ) ≤
       ∑ I ∈ F, π_star I * Real.log ‖(M.submatrix id (I.1.orderEmbOfFin I.2)).det‖) ∧
      0 < C_δ ∧
      (∀ j : Fin N, 0 < w j) ∧
      (∀ I : {I : Finset (Fin N) // I.card = m},
        comp ⊆ I.1 → Disjoint forb I.1 →
        π_star I = C_δ * ‖(M.submatrix id (I.1.orderEmbOfFin I.2)).det‖ ^ 2 *
          ∏ j ∈ I.1, w j) := by
  classical
  intro F π_δ
  let α := {I // I ∈ F}
  have : Nonempty α := ⟨⟨hF.choose, hF.choose_spec⟩⟩
  have hF_card_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hF.card_pos
  have hα_card : Fintype.card α = F.card := Fintype.card_coe F
  let L : α → ℝ := fun x => Real.log ‖(M.submatrix id (x.1.1.orderEmbOfFin x.1.2)).det‖
  let A : Fin N → α → ℝ := fun j x => if j ∈ x.1.1 then (1 : ℝ) else 0
  let q_δ : α → ℝ := fun x => (1 - δ) * π0 x.1 + δ / (F.card : ℝ)
  have hqδ_pos : ∀ x : α, 0 < q_δ x := by
    intro x
    have h1 : 0 ≤ (1 - δ) * π0 x.1 := mul_nonneg (by linarith) (hπ0_nn x.1 x.2)
    have h2 : 0 < δ / (F.card : ℝ) := div_pos hδ0 hF_card_pos
    linarith
  have hqδ_sum : ∑ x : α, q_δ x = 1 := by
    have hsum0 : ∑ x : α, π0 x.1 = 1 := by
      rw [Finset.sum_coe_sort F]
      exact hπ0_sum
    calc ∑ x : α, ((1 - δ) * π0 x.1 + δ / (F.card : ℝ))
        = (1 - δ) * (∑ x : α, π0 x.1) + ∑ _x : α, (δ / (F.card : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (1 - δ) * 1 + (Fintype.card α : ℝ) * (δ / (F.card : ℝ)) := by
          rw [hsum0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = 1 := by
          rw [hα_card, mul_div_cancel₀ _ (ne_of_gt hF_card_pos)]
          ring
  have hqδ_le1 : ∀ x : α, q_δ x ≤ 1 := fun x => by
    rw [← hqδ_sum]
    exact Finset.single_le_sum (fun y _ => le_of_lt (hqδ_pos y)) (Finset.mem_univ x)
  let m_δ : Fin N → ℝ := fun j => ∑ x : α, q_δ x * A j x
  let K_box : Set (α → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)
  let K_δ : Set (α → ℝ) :=
    K_box ∩ ({q : α → ℝ | ∑ x : α, q x = 1} ∩
      ⋂ j : Fin N, {q : α → ℝ | ∑ x : α, q x * A j x = m_δ j})
  have hK_compact : IsCompact K_δ := by
    have hbox : IsCompact K_box := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hcl1 : IsClosed {q : α → ℝ | ∑ x : α, q x = 1} :=
      isClosed_eq (continuous_finsetSum _ fun x _ => continuous_apply x) continuous_const
    have hcl2 : IsClosed (⋂ j : Fin N, {q : α → ℝ | ∑ x : α, q x * A j x = m_δ j}) :=
      isClosed_iInter fun j =>
        isClosed_eq (continuous_finsetSum _ fun x _ => (continuous_apply x).mul continuous_const)
          continuous_const
    exact hbox.inter_right (hcl1.inter hcl2)
  have hqδ_mem : q_δ ∈ K_δ :=
    ⟨fun x _ => ⟨le_of_lt (hqδ_pos x), hqδ_le1 x⟩, hqδ_sum, Set.mem_iInter.mpr fun _ => rfl⟩
  let Φ : (α → ℝ) → ℝ := fun q => ∑ x : α, (2 * q x * L x + Real.negMulLog (q x))
  have hΦ_cont : Continuous Φ :=
    continuous_finsetSum _ fun x _ =>
      ((continuous_const.mul (continuous_apply x)).mul continuous_const).add
        (Real.continuous_negMulLog.comp (continuous_apply x))
  rcases hK_compact.exists_isMaxOn ⟨q_δ, hqδ_mem⟩ hΦ_cont.continuousOn with ⟨q_star, hq_mem, hq_max⟩
  have hq_nn : ∀ x : α, 0 ≤ q_star x := fun x => (hq_mem.1 x trivial).1
  have hq_le1 : ∀ x : α, q_star x ≤ 1 := fun x => (hq_mem.1 x trivial).2
  have hq_sum : ∑ x : α, q_star x = 1 := hq_mem.2.1
  have hq_marg : ∀ j : Fin N, ∑ x : α, q_star x * A j x = m_δ j :=
    fun j => Set.mem_iInter.mp hq_mem.2.2 j
  -- Strict interior positivity: ∀ x : α, 0 < q_star x
  have hq_pos : ∀ x : α, 0 < q_star x := by
    intro x0
    rcases eq_or_lt_of_le (hq_nn x0) with hx0_zero | hx0_pos
    · exfalso
      have hx0 : q_star x0 = 0 := hx0_zero.symm
      set M_diff : ℝ := max 0 (Φ q_star - Φ q_δ) + 1
      have hM_pos : 0 < M_diff := by positivity
      have hexp_neg : -M_diff / q_δ x0 < 0 :=
        div_neg_of_neg_of_pos (neg_lt_zero.mpr hM_pos) (hqδ_pos x0)
      set ε : ℝ := Real.exp (-M_diff / q_δ x0)
      have hε0 : 0 < ε := Real.exp_pos _
      have hε1 : ε < 1 := Real.exp_lt_one_iff.mpr hexp_neg
      have hlog_ε : -Real.log ε = M_diff / q_δ x0 := by
        simp only [ε, Real.log_exp]
        ring
      let q_ε : α → ℝ := fun x => (1 - ε) * q_star x + ε * q_δ x
      have hqε_mem : q_ε ∈ K_δ := by
        refine ⟨fun x _ => ⟨?_, ?_⟩, ?_, Set.mem_iInter.mpr fun j => ?_⟩
        · exact add_nonneg (mul_nonneg (by linarith) (hq_nn x))
            (mul_nonneg (le_of_lt hε0) (le_of_lt (hqδ_pos x)))
        · calc (1 - ε) * q_star x + ε * q_δ x
              ≤ (1 - ε) * 1 + ε * 1 :=
                add_le_add (mul_le_mul_of_nonneg_left (hq_le1 x) (by linarith))
                  (mul_le_mul_of_nonneg_left (hqδ_le1 x) (le_of_lt hε0))
            _ = 1 := by ring
        · calc ∑ x : α, ((1 - ε) * q_star x + ε * q_δ x)
              = (1 - ε) * (∑ x : α, q_star x) + ε * (∑ x : α, q_δ x) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            _ = 1 := by rw [hq_sum, hqδ_sum]; ring
        · calc ∑ x : α, ((1 - ε) * q_star x + ε * q_δ x) * A j x
              = (1 - ε) * (∑ x : α, q_star x * A j x) + ε * (∑ x : α, q_δ x * A j x) := by
                have : ∀ x : α, ((1 - ε) * q_star x + ε * q_δ x) * A j x =
                    (1 - ε) * (q_star x * A j x) + ε * (q_δ x * A j x) := fun x => by ring
                simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
            _ = m_δ j := by rw [hq_marg j]; dsimp [m_δ]; ring
      have hterm_ge : ∀ x : α,
          (2 * q_star x * L x + Real.negMulLog (q_star x)) +
            ε * ((2 * q_δ x * L x + Real.negMulLog (q_δ x)) -
              (2 * q_star x * L x + Real.negMulLog (q_star x))) +
            (if x = x0 then ε * q_δ x0 * (-Real.log ε) else 0) ≤
          2 * q_ε x * L x + Real.negMulLog (q_ε x) := by
        intro x
        by_cases hx : x = x0
        · subst x
          simp only [↓reduceIte, q_ε, hx0, mul_zero, zero_mul, add_zero, zero_add,
            Real.negMulLog_zero, sub_zero]
          have hmul := Real.negMulLog_mul ε (q_δ x0)
          have hneg_ε : Real.negMulLog ε = ε * (-Real.log ε) := by
            unfold Real.negMulLog; ring
          rw [hmul, hneg_ε]
          linarith
        · simp only [hx, ↓reduceIte, add_zero]
          have hconc := Real.concaveOn_negMulLog.2
            (Set.mem_Ici.mpr (hq_nn x)) (Set.mem_Ici.mpr (le_of_lt (hqδ_pos x)))
            (by linarith : 0 ≤ 1 - ε) (le_of_lt hε0) (by ring)
          simp only [smul_eq_mul] at hconc
          dsimp [q_ε]
          linarith
      have hsum_ge := Finset.sum_le_sum (s := (Finset.univ : Finset α)) (fun x _ => hterm_ge x)
      have hsum_lhs :
          ∑ x : α, ((2 * q_star x * L x + Real.negMulLog (q_star x)) +
            ε * ((2 * q_δ x * L x + Real.negMulLog (q_δ x)) -
              (2 * q_star x * L x + Real.negMulLog (q_star x))) +
            (if x = x0 then ε * q_δ x0 * (-Real.log ε) else 0)) =
          Φ q_star + ε * (Φ q_δ - Φ q_star) + ε * M_diff := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ x0]
        simp only [Finset.mem_univ, ↓reduceIte, Φ]
        rw [hlog_ε, mul_assoc, mul_div_cancel₀ _ (ne_of_gt (hqδ_pos x0))]
      rw [hsum_lhs] at hsum_ge
      have hmax_le : Φ q_ε ≤ Φ q_star := hq_max hqε_mem
      have hM_ge : Φ q_star - Φ q_δ + 1 ≤ M_diff := by
        dsimp [M_diff]
        linarith [le_max_right (0 : ℝ) (Φ q_star - Φ q_δ)]
      have hstrict : Φ q_star + ε ≤ Φ q_ε := by
        have : ε * 1 ≤ ε * (Φ q_δ - Φ q_star + M_diff) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hε0)
        linarith
      linarith
    · exact hx0_pos
  -- First-order stationarity on the constraint nullspace
  let grad : α → ℝ := fun x => 2 * L x - Real.log (q_star x) - 1
  have hann : ∀ v : α → ℝ,
      (∑ x : α, v x = 0) →
      (∀ j : Fin N, ∑ x : α, v x * A j x = 0) →
      ∑ x : α, grad x * v x = 0 := by
    intro v hv_sum hv_A
    let q_min : ℝ := Finset.univ.inf' Finset.univ_nonempty q_star
    have hq_min_pos : 0 < q_min :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun x _ => hq_pos x
    let v_max : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun x => |v x|) + 1
    have hv_max_pos : 0 < v_max := by
      have : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun x => |v x|) :=
        le_trans (abs_nonneg _)
          (Finset.le_sup' (fun x => |v x|) (Finset.mem_univ (Classical.arbitrary α)))
      linarith
    set ε0 : ℝ := q_min / v_max
    have hε0_pos : 0 < ε0 := div_pos hq_min_pos hv_max_pos
    let g_t : ℝ → ℝ := fun t => Φ (fun x => q_star x + t * v x)
    have hloc : IsLocalMax g_t 0 := by
      refine Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hε0_pos) hε0_pos) ?_
      intro t ht
      have habs_t : |t| < ε0 := abs_lt.mpr ht
      have hmem_t : (fun x => q_star x + t * v x) ∈ K_δ := by
        have hnn_t : ∀ x : α, 0 ≤ q_star x + t * v x := by
          intro x
          have hvx : |v x| ≤ v_max := by
            have := Finset.le_sup' (fun y => |v y|) (Finset.mem_univ x)
            dsimp [v_max]; linarith
          have htv : |t * v x| ≤ q_min := by
            rw [abs_mul]
            calc |t| * |v x| ≤ ε0 * v_max :=
                  mul_le_mul (le_of_lt habs_t) hvx (abs_nonneg _) (le_of_lt hε0_pos)
              _ = q_min := div_mul_cancel₀ q_min (ne_of_gt hv_max_pos)
          have hq_ge : q_min ≤ q_star x := Finset.inf'_le q_star (Finset.mem_univ x)
          have hneg_le := neg_le_of_abs_le htv
          linarith
        have hsum_t : ∑ x : α, (q_star x + t * v x) = 1 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hq_sum, hv_sum, mul_zero, add_zero]
        refine ⟨fun x _ => ⟨hnn_t x, ?_⟩, hsum_t, Set.mem_iInter.mpr fun j => ?_⟩
        · rw [← hsum_t]
          exact Finset.single_le_sum (fun y _ => hnn_t y) (Finset.mem_univ x)
        · change ∑ x : α, (q_star x + t * v x) * A j x = m_δ j
          calc ∑ x : α, (q_star x + t * v x) * A j x
              = ∑ x : α, (q_star x * A j x + t * (v x * A j x)) :=
                Finset.sum_congr rfl fun x _ => by ring
            _ = (∑ x : α, q_star x * A j x) + t * ∑ x : α, v x * A j x := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            _ = m_δ j := by rw [hq_marg j, hv_A j, mul_zero, add_zero]
      have h0 : g_t 0 = Φ q_star := by
        dsimp [g_t]
        congr 1
        ext x
        ring
      rw [h0]
      exact hq_max hmem_t
    have hderiv_t : HasDerivAt g_t (∑ x : α, grad x * v x) 0 := by
      refine HasDerivAt.fun_sum fun x _ => ?_
      have hlin_in : HasDerivAt (fun t : ℝ => q_star x + t * v x) (v x) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v x)).const_add (q_star x)
      have h1 : HasDerivAt (fun t : ℝ => 2 * (q_star x + t * v x) * L x) (2 * L x * v x) 0 := by
        have := (hlin_in.const_mul (2 : ℝ)).mul_const (L x)
        convert this using 1
        ring
      have h2 : HasDerivAt (fun t : ℝ => Real.negMulLog (q_star x + t * v x))
          ((-Real.log (q_star x) - 1) * v x) 0 := by
        have hx_ne : q_star x + (0 : ℝ) * v x ≠ 0 := by simpa using ne_of_gt (hq_pos x)
        have hq_ne : q_star x ≠ 0 := ne_of_gt (hq_pos x)
        have hmul_log := (hlin_in.fun_neg).fun_mul (hlin_in.log hx_ne)
        change HasDerivAt (fun t : ℝ => -(q_star x + t * v x) * Real.log (q_star x + t * v x))
          ((-Real.log (q_star x) - 1) * v x) 0
        convert hmul_log using 1
        simp only [zero_mul, add_zero]
        field_simp [hq_ne]
        ring
      convert h1.fun_add h2 using 1
      dsimp [grad]
      ring
    exact hloc.hasDerivAt_eq_zero hderiv_t
  rcases orthogonal_row_span_of_ker_annihilator A grad hann with ⟨lam0, lam, hlagr⟩
  let π_star : {I : Finset (Fin N) // I.card = m} → ℝ :=
    fun I => if h : I ∈ F then q_star ⟨I, h⟩ else 0
  let C_δ : ℝ := Real.exp (-1 - lam0)
  let w : Fin N → ℝ := fun j => Real.exp (-lam j)
  refine ⟨π_star, C_δ, w, ?_, ?_, ?_, ?_, ?_, Real.exp_pos _, fun j => Real.exp_pos _, ?_⟩
  · intro I hIF
    simp [π_star, hIF]
  · intro I hIF
    simpa [π_star, hIF] using hq_pos ⟨I, hIF⟩
  · have : ∑ I ∈ F, π_star I = ∑ x : α, q_star x := by
      rw [← Finset.sum_coe_sort F]
      refine Finset.sum_congr rfl fun x _ => by simp [π_star, x.2]
    rw [this, hq_sum]
  · intro j
    have hL_m : ∑ I ∈ F, π_star I * (if j ∈ I.1 then (1 : ℝ) else 0) =
        ∑ x : α, q_star x * A j x := by
      rw [← Finset.sum_coe_sort F]
      refine Finset.sum_congr rfl fun x _ => by simp [π_star, A, x.2]
    have hR_m : ∑ I ∈ F, π_δ I * (if j ∈ I.1 then (1 : ℝ) else 0) =
        ∑ x : α, q_δ x * A j x := by
      rw [← Finset.sum_coe_sort F]
      refine Finset.sum_congr rfl fun x _ => by simp [π_δ, q_δ, A, x.2]
    rw [hL_m, hR_m, hq_marg j]
  · -- Log-det lower bound from Φ(q_δ) ≤ Φ(q_star) and 0 ≤ H(q_δ), H(q_star) ≤ log |F|
    have hΦ_le : Φ q_δ ≤ Φ q_star := hq_max hqδ_mem
    have hH_nn : 0 ≤ ∑ x : α, Real.negMulLog (q_δ x) :=
      Finset.sum_nonneg fun x _ => Real.negMulLog_nonneg (le_of_lt (hqδ_pos x)) (hqδ_le1 x)
    have hH_up : ∑ x : α, Real.negMulLog (q_star x) ≤ Real.log (F.card : ℝ) := by
      rw [← hα_card]
      exact entropy_upper_bound q_star hq_nn hq_sum
    have hΦ_δ_split : Φ q_δ = 2 * (∑ x : α, q_δ x * L x) + ∑ x : α, Real.negMulLog (q_δ x) := by
      dsimp [Φ]
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun x _ => by ring
    have hΦ_s_split : Φ q_star =
        2 * (∑ x : α, q_star x * L x) + ∑ x : α, Real.negMulLog (q_star x) := by
      dsimp [Φ]
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun x _ => by ring
    have hL_δ : ∑ I ∈ F, π_δ I * Real.log ‖(M.submatrix id (I.1.orderEmbOfFin I.2)).det‖ =
        ∑ x : α, q_δ x * L x := by
      rw [← Finset.sum_coe_sort F]
      refine Finset.sum_congr rfl fun x _ => by simp [π_δ, q_δ, L, x.2]
    have hL_s : ∑ I ∈ F, π_star I * Real.log ‖(M.submatrix id (I.1.orderEmbOfFin I.2)).det‖ =
        ∑ x : α, q_star x * L x := by
      rw [← Finset.sum_coe_sort F]
      refine Finset.sum_congr rfl fun x _ => by simp [π_star, L, x.2]
    rw [hL_δ, hL_s]
    linarith
  · -- Product form π_star I = C_δ * ‖det M_I‖^2 * ∏_{j ∈ I} w_j
    intro I hI_comp hI_forb
    by_cases hIF : I ∈ F
    · let x : α := ⟨I, hIF⟩
      have hx_lagr := hlagr x
      dsimp [grad, A] at hx_lagr
      have hsum_I : ∑ j : Fin N, lam j * (if j ∈ I.1 then (1 : ℝ) else 0) =
          ∑ j ∈ I.1, lam j := by
        simp only [mul_ite, mul_one, mul_zero]
        rw [← Finset.sum_filter]
        congr 1
        ext j
        simp
      rw [hsum_I] at hx_lagr
      have hlog_q : Real.log (q_star x) = (-1 - lam0) + 2 * L x + ∑ j ∈ I.1, (-lam j) := by
        rw [Finset.sum_neg_distrib]
        linarith
      have hdet_ne : (M.submatrix id (I.1.orderEmbOfFin I.2)).det ≠ 0 :=
        (Finset.mem_filter.mp hIF).2.2.2
      have hnorm_pos : 0 < ‖(M.submatrix id (I.1.orderEmbOfFin I.2)).det‖ :=
        norm_pos_iff.mpr hdet_ne
      have hexp_2L : Real.exp (2 * L x) =
          ‖(M.submatrix id (I.1.orderEmbOfFin I.2)).det‖ ^ 2 := by
        dsimp [L]
        rw [show (2 : ℝ) * Real.log ‖(M.submatrix id (I.1.orderEmbOfFin I.2)).det‖ =
            Real.log (‖(M.submatrix id (I.1.orderEmbOfFin I.2)).det‖ ^ 2) by
          rw [Real.log_pow]; norm_num]
        exact Real.exp_log (sq_pos_of_pos hnorm_pos)
      have hq_exp : q_star x = C_δ * ‖(M.submatrix id (I.1.orderEmbOfFin I.2)).det‖ ^ 2 *
          ∏ j ∈ I.1, w j := by
        rw [← Real.exp_log (hq_pos x), hlog_q, Real.exp_add, Real.exp_add, hexp_2L, Real.exp_sum]
      simpa [π_star, hIF, x] using hq_exp
    · have hdet_zero : (M.submatrix id (I.1.orderEmbOfFin I.2)).det = 0 := by
        by_contra hne
        exact hIF (Finset.mem_filter.mpr ⟨Finset.mem_univ I, hI_comp, hI_forb, hne⟩)
      simp [π_star, hIF, hdet_zero]

/-! ### Part 2: Projection DPP Construction & Subset-Count PGF via Cauchy–Binet -/

private lemma norm_det_submatrix_eq_of_injective_range_eq {α : Type*} [Fintype α] [DecidableEq α]
    {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℂ) (e0 : α ≃ Fin m)
    (f : α → Fin N) (g : Fin m → Fin N)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hrange : Set.range f = Set.range g) :
    ‖(A.submatrix e0 f).det‖ = ‖(A.submatrix id g).det‖ := by
  let eg : Fin m ≃ Set.range g := Equiv.ofInjective g hg
  let τ_fun : Fin m → Fin m :=
    fun i => eg.symm ⟨f (e0.symm i), hrange ▸ Set.mem_range_self (e0.symm i)⟩
  have hgτ : ∀ i : Fin m, g (τ_fun i) = f (e0.symm i) := by
    intro i
    have h1 : (eg (τ_fun i) : Fin N) = f (e0.symm i) := by
      simp [τ_fun]
    simpa [eg] using h1
  have hτ_inj : Function.Injective τ_fun := by
    intro i1 i2 hEq
    have : f (e0.symm i1) = f (e0.symm i2) := by
      rw [← hgτ i1, ← hgτ i2, hEq]
    exact e0.symm.injective (hf this)
  let τ : Equiv.Perm (Fin m) := Equiv.ofBijective τ_fun (Finite.injective_iff_bijective.mp hτ_inj)
  have hsub : A.submatrix e0 f = (((A.submatrix id g).submatrix id τ).submatrix e0 e0) := by
    ext i j
    have hτ_ap : g (τ (e0 j)) = f j := by
      simpa [τ] using hgτ (e0 j)
    simp [hτ_ap]
  rw [hsub, Matrix.det_submatrix_equiv_self, Matrix.det_permute']
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> simp [hs]

private lemma cauchyBinet_weighted_gram {m' : ℕ} {U : Type*}
    [Fintype U] [DecidableEq U] [LinearOrder U]
    (A : Matrix (Fin m') U ℂ) (d : U → ℂ) :
    (A * Matrix.diagonal d * Aᴴ).det =
      ∑ S : {S : Finset U // S.card = m'},
        ((‖(A.submatrix id (S.1.orderEmbOfFin S.2)).det‖ ^ 2 : ℝ) : ℂ) *
          ∏ u ∈ S.1, d u := by
  rw [AmoebaRonkin.Foundations.CauchyBinet.cauchyBinet (A * Matrix.diagonal d) Aᴴ]
  refine Finset.sum_congr rfl fun S _ => ?_
  set f := S.1.orderEmbOfFin S.2
  have h1 : (A * Matrix.diagonal d).submatrix id f =
      (A.submatrix id f) * Matrix.diagonal (fun k : Fin m' => d (f k)) := by
    ext i k
    simp [Matrix.mul_diagonal]
  have h2 : Aᴴ.submatrix f id = (A.submatrix id f)ᴴ := by
    ext k i
    rfl
  have hprod : ∏ k : Fin m', d (f k) = ∏ u ∈ S.1, d u := by
    refine Finset.prod_bij (fun (k : Fin m') _ => f k) ?_ ?_ ?_ ?_
    · intro k _
      exact Finset.orderEmbOfFin_mem S.1 S.2 k
    · intro k1 _ k2 _ hk
      exact f.injective hk
    · intro u hu
      have hu_range : u ∈ Set.range f := by
        rw [Finset.range_orderEmbOfFin S.1 S.2]
        exact hu
      rcases hu_range with ⟨k, rfl⟩
      exact ⟨k, Finset.mem_univ k, rfl⟩
    · intro _ _
      rfl
  have hnorm : (A.submatrix id f).det * star ((A.submatrix id f).det) =
      ((‖(A.submatrix id f).det‖ ^ 2 : ℝ) : ℂ) := by
    change (A.submatrix id f).det * (starRingEnd ℂ) ((A.submatrix id f).det) = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h1, h2, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_conjTranspose, hprod]
  calc (A.submatrix id f).det * (∏ u ∈ S.1, d u) * star ((A.submatrix id f).det)
      = ((A.submatrix id f).det * star ((A.submatrix id f).det)) * ∏ u ∈ S.1, d u := by ring
    _ = ((‖(A.submatrix id f).det‖ ^ 2 : ℝ) : ℂ) * ∏ u ∈ S.1, d u := by rw [hnorm]

private lemma dpp_bernoulli_pgf_fixed_delta {m N : ℕ} (M : Matrix (Fin m) (Fin N) ℂ)
    (comp forb : Finset (Fin N))
    (π0 : {I : Finset (Fin N) // I.card = m} → ℝ)
    (hF : (AdmissibleMinors M comp forb).Nonempty)
    (hπ0_nn : ∀ I ∈ AdmissibleMinors M comp forb, 0 ≤ π0 I)
    (hπ0_sum : ∑ I ∈ AdmissibleMinors M comp forb, π0 I = 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let F := AdmissibleMinors M comp forb
    ∃ (π_star : {I : Finset (Fin N) // I.card = m} → ℝ)
      (p_all : ∀ J : Finset (Fin N), Fin J.card → ℝ),
      (∀ I, 0 ≤ π_star I ∧ π_star I ≤ 1) ∧
      (∑ I ∈ F, π_star I = 1) ∧
      (∀ j : Fin N,
        ∑ I ∈ F, π_star I * (if j ∈ I.1 then (1 : ℝ) else 0) =
        ∑ I ∈ F, ((1 - δ) * π0 I + δ / (F.card : ℝ)) * (if j ∈ I.1 then (1 : ℝ) else 0)) ∧
      (∑ I ∈ F, ((1 - δ) * π0 I + δ / (F.card : ℝ)) *
          Real.log ‖(M.submatrix id (I.1.orderEmbOfFin I.2)).det‖ -
        (1 / 2 : ℝ) * Real.log (F.card : ℝ) ≤
       ∑ I ∈ F, π_star I * Real.log ‖(M.submatrix id (I.1.orderEmbOfFin I.2)).det‖) ∧
      (∀ J : Finset (Fin N),
        (∀ i : Fin J.card, 0 ≤ p_all J i ∧ p_all J i ≤ 1) ∧
        ∀ z : ℝ,
          ∑ I ∈ F, π_star I * z ^ ((I.1 ∩ J).card) =
            z ^ ((comp ∩ J).card) * ∏ i : Fin J.card, (1 - p_all J i + p_all J i * z)) := by
  classical
  intro F
  rcases max_entropy_fixed_delta M comp forb π0 hF hπ0_nn hπ0_sum hδ0 hδ1 with
    ⟨π_star, C_δ, w, hπ_out, hπ_pos, hπ_sum, hπ_marg, hπ_logdet, hC_pos, hw_pos, hπ_prod⟩
  -- Pick reference admissible minor I0 ∈ F to eliminate compulsory columns
  let I0 := hF.choose
  have hI0_F : I0 ∈ F := hF.choose_spec
  have hcomp0 : comp ⊆ I0.1 := (Finset.mem_filter.mp hI0_F).2.1
  have hforb0 : Disjoint forb I0.1 := (Finset.mem_filter.mp hI0_F).2.2.1
  have hdet0 : (M.submatrix id (I0.1.orderEmbOfFin I0.2)).det ≠ 0 :=
    (Finset.mem_filter.mp hI0_F).2.2.2
  have hdisj_fc : Disjoint forb comp := Disjoint.mono_right hcomp0 hforb0
  set r : ℕ := comp.card
  set m' : ℕ := (I0.1 \ comp).card
  have hr_m' : r + m' = m := by
    have hdisj : Disjoint comp (I0.1 \ comp) := disjoint_sdiff_self_right
    rw [← Finset.card_union_of_disjoint hdisj, Finset.union_sdiff_of_subset hcomp0]
    exact I0.2
  let U_set : Finset (Fin N) := Finset.univ \ (comp ∪ forb)
  let U := {j : Fin N // j ∈ U_set}
  let embU : U ↪ Fin N := Function.Embedding.subtype _
  have hdisj_comp_S : ∀ S : Finset U, Disjoint comp (S.map embU) := by
    intro S
    refine Finset.disjoint_left.mpr fun j hjc hjs => ?_
    rcases Finset.mem_map.mp hjs with ⟨u, _, rfl⟩
    have hu : u.1 ∉ comp ∪ forb := (Finset.mem_sdiff.mp u.2).2
    exact hu (Finset.mem_union_left forb hjc)
  have hdisj_forb_IS : ∀ S : Finset U, Disjoint forb (comp ∪ S.map embU) := by
    intro S
    refine Finset.disjoint_union_right.mpr ⟨hdisj_fc, Finset.disjoint_left.mpr fun j hjf hjs => ?_⟩
    rcases Finset.mem_map.mp hjs with ⟨u, _, rfl⟩
    have hu : u.1 ∉ comp ∪ forb := (Finset.mem_sdiff.mp u.2).2
    exact hu (Finset.mem_union_right comp hjf)
  let I_of_S : {S : Finset U // S.card = m'} → {I : Finset (Fin N) // I.card = m} :=
    fun S => ⟨comp ∪ S.1.map embU, by
      rw [Finset.card_union_of_disjoint (hdisj_comp_S S.1), Finset.card_map, S.2]
      exact hr_m'⟩
  have hI_of_S_inj : Function.Injective I_of_S := by
    intro S1 S2 hEq
    have hval : comp ∪ S1.1.map embU = comp ∪ S2.1.map embU := congr_arg Subtype.val hEq
    have hsdiff : S1.1.map embU = S2.1.map embU := by
      have h1 := congr_arg (fun T => T \ comp) hval
      rwa [Finset.union_sdiff_cancel_left (hdisj_comp_S S1.1),
        Finset.union_sdiff_cancel_left (hdisj_comp_S S2.1)] at h1
    ext1
    exact Finset.map_injective embU hsdiff
  have hS_of_I : ∀ (I : {I : Finset (Fin N) // I.card = m}),
      comp ⊆ I.1 → Disjoint forb I.1 →
      ∃ S : {S : Finset U // S.card = m'}, I_of_S S = I := by
    intro I hIc hIf
    let S_set : Finset U := Finset.univ.filter (fun u : U => u.1 ∈ I.1)
    have hmap : S_set.map embU = I.1 \ comp := by
      ext j
      simp only [S_set, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sdiff]
      constructor
      · rintro ⟨u, huI, rfl⟩
        exact ⟨huI, fun hjc => (Finset.mem_sdiff.mp u.2).2 (Finset.mem_union_left forb hjc)⟩
      · rintro ⟨hjI, hjnc⟩
        have hjnf : j ∉ forb := Finset.disjoint_right.mp hIf hjI
        have hjU : j ∈ U_set := Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ j, fun h => (Finset.mem_union.mp h).elim hjnc hjnf⟩
        exact ⟨⟨j, hjU⟩, hjI, rfl⟩
    have hcard : S_set.card = m' := by
      have hc1 : S_set.card = (I.1 \ comp).card := by
        rw [← hmap, Finset.card_map]
      have hc2 : comp.card + (I.1 \ comp).card = m := by
        rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset hIc]
        exact I.2
      omega
    refine ⟨⟨S_set, hcard⟩, ?_⟩
    ext1
    dsimp [I_of_S]
    rw [hmap, Finset.union_sdiff_of_subset hIc]
  -- Left-multiply by B0⁻¹ to reduce det M[:, comp ∪ S] to det P[:, S]
  let e0 : Fin r ⊕ Fin m' ≃ Fin m := finSumFinEquiv.trans (finCongr hr_m')
  let c_S : {S : Finset U // S.card = m'} → (Fin r ⊕ Fin m' → Fin N) :=
    fun S => Sum.elim (comp.orderEmbOfFin rfl) (fun y => (S.1.orderEmbOfFin S.2 y).1)
  have hc_inj : ∀ S, Function.Injective (c_S S) := by
    intro S a b hab
    cases a with
    | inl x =>
      cases b with
      | inl x' =>
        exact congr_arg Sum.inl ((comp.orderEmbOfFin rfl).injective hab)
      | inr y' =>
        exfalso
        have h1 : c_S S (Sum.inl x) ∈ comp := Finset.orderEmbOfFin_mem comp rfl x
        have hu : (S.1.orderEmbOfFin S.2 y').1 ∉ comp ∪ forb :=
          (Finset.mem_sdiff.mp (S.1.orderEmbOfFin S.2 y').2).2
        rw [hab] at h1
        exact hu (Finset.mem_union_left forb h1)
    | inr y =>
      cases b with
      | inl x' =>
        exfalso
        have h1 : c_S S (Sum.inl x') ∈ comp := Finset.orderEmbOfFin_mem comp rfl x'
        have hu : (S.1.orderEmbOfFin S.2 y).1 ∉ comp ∪ forb :=
          (Finset.mem_sdiff.mp (S.1.orderEmbOfFin S.2 y).2).2
        rw [← hab] at h1
        exact hu (Finset.mem_union_left forb h1)
      | inr y' =>
        have hy : S.1.orderEmbOfFin S.2 y = S.1.orderEmbOfFin S.2 y' := Subtype.ext hab
        exact congr_arg Sum.inr ((S.1.orderEmbOfFin S.2).injective hy)
  have hc_range : ∀ S,
      Set.range (c_S S) = Set.range ((I_of_S S).1.orderEmbOfFin (I_of_S S).2) := by
    intro S
    rw [Finset.range_orderEmbOfFin]
    ext j
    simp only [c_S, I_of_S, Set.mem_range, Sum.exists, Sum.elim_inl, Sum.elim_inr,
      Finset.mem_coe, Finset.mem_union, Finset.mem_map, embU]
    constructor
    · rintro (⟨x, rfl⟩ | ⟨y, rfl⟩)
      · exact Or.inl (Finset.orderEmbOfFin_mem comp rfl x)
      · exact Or.inr ⟨S.1.orderEmbOfFin S.2 y, Finset.orderEmbOfFin_mem S.1 S.2 y, rfl⟩
    · rintro (hjc | ⟨u, huS, rfl⟩)
      · have hjr : j ∈ Set.range (comp.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]
          exact hjc
        rcases hjr with ⟨x, rfl⟩
        exact Or.inl ⟨x, rfl⟩
      · have hur : u ∈ Set.range (S.1.orderEmbOfFin S.2) := by
          rw [Finset.range_orderEmbOfFin]
          exact huS
        rcases hur with ⟨y, rfl⟩
        exact Or.inr ⟨y, rfl⟩
  have hnorm_c_S : ∀ S,
      ‖(M.submatrix e0 (c_S S)).det‖ =
        ‖(M.submatrix id ((I_of_S S).1.orderEmbOfFin (I_of_S S).2)).det‖ := fun S =>
    norm_det_submatrix_eq_of_injective_range_eq M e0 (c_S S) _ (hc_inj S)
      ((I_of_S S).1.orderEmbOfFin (I_of_S S).2).injective (hc_range S)
  rcases hS_of_I I0 hcomp0 hforb0 with ⟨S0, hS0_eq⟩
  let B0 : Matrix (Fin r ⊕ Fin m') (Fin r ⊕ Fin m') ℂ := M.submatrix e0 (c_S S0)
  have hB0_norm : ‖B0.det‖ = ‖(M.submatrix id (I0.1.orderEmbOfFin I0.2)).det‖ := by
    simpa [B0, hS0_eq] using hnorm_c_S S0
  have hB0_det_ne : B0.det ≠ 0 := by
    intro h0
    have : ‖(M.submatrix id (I0.1.orderEmbOfFin I0.2)).det‖ = 0 := by
      rw [← hB0_norm, h0, norm_zero]
    exact hdet0 (norm_eq_zero.mp this)
  have hB0_unit : IsUnit B0.det := isUnit_iff_ne_zero.mpr hB0_det_ne
  let M_tilde : Matrix (Fin r ⊕ Fin m') (Fin N) ℂ := B0⁻¹ * (M.submatrix e0 id)
  let P : Matrix (Fin m') U ℂ := Matrix.of (fun x u => M_tilde (Sum.inr x) u.1)
  have hP_minor : ∀ S : {S : Finset U // S.card = m'},
      ‖(M.submatrix id ((I_of_S S).1.orderEmbOfFin (I_of_S S).2)).det‖ =
        ‖B0.det‖ * ‖(P.submatrix id (S.1.orderEmbOfFin S.2)).det‖ := by
    intro S
    have hmul_sub : ∀ S', B0⁻¹ * (M.submatrix e0 (c_S S')) = M_tilde.submatrix id (c_S S') := by
      intro S'
      ext i j
      simp [M_tilde, Matrix.mul_apply]
    have hS0_id : M_tilde.submatrix id (c_S S0) = 1 := by
      rw [← hmul_sub S0]
      exact Matrix.nonsing_inv_mul B0 hB0_unit
    have h_left_col : ∀ (i : Fin r ⊕ Fin m') (y : Fin r),
        M_tilde i (c_S S (Sum.inl y)) =
          (1 : Matrix (Fin r ⊕ Fin m') (Fin r ⊕ Fin m') ℂ) i (Sum.inl y) := by
      intro i y
      have hc_eq : c_S S (Sum.inl y) = c_S S0 (Sum.inl y) := rfl
      rw [hc_eq, ← hS0_id]
      rfl
    let B_top : Matrix (Fin r) (Fin m') ℂ :=
      Matrix.of (fun x y => M_tilde (Sum.inl x) (c_S S (Sum.inr y)))
    have hblocks : B0⁻¹ * (M.submatrix e0 (c_S S)) =
        Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℂ) B_top 0
          (P.submatrix id (S.1.orderEmbOfFin S.2)) := by
      rw [hmul_sub S]
      ext (i | i) (j | j)
      · change M_tilde (Sum.inl i) (c_S S (Sum.inl j)) = (1 : Matrix (Fin r) (Fin r) ℂ) i j
        simpa [Matrix.one_apply] using h_left_col (Sum.inl i) j
      · rfl
      · change M_tilde (Sum.inr i) (c_S S (Sum.inl j)) = 0
        simpa [Matrix.one_apply] using h_left_col (Sum.inr i) j
      · rfl
    have hdet_inv_mul : B0⁻¹.det * (M.submatrix e0 (c_S S)).det =
        (P.submatrix id (S.1.orderEmbOfFin S.2)).det := by
      rw [← Matrix.det_mul, hblocks]
      have hfb := Matrix.det_fromBlocks_zero₂₁ (1 : Matrix (Fin r) (Fin r) ℂ) B_top
        (P.submatrix id (S.1.orderEmbOfFin S.2))
      rw [hfb, Matrix.det_one, one_mul]
    have hdet_eq : (M.submatrix e0 (c_S S)).det =
        B0.det * (P.submatrix id (S.1.orderEmbOfFin S.2)).det := by
      have h1 := congr_arg (fun z => B0.det * z) hdet_inv_mul
      have hinv1 : B0.det * B0⁻¹.det = 1 := by
        rw [mul_comm]
        exact Matrix.det_nonsing_inv_mul_det B0 hB0_unit
      change B0.det * (B0⁻¹.det * (M.submatrix e0 (c_S S)).det) =
        B0.det * (P.submatrix id (S.1.orderEmbOfFin S.2)).det at h1
      rwa [← mul_assoc, hinv1, one_mul] at h1
    rw [← hnorm_c_S S, hdet_eq, norm_mul]
  -- Column-scaled matrix P_tilde and orthonormal row matrix Q = R * P_tilde
  let P_tilde : Matrix (Fin m') U ℂ :=
    P * Matrix.diagonal (fun u : U => ((Real.sqrt (w u.1) : ℝ) : ℂ))
  set C'_δ : ℝ := C_δ * ‖B0.det‖ ^ 2 * ∏ j ∈ comp, w j
  have hC'_pos : 0 < C'_δ :=
    mul_pos (mul_pos hC_pos (sq_pos_of_pos (norm_pos_iff.mpr hB0_det_ne)))
      (Finset.prod_pos fun j _ => hw_pos j)
  have hπ_P_tilde : ∀ S : {S : Finset U // S.card = m'},
      π_star (I_of_S S) =
        C'_δ * ‖(P_tilde.submatrix id (S.1.orderEmbOfFin S.2)).det‖ ^ 2 := by
    intro S
    have hIc : comp ⊆ (I_of_S S).1 := Finset.subset_union_left
    have hIf : Disjoint forb (I_of_S S).1 := hdisj_forb_IS S.1
    rw [hπ_prod (I_of_S S) hIc hIf, hP_minor S]
    set f := S.1.orderEmbOfFin S.2
    have hsub_Pt : P_tilde.submatrix id f =
        (P.submatrix id f) *
          Matrix.diagonal (fun k : Fin m' => ((Real.sqrt (w (f k).1) : ℝ) : ℂ)) := by
      ext i k
      simp [P_tilde, Matrix.mul_diagonal]
    have hnorm_diag :
        ‖∏ k : Fin m', ((Real.sqrt (w (f k).1) : ℝ) : ℂ)‖ ^ 2 =
          ∏ j ∈ S.1.map embU, w j := by
      rw [← Complex.ofReal_prod, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Finset.prod_pow]
      have hsq : ∀ k : Fin m', (Real.sqrt (w (f k).1)) ^ 2 = w (f k).1 :=
        fun k => Real.sq_sqrt (le_of_lt (hw_pos (f k).1))
      simp_rw [hsq, Finset.prod_map]
      refine Finset.prod_bij (fun (k : Fin m') _ => f k) ?_ ?_ ?_ ?_
      · intro k _; exact Finset.orderEmbOfFin_mem S.1 S.2 k
      · intro k1 _ k2 _ hk; exact f.injective hk
      · intro u hu
        have : u ∈ Set.range f := by rw [Finset.range_orderEmbOfFin]; exact hu
        rcases this with ⟨k, rfl⟩
        exact ⟨k, Finset.mem_univ k, rfl⟩
      · intro _ _; rfl
    have hprod_I : ∏ j ∈ (I_of_S S).1, w j = (∏ j ∈ comp, w j) * ∏ j ∈ S.1.map embU, w j :=
      Finset.prod_union (hdisj_comp_S S.1)
    rw [hsub_Pt, Matrix.det_mul, Matrix.det_diagonal, norm_mul]
    simp only [mul_pow]
    rw [hnorm_diag, hprod_I]
    dsimp [C'_δ]
    ring
  have hsum_S_eq_F : ∀ g : {I : Finset (Fin N) // I.card = m} → ℝ,
      (∀ I ∉ F, g I = 0) →
      ∑ S : {S : Finset U // S.card = m'}, g (I_of_S S) = ∑ I ∈ F, g I := by
    intro g hg_out
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S => I_of_S S ∈ F)]
    have hzero : ∑ S ∈ Finset.univ.filter (fun S => ¬ I_of_S S ∈ F), g (I_of_S S) = 0 :=
      Finset.sum_eq_zero fun S hS => hg_out _ (Finset.mem_filter.mp hS).2
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun S _ => I_of_S S) ?_ ?_ ?_ ?_
    · intro S hS; exact (Finset.mem_filter.mp hS).2
    · intro S1 _ S2 _ h; exact hI_of_S_inj h
    · intro I hIF
      have hIc : comp ⊆ I.1 := (Finset.mem_filter.mp hIF).2.1
      have hIf : Disjoint forb I.1 := (Finset.mem_filter.mp hIF).2.2.1
      rcases hS_of_I I hIc hIf with ⟨S, rfl⟩
      exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hIF⟩, rfl⟩
    · intro _ _; rfl
  have hPt_sum :
      ∑ S : {S : Finset U // S.card = m'},
        ‖(P_tilde.submatrix id (S.1.orderEmbOfFin S.2)).det‖ ^ 2 = 1 / C'_δ := by
    have h1 : ∑ S : {S : Finset U // S.card = m'}, π_star (I_of_S S) = 1 := by
      rw [hsum_S_eq_F π_star hπ_out, hπ_sum]
    simp_rw [hπ_P_tilde] at h1
    rw [← Finset.mul_sum] at h1
    exact eq_div_of_mul_eq (ne_of_gt hC'_pos) (by linarith)
  let G : Matrix (Fin m') (Fin m') ℂ := P_tilde * P_tildeᴴ
  have hG_herm : G.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self P_tilde
  have hG_psd : G.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose P_tilde
  have hG_det : G.det = ((1 / C'_δ : ℝ) : ℂ) := by
    have hcb := cauchyBinet_weighted_gram P_tilde (fun _ => (1 : ℂ))
    simp only [Matrix.diagonal_one, Matrix.mul_one, Finset.prod_const_one, mul_one] at hcb
    rw [← Complex.ofReal_sum, hPt_sum] at hcb
    exact hcb
  have hG_eig_pos : ∀ i : Fin m', 0 < hG_herm.eigenvalues i := by
    have hdet_ne : G.det ≠ 0 := by
      rw [hG_det]
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt (div_pos one_pos hC'_pos))
    rw [hG_herm.det_eq_prod_eigenvalues] at hdet_ne
    intro i
    have hne_c : ((hG_herm.eigenvalues i : ℝ) : ℂ) ≠ 0 :=
      (Finset.prod_ne_zero_iff.mp hdet_ne) i (Finset.mem_univ i)
    have hne : hG_herm.eigenvalues i ≠ 0 := Complex.ofReal_ne_zero.mp hne_c
    exact lt_of_le_of_ne (hG_psd.eigenvalues_nonneg i) hne.symm
  let D_inv : Matrix (Fin m') (Fin m') ℂ :=
    Matrix.diagonal (fun i => (((Real.sqrt (hG_herm.eigenvalues i))⁻¹ : ℝ) : ℂ))
  have hD_inv_herm : D_invᴴ = D_inv := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D_inv]
    · simp [D_inv, hij, Ne.symm hij]
  let V_u := hG_herm.eigenvectorUnitary
  let R : Matrix (Fin m') (Fin m') ℂ := D_inv * star (V_u : Matrix (Fin m') (Fin m') ℂ)
  let Q : Matrix (Fin m') U ℂ := R * P_tilde
  have hQQ : Q * Qᴴ = 1 := by
    have hspec := hG_herm.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at hspec
    have hmid : (star (V_u : Matrix (Fin m') (Fin m') ℂ)) * G * (V_u : Matrix (Fin m') (Fin m') ℂ) =
        Matrix.diagonal (fun i => ((hG_herm.eigenvalues i : ℝ) : ℂ)) := hspec
    have hcalc : Q * Qᴴ =
        D_inv * ((star (V_u : Matrix (Fin m') (Fin m') ℂ)) * G *
          (V_u : Matrix (Fin m') (Fin m') ℂ)) * D_inv := by
      dsimp [Q, R, G]
      simp only [Matrix.conjTranspose_mul, hD_inv_herm, star_eq_conjTranspose,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hcalc, hmid, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    have hdiag1 : (fun i : Fin m' =>
        (((Real.sqrt (hG_herm.eigenvalues i))⁻¹ : ℝ) : ℂ) *
          ((hG_herm.eigenvalues i : ℝ) : ℂ) *
          (((Real.sqrt (hG_herm.eigenvalues i))⁻¹ : ℝ) : ℂ)) = fun _ => (1 : ℂ) := by
      ext i
      have hpos := hG_eig_pos i
      have hsqrt_ne : Real.sqrt (hG_herm.eigenvalues i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
      norm_cast
      have hsq : Real.sqrt (hG_herm.eigenvalues i) * Real.sqrt (hG_herm.eigenvalues i) =
          hG_herm.eigenvalues i := Real.mul_self_sqrt (le_of_lt hpos)
      calc (Real.sqrt (hG_herm.eigenvalues i))⁻¹ * hG_herm.eigenvalues i *
            (Real.sqrt (hG_herm.eigenvalues i))⁻¹
          = (Real.sqrt (hG_herm.eigenvalues i))⁻¹ *
              (Real.sqrt (hG_herm.eigenvalues i) * Real.sqrt (hG_herm.eigenvalues i)) *
              (Real.sqrt (hG_herm.eigenvalues i))⁻¹ := by rw [hsq]
        _ = ((Real.sqrt (hG_herm.eigenvalues i))⁻¹ * Real.sqrt (hG_herm.eigenvalues i)) *
              (Real.sqrt (hG_herm.eigenvalues i) * (Real.sqrt (hG_herm.eigenvalues i))⁻¹) := by ring
        _ = 1 := by rw [inv_mul_cancel₀ hsqrt_ne, mul_inv_cancel₀ hsqrt_ne, mul_one]
    rw [hdiag1, Matrix.diagonal_one]
  have hQ_minor : ∀ S : {S : Finset U // S.card = m'},
      π_star (I_of_S S) = ‖(Q.submatrix id (S.1.orderEmbOfFin S.2)).det‖ ^ 2 := by
    have hQ_rel : ∀ S : {S : Finset U // S.card = m'},
        ‖(Q.submatrix id (S.1.orderEmbOfFin S.2)).det‖ ^ 2 =
          ‖R.det‖ ^ 2 * ‖(P_tilde.submatrix id (S.1.orderEmbOfFin S.2)).det‖ ^ 2 := by
      intro S
      have hsub : Q.submatrix id (S.1.orderEmbOfFin S.2) =
          R * (P_tilde.submatrix id (S.1.orderEmbOfFin S.2)) := by
        ext i k
        simp [Q, Matrix.mul_apply]
      rw [hsub, Matrix.det_mul, norm_mul, mul_pow]
    have hQ_sum1 : ∑ S : {S : Finset U // S.card = m'},
        ‖(Q.submatrix id (S.1.orderEmbOfFin S.2)).det‖ ^ 2 = 1 := by
      have hcb := cauchyBinet_weighted_gram Q (fun _ => (1 : ℂ))
      simp only [Matrix.diagonal_one, Matrix.mul_one, Finset.prod_const_one, mul_one, hQQ,
        Matrix.det_one] at hcb
      rw [← Complex.ofReal_sum] at hcb
      exact Complex.ofReal_injective hcb.symm
    have hR_eq : ‖R.det‖ ^ 2 = C'_δ := by
      simp_rw [hQ_rel] at hQ_sum1
      rw [← Finset.mul_sum, hPt_sum] at hQ_sum1
      have hne : C'_δ ≠ 0 := ne_of_gt hC'_pos
      field_simp [hne] at hQ_sum1
      linarith
    intro S
    rw [hQ_rel S, hR_eq, hπ_P_tilde S]
  -- Subset-count PGF for every column subset J : Finset (Fin N)
  have hJ_pgf : ∀ J : Finset (Fin N),
      ∃ p : Fin J.card → ℝ,
        (∀ i : Fin J.card, 0 ≤ p i ∧ p i ≤ 1) ∧
        ∀ z : ℝ,
          ∑ I ∈ F, π_star I * z ^ ((I.1 ∩ J).card) =
            z ^ ((comp ∩ J).card) * ∏ i : Fin J.card, (1 - p i + p i * z) := by
    intro J
    let J_U : Finset U := Finset.univ.filter (fun u : U => u.1 ∈ J)
    let J_Uc : Finset U := Finset.univ.filter (fun u : U => u ∉ J_U)
    have hJU_le : J_U.card ≤ J.card := by
      have hsub : J_U.map embU ⊆ J := by
        intro j hj
        rcases Finset.mem_map.mp hj with ⟨u, hu, rfl⟩
        exact (Finset.mem_filter.mp hu).2
      rw [← Finset.card_map embU]
      exact Finset.card_le_card hsub
    let Q_J : Matrix (Fin m') J_U ℂ := Matrix.of (fun i u => Q i u.1)
    let Q_Jc : Matrix (Fin m') J_Uc ℂ := Matrix.of (fun i u => Q i u.1)
    let K_mat : Matrix (Fin m') (Fin m') ℂ := Q_J * Q_Jᴴ
    let K_compl : Matrix (Fin m') (Fin m') ℂ := Q_Jc * Q_Jcᴴ
    have hK_sum : K_mat + K_compl = 1 := by
      rw [← hQQ]
      ext i l
      have hL_eq : (K_mat + K_compl) i l =
          (∑ u : J_U, Q i u.1 * star (Q l u.1)) + ∑ u : J_Uc, Q i u.1 * star (Q l u.1) := by
        simp only [Matrix.add_apply, K_mat, K_compl, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Q_J, Q_Jc, Matrix.of_apply]
      have hR_eq : (Q * Qᴴ) i l = ∑ u : U, Q i u * star (Q l u) := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [hL_eq, hR_eq,
        Finset.sum_coe_sort J_U (fun u => Q i u * star (Q l u)),
        Finset.sum_coe_sort J_Uc (fun u => Q i u * star (Q l u))]
      have hJ_filt : J_U = Finset.univ.filter (fun u : U => u ∈ J_U) := by
        ext u; simp
      calc (∑ u ∈ J_U, Q i u * star (Q l u)) + ∑ u ∈ J_Uc, Q i u * star (Q l u)
          = (∑ u ∈ Finset.univ.filter (fun u : U => u ∈ J_U), Q i u * star (Q l u)) +
              ∑ u ∈ Finset.univ.filter (fun u : U => u ∉ J_U), Q i u * star (Q l u) := by
            rw [← hJ_filt]
        _ = ∑ u : U, Q i u * star (Q l u) := Finset.sum_filter_add_sum_filter_not _ _ _
    have hK_herm : K_mat.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self Q_J
    have hK_psd : K_mat.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose Q_J
    have hKc_psd : K_compl.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose Q_Jc
    have hK_eig_01 : ∀ i : Fin m', 0 ≤ hK_herm.eigenvalues i ∧ hK_herm.eigenvalues i ≤ 1 := by
      intro i
      refine ⟨hK_psd.eigenvalues_nonneg i, ?_⟩
      let v : Fin m' → ℂ := ⇑(hK_herm.eigenvectorBasis i)
      have hv_ne : v ≠ 0 := by
        intro h0
        have hb0 : hK_herm.eigenvectorBasis i = 0 := by
          ext k
          exact congr_fun h0 k
        exact hK_herm.eigenvectorBasis.orthonormal.ne_zero i hb0
      rcases Function.ne_iff.mp hv_ne with ⟨idx, hidx⟩
      have hv_norm_pos : 0 < ∑ k : Fin m', ‖v k‖ ^ 2 := by
        have hpos_idx : 0 < ‖v idx‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hidx)
        exact lt_of_lt_of_le hpos_idx
          (Finset.single_le_sum (fun k _ => sq_nonneg ‖v k‖) (Finset.mem_univ idx))
      have hKc_eq : K_compl = 1 - K_mat := eq_sub_of_add_eq' hK_sum
      have hKc_v : K_compl *ᵥ v = ((1 - hK_herm.eigenvalues i : ℝ) : ℂ) • v := by
        rw [hKc_eq, Matrix.sub_mulVec, Matrix.one_mulVec, hK_herm.mulVec_eigenvectorBasis i]
        ext k
        simp only [Pi.sub_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
        push_cast
        ring
      have hdot_nn := hKc_psd.re_dotProduct_nonneg v
      have hdot_eq : RCLike.re (star v ⬝ᵥ (K_compl *ᵥ v)) =
          (1 - hK_herm.eigenvalues i) * ∑ k : Fin m', ‖v k‖ ^ 2 := by
        rw [hKc_v, dotProduct_smul]
        have hvv : star v ⬝ᵥ v = ((∑ k : Fin m', ‖v k‖ ^ 2 : ℝ) : ℂ) := by
          simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_comm]
          change (v k) * (starRingEnd ℂ) (v k) = _
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hvv]
        change Complex.re (((1 - hK_herm.eigenvalues i : ℝ) : ℂ) *
          ((∑ k : Fin m', ‖v k‖ ^ 2 : ℝ) : ℂ)) = _
        rw [← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hdot_eq] at hdot_nn
      have h1_nn : 0 ≤ 1 - hK_herm.eigenvalues i :=
        nonneg_of_mul_nonneg_left hdot_nn hv_norm_pos
      linarith
    -- Truncate/pad nonzero eigenvalues of K_mat to Fin J.card
    let S_nz : Finset (Fin m') := Finset.univ.filter (fun i : Fin m' => hK_herm.eigenvalues i ≠ 0)
    have hSnz_le : S_nz.card ≤ J.card := by
      have hcard_Snz : S_nz.card = Fintype.card {i : Fin m' // hK_herm.eigenvalues i ≠ 0} := by
        rw [← Fintype.card_coe S_nz]
        exact Fintype.card_congr
          (Equiv.subtypeEquivRight fun i => by simp [S_nz])
      calc S_nz.card
          = Fintype.card {i : Fin m' // hK_herm.eigenvalues i ≠ 0} := hcard_Snz
        _ = K_mat.rank := hK_herm.rank_eq_card_non_zero_eigs.symm
        _ ≤ Q_J.rank := Matrix.rank_mul_le_left Q_J Q_Jᴴ
        _ ≤ Fintype.card J_U := Matrix.rank_le_card_width Q_J
        _ = J_U.card := Fintype.card_coe J_U
        _ ≤ J.card := hJU_le
    let f_nz := S_nz.orderEmbOfFin rfl
    let p_J : Fin J.card → ℝ :=
      fun a => if h : a.1 < S_nz.card then hK_herm.eigenvalues (f_nz ⟨a.1, h⟩) else 0
    have hp_J_01 : ∀ a : Fin J.card, 0 ≤ p_J a ∧ p_J a ≤ 1 := by
      intro a
      dsimp [p_J]
      split_ifs with h
      · exact hK_eig_01 (f_nz ⟨a.1, h⟩)
      · exact ⟨le_rfl, zero_le_one⟩
    have hp_J_prod : ∀ z : ℝ,
        ∏ a : Fin J.card, (1 - p_J a + p_J a * z) =
          ∏ i : Fin m', (1 - hK_herm.eigenvalues i + hK_herm.eigenvalues i * z) := by
      intro z
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun a : Fin J.card => a.1 < S_nz.card)]
      have hone1 : ∏ a ∈ Finset.univ.filter (fun a : Fin J.card => ¬ a.1 < S_nz.card),
          (1 - p_J a + p_J a * z) = 1 := by
        apply Finset.prod_eq_one
        intro a ha
        have ha' : ¬ a.1 < S_nz.card := (Finset.mem_filter.mp ha).2
        simp [p_J, ha']
      rw [hone1, mul_one]
      have hbij1 : ∏ a ∈ Finset.univ.filter (fun a : Fin J.card => a.1 < S_nz.card),
          (1 - p_J a + p_J a * z) =
          ∏ k : Fin S_nz.card,
            (1 - hK_herm.eigenvalues (f_nz k) + hK_herm.eigenvalues (f_nz k) * z) := by
        symm
        refine Finset.prod_bij
          (fun (k : Fin S_nz.card) _ => (⟨k.1, Nat.lt_of_lt_of_le k.2 hSnz_le⟩ : Fin J.card))
          ?_ ?_ ?_ ?_
        · intro k _; simp [k.2]
        · intro k1 _ k2 _ h; ext; simpa using congr_arg Fin.val h
        · intro a ha
          have hak : a.1 < S_nz.card := (Finset.mem_filter.mp ha).2
          exact ⟨⟨a.1, hak⟩, Finset.mem_univ _, by ext; rfl⟩
        · intro k _; simp [p_J, k.2]
      have hbij2 : ∏ k : Fin S_nz.card,
          (1 - hK_herm.eigenvalues (f_nz k) + hK_herm.eigenvalues (f_nz k) * z) =
          ∏ i ∈ S_nz, (1 - hK_herm.eigenvalues i + hK_herm.eigenvalues i * z) := by
        refine Finset.prod_bij (fun (k : Fin S_nz.card) _ => f_nz k) ?_ ?_ ?_ ?_
        · intro k _; exact Finset.orderEmbOfFin_mem S_nz rfl k
        · intro k1 _ k2 _ hk; exact f_nz.injective hk
        · intro i hi
          have : i ∈ Set.range f_nz := by rw [Finset.range_orderEmbOfFin]; exact hi
          rcases this with ⟨k, rfl⟩
          exact ⟨k, Finset.mem_univ k, rfl⟩
        · intro _ _; rfl
      have hfull : ∏ i : Fin m', (1 - hK_herm.eigenvalues i + hK_herm.eigenvalues i * z) =
          ∏ i ∈ S_nz, (1 - hK_herm.eigenvalues i + hK_herm.eigenvalues i * z) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun i : Fin m' => hK_herm.eigenvalues i ≠ 0)]
        have hone2 : ∏ i ∈ Finset.univ.filter (fun i : Fin m' => ¬ hK_herm.eigenvalues i ≠ 0),
            (1 - hK_herm.eigenvalues i + hK_herm.eigenvalues i * z) = 1 := by
          apply Finset.prod_eq_one
          intro i hi
          have hi0 : hK_herm.eigenvalues i = 0 := not_not.mp (Finset.mem_filter.mp hi).2
          simp [hi0]
        rw [hone2, mul_one]
      rw [hbij1, hbij2, hfull]
    refine ⟨p_J, hp_J_01, fun z => ?_⟩
    -- Compute ∑_{I ∈ F} π_star I * z^{|I ∩ J|} via Cauchy-Binet and hermitian_det_pgf
    have hcard_split : ∀ S : {S : Finset U // S.card = m'},
        ((I_of_S S).1 ∩ J).card = (comp ∩ J).card + (S.1 ∩ J_U).card := by
      intro S
      dsimp [I_of_S]
      rw [Finset.union_inter_distrib_right]
      have hdisj_inter : Disjoint (comp ∩ J) ((S.1.map embU) ∩ J) :=
        Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hdisj_comp_S S.1)
      rw [Finset.card_union_of_disjoint hdisj_inter]
      congr 1
      have hmap_inter : (S.1.map embU) ∩ J = (S.1 ∩ J_U).map embU := by
        ext j
        simp only [Finset.mem_inter, Finset.mem_map, J_U, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨⟨u, huS, rfl⟩, huJ⟩
          exact ⟨u, ⟨huS, huJ⟩, rfl⟩
        · rintro ⟨u, ⟨huS, huJ⟩, rfl⟩
          exact ⟨⟨u, huS, rfl⟩, huJ⟩
      rw [hmap_inter, Finset.card_map]
    let d_z : U → ℂ := fun u => if u ∈ J_U then (z : ℂ) else 1
    have hQ_Dz_Q : Q * Matrix.diagonal d_z * Qᴴ =
        (1 : Matrix (Fin m') (Fin m') ℂ) + ((z : ℂ) - 1) • K_mat := by
      rw [← hQQ]
      ext i l
      have hQd : (Q * Matrix.diagonal d_z * Qᴴ) i l =
          ∑ u : U, Q i u * d_z u * star (Q l u) := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
      have hR_eq : ((Q * Qᴴ) + ((z : ℂ) - 1) • K_mat) i l =
          (∑ u : U, Q i u * star (Q l u)) +
            ((z : ℂ) - 1) * ∑ u : J_U, Q i u.1 * star (Q l u.1) := by
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, K_mat, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Q_J, Matrix.of_apply]
      rw [hQd, hR_eq, Finset.sum_coe_sort J_U (fun u => Q i u * star (Q l u))]
      have h_u : ∀ u : U,
          Q i u * d_z u * star (Q l u) =
            Q i u * star (Q l u) +
              ((z : ℂ) - 1) * (if u ∈ J_U then Q i u * star (Q l u) else 0) := by
        intro u
        dsimp [d_z]
        split_ifs <;> ring
      calc ∑ u : U, Q i u * d_z u * star (Q l u)
          = ∑ u : U, (Q i u * star (Q l u) +
              ((z : ℂ) - 1) * (if u ∈ J_U then Q i u * star (Q l u) else 0)) :=
            Finset.sum_congr rfl fun u _ => h_u u
        _ = (∑ u : U, Q i u * star (Q l u)) +
              ((z : ℂ) - 1) * ∑ u : U, (if u ∈ J_U then Q i u * star (Q l u) else 0) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = (∑ u : U, Q i u * star (Q l u)) +
              ((z : ℂ) - 1) * ∑ u ∈ J_U, Q i u * star (Q l u) := by
            rw [← Finset.sum_filter]
            have hJ_filt : Finset.univ.filter (fun u : U => u ∈ J_U) = J_U := by
              ext u; simp
            rw [hJ_filt]
    have hdet_K : ((1 : Matrix (Fin m') (Fin m') ℂ) + ((z : ℂ) - 1) • K_mat).det =
        ((∏ i : Fin m', (1 - hK_herm.eigenvalues i + hK_herm.eigenvalues i * z) : ℝ) : ℂ) := by
      let V_K := hK_herm.eigenvectorUnitary
      let U_unit : (Matrix (Fin m') (Fin m') ℂ)ˣ :=
        ⟨(V_K : Matrix (Fin m') (Fin m') ℂ), star (V_K : Matrix (Fin m') (Fin m') ℂ),
          Unitary.coe_mul_star_self V_K, Unitary.coe_star_mul_self V_K⟩
      have hspec_K : K_mat =
          U_unit.val * Matrix.diagonal (fun i => ((hK_herm.eigenvalues i : ℝ) : ℂ)) *
            U_unit.inv := by
        have hs := hK_herm.spectral_theorem
        rw [Unitary.conjStarAlgAut_apply] at hs
        exact hs
      have hpgf_K := AmoebaRonkin.hermitian_det_pgf_eigenvalue_product U_unit
        (fun i => ((hK_herm.eigenvalues i : ℝ) : ℂ)) (z : ℂ)
      dsimp only at hpgf_K
      rw [← hspec_K] at hpgf_K
      rw [hpgf_K]
      push_cast
      rfl
    have hcb_z := cauchyBinet_weighted_gram Q d_z
    have hprod_dz : ∀ S : {S : Finset U // S.card = m'},
        ∏ u ∈ S.1, d_z u = ((z ^ ((S.1 ∩ J_U).card) : ℝ) : ℂ) := by
      intro S
      dsimp [d_z]
      rw [← Finset.prod_filter_mul_prod_filter_not S.1 (fun u => u ∈ J_U)]
      have h1 : ∏ u ∈ S.1.filter (fun u => u ∈ J_U), (if u ∈ J_U then (z : ℂ) else 1) =
          (z : ℂ) ^ ((S.1 ∩ J_U).card) := by
        have hcongr : ∏ u ∈ S.1.filter (fun u => u ∈ J_U), (if u ∈ J_U then (z : ℂ) else 1) =
            ∏ _u ∈ S.1.filter (fun u => u ∈ J_U), (z : ℂ) :=
          Finset.prod_congr rfl fun u hu => by
            have huJ : u ∈ J_U := (Finset.mem_filter.mp hu).2
            simp [huJ]
        have hfilt_eq : S.1.filter (fun u => u ∈ J_U) = S.1 ∩ J_U := by
          ext u; simp
        rw [hcongr, hfilt_eq, Finset.prod_const]
      have h2 : ∏ u ∈ S.1.filter (fun u => u ∉ J_U), (if u ∈ J_U then (z : ℂ) else 1) = 1 :=
        Finset.prod_eq_one fun u hu => by
          have huJ : u ∉ J_U := (Finset.mem_filter.mp hu).2
          simp [huJ]
      rw [h1, h2, mul_one]
      push_cast
      rfl
    simp_rw [hprod_dz, ← Complex.ofReal_mul] at hcb_z
    rw [← Complex.ofReal_sum, hQ_Dz_Q, hdet_K] at hcb_z
    have hreal_cb :
        ∑ S : {S : Finset U // S.card = m'},
          ‖(Q.submatrix id (S.1.orderEmbOfFin S.2)).det‖ ^ 2 * z ^ ((S.1 ∩ J_U).card) =
        ∏ i : Fin m', (1 - hK_herm.eigenvalues i + hK_herm.eigenvalues i * z) :=
      Complex.ofReal_injective hcb_z.symm
    have hsum_F := (hsum_S_eq_F (fun I => π_star I * z ^ ((I.1 ∩ J).card))
      (fun I hI => by simp [hπ_out I hI])).symm
    rw [hsum_F]
    calc ∑ S : {S : Finset U // S.card = m'},
          π_star (I_of_S S) * z ^ (((I_of_S S).1 ∩ J).card)
        = ∑ S : {S : Finset U // S.card = m'},
            ‖(Q.submatrix id (S.1.orderEmbOfFin S.2)).det‖ ^ 2 *
              (z ^ ((comp ∩ J).card) * z ^ ((S.1 ∩ J_U).card)) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [hQ_minor S, hcard_split S, pow_add]
      _ = z ^ ((comp ∩ J).card) *
            ∑ S : {S : Finset U // S.card = m'},
              ‖(Q.submatrix id (S.1.orderEmbOfFin S.2)).det‖ ^ 2 * z ^ ((S.1 ∩ J_U).card) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ => by ring
      _ = z ^ ((comp ∩ J).card) * ∏ a : Fin J.card, (1 - p_J a + p_J a * z) := by
          rw [hreal_cb, hp_J_prod z]
  let p_all : ∀ J : Finset (Fin N), Fin J.card → ℝ := fun J => (hJ_pgf J).choose
  refine ⟨π_star, p_all, ?_, hπ_sum, ?_, ?_, fun J => (hJ_pgf J).choose_spec⟩
  · intro I
    by_cases hIF : I ∈ F
    · refine ⟨le_of_lt (hπ_pos I hIF), ?_⟩
      rw [← hπ_sum]
      exact Finset.single_le_sum (fun I' hI' => le_of_lt (hπ_pos I' hI')) hIF
    · simp [hπ_out I hIF]
  · intro j
    rw [hπ_marg j]
    refine Finset.sum_congr rfl fun I hIF => ?_
    have hIF' : I ∈ AdmissibleMinors M comp forb := hIF
    change (if I ∈ AdmissibleMinors M comp forb then (1 - δ) * π0 I + δ / (F.card : ℝ) else 0) * _ =
      _
    simp only [hIF', ↓reduceIte]
  · refine le_trans ?_ hπ_logdet
    apply sub_le_sub_right
    refine le_of_eq (Finset.sum_congr rfl fun I hIF => ?_)
    have hIF' : I ∈ AdmissibleMinors M comp forb := hIF
    change _ =
      (if I ∈ AdmissibleMinors M comp forb then (1 - δ) * π0 I + δ / (F.card : ℝ) else 0) * _
    simp only [hIF', ↓reduceIte]

/-! ### Part 3: Hoeffding Tail Bounds from Bernoulli-Sum PGF -/

private lemma hasDerivAt_bernoulli_prod {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (p : ι → ℝ) :
    HasDerivAt (fun z : ℝ => ∏ i ∈ s, (1 - p i + p i * z)) (∑ i ∈ s, p i) 1 := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const (1 : ℝ) (1 : ℝ)
  | @insert a s ha ih =>
    have h_head : HasDerivAt (fun z : ℝ => 1 - p a + p a * z) (p a) 1 := by
      have h1 : HasDerivAt (fun z : ℝ => p a * z) (p a * 1) 1 :=
        (hasDerivAt_id (1 : ℝ)).const_mul (p a)
      simpa using h1.const_add (1 - p a)
    have h_val_s : (∏ i ∈ s, (1 - p i + p i * (1 : ℝ))) = 1 := by
      apply Finset.prod_eq_one
      intro i _
      ring
    have h_val_a : 1 - p a + p a * (1 : ℝ) = 1 := by ring
    have h_mul := h_head.fun_mul ih
    rw [h_val_s, h_val_a, mul_one, one_mul, ← Finset.sum_insert ha] at h_mul
    simpa only [Finset.prod_insert ha] using h_mul

private lemma bernoulli_pgf_mean_eq {α : Type*} [DecidableEq α]
    (F : Finset α) (π : α → ℝ) (X : α → ℕ) {k cJ : ℕ} (p : Fin k → ℝ)
    (hpgf : ∀ z : ℝ, ∑ I ∈ F, π I * z ^ (X I) =
      z ^ cJ * ∏ i : Fin k, (1 - p i + p i * z)) :
    ∑ I ∈ F, π I * (X I : ℝ) = (cJ : ℝ) + ∑ i : Fin k, p i := by
  have hL : HasDerivAt (fun z : ℝ => ∑ I ∈ F, π I * z ^ (X I))
      (∑ I ∈ F, π I * (X I : ℝ)) 1 := by
    refine HasDerivAt.fun_sum fun I _ => ?_
    have hp := (hasDerivAt_pow (X I) (1 : ℝ)).const_mul (π I)
    simpa using hp
  have hR : HasDerivAt (fun z : ℝ => z ^ cJ * ∏ i : Fin k, (1 - p i + p i * z))
      ((cJ : ℝ) + ∑ i : Fin k, p i) 1 := by
    have h1 : HasDerivAt (fun z : ℝ => z ^ cJ) (cJ : ℝ) 1 := by
      simpa using hasDerivAt_pow cJ (1 : ℝ)
    have h2 := hasDerivAt_bernoulli_prod Finset.univ p
    have h_val2 : (∏ i : Fin k, (1 - p i + p i * (1 : ℝ))) = 1 := by
      apply Finset.prod_eq_one
      intro i _
      ring
    have hm := h1.fun_mul h2
    simpa [h_val2] using hm
  have hL' : HasDerivAt (fun z : ℝ => z ^ cJ * ∏ i : Fin k, (1 - p i + p i * z))
      (∑ I ∈ F, π I * (X I : ℝ)) 1 := by
    have hfun : (fun z : ℝ => ∑ I ∈ F, π I * z ^ (X I)) =
        (fun z : ℝ => z ^ cJ * ∏ i : Fin k, (1 - p i + p i * z)) := funext hpgf
    rwa [← hfun]
  exact hL'.unique hR

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {A B : Finset α}
    {f : α → ℝ} (hf : ∀ x ∈ A ∪ B, 0 ≤ f x) :
    ∑ x ∈ A ∪ B, f x ≤ ∑ x ∈ A, f x + ∑ x ∈ B, f x := by
  have h1 := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  have h2 : 0 ≤ ∑ x ∈ A ∩ B, f x :=
    Finset.sum_nonneg fun x hx => hf x (Finset.mem_union_left B (Finset.mem_of_mem_inter_left hx))
  linarith

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset β) (t : β → Finset α) {f : α → ℝ}
    (hf : ∀ b ∈ s, ∀ x ∈ t b, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ b ∈ s, ∑ x ∈ t b, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hb]
    have hnn : ∀ x ∈ t b ∪ s.biUnion t, 0 ≤ f x := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxb | hxs
      · exact hf b (Finset.mem_insert_self b s) x hxb
      · rcases Finset.mem_biUnion.mp hxs with ⟨b', hb', hxb'⟩
        exact hf b' (Finset.mem_insert_of_mem hb') x hxb'
    calc ∑ x ∈ t b ∪ s.biUnion t, f x
        ≤ ∑ x ∈ t b, f x + ∑ x ∈ s.biUnion t, f x := sum_union_le_of_nonneg hnn
      _ ≤ ∑ x ∈ t b, f x + ∑ b' ∈ s, ∑ x ∈ t b', f x :=
          add_le_add_right (ih fun b' hb' x hx => hf b' (Finset.mem_insert_of_mem hb') x hx) _

private lemma bernoulli_pgf_two_sided_tail {α : Type*} [DecidableEq α]
    (F : Finset α) (π : α → ℝ) (hπ_nn : ∀ I ∈ F, 0 ≤ π I) (X : α → ℕ)
    {M_patch k cJ : ℕ} (hMp : 1 ≤ M_patch) (hkM : k ≤ M_patch)
    (p : Fin k → ℝ) (hp : ∀ i : Fin k, 0 ≤ p i ∧ p i ≤ 1)
    (hpgf : ∀ z : ℝ, ∑ I ∈ F, π I * z ^ (X I) =
      z ^ cJ * ∏ i : Fin k, (1 - p i + p i * z))
    {t : ℝ} (ht : 0 < t) :
    let μ : ℝ := ∑ I ∈ F, π I * (X I : ℝ)
    ∑ I ∈ F.filter (fun I => t < |(X I : ℝ) - μ|), π I ≤
      2 * Real.exp (-2 * t ^ 2 / (M_patch : ℝ)) := by
  intro μ
  let p' : Fin M_patch → ℝ := fun j => if h : j.1 < k then p ⟨j.1, h⟩ else 0
  have hp' : ∀ j : Fin M_patch, 0 ≤ p' j ∧ p' j ≤ 1 := by
    intro j
    dsimp [p']
    split_ifs with h
    · exact hp ⟨j.1, h⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hp'_sum : ∑ j : Fin M_patch, p' j = ∑ i : Fin k, p i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin M_patch => j.1 < k)]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin M_patch => ¬ j.1 < k), p' j = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hj' : ¬ j.1 < k := (Finset.mem_filter.mp hj).2
      simp [p', hj']
    rw [hzero, add_zero]
    symm
    refine Finset.sum_bij (fun (i : Fin k) _ => (⟨i.1, Nat.lt_of_lt_of_le i.2 hkM⟩ : Fin M_patch))
      ?_ ?_ ?_ ?_
    · intro i _
      simp [i.2]
    · intro i₁ _ i₂ _ h
      ext
      simpa using congr_arg Fin.val h
    · intro j hj
      have hjk : j.1 < k := (Finset.mem_filter.mp hj).2
      exact ⟨⟨j.1, hjk⟩, Finset.mem_univ _, by ext; rfl⟩
    · intro i _
      simp [p', i.2]
  have hp'_prod : ∀ z : ℝ,
      ∏ j : Fin M_patch, (1 - p' j + p' j * z) = ∏ i : Fin k, (1 - p i + p i * z) := by
    intro z
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin M_patch => j.1 < k)]
    have hone : ∏ j ∈ Finset.univ.filter (fun j : Fin M_patch => ¬ j.1 < k),
        (1 - p' j + p' j * z) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      have hj' : ¬ j.1 < k := (Finset.mem_filter.mp hj).2
      simp [p', hj']
    rw [hone, mul_one]
    symm
    refine Finset.prod_bij (fun (i : Fin k) _ => (⟨i.1, Nat.lt_of_lt_of_le i.2 hkM⟩ : Fin M_patch))
      ?_ ?_ ?_ ?_
    · intro i _
      simp [i.2]
    · intro i₁ _ i₂ _ h
      ext
      simpa using congr_arg Fin.val h
    · intro j hj
      have hjk : j.1 < k := (Finset.mem_filter.mp hj).2
      exact ⟨⟨j.1, hjk⟩, Finset.mem_univ _, by ext; rfl⟩
    · intro i _
      simp [p', i.2]
  have hμ_eq : μ = (cJ : ℝ) + ∑ j : Fin M_patch, p' j := by
    rw [hp'_sum]
    exact bernoulli_pgf_mean_eq F π X p hpgf
  have hMp_pos : (0 : ℝ) < (M_patch : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hMp)
  set u : ℝ := 4 * t / (M_patch : ℝ)
  have hu_pos : 0 < u := div_pos (by linarith) hMp_pos
  -- Upper tail: t < X I - μ
  let Bpos := F.filter (fun I => t < (X I : ℝ) - μ)
  have hBpos : ∑ I ∈ Bpos, π I ≤ Real.exp (-2 * t ^ 2 / (M_patch : ℝ)) := by
    calc ∑ I ∈ Bpos, π I
        ≤ ∑ I ∈ Bpos, π I * (Real.exp (-u * t - u * μ) * (Real.exp u) ^ (X I)) := by
          refine Finset.sum_le_sum fun I hI => ?_
          have hIF : I ∈ F := (Finset.mem_filter.mp hI).1
          have hIt : t < (X I : ℝ) - μ := (Finset.mem_filter.mp hI).2
          have hexp1 : 1 ≤ Real.exp (-u * t - u * μ) * (Real.exp u) ^ (X I) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]
            rw [Real.one_le_exp_iff]
            have hmul : u * t ≤ u * ((X I : ℝ) - μ) :=
              mul_le_mul_of_nonneg_left (le_of_lt hIt) (le_of_lt hu_pos)
            linarith
          exact le_mul_of_one_le_right (hπ_nn I hIF) hexp1
      _ ≤ ∑ I ∈ F, π I * (Real.exp (-u * t - u * μ) * (Real.exp u) ^ (X I)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ F) ?_
          intro I hIF _
          exact mul_nonneg (hπ_nn I hIF)
            (mul_nonneg (le_of_lt (Real.exp_pos _)) (pow_nonneg (le_of_lt (Real.exp_pos _)) _))
      _ = Real.exp (-u * t - u * μ) * ∑ I ∈ F, π I * (Real.exp u) ^ (X I) := by
          symm
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun I _ => by ring
      _ = Real.exp (-u * t) *
            ∏ j : Fin M_patch, (Real.exp (-p' j * u) * (1 - p' j + p' j * Real.exp u)) := by
          rw [hpgf (Real.exp u), ← hp'_prod (Real.exp u), hμ_eq]
          have hcJ : Real.exp (-(cJ : ℝ) * u) * (Real.exp u) ^ cJ = 1 := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]
            have : -(cJ : ℝ) * u + (cJ : ℝ) * u = 0 := by ring
            rw [this, Real.exp_zero]
          have hexp_split :
              Real.exp (-u * t - u * ((cJ : ℝ) + ∑ j : Fin M_patch, p' j)) =
                Real.exp (-u * t) * Real.exp (-(cJ : ℝ) * u) *
                  ∏ j : Fin M_patch, Real.exp (-p' j * u) := by
            rw [← Real.exp_sum, ← Real.exp_add, ← Real.exp_add]
            congr 1
            rw [mul_add, Finset.mul_sum]
            have : ∑ x : Fin M_patch, -p' x * u = -(∑ x : Fin M_patch, u * p' x) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
            rw [this]
            ring
          rw [hexp_split]
          calc Real.exp (-u * t) * Real.exp (-(cJ : ℝ) * u) *
                (∏ x : Fin M_patch, Real.exp (-p' x * u)) *
                ((Real.exp u) ^ cJ * ∏ j : Fin M_patch, (1 - p' j + p' j * Real.exp u))
              = Real.exp (-u * t) * (Real.exp (-(cJ : ℝ) * u) * (Real.exp u) ^ cJ) *
                  ((∏ x : Fin M_patch, Real.exp (-p' x * u)) *
                    ∏ j : Fin M_patch, (1 - p' j + p' j * Real.exp u)) := by ring
            _ = Real.exp (-u * t) *
                  ∏ j : Fin M_patch,
                    (Real.exp (-p' j * u) * (1 - p' j + p' j * Real.exp u)) := by
                  rw [hcJ, mul_one, ← Finset.prod_mul_distrib]
      _ ≤ Real.exp (-2 * t ^ 2 / (M_patch : ℝ)) :=
          AmoebaRonkin.bernoulli_hoeffding_and_pgf_bound.2 hMp p' t hp' (le_of_lt ht)
  -- Lower tail: t < μ - X I
  let Bneg := F.filter (fun I => t < μ - (X I : ℝ))
  have hBneg : ∑ I ∈ Bneg, π I ≤ Real.exp (-2 * t ^ 2 / (M_patch : ℝ)) := by
    let q : Fin M_patch → ℝ := fun j => 1 - p' j
    have hq : ∀ j : Fin M_patch, 0 ≤ q j ∧ q j ≤ 1 := fun j =>
      ⟨by linarith [(hp' j).2], by linarith [(hp' j).1]⟩
    calc ∑ I ∈ Bneg, π I
        ≤ ∑ I ∈ Bneg, π I * (Real.exp (-u * t + u * μ) * (Real.exp (-u)) ^ (X I)) := by
          refine Finset.sum_le_sum fun I hI => ?_
          have hIF : I ∈ F := (Finset.mem_filter.mp hI).1
          have hIt : t < μ - (X I : ℝ) := (Finset.mem_filter.mp hI).2
          have hexp1 : 1 ≤ Real.exp (-u * t + u * μ) * (Real.exp (-u)) ^ (X I) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]
            rw [Real.one_le_exp_iff]
            have hmul : u * t ≤ u * (μ - (X I : ℝ)) :=
              mul_le_mul_of_nonneg_left (le_of_lt hIt) (le_of_lt hu_pos)
            linarith
          exact le_mul_of_one_le_right (hπ_nn I hIF) hexp1
      _ ≤ ∑ I ∈ F, π I * (Real.exp (-u * t + u * μ) * (Real.exp (-u)) ^ (X I)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ F) ?_
          intro I hIF _
          exact mul_nonneg (hπ_nn I hIF)
            (mul_nonneg (le_of_lt (Real.exp_pos _)) (pow_nonneg (le_of_lt (Real.exp_pos _)) _))
      _ = Real.exp (-u * t + u * μ) * ∑ I ∈ F, π I * (Real.exp (-u)) ^ (X I) := by
          symm
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun I _ => by ring
      _ = Real.exp (-u * t) *
            ∏ j : Fin M_patch, (Real.exp (-q j * u) * (1 - q j + q j * Real.exp u)) := by
          rw [hpgf (Real.exp (-u)), ← hp'_prod (Real.exp (-u)), hμ_eq]
          have hcJ : Real.exp ((cJ : ℝ) * u) * (Real.exp (-u)) ^ cJ = 1 := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]
            have : (cJ : ℝ) * u + (cJ : ℝ) * (-u) = 0 := by ring
            rw [this, Real.exp_zero]
          have hexp_split :
              Real.exp (-u * t + u * ((cJ : ℝ) + ∑ j : Fin M_patch, p' j)) =
                Real.exp (-u * t) * Real.exp ((cJ : ℝ) * u) *
                  ∏ j : Fin M_patch, Real.exp (p' j * u) := by
            rw [← Real.exp_sum, ← Real.exp_add, ← Real.exp_add]
            congr 1
            rw [mul_add, Finset.mul_sum]
            have : ∑ x : Fin M_patch, p' x * u = ∑ x : Fin M_patch, u * p' x :=
              Finset.sum_congr rfl fun j _ => by ring
            rw [this]
            ring
          have hfactor_eq : ∀ j : Fin M_patch,
              Real.exp (p' j * u) * (1 - p' j + p' j * Real.exp (-u)) =
                Real.exp (-q j * u) * (1 - q j + q j * Real.exp u) := by
            intro j
            have hexp_u : Real.exp (p' j * u) = Real.exp (-q j * u) * Real.exp u := by
              rw [← Real.exp_add]
              congr 1
              dsimp [q]
              ring
            have hinv : Real.exp u * Real.exp (-u) = 1 := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            rw [hexp_u]
            calc Real.exp (-q j * u) * Real.exp u * (1 - p' j + p' j * Real.exp (-u))
                = Real.exp (-q j * u) *
                    ((1 - p' j) * Real.exp u + p' j * (Real.exp u * Real.exp (-u))) := by ring
              _ = Real.exp (-q j * u) * ((1 - p' j) * Real.exp u + p' j * 1) := by rw [hinv]
              _ = Real.exp (-q j * u) * (1 - q j + q j * Real.exp u) := by dsimp [q]; ring
          rw [hexp_split]
          calc Real.exp (-u * t) * Real.exp ((cJ : ℝ) * u) *
                (∏ x : Fin M_patch, Real.exp (p' x * u)) *
                ((Real.exp (-u)) ^ cJ * ∏ j : Fin M_patch, (1 - p' j + p' j * Real.exp (-u)))
              = Real.exp (-u * t) * (Real.exp ((cJ : ℝ) * u) * (Real.exp (-u)) ^ cJ) *
                  ((∏ x : Fin M_patch, Real.exp (p' x * u)) *
                    ∏ j : Fin M_patch, (1 - p' j + p' j * Real.exp (-u))) := by ring
            _ = Real.exp (-u * t) *
                  ∏ j : Fin M_patch, (Real.exp (p' j * u) * (1 - p' j + p' j * Real.exp (-u))) := by
                  rw [hcJ, mul_one, ← Finset.prod_mul_distrib]
            _ = Real.exp (-u * t) *
                  ∏ j : Fin M_patch, (Real.exp (-q j * u) * (1 - q j + q j * Real.exp u)) := by
                  congr 1
                  exact Finset.prod_congr rfl fun j _ => hfactor_eq j
      _ ≤ Real.exp (-2 * t ^ 2 / (M_patch : ℝ)) :=
          AmoebaRonkin.bernoulli_hoeffding_and_pgf_bound.2 hMp q t hq (le_of_lt ht)
  have hsub : F.filter (fun I => t < |(X I : ℝ) - μ|) ⊆ Bpos ∪ Bneg := by
    intro I hI
    have hIF : I ∈ F := (Finset.mem_filter.mp hI).1
    have habs : t < |(X I : ℝ) - μ| := (Finset.mem_filter.mp hI).2
    rcases lt_abs.mp habs with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hIF, h1⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hIF, ?_⟩)
      linarith
  have hnn_union : ∀ I ∈ Bpos ∪ Bneg, 0 ≤ π I := by
    intro I hI
    rcases Finset.mem_union.mp hI with h1 | h2
    · exact hπ_nn I (Finset.mem_filter.mp h1).1
    · exact hπ_nn I (Finset.mem_filter.mp h2).1
  calc ∑ I ∈ F.filter (fun I => t < |(X I : ℝ) - μ|), π I
      ≤ ∑ I ∈ Bpos ∪ Bneg, π I :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun I hI _ => hnn_union I hI)
    _ ≤ ∑ I ∈ Bpos, π I + ∑ I ∈ Bneg, π I := sum_union_le_of_nonneg hnn_union
    _ ≤ Real.exp (-2 * t ^ 2 / (M_patch : ℝ)) + Real.exp (-2 * t ^ 2 / (M_patch : ℝ)) :=
        add_le_add hBpos hBneg
    _ = 2 * Real.exp (-2 * t ^ 2 / (M_patch : ℝ)) := by ring

/-! ### Part 4: Public Theorems -/

/-- **Max-entropy projection DPP law & Bernoulli-sum representation** (Section 5 core):
Given an initial probability distribution `π_0` on `F := AdmissibleMinors M comp forb` with
`F.Nonempty`, there exists a probability distribution `π` on `F` such that:
1. `π` has the exact same column marginals as `π_0`: for every `j : Fin N`,
   `∑ I ∈ F, π I * (if j ∈ I.1 then 1 else 0) = ∑ I ∈ F, π_0 I * (if j ∈ I.1 then 1 else 0)`.
2. Expected log-determinant loses at most `(1/2) log |F|`:
   `∑ I ∈ F, π I * Real.log ‖(M.submatrix id (I.1.orderEmbOfFin I.2)).det‖ ≥
      ∑ I ∈ F, π_0 I * Real.log ‖(M.submatrix id (I.1.orderEmbOfFin I.2)).det‖ -
      (1 / 2 : ℝ) * Real.log (F.card : ℝ)`.
3. For EVERY subset of columns `J : Finset (Fin N)`, there exist `k ≤ J.card` Bernoulli
   parameters `p : Fin k → ℝ` with `∀ i, 0 ≤ p i ∧ p i ≤ 1` and a fixed offset `c_J : ℕ`
   (the number of compulsory columns in `J`) such that the probability generating function of
   `X(I) = (I.1 ∩ J).card` under `π` is exact: for all `z : ℝ`,
   `∑ I ∈ F, π I * z ^ ((I.1 ∩ J).card) = z ^ c_J * ∏ i : Fin k, (1 - p i + p i * z)`. -/
theorem projection_dpp_bernoulli_pgf {m N : ℕ} (M : Matrix (Fin m) (Fin N) ℂ)
    (comp forb : Finset (Fin N))
    (π0 : {I : Finset (Fin N) // I.card = m} → ℝ)
    (hF : (AdmissibleMinors M comp forb).Nonempty)
    (hπ0_nn : ∀ I ∈ AdmissibleMinors M comp forb, 0 ≤ π0 I)
    (hπ0_sum : ∑ I ∈ AdmissibleMinors M comp forb, π0 I = 1) :
    ∃ π : {I : Finset (Fin N) // I.card = m} → ℝ,
      (∀ I ∈ AdmissibleMinors M comp forb, 0 ≤ π I) ∧
      (∑ I ∈ AdmissibleMinors M comp forb, π I = 1) ∧
      (∀ j : Fin N,
        ∑ I ∈ AdmissibleMinors M comp forb, π I * (if j ∈ I.1 then (1 : ℝ) else 0) =
        ∑ I ∈ AdmissibleMinors M comp forb, π0 I * (if j ∈ I.1 then (1 : ℝ) else 0)) ∧
      (∑ I ∈ AdmissibleMinors M comp forb,
          π0 I * Real.log ‖(M.submatrix id (I.1.orderEmbOfFin I.2)).det‖ -
        (1 / 2 : ℝ) * Real.log ((AdmissibleMinors M comp forb).card : ℝ) ≤
       ∑ I ∈ AdmissibleMinors M comp forb,
          π I * Real.log ‖(M.submatrix id (I.1.orderEmbOfFin I.2)).det‖) ∧
      (∀ J : Finset (Fin N),
        ∃ (k : ℕ) (p : Fin k → ℝ) (cJ : ℕ),
          k ≤ J.card ∧
          (∀ i : Fin k, 0 ≤ p i ∧ p i ≤ 1) ∧
          ∀ z : ℝ,
            ∑ I ∈ AdmissibleMinors M comp forb, π I * z ^ ((I.1 ∩ J).card) =
              z ^ cJ * ∏ i : Fin k, (1 - p i + p i * z)) := by
  classical
  set F := AdmissibleMinors M comp forb
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  have hδ0 : ∀ n : ℕ, 0 < δ n := fun n => by dsimp [δ]; positivity
  have hδ1 : ∀ n : ℕ, δ n < 1 := fun n => by
    dsimp [δ]
    rw [div_lt_one (by positivity)]
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hδ_tendsto : Tendsto δ atTop (nhds 0) := by
    have h_atTop : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa only [δ, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h_atTop
  have h_seq := fun n : ℕ =>
    dpp_bernoulli_pgf_fixed_delta M comp forb π0 hF hπ0_nn hπ0_sum (hδ0 n) (hδ1 n)
  let π_seq : ℕ → ({I : Finset (Fin N) // I.card = m} → ℝ) := fun n => (h_seq n).choose
  let p_seq : ℕ → (∀ J : Finset (Fin N), Fin J.card → ℝ) :=
    fun n => (h_seq n).choose_spec.choose
  have h_spec := fun n : ℕ => (h_seq n).choose_spec.choose_spec
  let Ω := ({I : Finset (Fin N) // I.card = m} → ℝ) × (∀ J : Finset (Fin N), Fin J.card → ℝ)
  let C_Ω : Set Ω :=
    (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1) ×ˢ
      (Set.pi Set.univ fun _J => Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1)
  have hC_compact : IsCompact C_Ω :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
  have h_mem_C : ∀ n : ℕ, ((π_seq n, p_seq n) : Ω) ∈ C_Ω := fun n =>
    ⟨fun I _ => (h_spec n).1 I, fun J _ i _ => ((h_spec n).2.2.2.2 J).1 i⟩
  rcases hC_compact.tendsto_subseq h_mem_C with ⟨⟨π_lim, p_lim⟩, h_lim_mem, φ, hφ_mono, hφ_lim⟩
  have hπ_tendsto : ∀ I, Tendsto (fun n => π_seq (φ n) I) atTop (nhds (π_lim I)) := fun I =>
    ((continuous_apply I).tendsto _).comp ((continuous_fst.tendsto _).comp hφ_lim)
  have hp_tendsto : ∀ (J : Finset (Fin N)) (i : Fin J.card),
      Tendsto (fun n => p_seq (φ n) J i) atTop (nhds (p_lim J i)) := fun J i =>
    ((continuous_apply i).tendsto _).comp
      (((continuous_apply J).tendsto _).comp ((continuous_snd.tendsto _).comp hφ_lim))
  have hδφ : Tendsto (fun n => δ (φ n)) atTop (nhds 0) :=
    hδ_tendsto.comp hφ_mono.tendsto_atTop
  have hπδ_tendsto : ∀ I,
      Tendsto (fun n => (1 - δ (φ n)) * π0 I + δ (φ n) / (F.card : ℝ)) atTop (nhds (π0 I)) := by
    intro I
    have h1 : Tendsto (fun n => (1 - δ (φ n)) * π0 I) atTop (nhds ((1 - 0) * π0 I)) :=
      (tendsto_const_nhds.sub hδφ).mul tendsto_const_nhds
    have h2 : Tendsto (fun n => δ (φ n) / (F.card : ℝ)) atTop (nhds (0 / (F.card : ℝ))) :=
      hδφ.div_const (F.card : ℝ)
    simpa using h1.add h2
  refine ⟨π_lim, ?_, ?_, ?_, ?_, ?_⟩
  · intro I _
    exact (h_lim_mem.1 I trivial).1
  · have hsum_t : Tendsto (fun n => ∑ I ∈ F, π_seq (φ n) I) atTop (nhds (∑ I ∈ F, π_lim I)) :=
      tendsto_finsetSum F fun I _ => hπ_tendsto I
    have hsum_1 : ∀ n : ℕ, ∑ I ∈ F, π_seq (φ n) I = 1 := fun n => (h_spec (φ n)).2.1
    have hsum_c : Tendsto (fun n => ∑ I ∈ F, π_seq (φ n) I) atTop (nhds 1) := by
      simp_rw [hsum_1]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hsum_t hsum_c
  · intro j
    have hL_t : Tendsto
        (fun n => ∑ I ∈ F, π_seq (φ n) I * (if j ∈ I.1 then (1 : ℝ) else 0)) atTop
        (nhds (∑ I ∈ F, π_lim I * (if j ∈ I.1 then (1 : ℝ) else 0))) :=
      tendsto_finsetSum F fun I _ => (hπ_tendsto I).mul tendsto_const_nhds
    have hR_t : Tendsto
        (fun n => ∑ I ∈ F, ((1 - δ (φ n)) * π0 I + δ (φ n) / (F.card : ℝ)) *
          (if j ∈ I.1 then (1 : ℝ) else 0)) atTop
        (nhds (∑ I ∈ F, π0 I * (if j ∈ I.1 then (1 : ℝ) else 0))) :=
      tendsto_finsetSum F fun I _ => (hπδ_tendsto I).mul tendsto_const_nhds
    have hEq : (fun n => ∑ I ∈ F, π_seq (φ n) I * (if j ∈ I.1 then (1 : ℝ) else 0)) =
        (fun n => ∑ I ∈ F, ((1 - δ (φ n)) * π0 I + δ (φ n) / (F.card : ℝ)) *
          (if j ∈ I.1 then (1 : ℝ) else 0)) :=
      funext fun n => (h_spec (φ n)).2.2.1 j
    rw [hEq] at hL_t
    exact tendsto_nhds_unique hL_t hR_t
  · let L_I : {I : Finset (Fin N) // I.card = m} → ℝ :=
      fun I => Real.log ‖(M.submatrix id (I.1.orderEmbOfFin I.2)).det‖
    have hL_t : Tendsto
        (fun n => (∑ I ∈ F, ((1 - δ (φ n)) * π0 I + δ (φ n) / (F.card : ℝ)) * L_I I) -
          (1 / 2 : ℝ) * Real.log (F.card : ℝ)) atTop
        (nhds ((∑ I ∈ F, π0 I * L_I I) - (1 / 2 : ℝ) * Real.log (F.card : ℝ))) :=
      (tendsto_finsetSum F fun I _ => (hπδ_tendsto I).mul tendsto_const_nhds).sub
        tendsto_const_nhds
    have hR_t : Tendsto (fun n => ∑ I ∈ F, π_seq (φ n) I * L_I I) atTop
        (nhds (∑ I ∈ F, π_lim I * L_I I)) :=
      tendsto_finsetSum F fun I _ => (hπ_tendsto I).mul tendsto_const_nhds
    exact le_of_tendsto_of_tendsto hL_t hR_t
      (Filter.Eventually.of_forall fun n => (h_spec (φ n)).2.2.2.1)
  · intro J
    refine ⟨J.card, p_lim J, (comp ∩ J).card, le_rfl,
      fun i => h_lim_mem.2 J trivial i trivial, fun z => ?_⟩
    have hL_t : Tendsto (fun n => ∑ I ∈ F, π_seq (φ n) I * z ^ ((I.1 ∩ J).card)) atTop
        (nhds (∑ I ∈ F, π_lim I * z ^ ((I.1 ∩ J).card))) :=
      tendsto_finsetSum F fun I _ => (hπ_tendsto I).mul tendsto_const_nhds
    have hR_t : Tendsto
        (fun n => z ^ ((comp ∩ J).card) *
          ∏ i : Fin J.card, (1 - p_seq (φ n) J i + p_seq (φ n) J i * z)) atTop
        (nhds (z ^ ((comp ∩ J).card) *
          ∏ i : Fin J.card, (1 - p_lim J i + p_lim J i * z))) :=
      tendsto_const_nhds.mul
        (tendsto_finsetProd Finset.univ fun i _ =>
          (tendsto_const_nhds.sub (hp_tendsto J i)).add
            ((hp_tendsto J i).mul tendsto_const_nhds))
    have hEq : (fun n => ∑ I ∈ F, π_seq (φ n) I * z ^ ((I.1 ∩ J).card)) =
        (fun n => z ^ ((comp ∩ J).card) *
          ∏ i : Fin J.card, (1 - p_seq (φ n) J i + p_seq (φ n) J i * z)) :=
      funext fun n => ((h_spec (φ n)).2.2.2.2 J).2 z
    rw [hEq] at hL_t
    exact tendsto_nhds_unique hL_t hR_t

/-- **Simultaneous minor extraction** (Lemma 5.1 conclusion):
From a probability law `π` satisfying the Bernoulli-sum PGF on a finite family of patches
`patches : Fin K → Finset (Fin N)` each of size `≤ M_patch`, with uniform log-determinant upper
bound `U_max`, expected log-determinant `≥ L_0`, and deviation threshold `t > 0` satisfying
`p_bad := 2 * K * exp(-2 t^2 / M_patch) < 1`, there exists ONE admissible minor `I ∈ F` such that:
1. `|((I.1 ∩ patches r).card : ℝ) - μ_r| ≤ t` for every `r : Fin K` (where `μ_r` is the `π`-mean),
2. `Real.log ‖det M_I‖ ≥ (L_0 - p_bad * U_max) / (1 - p_bad)`. -/
theorem simultaneous_minor_from_dpp {m N K : ℕ} (M : Matrix (Fin m) (Fin N) ℂ)
    (comp forb : Finset (Fin N))
    (π : {I : Finset (Fin N) // I.card = m} → ℝ)
    (hπ_nn : ∀ I ∈ AdmissibleMinors M comp forb, 0 ≤ π I)
    (hπ_sum : ∑ I ∈ AdmissibleMinors M comp forb, π I = 1)
    (patches : Fin K → Finset (Fin N)) (M_patch : ℕ) (hMp : 1 ≤ M_patch)
    (hpatch_card : ∀ r : Fin K, (patches r).card ≤ M_patch)
    (hpgf : ∀ r : Fin K,
      ∃ (k : ℕ) (p : Fin k → ℝ) (cJ : ℕ),
        k ≤ (patches r).card ∧
        (∀ i : Fin k, 0 ≤ p i ∧ p i ≤ 1) ∧
        ∀ z : ℝ,
          ∑ I ∈ AdmissibleMinors M comp forb, π I * z ^ ((I.1 ∩ patches r).card) =
            z ^ cJ * ∏ i : Fin k, (1 - p i + p i * z))
    (L0 Umax t : ℝ) (ht : 0 < t)
    (hU : ∀ I ∈ AdmissibleMinors M comp forb,
      Real.log ‖(M.submatrix id (I.1.orderEmbOfFin I.2)).det‖ ≤ Umax)
    (hL0 : L0 ≤ ∑ I ∈ AdmissibleMinors M comp forb,
      π I * Real.log ‖(M.submatrix id (I.1.orderEmbOfFin I.2)).det‖)
    (hpbad : 2 * (K : ℝ) * Real.exp (-2 * t ^ 2 / (M_patch : ℝ)) < 1) :
    ∃ I ∈ AdmissibleMinors M comp forb,
      (∀ r : Fin K,
        |((I.1 ∩ patches r).card : ℝ) -
          ∑ I' ∈ AdmissibleMinors M comp forb, π I' * ((I'.1 ∩ patches r).card : ℝ)| ≤ t) ∧
      (L0 - (2 * (K : ℝ) * Real.exp (-2 * t ^ 2 / (M_patch : ℝ))) * Umax) /
        (1 - 2 * (K : ℝ) * Real.exp (-2 * t ^ 2 / (M_patch : ℝ))) ≤
        Real.log ‖(M.submatrix id (I.1.orderEmbOfFin I.2)).det‖ := by
  set F := AdmissibleMinors M comp forb
  let μ : Fin K → ℝ := fun r => ∑ I' ∈ F, π I' * ((I'.1 ∩ patches r).card : ℝ)
  let good : {I : Finset (Fin N) // I.card = m} → Prop :=
    fun I => ∀ r : Fin K, |((I.1 ∩ patches r).card : ℝ) - μ r| ≤ t
  classical
  let G := F.filter good
  let B := F.filter (fun I => ¬ good I)
  set p_bad : ℝ := 2 * (K : ℝ) * Real.exp (-2 * t ^ 2 / (M_patch : ℝ))
  have hB_sub : B ⊆ (Finset.univ : Finset (Fin K)).biUnion
      (fun r => F.filter (fun I => t < |((I.1 ∩ patches r).card : ℝ) - μ r|)) := by
    intro I hI
    have hIF : I ∈ F := (Finset.mem_filter.mp hI).1
    have hnot : ¬ good I := (Finset.mem_filter.mp hI).2
    dsimp [good] at hnot
    push Not at hnot
    rcases hnot with ⟨r, hr⟩
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_filter.mpr ⟨hIF, hr⟩⟩
  have hB_le : ∑ I ∈ B, π I ≤ p_bad := by
    calc ∑ I ∈ B, π I
        ≤ ∑ I ∈ (Finset.univ : Finset (Fin K)).biUnion
            (fun r => F.filter (fun I => t < |((I.1 ∩ patches r).card : ℝ) - μ r|)), π I := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hB_sub ?_
          intro I hI _
          rcases Finset.mem_biUnion.mp hI with ⟨r, _, hrF⟩
          exact hπ_nn I (Finset.mem_filter.mp hrF).1
      _ ≤ ∑ r : Fin K,
            ∑ I ∈ F.filter (fun I => t < |((I.1 ∩ patches r).card : ℝ) - μ r|), π I := by
          refine sum_biUnion_le_of_nonneg Finset.univ _ ?_
          intro r _ I hI
          exact hπ_nn I (Finset.mem_filter.mp hI).1
      _ ≤ ∑ _r : Fin K, (2 * Real.exp (-2 * t ^ 2 / (M_patch : ℝ))) := by
          refine Finset.sum_le_sum fun r _ => ?_
          rcases hpgf r with ⟨k, p, cJ, hk_card, hp, hpgf_r⟩
          exact bernoulli_pgf_two_sided_tail F π hπ_nn
            (fun I => (I.1 ∩ patches r).card) hMp (hk_card.trans (hpatch_card r)) p hp hpgf_r ht
      _ = p_bad := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, p_bad]
          ring
  have hGB_sum : ∑ I ∈ G, π I + ∑ I ∈ B, π I = 1 := by
    have := Finset.sum_filter_add_sum_filter_not F good π
    simpa only [G, B, hπ_sum] using this
  have hG_pos : 0 < ∑ I ∈ G, π I := by linarith
  have hG_ne : G.Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    rw [h_empty, Finset.sum_empty] at hG_pos
    exact lt_irrefl 0 hG_pos
  let f : {I : Finset (Fin N) // I.card = m} → ℝ :=
    fun I => Real.log ‖(M.submatrix id (I.1.orderEmbOfFin I.2)).det‖
  rcases Finset.exists_max_image G f hG_ne with ⟨I_star, hI_star_G, hI_star_max⟩
  have hI_star_F : I_star ∈ F := (Finset.mem_filter.mp hI_star_G).1
  have hI_star_good : good I_star := (Finset.mem_filter.mp hI_star_G).2
  have hf_le_U : f I_star ≤ Umax := hU I_star hI_star_F
  have hL0_bound : L0 ≤ (1 - p_bad) * f I_star + p_bad * Umax := by
    have hsplit : ∑ I ∈ F, π I * f I = ∑ I ∈ G, π I * f I + ∑ I ∈ B, π I * f I :=
      (Finset.sum_filter_add_sum_filter_not F good (fun I => π I * f I)).symm
    have hG_le : ∑ I ∈ G, π I * f I ≤ (∑ I ∈ G, π I) * f I_star := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun I hIG => ?_
      exact mul_le_mul_of_nonneg_left (hI_star_max I hIG) (hπ_nn I (Finset.mem_filter.mp hIG).1)
    have hB_f_le : ∑ I ∈ B, π I * f I ≤ (∑ I ∈ B, π I) * Umax := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun I hIB => ?_
      have hIF : I ∈ F := (Finset.mem_filter.mp hIB).1
      exact mul_le_mul_of_nonneg_left (hU I hIF) (hπ_nn I hIF)
    have h_diff_nn : 0 ≤ Umax - f I_star := sub_nonneg.mpr hf_le_U
    have h_pbad_mul : (∑ I ∈ B, π I) * (Umax - f I_star) ≤ p_bad * (Umax - f I_star) :=
      mul_le_mul_of_nonneg_right hB_le h_diff_nn
    have hG_eq : ∑ I ∈ G, π I = 1 - ∑ I ∈ B, π I := by linarith [hGB_sum]
    calc L0 ≤ ∑ I ∈ F, π I * f I := hL0
      _ = ∑ I ∈ G, π I * f I + ∑ I ∈ B, π I * f I := hsplit
      _ ≤ (∑ I ∈ G, π I) * f I_star + (∑ I ∈ B, π I) * Umax := add_le_add hG_le hB_f_le
      _ = f I_star + (∑ I ∈ B, π I) * (Umax - f I_star) := by rw [hG_eq]; ring
      _ ≤ f I_star + p_bad * (Umax - f I_star) := by linarith [h_pbad_mul]
      _ = (1 - p_bad) * f I_star + p_bad * Umax := by ring
  refine ⟨I_star, hI_star_F, hI_star_good, ?_⟩
  have h1_pos : 0 < 1 - p_bad := sub_pos.mpr hpbad
  rw [div_le_iff₀ h1_pos]
  linarith

end AmoebaRonkin.Pipeline.WP6_ProjectionDPP
end
