/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Weyl Rank-`k` Singular-Value Interlacing & Clipped-Log Shift -/

@[expose] public section
noncomputable section

namespace AmoebaRonkin.Foundations.WeylSingularValues

open Matrix Finset BigOperators
open scoped Matrix InnerProductSpace

/-- Logarithm clipped below at `-Q`, returning `-Q` for `x ≤ 0` so zero singular values map
to `-Q` rather than Lean's default `Real.log 0 = 0`. -/
def clipLog (Q x : ℝ) : ℝ :=
  if x ≤ 0 then -Q else max (-Q) (Real.log x)

lemma clipLog_mono (Q : ℝ) : Monotone (clipLog Q) := by
  intro x y hxy
  unfold clipLog
  by_cases hx : x ≤ 0
  · by_cases hy : y ≤ 0
    · simp [hx, hy]
    · simp [hx, hy]
  · have hy : ¬ y ≤ 0 := fun h => hx (hxy.trans h)
    simp only [hx, hy, ↓reduceIte]
    exact max_le_max_left (-Q) (Real.log_le_log (lt_of_not_ge hx) hxy)

lemma clipLog_ge_neg (Q x : ℝ) : -Q ≤ clipLog Q x := by
  unfold clipLog
  split_ifs
  · exact le_rfl
  · exact le_max_left _ _

lemma clipLog_le_log {Q M_op x : ℝ} (hQ : 0 ≤ Q) (hM : 1 ≤ M_op) (hx : x ≤ M_op) :
    clipLog Q x ≤ Real.log M_op := by
  have hlogM : 0 ≤ Real.log M_op := Real.log_nonneg hM
  unfold clipLog
  split_ifs with hx0
  · linarith
  · exact max_le (by linarith) (Real.log_le_log (lt_of_not_ge hx0) hx)

private lemma norm_sq_apply_eq_sum_singularValues {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (T : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ m)
    (x : EuclideanSpace ℂ n) :
    let hn : Module.finrank ℂ (EuclideanSpace ℂ n) = Fintype.card n := finrank_euclideanSpace
    let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn
    ‖T x‖ ^ 2 = ∑ i : Fin (Fintype.card n), (T.singularValues i ^ 2) * ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
  intro hn b
  have hx_repr : x = ∑ i : Fin (Fintype.card n), ⟪b i, x⟫_ℂ • b i := (b.sum_repr' x).symm
  have hnorm_inner : ((‖T x‖ ^ 2 : ℝ) : ℂ) = ⟪x, (LinearMap.adjoint T ∘ₗ T) x⟫_ℂ := by
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    simp
  have hTx : (LinearMap.adjoint T ∘ₗ T) x =
      ∑ i : Fin (Fintype.card n), (⟪b i, x⟫_ℂ * ((T.singularValues i ^ 2 : ℝ) : ℂ)) • b i := by
    conv_lhs => rw [hx_repr]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    change ⟪b i, x⟫_ℂ • ((LinearMap.adjoint T ∘ₗ T) (T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn i)) = _
    rw [T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis hn i,
      ← T.sq_singularValues_fin hn i, smul_smul]
    rfl
  have hinner : ⟪x, (LinearMap.adjoint T ∘ₗ T) x⟫_ℂ =
      ((∑ i : Fin (Fintype.card n), (T.singularValues i ^ 2) * ‖⟪b i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [hTx, inner_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right]
    have hconj : ⟪x, b i⟫_ℂ = starRingEnd ℂ ⟪b i, x⟫_ℂ := (inner_conj_symm x (b i)).symm
    rw [hconj]
    have hmul : ⟪b i, x⟫_ℂ * starRingEnd ℂ ⟪b i, x⟫_ℂ = ((‖⟪b i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc
      ⟪b i, x⟫_ℂ * ((T.singularValues i ^ 2 : ℝ) : ℂ) * starRingEnd ℂ ⟪b i, x⟫_ℂ
          = ((T.singularValues i ^ 2 : ℝ) : ℂ) * (⟪b i, x⟫_ℂ * starRingEnd ℂ ⟪b i, x⟫_ℂ) := by ring
      _ = ((T.singularValues i ^ 2 : ℝ) : ℂ) * ((‖⟪b i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by rw [hmul]
      _ = (((T.singularValues i ^ 2) * ‖⟪b i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  exact Complex.ofReal_injective (hnorm_inner.trans hinner)

private lemma toEuclideanLin_eq_comp {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Y : Matrix m n ℂ) :
    Matrix.toEuclideanLin Y =
      (EuclideanSpace.equiv m ℂ).symm.toLinearEquiv.toLinearMap ∘ₗ
        Y.mulVecLin ∘ₗ (EuclideanSpace.equiv n ℂ).toLinearEquiv.toLinearMap := by
  ext x i
  rfl

private lemma rank_eq_finrank_range_toEuclideanLin {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Y : Matrix m n ℂ) :
    Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin Y)) = Y.rank := by
  unfold Matrix.rank
  rw [toEuclideanLin_eq_comp]
  have h1 :
      LinearMap.range ((EuclideanSpace.equiv m ℂ).symm.toLinearEquiv.toLinearMap ∘ₗ
        Y.mulVecLin ∘ₗ (EuclideanSpace.equiv n ℂ).toLinearEquiv.toLinearMap) =
      (LinearMap.range Y.mulVecLin).map (EuclideanSpace.equiv m ℂ).symm.toLinearEquiv.toLinearMap := by
    rw [LinearMap.range_comp, LinearMap.range_comp,
      LinearEquiv.range (EuclideanSpace.equiv n ℂ).toLinearEquiv, Submodule.map_top]
  rw [h1]
  exact LinearEquiv.finrank_map_eq (EuclideanSpace.equiv m ℂ).symm.toLinearEquiv
    (LinearMap.range Y.mulVecLin)

/-- **Weyl rank-`r` singular-value interlacing** over `ℂ`: if `Y.rank ≤ r`, then
`σ_{r + j}(Y + E) ≤ σ_j(E)` for every `j : ℕ`. -/
theorem weyl_singularValues_rank_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {Y : Matrix m n ℂ} (E : Matrix m n ℂ) {r : ℕ}
    (hY : Y.rank ≤ r) (j : ℕ) :
    (Matrix.toEuclideanLin (Y + E)).singularValues (r + j) ≤
      (Matrix.toEuclideanLin E).singularValues j := by
  let T := Matrix.toEuclideanLin (Y + E)
  let TY := Matrix.toEuclideanLin Y
  let TE := Matrix.toEuclideanLin E
  have hT_eq : T = TY + TE := by
    simp only [T, TY, TE, map_add]
  let N := Fintype.card n
  have hn : Module.finrank ℂ (EuclideanSpace ℂ n) = N := finrank_euclideanSpace
  by_cases hrj : N ≤ r + j
  · rw [T.singularValues_of_finrank_le (by omega : Module.finrank ℂ (EuclideanSpace ℂ n) ≤ r + j)]
    exact TE.singularValues_nonneg j
  push Not at hrj
  let V : Submodule ℂ (EuclideanSpace ℂ n) := LinearMap.ker TY
  have hV_dim : N - r ≤ Module.finrank ℂ V := by
    have hrn := LinearMap.finrank_range_add_finrank_ker TY
    have hrg : Module.finrank ℂ (LinearMap.range TY) ≤ r := by
      rw [rank_eq_finrank_range_toEuclideanLin]
      exact hY
    change N - r ≤ Module.finrank ℂ (LinearMap.ker TY)
    omega
  let eE := TE.isSymmetric_adjoint_comp_self.eigenvectorBasis hn
  let S_E : Finset (Fin N) := Finset.univ.filter fun i : Fin N => i.1 < j
  let W0 : Submodule ℂ (EuclideanSpace ℂ n) :=
    Submodule.span ℂ (Set.range (fun i : {i : Fin N // i ∈ S_E} => eE i.1))
  let W : Submodule ℂ (EuclideanSpace ℂ n) := W0ᗮ
  have hW0_dim : Module.finrank ℂ W0 ≤ j := by
    have hlinE : LinearIndependent ℂ (fun i : {i : Fin N // i ∈ S_E} => eE i.1) :=
      eE.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
    have h1 : Module.finrank ℂ W0 = S_E.card := by
      rw [finrank_span_eq_card hlinE, Fintype.card_coe]
    have h3 : S_E.card ≤ j := by
      have hsub : S_E.image Fin.val ⊆ Finset.range j := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      calc
        S_E.card = (S_E.image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.range j).card := Finset.card_le_card hsub
        _ = j := Finset.card_range j
    omega
  have hW_dim : N - j ≤ Module.finrank ℂ W := by
    have horth := Submodule.finrank_add_finrank_orthogonal W0
    change N - j ≤ Module.finrank ℂ W0ᗮ
    omega
  let eT := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn
  let S_T : Finset (Fin N) := Finset.univ.filter fun i : Fin N => i.1 ≤ r + j
  let U : Submodule ℂ (EuclideanSpace ℂ n) := Submodule.span ℂ (eT '' (S_T : Set (Fin N)))
  have hU_dim : r + j + 1 ≤ Module.finrank ℂ U := by
    have hlin : LinearIndependent ℂ (fun i : {i : Fin N // i ∈ S_T} => eT i.1) :=
      eT.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
    have hspan_eq : Submodule.span ℂ (Set.range (fun i : {i : Fin N // i ∈ S_T} => eT i.1)) = U := by
      congr 1; ext x; simp
    rw [← hspan_eq, finrank_span_eq_card hlin, Fintype.card_coe]
    have hcard : S_T.card = r + j + 1 := by
      have himg : S_T.image Fin.val = Finset.range (r + j + 1) := by
        ext a
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range, S_T]
        constructor
        · rintro ⟨i, hi, rfl⟩; omega
        · intro ha; exact ⟨⟨a, by omega⟩, by simp; omega, rfl⟩
      rw [← Finset.card_image_of_injective S_T Fin.val_injective, himg, Finset.card_range]
    omega
  have hVW_dim : N - r - j ≤ Module.finrank ℂ (V ⊓ W : Submodule ℂ (EuclideanSpace ℂ n)) := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq V W
    have hle : Module.finrank ℂ (V ⊔ W : Submodule ℂ (EuclideanSpace ℂ n)) ≤ N := by
      rw [← hn]; exact Submodule.finrank_le _
    omega
  have hUVW_dim : 1 ≤ Module.finrank ℂ (U ⊓ (V ⊓ W) : Submodule ℂ (EuclideanSpace ℂ n)) := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq U (V ⊓ W)
    have hle : Module.finrank ℂ (U ⊔ (V ⊓ W) : Submodule ℂ (EuclideanSpace ℂ n)) ≤ N := by
      rw [← hn]; exact Submodule.finrank_le _
    omega
  have hne_bot : (U ⊓ (V ⊓ W) : Submodule ℂ (EuclideanSpace ℂ n)) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hUVW_dim
    omega
  obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  rcases hx_mem with ⟨hxU, hxV, hxW⟩
  have hTx_eq : T x = TE x := by
    have h0 : TY x = 0 := hxV
    rw [hT_eq, LinearMap.add_apply, h0, zero_add]
  have hTE_ub : ‖TE x‖ ^ 2 ≤ (TE.singularValues j) ^ 2 * ‖x‖ ^ 2 := by
    have hsqE := norm_sq_apply_eq_sum_singularValues TE x
    dsimp only at hsqE
    rw [hsqE]
    have hx_norm : ‖x‖ ^ 2 = ∑ i : Fin N, ‖⟪eE i, x⟫_ℂ‖ ^ 2 := by
      simpa [eE] using (eE.sum_sq_norm_inner_right x).symm
    rw [hx_norm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    change TE.singularValues i ^ 2 * ‖⟪eE i, x⟫_ℂ‖ ^ 2 ≤ TE.singularValues j ^ 2 * ‖⟪eE i, x⟫_ℂ‖ ^ 2
    by_cases hij : i.1 < j
    · have hiW0 : eE i ∈ W0 := Submodule.subset_span
        ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩, rfl⟩
      have hinner0 : ⟪eE i, x⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal hiW0 hxW
      simp [hinner0]
    · have hle : TE.singularValues i ≤ TE.singularValues j :=
        TE.singularValues_antitone (Nat.le_of_not_lt hij)
      have hsq : TE.singularValues i ^ 2 ≤ TE.singularValues j ^ 2 :=
        pow_le_pow_left₀ (TE.singularValues_nonneg _) hle 2
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hT_lb : (T.singularValues (r + j)) ^ 2 * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2 := by
    have hsqT := norm_sq_apply_eq_sum_singularValues T x
    dsimp only at hsqT
    rw [hsqT]
    have hx_norm : ‖x‖ ^ 2 = ∑ i : Fin N, ‖⟪eT i, x⟫_ℂ‖ ^ 2 := by
      simpa [eT] using (eT.sum_sq_norm_inner_right x).symm
    rw [hx_norm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    change T.singularValues (r + j) ^ 2 * ‖⟪eT i, x⟫_ℂ‖ ^ 2 ≤ T.singularValues i ^ 2 * ‖⟪eT i, x⟫_ℂ‖ ^ 2
    by_cases hij : i.1 ≤ r + j
    · have hle : T.singularValues (r + j) ≤ T.singularValues i :=
        T.singularValues_antitone hij
      have hsq : T.singularValues (r + j) ^ 2 ≤ T.singularValues i ^ 2 :=
        pow_le_pow_left₀ (T.singularValues_nonneg _) hle 2
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    · have hinner0 : ⟪eT i, x⟫_ℂ = 0 := by
        have horth_U : eT i ∈ Uᗮ := by
          rw [Submodule.mem_orthogonal]
          intro y hy
          refine Submodule.span_induction ?_ (by simp)
            (fun a b _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
            (fun c a _ ha => by rw [inner_smul_left, ha, mul_zero]) hy
          rintro z ⟨k, hk, rfl⟩
          have hne : k ≠ i := fun h => hij (h ▸ (Finset.mem_filter.mp hk).2)
          exact eT.orthonormal.2 hne
        exact inner_eq_zero_symm.mp (Submodule.inner_right_of_mem_orthogonal hxU horth_U)
      simp [hinner0]
  have hsq_le : (T.singularValues (r + j)) ^ 2 * ‖x‖ ^ 2 ≤ (TE.singularValues j) ^ 2 * ‖x‖ ^ 2 :=
    hT_lb.trans (hTx_eq ▸ hTE_ub)
  have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx_ne)
  have hsq' : (T.singularValues (r + j)) ^ 2 ≤ (TE.singularValues j) ^ 2 :=
    le_of_mul_le_mul_right hsq_le hx_pos
  nlinarith [T.singularValues_nonneg (r + j), TE.singularValues_nonneg j]

private lemma clipped_log_one_side {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A B : Matrix m n ℂ) {k : ℕ} {Q M_op : ℝ}
    (hrank : (A - B).rank ≤ k) (hQ : 0 ≤ Q) (hM : 1 ≤ M_op)
    (hA : ∀ j : ℕ, (Matrix.toEuclideanLin A).singularValues j ≤ M_op) :
    (∑ j ∈ Finset.range (Fintype.card m),
        clipLog Q ((Matrix.toEuclideanLin A).singularValues j)) -
      (∑ j ∈ Finset.range (Fintype.card m),
        clipLog Q ((Matrix.toEuclideanLin B).singularValues j)) ≤
      (k : ℝ) * (Q + Real.log M_op) := by
  let N := Fintype.card m
  have hlogM : 0 ≤ Real.log M_op := Real.log_nonneg hM
  have hQM : 0 ≤ Q + Real.log M_op := add_nonneg hQ hlogM
  by_cases hkN : N ≤ k
  · have h1 : ∑ j ∈ Finset.range N, clipLog Q ((Matrix.toEuclideanLin A).singularValues j) ≤
        (N : ℝ) * Real.log M_op := by
      calc
        _ ≤ ∑ _j ∈ Finset.range N, Real.log M_op :=
          Finset.sum_le_sum fun j _ => clipLog_le_log hQ hM (hA j)
        _ = (N : ℝ) * Real.log M_op := by simp
    have h2 : -(N : ℝ) * Q ≤ ∑ j ∈ Finset.range N, clipLog Q ((Matrix.toEuclideanLin B).singularValues j) := by
      calc
        -(N : ℝ) * Q = ∑ _j ∈ Finset.range N, (-Q) := by simp
        _ ≤ _ := Finset.sum_le_sum fun j _ => clipLog_ge_neg Q _
    have hNk : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkN
    nlinarith
  · push Not at hkN
    have hsplitA :
        ∑ j ∈ Finset.range N, clipLog Q ((Matrix.toEuclideanLin A).singularValues j) =
        (∑ j ∈ Finset.range k, clipLog Q ((Matrix.toEuclideanLin A).singularValues j)) +
        (∑ j ∈ Finset.range (N - k), clipLog Q ((Matrix.toEuclideanLin A).singularValues (k + j))) := by
      have hN : N = k + (N - k) := (Nat.add_sub_of_le hkN.le).symm
      conv_lhs => rw [hN, Finset.sum_range_add]
    have hsplitB :
        ∑ j ∈ Finset.range N, clipLog Q ((Matrix.toEuclideanLin B).singularValues j) =
        (∑ j ∈ Finset.range (N - k), clipLog Q ((Matrix.toEuclideanLin B).singularValues j)) +
        (∑ j ∈ Finset.range k, clipLog Q ((Matrix.toEuclideanLin B).singularValues ((N - k) + j))) := by
      have hN : N = (N - k) + k := (Nat.sub_add_cancel hkN.le).symm
      conv_lhs => rw [hN, Finset.sum_range_add]
    rw [hsplitA, hsplitB]
    have hhead :
        ∑ j ∈ Finset.range k, clipLog Q ((Matrix.toEuclideanLin A).singularValues j) ≤
          (k : ℝ) * Real.log M_op := by
      calc
        _ ≤ ∑ _j ∈ Finset.range k, Real.log M_op :=
          Finset.sum_le_sum fun j _ => clipLog_le_log hQ hM (hA j)
        _ = (k : ℝ) * Real.log M_op := by simp
    have htail :
        -(k : ℝ) * Q ≤ ∑ j ∈ Finset.range k,
          clipLog Q ((Matrix.toEuclideanLin B).singularValues ((N - k) + j)) := by
      calc
        -(k : ℝ) * Q = ∑ _j ∈ Finset.range k, (-Q) := by simp
        _ ≤ _ := Finset.sum_le_sum fun j _ => clipLog_ge_neg Q _
    have hmid :
        ∑ j ∈ Finset.range (N - k), clipLog Q ((Matrix.toEuclideanLin A).singularValues (k + j)) ≤
        ∑ j ∈ Finset.range (N - k), clipLog Q ((Matrix.toEuclideanLin B).singularValues j) := by
      refine Finset.sum_le_sum fun j _ => clipLog_mono Q ?_
      have hAB : (A - B) + B = A := sub_add_cancel A B
      simpa [hAB] using weyl_singularValues_rank_le (Y := A - B) B hrank j
    linarith

/-- Clipped-logarithm singular-value perturbation bound (used in Lemmas 2.2, 7.1, and Cor. 9.3):
if `rank(A - B) ≤ k`, and both `A, B` have all singular values `≤ M_op` with `M_op ≥ 1`, then for
any `Q ≥ 0`,
`|∑_{j < N} clipLog Q (σ_j(A)) - ∑_{j < N} clipLog Q (σ_j(B))| ≤ k * (Q + log M_op)`. -/
theorem clipped_log_singularValues_rank_pert {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A B : Matrix m n ℂ) {k : ℕ} {Q M_op : ℝ}
    (hrank : (A - B).rank ≤ k) (hQ : 0 ≤ Q) (hM : 1 ≤ M_op)
    (hA : ∀ j : ℕ, (Matrix.toEuclideanLin A).singularValues j ≤ M_op)
    (hB : ∀ j : ℕ, (Matrix.toEuclideanLin B).singularValues j ≤ M_op) :
    |(∑ j ∈ Finset.range (Fintype.card m),
        clipLog Q ((Matrix.toEuclideanLin A).singularValues j)) -
      (∑ j ∈ Finset.range (Fintype.card m),
        clipLog Q ((Matrix.toEuclideanLin B).singularValues j))| ≤
      (k : ℝ) * (Q + Real.log M_op) := by
  rw [abs_le]
  have hrank_sym : (B - A).rank ≤ k := by
    have hrange_eq : LinearMap.range (B - A).mulVecLin = LinearMap.range (A - B).mulVecLin := by
      ext v
      simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨-x, by simp [Matrix.mulVec_neg, Matrix.sub_mulVec]⟩
      · rintro ⟨x, rfl⟩; exact ⟨-x, by simp [Matrix.mulVec_neg, Matrix.sub_mulVec]⟩
    have hrank_eq : (B - A).rank = (A - B).rank := by
      unfold Matrix.rank
      rw [hrange_eq]
    rw [hrank_eq]
    exact hrank
  have h1 := clipped_log_one_side A B hrank hQ hM hA
  have h2 := clipped_log_one_side B A hrank_sym hQ hM hB
  exact ⟨by linarith, h1⟩

/-- For a square complex matrix `A : Matrix ι ι ℂ`, `‖A.det‖` equals the product of its
singular values `∏_{j < card ι} σ_j(A)`. -/
theorem norm_det_eq_prod_singularValues {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    ‖A.det‖ = ∏ j ∈ Finset.range (Fintype.card ι), (Matrix.toEuclideanLin A).singularValues j := by
  let T := Matrix.toEuclideanLin A
  let N := Fintype.card ι
  have hn : Module.finrank ℂ (EuclideanSpace ℂ ι) = N := finrank_euclideanSpace
  let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn
  have hconj : LinearMap.adjoint T ∘ₗ T = Matrix.toEuclideanLin (Aᴴ * A) := by
    apply LinearMap.ext; intro x
    apply ext_inner_left ℂ; intro y
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    simp only [T, toEuclideanLin_eq_comp, LinearMap.comp_apply,
      EuclideanSpace.inner_eq_star_dotProduct, Matrix.mulVecLin_apply]
    change (A *ᵥ x.ofLp) ⬝ᵥ star (A *ᵥ y.ofLp) = ((Aᴴ * A) *ᵥ x.ofLp) ⬝ᵥ star y.ofLp
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Pi.star_apply, star_sum, star_mul',
      conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hdet_eq : LinearMap.det (LinearMap.adjoint T ∘ₗ T) = (Aᴴ * A).det := by
    rw [hconj, toEuclideanLin_eq_comp]
    let eL : (ι → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ ι := (EuclideanSpace.equiv ι ℂ).symm.toLinearEquiv
    have hsim : LinearMap.det (eL.toLinearMap ∘ₗ (Aᴴ * A).mulVecLin ∘ₗ eL.symm.toLinearMap) =
        LinearMap.det (Aᴴ * A).mulVecLin :=
      LinearMap.det_conj (Aᴴ * A).mulVecLin eL
    change LinearMap.det (eL.toLinearMap ∘ₗ (Aᴴ * A).mulVecLin ∘ₗ eL.symm.toLinearMap) = (Aᴴ * A).det
    rw [hsim]
    simpa [Matrix.toLin'_apply'] using LinearMap.det_toLin' (Aᴴ * A)
  have hmat_diag :
      LinearMap.toMatrix b.toBasis b.toBasis (LinearMap.adjoint T ∘ₗ T) =
        Matrix.diagonal (fun i : Fin N => ((T.singularValues i ^ 2 : ℝ) : ℂ)) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change b.toBasis.repr ((LinearMap.adjoint T ∘ₗ T) (T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn j)) i = _
    rw [T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis hn j,
      ← T.sq_singularValues_fin hn j]
    simp only [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
      inner_smul_right]
    change ((T.singularValues j ^ 2 : ℝ) : ℂ) * ⟪b i, b j⟫_ℂ = _
    by_cases hij : i = j
    · subst hij
      rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
      simp [Matrix.diagonal_apply_eq]
    · rw [b.orthonormal.2 hij, mul_zero, Matrix.diagonal_apply_ne _ hij]
  have hdet_prod : LinearMap.det (LinearMap.adjoint T ∘ₗ T) =
      ∏ i : Fin N, ((T.singularValues i ^ 2 : ℝ) : ℂ) := by
    rw [← LinearMap.det_toMatrix b.toBasis, hmat_diag, Matrix.det_diagonal]
  have hnorm_sq : ((‖A.det‖ ^ 2 : ℝ) : ℂ) = (Aᴴ * A).det := by
    rw [Matrix.det_mul, Matrix.det_conjTranspose, mul_comm, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  have hre : ‖A.det‖ ^ 2 = (∏ j ∈ Finset.range N, T.singularValues j) ^ 2 := by
    have h1 : ((‖A.det‖ ^ 2 : ℝ) : ℂ) = ((∏ i : Fin N, T.singularValues i ^ 2 : ℝ) : ℂ) := by
      rw [hnorm_sq, ← hdet_eq, hdet_prod, Complex.ofReal_prod]
    have h2 : ‖A.det‖ ^ 2 = ∏ i : Fin N, T.singularValues i ^ 2 := Complex.ofReal_injective h1
    rw [h2, Finset.prod_pow, Fin.prod_univ_eq_prod_range]
  have hprod_nn : 0 ≤ ∏ j ∈ Finset.range N, T.singularValues j :=
    Finset.prod_nonneg fun j _ => T.singularValues_nonneg j
  nlinarith [norm_nonneg A.det]

/-- Smallest singular value lower bound (Lemma 2.2): for `A : Matrix (Fin b) (Fin b) ℂ` (`b ≥ 1`)
with operator norm bound `σ_0(A) ≤ M_op` (`M_op > 0`),
`‖A.det‖ / M_op ^ (b - 1) ≤ σ_{b - 1}(A)`. -/
theorem minSingularValue_ge_det_div_opNorm {b : ℕ} (hb : 1 ≤ b)
    (A : Matrix (Fin b) (Fin b) ℂ) {M_op : ℝ} (hM : 0 < M_op)
    (hA : ∀ j : ℕ, (Matrix.toEuclideanLin A).singularValues j ≤ M_op) :
    ‖A.det‖ / M_op ^ (b - 1) ≤ (Matrix.toEuclideanLin A).singularValues (b - 1) := by
  rw [div_le_iff₀ (pow_pos hM (b - 1)), norm_det_eq_prod_singularValues]
  have hcard : Fintype.card (Fin b) = (b - 1) + 1 := by simp; omega
  rw [hcard, Finset.prod_range_succ, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ ((Matrix.toEuclideanLin A).singularValues_nonneg (b - 1))
  have hprod_le : ∀ k : ℕ,
      ∏ j ∈ Finset.range k, (Matrix.toEuclideanLin A).singularValues j ≤ M_op ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, pow_succ]
      exact mul_le_mul ih (hA k) ((Matrix.toEuclideanLin A).singularValues_nonneg k) (pow_nonneg hM.le k)
  exact hprod_le (b - 1)

end AmoebaRonkin.Foundations.WeylSingularValues
end
