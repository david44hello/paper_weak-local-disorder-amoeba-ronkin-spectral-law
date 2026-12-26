/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Fischer's Block PSD Determinant Inequality -/

@[expose] public section
noncomputable section

namespace AmoebaRonkin.Foundations.FischerDet

open Matrix Finset BigOperators Filter
open scoped Matrix ComplexOrder Topology

private lemma det_eq_ofReal_prod_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A.det = ((∏ i : n, hA.eigenvalues i : ℝ) : ℂ) := by
  rw [hA.det_eq_prod_eigenvalues]
  simp only [Complex.ofReal_prod]
  rfl

private lemma det_re_eq_norm_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    ‖A.det‖ = A.det.re := by
  have h1 := det_eq_ofReal_prod_eigenvalues hA.isHermitian
  have hnn : ∀ i : n, 0 ≤ hA.isHermitian.eigenvalues i :=
    hA.isHermitian.posSemidef_iff_eigenvalues_nonneg.mp hA
  rw [h1, Complex.norm_real, Complex.ofReal_re,
    Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => hnn i)]

private lemma det_pos_of_posDef_re {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) :
    0 < A.det.re := by
  rw [det_eq_ofReal_prod_eigenvalues hA.isHermitian, Complex.ofReal_re]
  exact Finset.prod_pos fun i _ => hA.eigenvalues_pos i

private lemma det_le_det_of_loewner {n : Type*} [Fintype n] [DecidableEq n]
    {S D : Matrix n n ℂ} (hS : S.PosDef) (hD : D.PosDef) (hDS : (D - S).PosSemidef) :
    S.det.re ≤ D.det.re := by
  let U : Matrix n n ℂ := hD.isHermitian.eigenvectorUnitary.1
  have hU_mul : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hD.isHermitian.eigenvectorUnitary.2)
  have hU_mul' : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hD.isHermitian.eigenvectorUnitary.2)
  let d : n → ℝ := hD.isHermitian.eigenvalues
  have hd_pos : ∀ i, 0 < d i := hD.eigenvalues_pos
  have hD_spec : D = U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ := by
    simpa [U, d, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
      hD.isHermitian.spectral_theorem
  let E : Matrix n n ℂ := U * Matrix.diagonal (fun i => ((Real.sqrt (d i))⁻¹ : ℂ)) * Uᴴ
  have hE_herm : E.IsHermitian := by
    simp only [Matrix.IsHermitian, E, conjTranspose_mul, conjTranspose_conjTranspose,
      diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [diagonal_apply_ne _ hij]
  have hEDE : E * D * E = 1 := by
    have hdiag :
        Matrix.diagonal (fun i => ((Real.sqrt (d i))⁻¹ : ℂ)) *
        Matrix.diagonal (fun i => (d i : ℂ)) *
        Matrix.diagonal (fun i => ((Real.sqrt (d i))⁻¹ : ℂ)) = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [diagonal_mul_diagonal, diagonal_apply_eq, one_apply_eq]
        have hsq : Real.sqrt (d i) * Real.sqrt (d i) = d i := Real.mul_self_sqrt (hd_pos i).le
        have hne : (Real.sqrt (d i) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hd_pos i))
        have hsqc : ((Real.sqrt (d i) : ℂ) * (Real.sqrt (d i) : ℂ)) = (d i : ℂ) := by
          exact_mod_cast hsq
        rw [← hsqc]
        field_simp [hne]
      · simp [diagonal_mul_diagonal, diagonal_apply_ne _ hij, one_apply_ne hij]
    calc
      E * D * E
          = U * Matrix.diagonal (fun i => ((Real.sqrt (d i))⁻¹ : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun i => (d i : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun i => ((Real.sqrt (d i))⁻¹ : ℂ)) * Uᴴ := by
            simp only [E, hD_spec, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => ((Real.sqrt (d i))⁻¹ : ℂ)) *
              Matrix.diagonal (fun i => (d i : ℂ)) *
              Matrix.diagonal (fun i => ((Real.sqrt (d i))⁻¹ : ℂ))) * Uᴴ := by
            simp only [hU_mul', Matrix.mul_one, Matrix.mul_assoc]
      _ = U * Uᴴ := by rw [hdiag, Matrix.mul_one]
      _ = 1 := hU_mul
  let Q : Matrix n n ℂ := E * S * E
  have hQ_psd : Q.PosSemidef := by
    have h1 := hS.posSemidef.conjTranspose_mul_mul_same E
    rwa [hE_herm.eq] at h1
  have h1Q_psd : (1 - Q).PosSemidef := by
    have hsub : 1 - Q = Eᴴ * (D - S) * E := by
      rw [hE_herm.eq, Matrix.mul_sub, Matrix.sub_mul, hEDE]
    rw [hsub]
    exact hDS.conjTranspose_mul_mul_same E
  have heig_bounds : ∀ i : n, 0 ≤ hQ_psd.isHermitian.eigenvalues i ∧
      hQ_psd.isHermitian.eigenvalues i ≤ 1 := by
    intro i
    refine ⟨hQ_psd.isHermitian.posSemidef_iff_eigenvalues_nonneg.mp hQ_psd i, ?_⟩
    let v : n → ℂ := ⇑(hQ_psd.isHermitian.eigenvectorBasis i)
    have hQv : Q *ᵥ v = (hQ_psd.isHermitian.eigenvalues i : ℂ) • v :=
      hQ_psd.isHermitian.mulVec_eigenvectorBasis i
    have hv_norm : star v ⬝ᵥ v = 1 := by
      have h1 : ‖hQ_psd.isHermitian.eigenvectorBasis i‖ = 1 :=
        hQ_psd.isHermitian.eigenvectorBasis.orthonormal.1 i
      have h2 : ∑ j : n, ‖v j‖ ^ 2 = 1 := by
        have hsq := congrArg (fun r : ℝ => r ^ 2) h1
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
        simpa [v] using hsq
      have h3 : (star v ⬝ᵥ v) = ∑ j : n, ((‖v j‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, Complex.star_def]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [h3, ← Complex.ofReal_sum, h2, Complex.ofReal_one]
    have hnn := h1Q_psd.dotProduct_mulVec_nonneg v
    have hval : star v ⬝ᵥ (1 - Q) *ᵥ v = ((1 - hQ_psd.isHermitian.eigenvalues i : ℝ) : ℂ) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hQv, dotProduct_sub, dotProduct_smul, hv_norm,
        smul_eq_mul, mul_one, Complex.ofReal_sub, Complex.ofReal_one]
    rw [hval] at hnn
    have hre : 0 ≤ 1 - hQ_psd.isHermitian.eigenvalues i := by
      have h1 := (Complex.nonneg_iff.mp hnn).1
      simpa using h1
    linarith
  have hQ_det_le : Q.det.re ≤ 1 := by
    rw [det_eq_ofReal_prod_eigenvalues hQ_psd.isHermitian, Complex.ofReal_re]
    have hprod_le : ∀ s : Finset n, ∏ i ∈ s, hQ_psd.isHermitian.eigenvalues i ≤ 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have ha0 := (heig_bounds a).1
        have ha1 := (heig_bounds a).2
        have hs0 : 0 ≤ ∏ i ∈ s, hQ_psd.isHermitian.eigenvalues i :=
          Finset.prod_nonneg fun i _ => (heig_bounds i).1
        nlinarith
    exact hprod_le Finset.univ
  have hdet_rel : S.det = Q.det * D.det := by
    have h1 : Q.det = E.det * S.det * E.det := by simp [Q, Matrix.det_mul]
    have h2 : (1 : ℂ) = E.det * D.det * E.det := by
      have := congrArg Matrix.det hEDE
      simpa [Matrix.det_mul, Matrix.det_one] using this.symm
    have hE_ne : E.det ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_mul] at h2
      exact one_ne_zero h2
    have hS_eq : S.det * (E.det * E.det) = Q.det := by rw [h1]; ring
    have hD_eq : D.det * (E.det * E.det) = 1 := by rw [h2]; ring
    have hmul : S.det * (E.det * E.det) = (Q.det * D.det) * (E.det * E.det) := by
      calc
        S.det * (E.det * E.det) = Q.det := hS_eq
        _ = Q.det * 1 := (mul_one _).symm
        _ = Q.det * (D.det * (E.det * E.det)) := by rw [hD_eq]
        _ = (Q.det * D.det) * (E.det * E.det) := by ring
    exact mul_right_cancel₀ (mul_ne_zero hE_ne hE_ne) hmul
  have hQ_real : Q.det.im = 0 := by
    rw [det_eq_ofReal_prod_eigenvalues hQ_psd.isHermitian, Complex.ofReal_im]
  have hD_real : D.det.im = 0 := by
    rw [det_eq_ofReal_prod_eigenvalues hD.isHermitian, Complex.ofReal_im]
  have hS_re : S.det.re = Q.det.re * D.det.re := by
    rw [hdet_rel, Complex.mul_re, hQ_real, hD_real, mul_zero, sub_zero]
  rw [hS_re]
  nlinarith [det_pos_of_posDef_re hD]

private lemma fischer_det_posDef {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {M : Matrix (m ⊕ n) (m ⊕ n) ℂ} (hM : M.PosDef) :
    ‖M.det‖ ≤ ‖M.toBlocks₁₁.det‖ * ‖M.toBlocks₂₂.det‖ := by
  let A := M.toBlocks₁₁
  let B := M.toBlocks₁₂
  let C := M.toBlocks₂₁
  let D := M.toBlocks₂₂
  have hA : A.PosDef := hM.submatrix Sum.inl_injective
  have hD : D.PosDef := hM.submatrix Sum.inr_injective
  have hCB : C = Bᴴ := by
    ext i j
    have h := congrFun (congrFun hM.isHermitian.eq (Sum.inr i)) (Sum.inl j)
    simpa [C, B, toBlocks₂₁, toBlocks₁₂, conjTranspose_apply] using h.symm
  have hM_blk : M = Matrix.fromBlocks A B Bᴴ D := by
    rw [← hCB]
    exact (Matrix.fromBlocks_toBlocks M).symm
  let _ : Invertible A := hA.isUnit.invertible
  let S : Matrix n n ℂ := D - Bᴴ * A⁻¹ * B
  have hdetM : M.det = A.det * S.det := by
    have h1 := Matrix.det_fromBlocks₁₁ A B Bᴴ D
    have hinv : ⅟ A = A⁻¹ := invOf_eq_nonsing_inv A
    rw [hM_blk, h1, hinv]
  have hS_posDef : S.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · simp only [Matrix.IsHermitian, S, conjTranspose_sub, conjTranspose_mul,
        conjTranspose_conjTranspose, hD.isHermitian.eq, hA.inv.isHermitian.eq, Matrix.mul_assoc]
    · intro y hy
      let x : m → ℂ := -(A⁻¹ *ᵥ (B *ᵥ y))
      let v : m ⊕ n → ℂ := Sum.elim x y
      have hv : v ≠ 0 := by
        intro h0
        apply hy
        ext j
        have := congrFun h0 (Sum.inr j)
        simpa [v] using this
      have hpos := hM.dotProduct_mulVec_pos hv
      have hquad : star v ⬝ᵥ M *ᵥ v = star y ⬝ᵥ S *ᵥ y := by
        have hMv : M *ᵥ v = Sum.elim (A *ᵥ x + B *ᵥ y) (Bᴴ *ᵥ x + D *ᵥ y) := by
          rw [hM_blk, Matrix.fromBlocks_mulVec]; rfl
        have hA_det_unit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
        have htop : A *ᵥ x + B *ᵥ y = 0 := by
          simp only [x, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
            Matrix.mul_nonsing_inv _ hA_det_unit, Matrix.one_mul, neg_add_cancel]
        have hbot : Bᴴ *ᵥ x + D *ᵥ y = S *ᵥ y := by
          simp only [S, x, Matrix.mulVec_neg, Matrix.sub_mulVec, Matrix.mulVec_mulVec,
            Matrix.mul_assoc]
          abel
        rw [hMv, htop, hbot]
        simp [v, dotProduct, Fintype.sum_sum_type]
      rwa [← hquad]
  have hDS_psd : (D - S).PosSemidef := by
    have heq : D - S = Bᴴ * A⁻¹ * B := by simp [S]
    rw [heq]
    exact hA.inv.posSemidef.conjTranspose_mul_mul_same B
  have hS_le : S.det.re ≤ D.det.re := det_le_det_of_loewner hS_posDef hD hDS_psd
  rw [hdetM, norm_mul, det_re_eq_norm_of_posSemidef hA.posSemidef,
    det_re_eq_norm_of_posSemidef hS_posDef.posSemidef,
    det_re_eq_norm_of_posSemidef hD.posSemidef]
  exact mul_le_mul_of_nonneg_left hS_le (det_pos_of_posDef_re hA).le

/-- Fischer's inequality for a `2 × 2` block positive semidefinite complex matrix:
`‖M.det‖ ≤ ‖M.toBlocks₁₁.det‖ * ‖M.toBlocks₂₂.det‖`. -/
theorem fischer_det_inequality {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {M : Matrix (m ⊕ n) (m ⊕ n) ℂ} (hM : M.PosSemidef) :
    ‖M.det‖ ≤ ‖M.toBlocks₁₁.det‖ * ‖M.toBlocks₂₂.det‖ := by
  let f : ℝ → Matrix (m ⊕ n) (m ⊕ n) ℂ := fun ε => M + (ε : ℂ) • (1 : Matrix (m ⊕ n) (m ⊕ n) ℂ)
  have hf_cont : Continuous f :=
    continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  have hf_tend : Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds M) := by
    have h0 : f 0 = M := by simp [f]
    rw [← h0]
    exact hf_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hdet_cont : Continuous (Matrix.det : Matrix (m ⊕ n) (m ⊕ n) ℂ → ℂ) :=
    Continuous.matrix_det continuous_id
  have hlhs : Tendsto (fun ε : ℝ => ‖(f ε).det‖) (nhdsWithin 0 (Set.Ioi 0)) (nhds ‖M.det‖) :=
    (continuous_norm.comp hdet_cont).continuousAt.tendsto.comp hf_tend
  have hrhs : Tendsto (fun ε : ℝ => ‖(f ε).toBlocks₁₁.det‖ * ‖(f ε).toBlocks₂₂.det‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (‖M.toBlocks₁₁.det‖ * ‖M.toBlocks₂₂.det‖)) := by
    have h11 : Continuous (fun A : Matrix (m ⊕ n) (m ⊕ n) ℂ => A.toBlocks₁₁) :=
      continuous_pi fun i => continuous_pi fun j =>
        (continuous_apply (Sum.inl j)).comp (continuous_apply (Sum.inl i))
    have h22 : Continuous (fun A : Matrix (m ⊕ n) (m ⊕ n) ℂ => A.toBlocks₂₂) :=
      continuous_pi fun i => continuous_pi fun j =>
        (continuous_apply (Sum.inr j)).comp (continuous_apply (Sum.inr i))
    exact ((continuous_norm.comp (Continuous.matrix_det h11)).mul
      (continuous_norm.comp (Continuous.matrix_det h22))).continuousAt.tendsto.comp hf_tend
  refine le_of_tendsto_of_tendsto hlhs hrhs ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hf_posDef : (f ε).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · simp only [Matrix.IsHermitian, f, conjTranspose_add, conjTranspose_smul, conjTranspose_one,
        hM.isHermitian.eq, Complex.star_def, Complex.conj_ofReal]
    · intro x hx
      have h1 : 0 ≤ star x ⬝ᵥ M *ᵥ x := hM.dotProduct_mulVec_nonneg x
      have hpos : (0 : ℂ) < (ε : ℂ) := by simpa [Complex.pos_iff] using hε
      have hx_pos : (0 : ℂ) < star x ⬝ᵥ x := by
        simpa using Matrix.PosDef.one.dotProduct_mulVec_pos hx
      have h2 : (0 : ℂ) < star x ⬝ᵥ ((ε : ℂ) • (1 : Matrix (m ⊕ n) (m ⊕ n) ℂ)) *ᵥ x := by
        simpa [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] using
          mul_pos hpos hx_pos
      simpa [f, Matrix.add_mulVec, dotProduct_add] using add_pos_of_nonneg_of_pos h1 h2
  exact fischer_det_posDef hf_posDef

/-- Block-Gram Fischer inequality for rows partitioned by `part : ι → Fin K`:
`‖(V * Vᴴ).det‖ ≤ ∏ k : Fin K, ‖(V_k * V_kᴴ).det‖`. -/
theorem fischer_block_gram_prod {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {K : ℕ} (part : ι → Fin K) (V : Matrix ι κ ℂ) :
    ‖(V * Vᴴ).det‖ ≤
      ∏ k : Fin K,
        ‖((V.submatrix (fun i : {i : ι // part i = k} => i.1) id) *
          (V.submatrix (fun i : {i : ι // part i = k} => i.1) id)ᴴ).det‖ := by
  induction K generalizing ι with
  | zero =>
    have : IsEmpty ι := ⟨fun i => Fin.elim0 (part i)⟩
    simp [Matrix.det_isEmpty]
  | succ K ih =>
    let e : {i : ι // part i ≠ Fin.last K} ⊕ {i : ι // part i = Fin.last K} ≃ ι :=
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun i => if h : part i = Fin.last K then Sum.inr ⟨i, h⟩ else Sum.inl ⟨i, h⟩
        left_inv := fun s => by rcases s with ⟨i, h⟩ | ⟨i, h⟩ <;> simp [h]
        right_inv := fun i => by by_cases h : part i = Fin.last K <;> simp [h] }
    have hM_psd : (V * Vᴴ).PosSemidef := by
      simpa using Matrix.posSemidef_conjTranspose_mul_self Vᴴ
    let M' := (V * Vᴴ).submatrix e e
    have hM'_psd : M'.PosSemidef := hM_psd.submatrix e
    have hdet_eq : (V * Vᴴ).det = M'.det := (Matrix.det_submatrix_equiv_self e (V * Vᴴ)).symm
    have hfisch := fischer_det_inequality hM'_psd
    have hblk1 : M'.toBlocks₁₁ =
        (V.submatrix (fun i : {i : ι // part i ≠ Fin.last K} => i.1) id) *
        (V.submatrix (fun i : {i : ι // part i ≠ Fin.last K} => i.1) id)ᴴ := by
      ext i j; simp [M', toBlocks₁₁, Matrix.mul_apply, e]
    have hblk2 : M'.toBlocks₂₂ =
        (V.submatrix (fun i : {i : ι // part i = Fin.last K} => i.1) id) *
        (V.submatrix (fun i : {i : ι // part i = Fin.last K} => i.1) id)ᴴ := by
      ext i j; simp [M', toBlocks₂₂, Matrix.mul_apply, e]
    let part' : {i : ι // part i ≠ Fin.last K} → Fin K := fun i =>
      ⟨(part i.1).val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (part i.1).isLt)
        (fun h => i.2 (Fin.ext h))⟩
    have hih := ih part' (V.submatrix (fun i : {i : ι // part i ≠ Fin.last K} => i.1) id)
    rw [Fin.prod_univ_castSucc, hdet_eq]
    refine hfisch.trans ?_
    rw [hblk1, hblk2]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine hih.trans_eq ?_
    refine Finset.prod_congr rfl fun k _ => ?_
    let ek : {i : {i : ι // part i ≠ Fin.last K} // part' i = k} ≃
        {i : ι // part i = Fin.castSucc k} :=
      { toFun := fun x => ⟨x.1.1, Fin.ext (by simpa [part'] using congrArg Fin.val x.2)⟩
        invFun := fun y =>
          ⟨⟨y.1, fun h => by
              have hk := congrArg Fin.val (y.2.symm.trans h)
              exact Nat.ne_of_lt k.isLt hk⟩,
            Fin.ext (by simpa [part'] using congrArg Fin.val y.2)⟩
        left_inv := fun x => by ext; rfl
        right_inv := fun y => by ext; rfl }
    congr 1
    have hsub_eq :
        ((V.submatrix (fun i : {i : ι // part i ≠ Fin.last K} => i.1) id).submatrix
          (fun i : {i : {i : ι // part i ≠ Fin.last K} // part' i = k} => i.1) id) *
        ((V.submatrix (fun i : {i : ι // part i ≠ Fin.last K} => i.1) id).submatrix
          (fun i : {i : {i : ι // part i ≠ Fin.last K} // part' i = k} => i.1) id)ᴴ =
        ((V.submatrix (fun i : {i : ι // part i = Fin.castSucc k} => i.1) id) *
         (V.submatrix (fun i : {i : ι // part i = Fin.castSucc k} => i.1) id)ᴴ).submatrix ek ek := by
      ext i j; simp [Matrix.mul_apply, ek]
    rw [hsub_eq, Matrix.det_submatrix_equiv_self]

end AmoebaRonkin.Foundations.FischerDet
end
