/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Unitary Schur Triangularization & Eigenvalue–Frobenius Bound -/

@[expose] public section
noncomputable section

namespace AmoebaRonkin.Foundations.SchurFrobenius

open Matrix Finset BigOperators Polynomial
open scoped Matrix InnerProductSpace

private lemma isUpperTriangular_iff_lt {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) :
    T.IsUpperTriangular ↔ ∀ i j : Fin n, j < i → T i j = 0 := Iff.rfl

/-- Unitary Schur triangularization over `ℂ`: every `n × n` complex matrix is unitarily similar
to an upper triangular matrix. -/
theorem exists_unitary_upperTriangular {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ,
      U ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ (star U * A * U).IsUpperTriangular := by
  induction n with
  | zero =>
    refine ⟨1, Submonoid.one_mem _, ?_⟩
    intro i; exact Fin.elim0 i
  | succ n ih =>
    let Tlin : Module.End ℂ (EuclideanSpace ℂ (Fin (n + 1))) := Matrix.toEuclideanLin A
    have hnt : Nontrivial (EuclideanSpace ℂ (Fin (n + 1))) := by
      refine ⟨⟨0, EuclideanSpace.single 0 1, ?_⟩⟩
      intro h
      have h0 := congrFun (congrArg (EuclideanSpace.equiv (Fin (n + 1)) ℂ) h) 0
      simp at h0
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue Tlin
    obtain ⟨v, hv_mem, hv_ne⟩ := hμ.exists_hasEigenvector
    have hv_eig : Tlin v = μ • v := Module.End.mem_eigenspace_iff.mp hv_mem
    have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let e0 : EuclideanSpace ℂ (Fin (n + 1)) := ((‖v‖⁻¹ : ℝ) : ℂ) • v
    have he0_norm : ‖e0‖ = 1 := by
      simp [e0, norm_smul, inv_mul_cancel₀ hv_norm_pos.ne']
    have he0_eig : Tlin e0 = μ • e0 := by
      dsimp only [e0]
      rw [map_smul, hv_eig, smul_comm]
    let L0 : Submodule ℂ (EuclideanSpace ℂ (Fin (n + 1))) := Submodule.span ℂ {e0}
    let K : Submodule ℂ (EuclideanSpace ℂ (Fin (n + 1))) := L0ᗮ
    have hL0_dim : Module.finrank ℂ L0 = 1 :=
      finrank_span_singleton (by intro h; rw [h, norm_zero] at he0_norm; norm_num at he0_norm)
    have hK_dim : Module.finrank ℂ K = n := by
      have hsum := Submodule.finrank_add_finrank_orthogonal L0
      have htot : Module.finrank ℂ (EuclideanSpace ℂ (Fin (n + 1))) = n + 1 := by
        simp [finrank_euclideanSpace]
      change Module.finrank ℂ L0ᗮ = n
      omega
    let bK : OrthonormalBasis (Fin n) ℂ K :=
      (stdOrthonormalBasis ℂ K).reindex (Fintype.equivFinOfCardEq (by simp [hK_dim]))
    let bVec : Fin (n + 1) → EuclideanSpace ℂ (Fin (n + 1)) :=
      Fin.cons e0 (fun i => (bK i).1)
    have hb_ortho : Orthonormal ℂ bVec := by
      refine ⟨?_, ?_⟩
      · intro i
        refine Fin.cases ?_ ?_ i
        · simpa [bVec] using he0_norm
        · intro j
          exact bK.orthonormal.1 j
      · intro i j
        refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
        · intro hij; exact absurd rfl hij
        · intro k _
          have hkK : (bK k).1 ∈ L0ᗮ := (bK k).2
          have he0L : e0 ∈ L0 := Submodule.subset_span (Set.mem_singleton e0)
          simpa [bVec] using Submodule.inner_right_of_mem_orthogonal he0L hkK
        · intro k _
          have hkK : (bK k).1 ∈ L0ᗮ := (bK k).2
          have he0L : e0 ∈ L0 := Submodule.subset_span (Set.mem_singleton e0)
          have h0 := Submodule.inner_right_of_mem_orthogonal he0L hkK
          simpa [bVec] using inner_eq_zero_symm.mp h0
        · intro l k hij
          have hkl : k ≠ l := fun h => hij (congrArg Fin.succ h)
          simpa [bVec] using bK.orthonormal.2 hkl
    -- Build unitary `U1` whose columns are `bVec j`.
    let U1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun i j => bVec j i
    have hU1_mem : U1 ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff']
      ext i j
      simp only [U1, Matrix.mul_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply,
        of_apply, Matrix.one_apply]
      have hinner : ∑ k : Fin (n + 1), star (bVec i k) * bVec j k = ⟪bVec i, bVec j⟫_ℂ := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      rw [hinner]
      by_cases hij : i = j
      · subst hij
        rw [inner_self_eq_norm_sq_to_K, hb_ortho.1 i]
        simp
      · simp [hb_ortho.2 hij, hij]
    let M1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := star U1 * A * U1
    have hM1_col0 : ∀ i : Fin n, M1 i.succ 0 = 0 := by
      intro i
      have hAU1 : ∀ k : Fin (n + 1), (A * U1) k 0 = μ * bVec 0 k := by
        intro k
        have h1 : (Tlin e0).ofLp k = (μ • e0).ofLp k := congrFun (congrArg WithLp.ofLp he0_eig) k
        change ∑ l : Fin (n + 1), A k l * bVec 0 l = μ * bVec 0 k
        simpa [Tlin, Matrix.mulVec, dotProduct, bVec] using h1
      calc
        M1 i.succ 0 = ∑ k : Fin (n + 1), star (bVec i.succ k) * (A * U1) k 0 := by
          simp [M1, Matrix.mul_assoc, Matrix.mul_apply, Matrix.star_eq_conjTranspose, U1]
        _ = ∑ k : Fin (n + 1), star (bVec i.succ k) * (μ * bVec 0 k) := by
          refine Finset.sum_congr rfl fun k _ => by rw [hAU1 k]
        _ = μ * ∑ k : Fin (n + 1), star (bVec i.succ k) * bVec 0 k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ = μ * ⟪bVec i.succ, bVec 0⟫_ℂ := by
          congr 1; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
        _ = 0 := by
          rw [hb_ortho.2 (Fin.succ_ne_zero i), mul_zero]
    -- Apply IH to the bottom-right `n × n` block of `M1`.
    let A' : Matrix (Fin n) (Fin n) ℂ := M1.submatrix Fin.succ Fin.succ
    obtain ⟨U2, hU2_mem, hU2_tri⟩ := ih A'
    -- Lift `U2` to block-diagonal unitary `V = diag(1, U2)`.
    let V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Matrix.of fun i j =>
        Fin.cases (Fin.cases (1 : ℂ) (fun _ => 0) j)
          (fun i' => Fin.cases (0 : ℂ) (fun j' => U2 i' j') j) i
    have hV_mem : V ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff']
      have hU2' := Matrix.mem_unitaryGroup_iff'.mp hU2_mem
      ext i j
      refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
      · simp [V, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.star_eq_conjTranspose]
      · intro j'
        simp [V, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.star_eq_conjTranspose,
          (Fin.succ_ne_zero j').symm]
      · intro i'; simp [V, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.star_eq_conjTranspose]
      · intro j' i'
        have hij := congrFun (congrFun hU2' i') j'
        simpa [V, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.star_eq_conjTranspose,
          Matrix.one_apply] using hij
    refine ⟨U1 * V, Submonoid.mul_mem _ hU1_mem hV_mem, ?_⟩
    have hstar : star (U1 * V) * A * (U1 * V) = star V * M1 * V := by
      simp only [star_mul, M1, Matrix.mul_assoc]
    rw [hstar]
    intro i j
    refine Fin.cases ?_ ?_ i
    · intro hij; exact absurd hij (Fin.not_lt_zero j)
    · intro i'
      refine Fin.cases ?_ ?_ j
      · intro _
        simp only [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.star_eq_conjTranspose,
          conjTranspose_apply, V, of_apply, Fin.cases_zero, Fin.cases_succ, star_zero,
          mul_zero, zero_mul, zero_add, mul_one, Finset.sum_const_zero, add_zero]
        calc
          ∑ k : Fin n, star (U2 k i') * M1 k.succ 0
              = ∑ k : Fin n, star (U2 k i') * 0 :=
                Finset.sum_congr rfl fun k _ => by rw [hM1_col0 k]
          _ = 0 := by simp
      · intro j' hij
        have hij' : j' < i' := Fin.succ_lt_succ_iff.mp hij
        have htri := hU2_tri hij'
        have hblk : (star V * M1 * V) i'.succ j'.succ = (star U2 * A' * U2) i' j' := by
          simp only [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.star_eq_conjTranspose,
            conjTranspose_apply, V, A', of_apply, submatrix_apply, Fin.cases_zero, Fin.cases_succ,
            star_zero, mul_zero, zero_mul, zero_add]
        rw [hblk]
        exact htri

/-- **Schur's eigenvalue–Frobenius inequality**: the sum of squared moduli of all eigenvalues
(counted with algebraic multiplicity via `charpoly.roots`) is bounded by the squared Frobenius
norm `∑ i j, ‖A i j‖^2`. -/
theorem schur_eigNormSqSum_le_frobenius {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (A.charpoly.roots.map (fun z : ℂ => ‖z‖ ^ 2)).sum ≤
      ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2 := by
  obtain ⟨U, hU_mem, hT_tri⟩ := exists_unitary_upperTriangular A
  let T : Matrix (Fin n) (Fin n) ℂ := star U * A * U
  have hU_mul : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU_mem
  have hU_mul' : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
  -- `A.charpoly = T.charpoly`
  have hchar_eq : A.charpoly = T.charpoly := by
    calc
      A.charpoly = (A * (U * star U)).charpoly := by rw [hU_mul, Matrix.mul_one]
      _ = ((A * U) * star U).charpoly := by rw [Matrix.mul_assoc]
      _ = (star U * (A * U)).charpoly := Matrix.charpoly_mul_comm (A * U) (star U)
      _ = T.charpoly := by simp [T, Matrix.mul_assoc]
  have hT_char : T.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (T i i)) := by
    unfold Matrix.charpoly Matrix.charmatrix
    have htri_ch : (Matrix.scalar (Fin n) Polynomial.X - Polynomial.C.mapMatrix T).IsUpperTriangular := by
      intro i j hij
      change (Matrix.scalar (Fin n) Polynomial.X i j) - Polynomial.C (T i j) = 0
      have hne : i ≠ j := ne_of_gt hij
      have hT0 : T i j = 0 := hT_tri hij
      simp [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hne, hT0]
    rw [Matrix.det_of_isUpperTriangular htri_ch]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [Matrix.scalar_apply]
  have hroots : A.charpoly.roots = (Finset.univ : Finset (Fin n)).val.map (fun i => T i i) := by
    rw [hchar_eq, hT_char]
    have hne : (∏ i : Fin n, (Polynomial.X - Polynomial.C (T i i))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero (T i i)
    rw [Polynomial.roots_prod (f := fun i : Fin n => Polynomial.X - Polynomial.C (T i i)) Finset.univ hne]
    simp only [Polynomial.roots_X_sub_C]
    ext z
    simp
  have hdiag_le : (A.charpoly.roots.map (fun z : ℂ => ‖z‖ ^ 2)).sum ≤
      ∑ i : Fin n, ∑ j : Fin n, ‖T i j‖ ^ 2 := by
    rw [hroots, Multiset.map_map]
    change ∑ i : Fin n, ‖T i i‖ ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, ‖T i j‖ ^ 2
    refine Finset.sum_le_sum fun i _ => ?_
    exact Finset.single_le_sum (fun j _ => sq_nonneg ‖T i j‖) (Finset.mem_univ i)
  have hfrob_eq : ∑ i : Fin n, ∑ j : Fin n, ‖T i j‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2 := by
    have htr : ∀ M : Matrix (Fin n) (Fin n) ℂ,
        ((∑ i : Fin n, ∑ j : Fin n, ‖M i j‖ ^ 2 : ℝ) : ℂ) = (Mᴴ * M).trace := by
      intro M
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply,
        Complex.ofReal_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hT_tr : (Tᴴ * T).trace = (Aᴴ * A).trace := by
      have hUU : U * Uᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using hU_mul
      have h1 : Tᴴ * T = star U * (Aᴴ * A) * U := by
        simp only [T, Matrix.star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
          Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U Uᴴ, hUU, Matrix.one_mul]
      rw [h1, Matrix.trace_mul_cycle, hU_mul, Matrix.one_mul]
    have hc : ((∑ i : Fin n, ∑ j : Fin n, ‖T i j‖ ^ 2 : ℝ) : ℂ) =
        ((∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [htr T, hT_tr, ← htr A]
    exact Complex.ofReal_injective hc
  exact hfrob_eq ▸ hdiag_le

end AmoebaRonkin.Foundations.SchurFrobenius
end
