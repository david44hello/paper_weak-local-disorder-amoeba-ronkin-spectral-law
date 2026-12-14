/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import AmoebaRonkin.Defs.Core
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Section 7 & 9 Proofs: Coefficient Extraction, Equicontinuity, Martingale Tails & Gaussian Truncation -/

@[expose] public section
noncomputable section

namespace AmoebaRonkin.Proofs.Section7DetRotation

open Matrix Finset Polynomial Filter

private lemma sum_natDegree_le_m {R : Type*} [CommRing R] {k m : ℕ}
    (M : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) (Polynomial R))
    (hL : ∀ (a : Fin k) (x : Fin k ⊕ Fin m), (M x (Sum.inl a)).natDegree = 0)
    (hR_off : ∀ (b : Fin m) (x : Fin k ⊕ Fin m), x ≠ Sum.inr b → (M x (Sum.inr b)).natDegree = 0)
    (hR_diag : ∀ (b : Fin m), (M (Sum.inr b) (Sum.inr b)).natDegree ≤ 1)
    (τ : Equiv.Perm (Fin k ⊕ Fin m)) :
    (∏ x : Fin k ⊕ Fin m, M (τ x) x).natDegree ≤ m ∧
    ((∃ b : Fin m, τ (Sum.inr b) ≠ Sum.inr b) → (∏ x : Fin k ⊕ Fin m, M (τ x) x).coeff m = 0) := by
  have hdeg_le : ∀ s : Finset (Fin k ⊕ Fin m),
      (∏ x ∈ s, M (τ x) x).natDegree ≤ ∑ x ∈ s, (M (τ x) x).natDegree := fun s =>
    Polynomial.natDegree_prod_le s (fun x => M (τ x) x)
  have hsum_eq : ∑ x : Fin k ⊕ Fin m, (M (τ x) x).natDegree =
      ∑ b : Fin m, (M (τ (Sum.inr b)) (Sum.inr b)).natDegree := by
    rw [Fintype.sum_sum_type]
    have hzero : ∑ a : Fin k, (M (τ (Sum.inl a)) (Sum.inl a)).natDegree = 0 :=
      Finset.sum_eq_zero (fun a _ => hL a (τ (Sum.inl a)))
    rw [hzero, zero_add]
  have hterm_le : ∀ b : Fin m, (M (τ (Sum.inr b)) (Sum.inr b)).natDegree ≤ 1 := by
    intro b
    by_cases h : τ (Sum.inr b) = Sum.inr b
    · rw [h]; exact hR_diag b
    · rw [hR_off b _ h]; exact Nat.zero_le 1
  have hsum_le_m : ∑ b : Fin m, (M (τ (Sum.inr b)) (Sum.inr b)).natDegree ≤ m := by
    calc ∑ b : Fin m, (M (τ (Sum.inr b)) (Sum.inr b)).natDegree
        ≤ ∑ _b : Fin m, 1 := Finset.sum_le_sum (fun b _ => hterm_le b)
      _ = m := by simp
  refine ⟨le_trans (hdeg_le Finset.univ) (hsum_eq ▸ hsum_le_m), ?_⟩
  rintro ⟨b0, hb0⟩
  have hstrict : ∑ b : Fin m, (M (τ (Sum.inr b)) (Sum.inr b)).natDegree < m := by
    have hlt : (M (τ (Sum.inr b0)) (Sum.inr b0)).natDegree < 1 := by
      rw [hR_off b0 _ hb0]; exact Nat.one_pos
    calc ∑ b : Fin m, (M (τ (Sum.inr b)) (Sum.inr b)).natDegree
        < ∑ _b : Fin m, 1 :=
          Finset.sum_lt_sum (fun b _ => hterm_le b) ⟨b0, Finset.mem_univ b0, hlt⟩
      _ = m := by simp
  have hdeg_lt : (∏ x : Fin k ⊕ Fin m, M (τ x) x).natDegree < m :=
    lt_of_le_of_lt (hdeg_le Finset.univ) (hsum_eq ▸ hstrict)
  exact Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt

private lemma linear_prod_natDegree_and_coeff {R : Type*} [CommRing R] (ε : R) :
    ∀ (q : ℕ) (c : Fin q → R),
      (∏ j : Fin q, (Polynomial.C (c j) + Polynomial.C ε * Polynomial.X)).natDegree ≤ q ∧
      (∏ j : Fin q, (Polynomial.C (c j) + Polynomial.C ε * Polynomial.X)).coeff q = ε ^ q := by
  intro q
  induction q with
  | zero => intro c; simp
  | succ q ih =>
    intro c
    rw [Fin.prod_univ_succ]
    set Q := ∏ j : Fin q, (Polynomial.C (c j.succ) + Polynomial.C ε * Polynomial.X)
    have hQ : Q.natDegree ≤ q ∧ Q.coeff q = ε ^ q := ih (fun j => c j.succ)
    have hfac_deg : (Polynomial.C (c 0) + Polynomial.C ε * Polynomial.X).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
      refine le_trans Polynomial.natDegree_mul_le ?_
      simp [Polynomial.natDegree_X_le]
    refine ⟨le_trans Polynomial.natDegree_mul_le (by omega), ?_⟩
    rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    have h0 : Q.coeff (q + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h0, mul_zero, zero_add, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
      hQ.2, pow_succ']

private lemma matched_extraction_ring {R : Type*} [CommRing R] {k m N : ℕ}
    (A : Matrix (Fin N) (Fin N) R) (ε : R)
    (eR eC : Fin k ⊕ Fin m ≃ Fin N) :
    let P : Polynomial R := (matchedPerturbPolyMatrix A ε eR eC).det
    P.natDegree ≤ m ∧
    P.coeff m =
      (Equiv.Perm.sign (eR.trans eC.symm) : R) * ε ^ m *
        (A.submatrix (eR ∘ Sum.inl) (eC ∘ Sum.inl)).det := by
  dsimp only
  set X := matchedPerturbPolyMatrix A ε eR eC
  set M : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) (Polynomial R) := X.submatrix eR eC
  set σ : Equiv.Perm (Fin k ⊕ Fin m) := eR.trans eC.symm
  have hM_eq : M = (X.submatrix eC eC).submatrix σ id := by
    ext x y; simp [M, σ, Matrix.submatrix_apply]
  have hXdet : X.det = ((Equiv.Perm.sign σ : ℤ) : Polynomial R) * M.det := by
    have h1 : M.det = ((Equiv.Perm.sign σ : ℤ) : Polynomial R) * (X.submatrix eC eC).det := by
      rw [hM_eq]; exact Matrix.det_permute σ (X.submatrix eC eC)
    have h2 : (X.submatrix eC eC).det = X.det := by
      simp
    rw [h2] at h1
    have hsq : ((Equiv.Perm.sign σ : ℤ) : Polynomial R) * ((Equiv.Perm.sign σ : ℤ) : Polynomial R) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    calc X.det = 1 * X.det := (one_mul _).symm
      _ = ((Equiv.Perm.sign σ : ℤ) : Polynomial R) * ((Equiv.Perm.sign σ : ℤ) : Polynomial R) * X.det := by rw [hsq]
      _ = ((Equiv.Perm.sign σ : ℤ) : Polynomial R) * (((Equiv.Perm.sign σ : ℤ) : Polynomial R) * X.det) := mul_assoc _ _ _
      _ = ((Equiv.Perm.sign σ : ℤ) : Polynomial R) * M.det := by rw [← h1]
  have hM_entry : ∀ x y : Fin k ⊕ Fin m,
      M x y = Polynomial.C (A (eR x) (eC y)) +
        match x, y with
        | Sum.inr a, Sum.inr b => if a = b then Polynomial.C ε * Polynomial.X else 0
        | _, _ => 0 := by
    intro x y
    simp only [M, X, matchedPerturbPolyMatrix, Matrix.submatrix_apply, Matrix.of_apply,
      Equiv.symm_apply_apply]
    cases x <;> cases y <;> rfl
  have hL : ∀ (a : Fin k) (x : Fin k ⊕ Fin m), (M x (Sum.inl a)).natDegree = 0 := by
    intro a x; rw [hM_entry]; cases x <;> simp
  have hR_off : ∀ (b : Fin m) (x : Fin k ⊕ Fin m), x ≠ Sum.inr b → (M x (Sum.inr b)).natDegree = 0 := by
    intro b x hx; rw [hM_entry]; cases x with
    | inl a => simp
    | inr a =>
      have hab : a ≠ b := fun h => hx (congrArg Sum.inr h)
      simp [hab]
  have hR_diag : ∀ (b : Fin m), (M (Sum.inr b) (Sum.inr b)).natDegree ≤ 1 := by
    intro b; rw [hM_entry]; simp only [↓reduceIte]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
    refine le_trans Polynomial.natDegree_mul_le ?_
    simp [Polynomial.natDegree_X_le]
  have hMdeg : M.det.natDegree ≤ m := by
    rw [Matrix.det_apply]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro τ _
    rw [Units.smul_def, zsmul_eq_mul]
    refine le_trans Polynomial.natDegree_mul_le ?_
    have h1 : ((Equiv.Perm.sign τ : ℤ) : Polynomial R).natDegree = 0 := by simp
    rw [h1, zero_add]
    exact (sum_natDegree_le_m M hL hR_off hR_diag τ).1
  have hPdeg : X.det.natDegree ≤ m := by
    rw [hXdet]
    refine le_trans Polynomial.natDegree_mul_le ?_
    have h1 : ((Equiv.Perm.sign σ : ℤ) : Polynomial R).natDegree = 0 := by simp
    rw [h1, zero_add]
    exact hMdeg
  have hMcoeff : M.det.coeff m = ε ^ m * (A.submatrix (eR ∘ Sum.inl) (eC ∘ Sum.inl)).det := by
    rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
    have hterm_zero : ∀ τ : Equiv.Perm (Fin k ⊕ Fin m),
        (∃ b : Fin m, τ (Sum.inr b) ≠ Sum.inr b) →
        (Equiv.Perm.sign τ • ∏ x : Fin k ⊕ Fin m, M (τ x) x).coeff m = 0 := by
      intro τ hne
      rw [Units.smul_def, zsmul_eq_mul, ← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul,
        (sum_natDegree_le_m M hL hR_off hR_diag τ).2 hne, mul_zero]
    let lift : Equiv.Perm (Fin k) → Equiv.Perm (Fin k ⊕ Fin m) :=
      fun τ => Equiv.Perm.sumCongr τ 1
    have hlift_inj : Function.Injective lift := by
      intro τ₁ τ₂ h
      ext a
      have h1 := Equiv.congr_fun h (Sum.inl a)
      simp only [lift, Equiv.Perm.sumCongr_apply, Sum.map_inl, Sum.inl.injEq] at h1
      exact congrArg Fin.val h1
    have hsum_filt :
        ∑ τ : Equiv.Perm (Fin k ⊕ Fin m),
            (Equiv.Perm.sign τ • ∏ x : Fin k ⊕ Fin m, M (τ x) x).coeff m =
        ∑ τ : Equiv.Perm (Fin k),
            (Equiv.Perm.sign (lift τ) • ∏ x : Fin k ⊕ Fin m, M (lift τ x) x).coeff m := by
      rw [← Finset.sum_image (f := fun τ : Equiv.Perm (Fin k ⊕ Fin m) =>
            (Equiv.Perm.sign τ • ∏ x : Fin k ⊕ Fin m, M (τ x) x).coeff m)
          (fun _ _ _ _ h => hlift_inj h)]
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro τ _ hnot
      have hex : ∃ b : Fin m, τ (Sum.inr b) ≠ Sum.inr b := by
        by_contra hall
        push Not at hall
        have hinl : ∀ a : Fin k, ∃ a' : Fin k, τ (Sum.inl a) = Sum.inl a' := by
          intro a
          cases h : τ (Sum.inl a) with
          | inl a' => exact ⟨a', rfl⟩
          | inr b =>
            have h2 := τ.injective (h.trans (hall b).symm)
            exact nomatch h2
        let f : Fin k → Fin k := fun a => Classical.choose (hinl a)
        have hf : ∀ a, τ (Sum.inl a) = Sum.inl (f a) := fun a => Classical.choose_spec (hinl a)
        have hf_inj : Function.Injective f := by
          intro a₁ a₂ h12
          have : τ (Sum.inl a₁) = τ (Sum.inl a₂) := by rw [hf, hf, h12]
          exact Sum.inl.inj (τ.injective this)
        let τ0 : Equiv.Perm (Fin k) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
        have hτ_eq : lift τ0 = τ := by
          ext x; cases x with
          | inl a => simp [lift, τ0, hf]
          | inr b => simp [lift, hall b]
        exact hnot (Finset.mem_image.mpr ⟨τ0, Finset.mem_univ τ0, hτ_eq⟩)
      exact hterm_zero τ hex
    rw [hsum_filt, Matrix.det_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    have hsign : Equiv.Perm.sign (lift τ) = Equiv.Perm.sign τ := by simp [lift]
    rw [hsign, Fintype.prod_sum_type]
    have hLprod : (∏ a : Fin k, M (lift τ (Sum.inl a)) (Sum.inl a)) =
        Polynomial.C (∏ a : Fin k, A (eR (Sum.inl (τ a))) (eC (Sum.inl a))) := by
      rw [map_prod]
      refine Finset.prod_congr rfl (fun a _ => ?_)
      rw [hM_entry]; simp [lift]
    have hRprod : (∏ b : Fin m, M (lift τ (Sum.inr b)) (Sum.inr b)) =
        ∏ b : Fin m, (Polynomial.C (A (eR (Sum.inr b)) (eC (Sum.inr b))) + Polynomial.C ε * Polynomial.X) := by
      refine Finset.prod_congr rfl (fun b _ => ?_)
      rw [hM_entry]; simp [lift]
    rw [hLprod, hRprod, Units.smul_def, zsmul_eq_mul, ← Polynomial.C_eq_intCast,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      (linear_prod_natDegree_and_coeff ε m (fun b => A (eR (Sum.inr b)) (eC (Sum.inr b)))).2]
    simp only [Units.smul_def, zsmul_eq_mul, Matrix.submatrix_apply, Function.comp_apply]
    ring
  refine ⟨hPdeg, ?_⟩
  rw [hXdet, ← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul, hMcoeff]
  ring

theorem multiaffine_matched_coefficient_extraction_proof :
    (∀ {R : Type*} [CommRing R] {k m N : ℕ}
      (A : Matrix (Fin N) (Fin N) R) (ε : R)
      (eR eC : Fin k ⊕ Fin m ≃ Fin N),
      let P : Polynomial R := (matchedPerturbPolyMatrix A ε eR eC).det
      P.natDegree ≤ m ∧
      P.coeff m =
        (Equiv.Perm.sign (eR.trans eC.symm) : R) * ε ^ m *
          (A.submatrix (eR ∘ Sum.inl) (eC ∘ Sum.inl)).det) ∧
    (∀ {k m N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (ε : ℂ)
      (eR eC : Fin k ⊕ Fin m ≃ Fin N),
      ‖((matchedPerturbPolyMatrix A ε eR eC).det).coeff m‖ =
        ‖ε‖ ^ m * ‖(A.submatrix (eR ∘ Sum.inl) (eC ∘ Sum.inl)).det‖) := by
  refine ⟨fun A ε eR eC => matched_extraction_ring A ε eR eC, ?_⟩
  intro k m N A ε eR eC
  rw [(matched_extraction_ring A ε eR eC).2, norm_mul, norm_mul, norm_pow]
  have hsign : ‖((Equiv.Perm.sign (eR.trans eC.symm) : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (eR.trans eC.symm)) with h | h <;> simp [h]
  rw [hsign, one_mul]

theorem jensen_poly_lower_and_equicontinuity_limit_proof :
    (∀ (q : ℕ) (c : ℂ) (ζ : Fin q → ℂ),
      let p : Polynomial ℂ := Polynomial.C c * ∏ j : Fin q, (Polynomial.X - Polynomial.C (ζ j))
      p.eval 0 ≠ 0 →
      Real.log ‖p.eval 0‖ ≤ Real.log ‖c‖ + ∑ j : Fin q, max (0 : ℝ) (Real.log ‖ζ j‖)) ∧
    (∀ (φ : ℝ) (f : ℕ → ℝ → ℝ) (errLow errUp : ℕ → ℝ) (ω : ℝ → ℝ),
      Tendsto errLow atTop (nhds 0) →
      Tendsto errUp atTop (nhds 0) →
      Tendsto ω (nhds 0) (nhds 0) →
      (∀ L, IntervalIntegrable (f L) MeasureTheory.volume 0 (2 * Real.pi)) →
      (∀ L τ, f L τ ≤ φ + errUp L) →
      (∀ L, φ - errLow L ≤ (∫ τ in (0 : ℝ)..(2 * Real.pi), f L τ) / (2 * Real.pi)) →
      (∀ L τ, |f L τ - f L 0| ≤ ω |τ|) →
      Tendsto (fun L => f L 0) atTop (nhds φ)) := by
  refine ⟨?_, ?_⟩
  · intro q c ζ
    dsimp only
    intro hp0
    have heval : (Polynomial.C c * ∏ j : Fin q, (Polynomial.X - Polynomial.C (ζ j))).eval 0 =
        c * ∏ j : Fin q, (-ζ j) := by
      simp [Polynomial.eval_mul, Polynomial.eval_prod]
    rw [heval] at hp0 ⊢
    have hc_ne : c ≠ 0 := left_ne_zero_of_mul hp0
    have hprod_ne : (∏ j : Fin q, (-ζ j)) ≠ 0 := right_ne_zero_of_mul hp0
    have hζ_ne : ∀ j : Fin q, ζ j ≠ 0 := by
      intro j hj
      apply hprod_ne
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    have hnorm : ‖c * ∏ j : Fin q, (-ζ j)‖ = ‖c‖ * ∏ j : Fin q, ‖ζ j‖ := by
      rw [norm_mul, norm_prod]
      congr 1; apply Finset.prod_congr rfl; intro j _; simp
    rw [hnorm, Real.log_mul (norm_ne_zero_iff.mpr hc_ne)
        (Finset.prod_ne_zero_iff.mpr fun j _ => norm_ne_zero_iff.mpr (hζ_ne j)),
      Real.log_prod (fun j _ => norm_ne_zero_iff.mpr (hζ_ne j))]
    gcongr with j _
    exact le_max_right 0 (Real.log ‖ζ j‖)
  · intro φ f errLow errUp ω herrLow herrUp hω hint hup hlow hequi
    rw [Metric.tendsto_atTop]
    intro η hη
    have hω_ev := (Metric.tendsto_nhds_nhds.mp hω) (η / 4) (by linarith)
    rcases hω_ev with ⟨δ0, hδ0_pos, hδ0⟩
    set δ : ℝ := min Real.pi (δ0 / 2)
    have hδ_pos : 0 < δ := lt_min Real.pi_pos (by linarith)
    have hδ_lt_2pi : δ < 2 * Real.pi := by
      have : δ ≤ Real.pi := min_le_left _ _
      linarith [Real.pi_pos]
    have hδ_lt_δ0 : δ < δ0 := by
      have : δ ≤ δ0 / 2 := min_le_right _ _
      linarith
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hevLow := (Metric.tendsto_atTop.mp herrLow) (δ * η / (16 * Real.pi)) (by positivity)
    have hevUp1 := (Metric.tendsto_atTop.mp herrUp) (δ * η / (16 * Real.pi)) (by positivity)
    have hevUp2 := (Metric.tendsto_atTop.mp herrUp) η hη
    rcases hevLow with ⟨N1, hN1⟩
    rcases hevUp1 with ⟨N2, hN2⟩
    rcases hevUp2 with ⟨N3, hN3⟩
    refine ⟨max N1 (max N2 N3), fun L hL => ?_⟩
    have hL1 : N1 ≤ L := le_trans (le_max_left _ _) hL
    have hL2 : N2 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
    have hL3 : N3 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
    have hU3 : errUp L < η := by
      have := hN3 L hL3; rw [Real.dist_eq, sub_zero] at this; exact lt_of_le_of_lt (le_abs_self _) this
    have hLow_small : errLow L < δ * η / (16 * Real.pi) := by
      have := hN1 L hL1; rw [Real.dist_eq, sub_zero] at this; exact lt_of_le_of_lt (le_abs_self _) this
    have hUp_small : errUp L < δ * η / (16 * Real.pi) := by
      have := hN2 L hL2; rw [Real.dist_eq, sub_zero] at this; exact lt_of_le_of_lt (le_abs_self _) this
    have hUpper : f L 0 - φ < η := by linarith [hup L 0]
    have hint1 : IntervalIntegrable (f L) MeasureTheory.volume 0 δ :=
      (hint L).mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨le_of_lt hδ_pos, le_of_lt hδ_lt_2pi⟩)))
    have hint2 : IntervalIntegrable (f L) MeasureTheory.volume δ (2 * Real.pi) :=
      (hint L).mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨le_of_lt hδ_pos, le_of_lt hδ_lt_2pi⟩)))
    have hsplit : (∫ τ in (0 : ℝ)..(2 * Real.pi), f L τ) =
        (∫ τ in (0 : ℝ)..δ, f L τ) + (∫ τ in δ..(2 * Real.pi), f L τ) :=
      (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
    have hI1 : (∫ τ in (0 : ℝ)..δ, f L τ) ≤ δ * (f L 0 + η / 4) := by
      calc (∫ τ in (0 : ℝ)..δ, f L τ)
          ≤ (∫ _τ in (0 : ℝ)..δ, (f L 0 + η / 4)) := by
            apply intervalIntegral.integral_mono_on (le_of_lt hδ_pos) hint1 intervalIntegrable_const
            intro τ hτ
            have hτ_abs : |τ| < δ0 := by
              rw [abs_of_nonneg hτ.1]; exact lt_of_le_of_lt hτ.2 hδ_lt_δ0
            have hω_lt : |ω (|τ|)| < η / 4 := by
              have h1 := hδ0 (by rw [Real.dist_eq, sub_zero, abs_abs]; exact hτ_abs)
              rwa [Real.dist_eq, sub_zero] at h1
            have hdiff := hequi L τ
            have hle1 : f L τ - f L 0 ≤ ω (|τ|) := le_trans (le_abs_self _) hdiff
            linarith [le_abs_self (ω (|τ|))]
        _ = δ * (f L 0 + η / 4) := by simp [intervalIntegral.integral_const]; ring
    have hI2 : (∫ τ in δ..(2 * Real.pi), f L τ) ≤ (2 * Real.pi - δ) * (φ + errUp L) := by
      calc (∫ τ in δ..(2 * Real.pi), f L τ)
          ≤ (∫ _τ in δ..(2 * Real.pi), (φ + errUp L)) := by
            apply intervalIntegral.integral_mono_on (le_of_lt hδ_lt_2pi) hint2 intervalIntegrable_const
            intro τ _; exact hup L τ
        _ = (2 * Real.pi - δ) * (φ + errUp L) := by simp [intervalIntegral.integral_const]; ring
    have htot : (2 * Real.pi) * (φ - errLow L) ≤
        δ * (f L 0 + η / 4) + (2 * Real.pi - δ) * (φ + errUp L) := by
      have h1 := (le_div_iff₀ h2pi_pos).mp (hlow L)
      rw [hsplit] at h1
      linarith
    have herr_sum : (2 * Real.pi) * errLow L + (2 * Real.pi - δ) * errUp L < δ * η / 4 := by
      have h1 : (2 * Real.pi) * errLow L < δ * η / 8 := by
        have := mul_lt_mul_of_pos_left hLow_small h2pi_pos
        have hEq : (2 * Real.pi) * (δ * η / (16 * Real.pi)) = δ * η / 8 := by
          field_simp [ne_of_gt Real.pi_pos]; ring
        linarith
      have h2 : (2 * Real.pi - δ) * errUp L < δ * η / 8 := by
        have hpos2 : 0 < 2 * Real.pi - δ := by linarith
        have h3 : (2 * Real.pi - δ) * errUp L < (2 * Real.pi - δ) * (δ * η / (16 * Real.pi)) :=
          mul_lt_mul_of_pos_left hUp_small hpos2
        have h4 : (2 * Real.pi - δ) * (δ * η / (16 * Real.pi)) ≤ (2 * Real.pi) * (δ * η / (16 * Real.pi)) := by
          apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have hEq : (2 * Real.pi) * (δ * η / (16 * Real.pi)) = δ * η / 8 := by
          field_simp [ne_of_gt Real.pi_pos]; ring
        linarith
      linarith
    have hLower : φ - f L 0 < η := by
      have hmul : δ * (φ - f L 0) < δ * (η / 2) := by linarith
      have hlt := lt_of_mul_lt_mul_left hmul (le_of_lt hδ_pos)
      linarith
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, hUpper⟩

private lemma norm_exp_I_mul_sub_one_le (τ : ℝ) :
    ‖Complex.exp (Complex.I * (τ : ℂ)) - 1‖ ≤ |τ| := by
  let f : ℝ → ℂ := fun t => Complex.exp (Complex.I * (t : ℂ))
  have hderiv : ∀ t : ℝ, HasDerivAt f (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => Complex.I * (s : ℂ)) (Complex.I * 1) t := h1.const_mul Complex.I
    simpa [f, mul_comm] using h2.cexp
  have hbound : ∀ t ∈ (Set.univ : Set ℝ), ‖deriv f t‖ ≤ (1 : ℝ) := by
    intro t _
    rw [(hderiv t).deriv, norm_mul, Complex.norm_I, one_mul, mul_comm Complex.I (t : ℂ),
      Complex.norm_exp_ofReal_mul_I]
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ => (hderiv t).differentiableAt)
    hbound convex_univ (Set.mem_univ (0 : ℝ)) (Set.mem_univ τ)
  simpa [f] using hmvt

theorem entrywise_log_clipping_and_continuity_proof :
    (∀ (A0 B1 ξ : ℂ) (B0 : ℝ),
      1 ≤ B0 → max ‖A0‖ ‖B1‖ = 1 → ‖ξ‖ ≤ B0 → ‖B1‖ < 1 / (2 * B0) →
      (1 / 2 : ℝ) ≤ ‖A0 + B1 * ξ‖ ∧ ‖A0 + B1 * ξ‖ ≤ 1 + B0) ∧
    (∀ (t : ℝ) (z1 z2 : ℂ), 0 < t →
      |Real.log (max t ‖z1‖) - Real.log (max t ‖z2‖)| ≤ ‖z1 - z2‖ / t) ∧
    (∀ (A0 B1 ξ : ℂ) (B0 τ : ℝ),
      0 < |τ| → ‖B1‖ ≤ 1 → ‖ξ‖ ≤ B0 →
      |Real.log (max (Real.sqrt |τ|) ‖A0 + Complex.exp (Complex.I * (τ : ℂ)) * B1 * ξ‖) -
        Real.log (max (Real.sqrt |τ|) ‖A0 + B1 * ξ‖)| ≤ B0 * Real.sqrt |τ|) := by
  have hClip : ∀ (t : ℝ) (z1 z2 : ℂ), 0 < t →
      |Real.log (max t ‖z1‖) - Real.log (max t ‖z2‖)| ≤ ‖z1 - z2‖ / t := by
    intro t z1 z2 ht
    have hlog_lip : ∀ x y : ℝ, t ≤ x → t ≤ y → |Real.log x - Real.log y| ≤ |x - y| / t := by
      have h1 : ∀ a b : ℝ, t ≤ b → b ≤ a → Real.log a - Real.log b ≤ (a - b) / t := by
        intro a b htb hba
        have hbpos : 0 < b := lt_of_lt_of_le ht htb
        have hapos : 0 < a := lt_of_lt_of_le hbpos hba
        rw [← Real.log_div (ne_of_gt hapos) (ne_of_gt hbpos)]
        calc Real.log (a / b)
            ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos hapos hbpos)
          _ = (a - b) / b := by field_simp [ne_of_gt hbpos]
          _ ≤ (a - b) / t := div_le_div_of_nonneg_left (by linarith) ht htb
      intro x y htx hty
      rcases le_total y x with hyx | hxy
      · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (lt_of_lt_of_le ht hty) hyx)),
          abs_of_nonneg (sub_nonneg.mpr hyx)]
        exact h1 x y hty hyx
      · rw [abs_sub_comm, abs_sub_comm x y,
          abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (lt_of_lt_of_le ht htx) hxy)),
          abs_of_nonneg (sub_nonneg.mpr hxy)]
        exact h1 y x htx hxy
    have hmax_lip : |max t ‖z1‖ - max t ‖z2‖| ≤ ‖z1 - z2‖ := by
      have htri : |‖z1‖ - ‖z2‖| ≤ ‖z1 - z2‖ := abs_norm_sub_norm_le z1 z2
      have h1 : |max t ‖z1‖ - max t ‖z2‖| ≤ |‖z1‖ - ‖z2‖| := by
        rcases le_total t ‖z1‖ with h1 | h1 <;> rcases le_total t ‖z2‖ with h2 | h2 <;>
          simp only [max_eq_left, max_eq_right, h1, h2]
        · exact le_rfl
        · rw [abs_le]; constructor <;> linarith [le_abs_self (‖z1‖ - ‖z2‖), neg_abs_le (‖z1‖ - ‖z2‖)]
        · rw [abs_le]; constructor <;> linarith [le_abs_self (‖z1‖ - ‖z2‖), neg_abs_le (‖z1‖ - ‖z2‖)]
        · rw [sub_self, abs_zero]; exact abs_nonneg _
      exact le_trans h1 htri
    calc |Real.log (max t ‖z1‖) - Real.log (max t ‖z2‖)|
        ≤ |max t ‖z1‖ - max t ‖z2‖| / t := hlog_lip _ _ (le_max_left _ _) (le_max_left _ _)
      _ ≤ ‖z1 - z2‖ / t := div_le_div_of_nonneg_right hmax_lip (le_of_lt ht)
  refine ⟨?_, hClip, ?_⟩
  · intro A0 B1 ξ B0 hB0 hmax hξ hB1
    have hB0pos : 0 < B0 := by linarith
    have hB1_lt1 : ‖B1‖ < 1 := by
      have : 1 / (2 * B0) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hA0 : ‖A0‖ = 1 := by
      rcases max_choice ‖A0‖ ‖B1‖ with h | h <;> linarith
    have hB1ξ : ‖B1 * ξ‖ ≤ 1 / 2 := by
      rw [norm_mul]
      calc ‖B1‖ * ‖ξ‖
          ≤ (1 / (2 * B0)) * B0 := mul_le_mul (le_of_lt hB1) hξ (norm_nonneg _) (by positivity)
        _ = 1 / 2 := by field_simp [ne_of_gt hB0pos]
    constructor
    · have htri : ‖A0‖ ≤ ‖A0 + B1 * ξ‖ + ‖B1 * ξ‖ := by
        simpa [add_sub_cancel_right] using norm_sub_le (A0 + B1 * ξ) (B1 * ξ)
      linarith
    · calc ‖A0 + B1 * ξ‖
          ≤ ‖A0‖ + ‖B1 * ξ‖ := norm_add_le _ _
        _ = 1 + ‖B1‖ * ‖ξ‖ := by rw [hA0, norm_mul]
        _ ≤ 1 + 1 * B0 := by gcongr
        _ = 1 + B0 := by ring
  · intro A0 B1 ξ B0 τ hτ hB1 hξ
    have hsqrt_pos : 0 < Real.sqrt |τ| := Real.sqrt_pos.mpr hτ
    have hB0_nonneg : 0 ≤ B0 := le_trans (norm_nonneg ξ) hξ
    have hdiff : ‖(A0 + Complex.exp (Complex.I * (τ : ℂ)) * B1 * ξ) - (A0 + B1 * ξ)‖ ≤ B0 * |τ| := by
      have heq : (A0 + Complex.exp (Complex.I * (τ : ℂ)) * B1 * ξ) - (A0 + B1 * ξ) =
          (Complex.exp (Complex.I * (τ : ℂ)) - 1) * B1 * ξ := by ring
      rw [heq, norm_mul, norm_mul]
      calc ‖Complex.exp (Complex.I * (τ : ℂ)) - 1‖ * ‖B1‖ * ‖ξ‖
          ≤ |τ| * 1 * B0 := by
            have h1 := norm_exp_I_mul_sub_one_le τ
            have h2 : ‖Complex.exp (Complex.I * (τ : ℂ)) - 1‖ * ‖B1‖ ≤ |τ| * 1 :=
              mul_le_mul h1 hB1 (norm_nonneg _) (abs_nonneg _)
            exact mul_le_mul h2 hξ (norm_nonneg _) (by positivity)
        _ = B0 * |τ| := by ring
    calc |Real.log (max (Real.sqrt |τ|) ‖A0 + Complex.exp (Complex.I * (τ : ℂ)) * B1 * ξ‖) -
            Real.log (max (Real.sqrt |τ|) ‖A0 + B1 * ξ‖)|
        ≤ ‖(A0 + Complex.exp (Complex.I * (τ : ℂ)) * B1 * ξ) - (A0 + B1 * ξ)‖ / Real.sqrt |τ| :=
          hClip (Real.sqrt |τ|) _ _ hsqrt_pos
      _ ≤ (B0 * |τ|) / Real.sqrt |τ| := div_le_div_of_nonneg_right hdiff (le_of_lt hsqrt_pos)
      _ = B0 * Real.sqrt |τ| := by
          have hsq : Real.sqrt |τ| * Real.sqrt |τ| = |τ| := Real.mul_self_sqrt (abs_nonneg τ)
          rw [div_eq_iff (ne_of_gt hsqrt_pos), mul_assoc, hsq]

theorem subexponential_martingale_tail_optimization_proof :
    (∀ x : ℝ, Real.exp x ≤ 1 + x + x ^ 2 * Real.exp |x|) ∧
    (∀ (φ s0 C1 C2 δ : ℝ) (N : ℕ → ℕ) (ELogP : ℕ → ℝ) (pFail : ℕ → ℝ → ℝ),
      0 < s0 → 0 < C1 → 0 < C2 → 0 < δ →
      (∀ L, 1 ≤ N L) →
      Tendsto (fun L => ELogP L / (N L : ℝ)) atTop (nhds φ) →
      (∀ L s, 0 < s → s ≤ s0 / 4 →
        pFail L δ ≤ Real.exp (-s * (ELogP L - (N L : ℝ) * (φ - δ)) + C1 * C2 * s ^ 2 * (N L : ℝ))) →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ L in atTop, pFail L δ ≤ Real.exp (-c * (N L : ℝ))) := by
  refine ⟨?_, ?_⟩
  · intro x
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      let f : ℝ → ℝ := fun t => 1 + t + t ^ 2 * Real.exp t - Real.exp t
      have hf0 : f 0 = 0 := by simp [f]
      have hmono : MonotoneOn f (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · fun_prop
        · intro t _; exact (by fun_prop : DifferentiableAt ℝ f t).differentiableWithinAt
        · intro t ht
          have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
          have hd : deriv f t = 1 + (2 * t + t ^ 2 - 1) * Real.exp t := by
            have h1 : HasDerivAt f (0 + 1 + (2 * t * Real.exp t + t ^ 2 * Real.exp t) - Real.exp t) t := by
              have ha : HasDerivAt (fun u => 1 + u) (0 + 1) t := (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
              have hb : HasDerivAt (fun u => u ^ 2 * Real.exp u) (2 * t * Real.exp t + t ^ 2 * Real.exp t) t := by
                have hs : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
                  simpa using (hasDerivAt_pow 2 t)
                exact hs.mul (Real.hasDerivAt_exp t)
              exact (ha.add hb).sub (Real.hasDerivAt_exp t)
            rw [h1.deriv]; ring
          rw [hd]
          have hneg : 1 - 2 * t - t ^ 2 ≤ Real.exp (-t) := by
            linarith [Real.add_one_le_exp (-t), sq_nonneg t]
          have hmul := mul_le_mul_of_nonneg_right hneg (le_of_lt (Real.exp_pos t))
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
          linarith
      have hge := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
      simp only [f, hf0] at hge
      linarith
    · set y : ℝ := -x
      have hy : 0 ≤ y := by linarith
      rw [abs_of_neg hx]
      have hx_eq : x = -y := by linarith
      let g : ℝ → ℝ := fun t => 1 - t + t ^ 2 * Real.exp t - Real.exp (-t)
      have hg0 : g 0 = 0 := by simp [g]
      have hmono : MonotoneOn g (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · fun_prop
        · intro t _; exact (by fun_prop : DifferentiableAt ℝ g t).differentiableWithinAt
        · intro t ht
          have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
          have hd : deriv g t = -1 + (2 * t + t ^ 2) * Real.exp t + Real.exp (-t) := by
            have h1 : HasDerivAt g (0 - 1 + (2 * t * Real.exp t + t ^ 2 * Real.exp t) - Real.exp (-t) * (-1)) t := by
              have ha : HasDerivAt (fun u => 1 - u) (0 - 1) t := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
              have hb : HasDerivAt (fun u => u ^ 2 * Real.exp u) (2 * t * Real.exp t + t ^ 2 * Real.exp t) t := by
                have hs : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
                  simpa using (hasDerivAt_pow 2 t)
                exact hs.mul (Real.hasDerivAt_exp t)
              have hc : HasDerivAt (fun u => Real.exp (-u)) (Real.exp (-t) * (-1)) t :=
                (hasDerivAt_neg t).exp
              exact (ha.add hb).sub hc
            rw [h1.deriv]; ring
          rw [hd]
          have he1 : 1 ≤ Real.exp t := Real.one_le_exp ht0
          have he2 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
          nlinarith [sq_nonneg t]
      have hge := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
      simp only [g, hg0] at hge
      have hge' : 0 ≤ 1 + x + x ^ 2 * Real.exp (-x) - Real.exp x := by
        have : -y = x := by linarith
        simpa [y, neg_sq] using hge
      linarith
  · intro φ s0 C1 C2 δ N ELogP pFail hs0 hC1 hC2 hδ hN hLim hDoob
    set s : ℝ := min (s0 / 4) (δ / (4 * C1 * C2))
    have hs_pos : 0 < s := lt_min (by positivity) (by positivity)
    have hs_le1 : s ≤ s0 / 4 := min_le_left _ _
    have hs_le2 : s ≤ δ / (4 * C1 * C2) := min_le_right _ _
    have hCs : C1 * C2 * s ≤ δ / 4 := by
      have h1 := mul_le_mul_of_nonneg_left hs_le2 (by positivity : 0 ≤ C1 * C2)
      have hEq : C1 * C2 * (δ / (4 * C1 * C2)) = δ / 4 := by
        field_simp [ne_of_gt hC1, ne_of_gt hC2]
      linarith
    refine ⟨s * δ / 4, by positivity, ?_⟩
    have hev := (Metric.tendsto_atTop.mp hLim) (δ / 2) (by linarith)
    filter_upwards [Filter.eventually_atTop.mpr hev] with L hL
    have hNpos : (0 : ℝ) < (N L : ℝ) := by exact_mod_cast hN L
    have hEL : φ - δ / 2 ≤ ELogP L / (N L : ℝ) := by
      rw [Real.dist_eq, abs_lt] at hL; linarith
    have hEL_mul : (δ / 2) * (N L : ℝ) ≤ ELogP L - (N L : ℝ) * (φ - δ) := by
      have h1 := (le_div_iff₀ hNpos).mp hEL
      linarith
    have hterm1 : -s * (ELogP L - (N L : ℝ) * (φ - δ)) ≤ -(s * (δ / 2) * (N L : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hEL_mul (le_of_lt hs_pos)
      linarith
    have hterm2 : C1 * C2 * s ^ 2 * (N L : ℝ) ≤ s * (δ / 4) * (N L : ℝ) := by
      have := mul_le_mul_of_nonneg_left hCs (mul_nonneg (le_of_lt hs_pos) (le_of_lt hNpos))
      linarith
    calc pFail L δ
        ≤ Real.exp (-s * (ELogP L - (N L : ℝ) * (φ - δ)) + C1 * C2 * s ^ 2 * (N L : ℝ)) :=
          hDoob L s hs_pos hs_le1
      _ ≤ Real.exp (-(s * δ / 4) * (N L : ℝ)) := by
          apply Real.exp_le_exp.mpr
          linarith

theorem gaussian_truncation_and_tail_split_proof :
    (∀ (N : ℕ) (C : ℝ), 1 ≤ N →
      let T : ℝ := Real.sqrt (10 * Real.log (2 * (N : ℝ)))
      Real.exp (-T ^ 2 / 2) = ((2 * (N : ℝ)) ^ (5 : ℕ))⁻¹ ∧
      C * (N : ℝ) * Real.exp (-T ^ 2 / 2) = (C / 32) / ((N : ℝ) ^ (4 : ℕ))) ∧
    (∀ (A0 B1 ξ : ℂ) (t : ℝ),
      0 < t → t < 1 / 4 → max ‖A0‖ ‖B1‖ = 1 → ‖B1‖ < Real.sqrt t → ‖A0 + B1 * ξ‖ ≤ t →
      ‖A0‖ = 1 ∧ (1 - t) / Real.sqrt t < ‖ξ‖) ∧
    (∀ (N : ℕ → ℕ) (w : ℕ → ℝ) (Cdeg : ℝ) (deg : ℕ),
      0 < Cdeg →
      (∀ L, 1 ≤ N L) →
      (∀ L, (N L : ℝ) ≤ Cdeg * (((L + 1 : ℕ) : ℝ) ^ deg)) →
      (∀ L, 0 ≤ w L) →
      Tendsto (fun L => (w L / ((L + 1 : ℕ) : ℝ)) * Real.log ((L + 1 : ℕ) : ℝ)) atTop (nhds 0) →
      Tendsto (fun L =>
        (w L / ((L + 1 : ℕ) : ℝ)) *
          (1 + Real.log (1 + Real.sqrt (10 * Real.log (2 * (N L : ℝ)))))) atTop (nhds 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro N C hN
    dsimp only
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h2N : (1 : ℝ) ≤ 2 * (N : ℝ) := by linarith
    have hlog_nn : 0 ≤ 10 * Real.log (2 * (N : ℝ)) :=
      mul_nonneg (by norm_num) (Real.log_nonneg h2N)
    have hsq : (Real.sqrt (10 * Real.log (2 * (N : ℝ)))) ^ 2 = 10 * Real.log (2 * (N : ℝ)) :=
      Real.sq_sqrt hlog_nn
    have hexp : Real.exp (-(Real.sqrt (10 * Real.log (2 * (N : ℝ)))) ^ 2 / 2) =
        ((2 * (N : ℝ)) ^ (5 : ℕ))⁻¹ := by
      rw [hsq]
      have hneg : -(10 * Real.log (2 * (N : ℝ))) / 2 = -((5 : ℕ) * Real.log (2 * (N : ℝ))) := by
        push_cast; ring
      rw [hneg, Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity)]
    refine ⟨hexp, ?_⟩
    rw [hexp]
    have hNne : (N : ℝ) ≠ 0 := by linarith
    field_simp [hNne]; ring
  · intro A0 B1 ξ t ht ht4 hmax hB1 hsum
    have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hsqrt_lt1 : Real.sqrt t < 1 := by
      have h1 : Real.sqrt t < Real.sqrt 1 := Real.sqrt_lt_sqrt (le_of_lt ht) (by linarith)
      simpa using h1
    have hA0 : ‖A0‖ = 1 := by
      rcases max_choice ‖A0‖ ‖B1‖ with h | h <;> linarith
    refine ⟨hA0, ?_⟩
    have htri : ‖A0‖ ≤ ‖A0 + B1 * ξ‖ + ‖B1 * ξ‖ := by
      simpa [add_sub_cancel_right] using norm_sub_le (A0 + B1 * ξ) (B1 * ξ)
    rw [hA0, norm_mul] at htri
    have h1t : 1 - t ≤ ‖B1‖ * ‖ξ‖ := by linarith
    have hξ_pos : 0 < ‖ξ‖ := by
      by_contra h0
      push Not at h0
      have : ‖ξ‖ = 0 := le_antisymm h0 (norm_nonneg _)
      rw [this, mul_zero] at h1t
      linarith
    have hlt : ‖B1‖ * ‖ξ‖ < Real.sqrt t * ‖ξ‖ := mul_lt_mul_of_pos_right hB1 hξ_pos
    rw [div_lt_iff₀ hsqrt_pos]
    linarith
  · intro N w Cdeg deg hCdeg hNpos hNpoly hw hlim
    set M : ℝ := 2 + 10 * (max 0 (Real.log (2 * Cdeg)) + (deg : ℝ))
    have hM_pos : 0 < M := by positivity
    apply squeeze_zero_norm' (a := fun L => M * ((w L / ((L + 1 : ℕ) : ℝ)) * Real.log ((L + 1 : ℕ) : ℝ)))
    · filter_upwards [Filter.eventually_ge_atTop 2] with L hL
      have hL3 : (3 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ L + 1 by omega)
      have hlogL : 1 ≤ Real.log ((L + 1 : ℕ) : ℝ) := by
        have h1 : Real.exp 1 ≤ 3 := le_trans (le_of_lt Real.exp_one_lt_d9) (by norm_num)
        have h2 : Real.exp 1 ≤ ((L + 1 : ℕ) : ℝ) := le_trans h1 hL3
        have h3 := Real.log_le_log (Real.exp_pos 1) h2
        simpa [Real.log_exp] using h3
      have hN1 : (1 : ℝ) ≤ (N L : ℝ) := by exact_mod_cast hNpos L
      have h2N : (1 : ℝ) ≤ 2 * (N L : ℝ) := by linarith
      have hlog2N_nn : 0 ≤ Real.log (2 * (N L : ℝ)) := Real.log_nonneg h2N
      have hsqrt_nn : 0 ≤ Real.sqrt (10 * Real.log (2 * (N L : ℝ))) := Real.sqrt_nonneg _
      have hlog_step : Real.log (1 + Real.sqrt (10 * Real.log (2 * (N L : ℝ)))) ≤
          Real.sqrt (10 * Real.log (2 * (N L : ℝ))) := by
        linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + Real.sqrt (10 * Real.log (2 * (N L : ℝ))) by linarith)]
      have hsqrt_le : Real.sqrt (10 * Real.log (2 * (N L : ℝ))) ≤ 1 + 10 * Real.log (2 * (N L : ℝ)) := by
        have h1 : Real.sqrt (10 * Real.log (2 * (N L : ℝ))) ≤
            Real.sqrt ((1 + 10 * Real.log (2 * (N L : ℝ))) ^ 2) := by
          apply Real.sqrt_le_sqrt
          nlinarith
        rwa [Real.sqrt_sq (by linarith)] at h1
      have hlog2N_le : Real.log (2 * (N L : ℝ)) ≤
          max 0 (Real.log (2 * Cdeg)) + (deg : ℝ) * Real.log ((L + 1 : ℕ) : ℝ) := by
        have h1 : 2 * (N L : ℝ) ≤ (2 * Cdeg) * (((L + 1 : ℕ) : ℝ) ^ deg) := by
          linarith [hNpoly L]
        have h2 : Real.log (2 * (N L : ℝ)) ≤
            Real.log ((2 * Cdeg) * (((L + 1 : ℕ) : ℝ) ^ deg)) :=
          Real.log_le_log (by linarith) h1
        have h3 : Real.log ((2 * Cdeg) * (((L + 1 : ℕ) : ℝ) ^ deg)) =
            Real.log (2 * Cdeg) + (deg : ℝ) * Real.log ((L + 1 : ℕ) : ℝ) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
        rw [h3] at h2
        linarith [le_max_right 0 (Real.log (2 * Cdeg))]
      have hfac_nn : 0 ≤ 1 + Real.log (1 + Real.sqrt (10 * Real.log (2 * (N L : ℝ)))) := by
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ 1 + Real.sqrt (10 * Real.log (2 * (N L : ℝ))) by linarith)]
      have hfac_le : 1 + Real.log (1 + Real.sqrt (10 * Real.log (2 * (N L : ℝ)))) ≤
          M * Real.log ((L + 1 : ℕ) : ℝ) := by
        have h1 : 1 + Real.log (1 + Real.sqrt (10 * Real.log (2 * (N L : ℝ)))) ≤
            2 + 10 * (max 0 (Real.log (2 * Cdeg)) + (deg : ℝ) * Real.log ((L + 1 : ℕ) : ℝ)) := by
          linarith
        have h2 : 2 + 10 * max 0 (Real.log (2 * Cdeg)) ≤
            (2 + 10 * max 0 (Real.log (2 * Cdeg))) * Real.log ((L + 1 : ℕ) : ℝ) := by
          nlinarith [le_max_left 0 (Real.log (2 * Cdeg))]
        dsimp only [M]
        linarith
      have hwl_nn : 0 ≤ w L / ((L + 1 : ℕ) : ℝ) := div_nonneg (hw L) (by linarith)
      rw [Real.norm_of_nonneg (mul_nonneg hwl_nn hfac_nn)]
      calc (w L / ((L + 1 : ℕ) : ℝ)) *
            (1 + Real.log (1 + Real.sqrt (10 * Real.log (2 * (N L : ℝ)))))
          ≤ (w L / ((L + 1 : ℕ) : ℝ)) * (M * Real.log ((L + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hfac_le hwl_nn
        _ = M * ((w L / ((L + 1 : ℕ) : ℝ)) * Real.log ((L + 1 : ℕ) : ℝ)) := by ring
    · simpa using hlim.const_mul M

end AmoebaRonkin.Proofs.Section7DetRotation
end
