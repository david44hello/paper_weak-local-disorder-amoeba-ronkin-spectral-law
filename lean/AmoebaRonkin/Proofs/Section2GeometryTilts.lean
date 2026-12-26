/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import AmoebaRonkin.Defs.Core

/-! # Sections 1–4 & 6 Proofs: Radial Bi-Lipschitz Geometry, Ronkin Convexity, Tilts & Collar Capacity -/

@[expose] public section
noncomputable section

namespace AmoebaRonkin.Proofs.Section2GeometryTilts

open Matrix Finset Polynomial

private lemma norm_unit_smul {d : ℕ} {x : Fin d → ℝ} (hx : x ≠ 0) :
    ‖‖x‖⁻¹ • x‖ = 1 := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hpos)), inv_mul_cancel₀ (ne_of_gt hpos)]

private lemma radialMap_lip_core {d : ℕ} (φ : (Fin d → ℝ) → ℝ) (B L : ℝ)
    (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hhi : ∀ σ : Fin d → ℝ, ‖σ‖ = 1 → 0 ≤ φ σ ∧ φ σ ≤ B)
    (hlip : ∀ σ τ : Fin d → ℝ, ‖σ‖ = 1 → ‖τ‖ = 1 → |φ σ - φ τ| ≤ L * ‖σ - τ‖)
    (x y : Fin d → ℝ) :
    ‖radialMap φ x - radialMap φ y‖ ≤ (3 * B + 2 * L) * ‖x - y‖ := by
  have hAux : ∀ u v : Fin d → ℝ, ‖v‖ ≤ ‖u‖ →
      ‖radialMap φ u - radialMap φ v‖ ≤ (3 * B + 2 * L) * ‖u - v‖ := by
    intro u v hvu
    by_cases hv : v = 0
    · subst hv
      by_cases hu : u = 0
      · subst hu; simp [radialMap]
      · have hσ : ‖‖u‖⁻¹ • u‖ = 1 := norm_unit_smul hu
        have hφ := hhi (‖u‖⁻¹ • u) hσ
        simp only [radialMap, hu, ↓reduceIte, sub_zero, norm_smul, Real.norm_of_nonneg hφ.1]
        have h1 : φ (‖u‖⁻¹ • u) * ‖u‖ ≤ B * ‖u‖ :=
          mul_le_mul_of_nonneg_right hφ.2 (norm_nonneg u)
        nlinarith [norm_nonneg u]
    · have hu : u ≠ 0 := by
        intro hu0; subst hu0; simp at hvu; exact hv hvu
      set σ : Fin d → ℝ := ‖u‖⁻¹ • u
      set τ : Fin d → ℝ := ‖v‖⁻¹ • v
      have hσ : ‖σ‖ = 1 := norm_unit_smul hu
      have hτ : ‖τ‖ = 1 := norm_unit_smul hv
      have hφσ := hhi σ hσ
      have hφτ := hhi τ hτ
      have hu_eq : ‖u‖ • σ = u := smul_inv_smul₀ (norm_ne_zero_iff.mpr hu) u
      have hv_eq : ‖v‖ • τ = v := smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) v
      have hdir : ‖v‖ * ‖σ - τ‖ ≤ 2 * ‖u - v‖ := by
        have h1 : ‖v‖ • (σ - τ) = (‖v‖ - ‖u‖) • σ + (u - v) := by
          rw [smul_sub, hv_eq, sub_smul, hu_eq]; abel
        have h2 : ‖v‖ * ‖σ - τ‖ = ‖‖v‖ • (σ - τ)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (norm_nonneg v)]
        rw [h2, h1]
        calc ‖(‖v‖ - ‖u‖) • σ + (u - v)‖
            ≤ ‖(‖v‖ - ‖u‖) • σ‖ + ‖u - v‖ := norm_add_le _ _
          _ = |‖v‖ - ‖u‖| * ‖σ‖ + ‖u - v‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ = |‖v‖ - ‖u‖| + ‖u - v‖ := by rw [hσ, mul_one]
          _ ≤ ‖v - u‖ + ‖u - v‖ := by linarith [abs_norm_sub_norm_le v u]
          _ = 2 * ‖u - v‖ := by rw [norm_sub_rev]; ring
      have hdiff : radialMap φ u - radialMap φ v = φ σ • (u - v) + (φ σ - φ τ) • v := by
        simp only [radialMap, hu, hv, ↓reduceIte]
        rw [smul_sub, sub_smul]; abel
      rw [hdiff]
      calc ‖φ σ • (u - v) + (φ σ - φ τ) • v‖
          ≤ ‖φ σ • (u - v)‖ + ‖(φ σ - φ τ) • v‖ := norm_add_le _ _
        _ = φ σ * ‖u - v‖ + |φ σ - φ τ| * ‖v‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hφσ.1, Real.norm_eq_abs]
        _ ≤ B * ‖u - v‖ + (L * ‖σ - τ‖) * ‖v‖ := by
            gcongr
            · exact hφσ.2
            · exact hlip σ τ hσ hτ
        _ = B * ‖u - v‖ + L * (‖v‖ * ‖σ - τ‖) := by ring
        _ ≤ B * ‖u - v‖ + L * (2 * ‖u - v‖) := by gcongr
        _ ≤ (3 * B + 2 * L) * ‖u - v‖ := by nlinarith [norm_nonneg (u - v)]
  rcases le_total ‖y‖ ‖x‖ with hyx | hxy
  · exact hAux x y hyx
  · rw [norm_sub_rev, norm_sub_rev x y]
    exact hAux y x hxy

theorem radial_bijection_bilipschitz_proof
    {d : ℕ} (ρ : (Fin d → ℝ) → ℝ) (m M D : ℝ)
    (hm : 0 < m) (hD : 0 ≤ D)
    (hlo : ∀ σ : Fin d → ℝ, ‖σ‖ = 1 → m ≤ ρ σ)
    (hhi : ∀ σ : Fin d → ℝ, ‖σ‖ = 1 → ρ σ ≤ M)
    (hlip : ∀ σ τ : Fin d → ℝ, ‖σ‖ = 1 → ‖τ‖ = 1 → |ρ σ - ρ τ| ≤ D * ‖σ - τ‖) :
    (∀ x : Fin d → ℝ, radialMapInv ρ (radialMap ρ x) = x) ∧
    (∀ y : Fin d → ℝ, radialMap ρ (radialMapInv ρ y) = y) ∧
    (∀ (t : ℝ), 0 ≤ t → ∀ x : Fin d → ℝ, radialMap ρ (t • x) = t • radialMap ρ x) ∧
    (∀ x y : Fin d → ℝ, ‖radialMap ρ x - radialMap ρ y‖ ≤ (3 * M + 2 * D) * ‖x - y‖) ∧
    (∀ x y : Fin d → ℝ,
      ‖radialMapInv ρ x - radialMapInv ρ y‖ ≤ (3 / m + 2 * D / m ^ 2) * ‖x - y‖) := by
  have hInv_eq : radialMapInv ρ = radialMap (fun σ => (ρ σ)⁻¹) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x = 0
    · subst hx; simp [radialMap, radialMapInv]
    · set σ := ‖x‖⁻¹ • x
      have hσ : ‖σ‖ = 1 := norm_unit_smul hx
      have hρpos : 0 < ρ σ := lt_of_lt_of_le hm (hlo σ hσ)
      have hFx_ne : ρ σ • x ≠ 0 := smul_ne_zero (ne_of_gt hρpos) hx
      have hdir : ‖ρ σ • x‖⁻¹ • (ρ σ • x) = σ := by
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt hρpos), mul_inv, smul_smul]
        have : (ρ σ)⁻¹ * ‖x‖⁻¹ * ρ σ = ‖x‖⁻¹ := by field_simp [ne_of_gt hρpos]
        rw [this]
      simp only [radialMap, radialMapInv, hx, ↓reduceIte]
      change (if ρ σ • x = 0 then 0 else (ρ (‖ρ σ • x‖⁻¹ • (ρ σ • x)))⁻¹ • (ρ σ • x)) = x
      simp only [hFx_ne, ↓reduceIte, hdir, smul_smul, inv_mul_cancel₀ (ne_of_gt hρpos), one_smul]
  · intro y
    by_cases hy : y = 0
    · subst hy; simp [radialMap, radialMapInv]
    · set σ := ‖y‖⁻¹ • y
      have hσ : ‖σ‖ = 1 := norm_unit_smul hy
      have hρpos : 0 < ρ σ := lt_of_lt_of_le hm (hlo σ hσ)
      have hFy_ne : (ρ σ)⁻¹ • y ≠ 0 := smul_ne_zero (inv_ne_zero (ne_of_gt hρpos)) hy
      have hdir : ‖(ρ σ)⁻¹ • y‖⁻¹ • ((ρ σ)⁻¹ • y) = σ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hρpos)), mul_inv, inv_inv, smul_smul]
        have : ρ σ * ‖y‖⁻¹ * (ρ σ)⁻¹ = ‖y‖⁻¹ := by field_simp [ne_of_gt hρpos]
        rw [this]
      simp only [radialMap, radialMapInv, hy, ↓reduceIte]
      change (if (ρ σ)⁻¹ • y = 0 then 0 else ρ (‖(ρ σ)⁻¹ • y‖⁻¹ • ((ρ σ)⁻¹ • y)) • ((ρ σ)⁻¹ • y)) = y
      simp only [hFy_ne, ↓reduceIte, hdir, smul_smul, mul_inv_cancel₀ (ne_of_gt hρpos), one_smul]
  · intro t ht x
    by_cases ht0 : t = 0
    · subst ht0; simp [radialMap]
    · by_cases hx : x = 0
      · subst hx; simp [radialMap]
      · have htx_ne : t • x ≠ 0 := smul_ne_zero ht0 hx
        have hdir : ‖t • x‖⁻¹ • (t • x) = ‖x‖⁻¹ • x := by
          rw [norm_smul, Real.norm_of_nonneg ht, mul_inv, smul_smul]
          have : t⁻¹ * ‖x‖⁻¹ * t = ‖x‖⁻¹ := by field_simp [ht0]
          rw [this]
        simp only [radialMap, hx, htx_ne, ↓reduceIte, hdir]
        rw [smul_comm]
  · intro x y
    by_cases hxy : x = 0 ∧ y = 0
    · rcases hxy with ⟨rfl, rfl⟩; simp [radialMap]
    · have hM_nonneg : 0 ≤ M := by
        have hne : ∃ z : Fin d → ℝ, z ≠ 0 := by
          by_cases hx : x = 0
          · exact ⟨y, fun hy => hxy ⟨hx, hy⟩⟩
          · exact ⟨x, hx⟩
        rcases hne with ⟨z, hz⟩
        have hσ := norm_unit_smul hz
        linarith [hlo _ hσ, hhi _ hσ]
      exact radialMap_lip_core ρ M D hM_nonneg hD
        (fun σ hσ => ⟨le_trans (le_of_lt hm) (hlo σ hσ), hhi σ hσ⟩) hlip x y
  · intro x y
    rw [hInv_eq]
    have hinv_lip : ∀ σ τ : Fin d → ℝ, ‖σ‖ = 1 → ‖τ‖ = 1 →
        |(ρ σ)⁻¹ - (ρ τ)⁻¹| ≤ (D / m ^ 2) * ‖σ - τ‖ := by
      intro σ τ hσ hτ
      have h1 : 0 < ρ σ := lt_of_lt_of_le hm (hlo σ hσ)
      have h2 : 0 < ρ τ := lt_of_lt_of_le hm (hlo τ hτ)
      have heq : (ρ σ)⁻¹ - (ρ τ)⁻¹ = (ρ τ - ρ σ) / (ρ σ * ρ τ) := by
        field_simp [ne_of_gt h1, ne_of_gt h2]
      rw [heq, abs_div, abs_of_pos (mul_pos h1 h2), abs_sub_comm]
      have hprod : m ^ 2 ≤ ρ σ * ρ τ := by nlinarith [hlo σ hσ, hlo τ hτ]
      calc |ρ σ - ρ τ| / (ρ σ * ρ τ)
          ≤ (D * ‖σ - τ‖) / (ρ σ * ρ τ) := div_le_div_of_nonneg_right (hlip σ τ hσ hτ) (le_of_lt (mul_pos h1 h2))
        _ ≤ (D * ‖σ - τ‖) / m ^ 2 :=
            div_le_div_of_nonneg_left (mul_nonneg hD (norm_nonneg _)) (by positivity) hprod
        _ = (D / m ^ 2) * ‖σ - τ‖ := by ring
    have h1 := radialMap_lip_core (fun σ => (ρ σ)⁻¹) (1 / m) (D / m ^ 2)
      (by positivity) (by positivity)
      (fun σ hσ => ⟨inv_nonneg.mpr (le_trans (le_of_lt hm) (hlo σ hσ)), by
        rw [one_div]; exact inv_anti₀ hm (hlo σ hσ)⟩)
      hinv_lip x y
    have hconst : 3 * (1 / m) + 2 * (D / m ^ 2) = 3 / m + 2 * D / m ^ 2 := by ring
    rwa [hconst] at h1

private lemma euclidDot_le_mul_euclidNorm {d : ℕ} (a b : Fin d → ℝ) :
    euclidDot a b ≤ euclidNorm a * euclidNorm b := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have hsq : (euclidDot a b) ^ 2 ≤ (euclidNorm a * euclidNorm b) ^ 2 := by
    rw [mul_pow, euclidNorm, euclidNorm,
      Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (a i)),
      Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (b i))]
    exact hcs
  have hnn : 0 ≤ euclidNorm a * euclidNorm b :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith [sq_nonneg (euclidDot a b - euclidNorm a * euclidNorm b)]

private lemma poly_prod_coeff_bound (q : ℕ) :
    ∀ (ζ : Fin q → ℂ) (r : ℕ),
      ‖(∏ j : Fin q, (Polynomial.X - Polynomial.C (ζ j))).coeff r‖ ≤
        (2 : ℝ) ^ q * ∏ j : Fin q, max (1 : ℝ) ‖ζ j‖ := by
  induction q with
  | zero =>
    intro ζ r
    simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero, mul_one, Polynomial.coeff_one]
    split_ifs <;> simp
  | succ q ih =>
    intro ζ r
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    set Q : Polynomial ℂ := ∏ j : Fin q, (Polynomial.X - Polynomial.C (ζ j.succ))
    have hcoeff : ((Polynomial.X - Polynomial.C (ζ 0)) * Q).coeff r =
        (if r = 0 then 0 else Q.coeff (r - 1)) - ζ 0 * Q.coeff r := by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      congr 1
      cases r with
      | zero => simp
      | succ r' => simp [Polynomial.coeff_X_mul]
    rw [hcoeff]
    have hP_nonneg : 0 ≤ (2 : ℝ) ^ q * ∏ j : Fin q, max (1 : ℝ) ‖ζ j.succ‖ := by
      positivity
    have h1 : ‖if r = 0 then (0 : ℂ) else Q.coeff (r - 1)‖ ≤
        (2 : ℝ) ^ q * ∏ j : Fin q, max (1 : ℝ) ‖ζ j.succ‖ := by
      split_ifs
      · simpa using hP_nonneg
      · exact ih (fun j => ζ j.succ) (r - 1)
    have h2 : ‖ζ 0 * Q.coeff r‖ ≤ ‖ζ 0‖ * ((2 : ℝ) ^ q * ∏ j : Fin q, max (1 : ℝ) ‖ζ j.succ‖) := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (ih (fun j => ζ j.succ) r) (norm_nonneg _)
    have h3 : ‖(if r = 0 then (0 : ℂ) else Q.coeff (r - 1)) - ζ 0 * Q.coeff r‖ ≤
        (1 + ‖ζ 0‖) * ((2 : ℝ) ^ q * ∏ j : Fin q, max (1 : ℝ) ‖ζ j.succ‖) := by
      calc ‖(if r = 0 then (0 : ℂ) else Q.coeff (r - 1)) - ζ 0 * Q.coeff r‖
          ≤ ‖if r = 0 then (0 : ℂ) else Q.coeff (r - 1)‖ + ‖ζ 0 * Q.coeff r‖ := norm_sub_le _ _
        _ ≤ (2 : ℝ) ^ q * ∏ j : Fin q, max (1 : ℝ) ‖ζ j.succ‖ +
              ‖ζ 0‖ * ((2 : ℝ) ^ q * ∏ j : Fin q, max (1 : ℝ) ‖ζ j.succ‖) := add_le_add h1 h2
        _ = (1 + ‖ζ 0‖) * ((2 : ℝ) ^ q * ∏ j : Fin q, max (1 : ℝ) ‖ζ j.succ‖) := by ring
    have h4 : 1 + ‖ζ 0‖ ≤ 2 * max (1 : ℝ) ‖ζ 0‖ := by
      linarith [le_max_left (1 : ℝ) ‖ζ 0‖, le_max_right (1 : ℝ) ‖ζ 0‖]
    calc ‖(if r = 0 then (0 : ℂ) else Q.coeff (r - 1)) - ζ 0 * Q.coeff r‖
        ≤ (1 + ‖ζ 0‖) * ((2 : ℝ) ^ q * ∏ j : Fin q, max (1 : ℝ) ‖ζ j.succ‖) := h3
      _ ≤ (2 * max (1 : ℝ) ‖ζ 0‖) * ((2 : ℝ) ^ q * ∏ j : Fin q, max (1 : ℝ) ‖ζ j.succ‖) :=
          mul_le_mul_of_nonneg_right h4 hP_nonneg
      _ = (2 : ℝ) ^ (q + 1) * (max (1 : ℝ) ‖ζ 0‖ * ∏ j : Fin q, max (1 : ℝ) ‖ζ j.succ‖) := by
          rw [pow_succ]; ring

theorem ronkin_convex_lipschitz_and_poly_root_bound_proof :
    (∀ {d : ℕ} (R : (Fin d → ℝ) → ℝ) (S : Finset (Fin d → ℝ)) (hS : S.Nonempty) (C : ℝ),
      ConvexOn ℝ Set.univ R →
      (∀ u : Fin d → ℝ, R u ≤ C + S.sup' hS (fun k => euclidDot k u)) →
      ∀ u v : Fin d → ℝ, |R v - R u| ≤ (S.sup' hS euclidNorm) * euclidNorm (v - u)) ∧
    (∀ (q r : ℕ) (c : ℂ) (ζ : Fin q → ℂ),
      let p : Polynomial ℂ := Polynomial.C c * ∏ j : Fin q, (Polynomial.X - Polynomial.C (ζ j))
      (2 : ℝ)⁻¹ ^ q * ‖p.coeff r‖ ≤ ‖c‖ * ∏ j : Fin q, max (1 : ℝ) ‖ζ j‖) := by
  refine ⟨?_, ?_⟩
  · intro d R S hS C hConv hUb
    have hOneSide : ∀ u v : Fin d → ℝ, R v - R u ≤ (S.sup' hS euclidNorm) * euclidNorm (v - u) := by
      intro u v
      set Lval : ℝ := S.sup' hS (fun k => euclidDot k (v - u))
      set Mu : ℝ := S.sup' hS (fun k => euclidDot k u)
      have hRay : ∀ t : ℝ, 1 < t → R v - R u ≤ (C + Mu - R u) / t + Lval := by
        intro t ht
        have htpos : 0 < t := by linarith
        have ha : 0 ≤ 1 - t⁻¹ := by
          have : t⁻¹ ≤ 1 := by rw [inv_le_one₀ htpos]; linarith
          linarith
        have hb : 0 ≤ t⁻¹ := inv_nonneg.mpr (le_of_lt htpos)
        have hab : (1 - t⁻¹) + t⁻¹ = 1 := by ring
        have hcomb : (1 - t⁻¹) • u + t⁻¹ • (u + t • (v - u)) = v := by
          ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          field_simp [ne_of_gt htpos]; ring
        have hcv := hConv.2 (Set.mem_univ u) (Set.mem_univ (u + t • (v - u))) ha hb hab
        rw [hcomb] at hcv
        have hsup_le : S.sup' hS (fun k => euclidDot k (u + t • (v - u))) ≤ Mu + t * Lval := by
          apply Finset.sup'_le
          intro k hk
          have hlin : euclidDot k (u + t • (v - u)) = euclidDot k u + t * euclidDot k (v - u) := by
            simp only [euclidDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
              Finset.sum_add_distrib, Finset.mul_sum]
            congr 1; apply Finset.sum_congr rfl; intro i _; ring
          rw [hlin]
          have h1 : euclidDot k u ≤ Mu := Finset.le_sup' (fun k => euclidDot k u) hk
          have h2 : euclidDot k (v - u) ≤ Lval := Finset.le_sup' (fun k => euclidDot k (v - u)) hk
          nlinarith
        have hRub := hUb (u + t • (v - u))
        have hmul : R v - R u ≤ t⁻¹ * (R (u + t • (v - u)) - R u) := by
          simp only [smul_eq_mul] at hcv
          linarith
        have hstep : t⁻¹ * (R (u + t • (v - u)) - R u) ≤ t⁻¹ * (C + Mu - R u + t * Lval) := by
          apply mul_le_mul_of_nonneg_left _ hb
          linarith
        have hsimp : t⁻¹ * (C + Mu - R u + t * Lval) = (C + Mu - R u) / t + Lval := by
          field_simp [ne_of_gt htpos]
        linarith
      have hLeLval : R v - R u ≤ Lval := by
        by_contra hgt
        push Not at hgt
        set gap : ℝ := R v - R u - Lval
        have hgap : 0 < gap := by linarith
        set t : ℝ := max 2 (2 * |C + Mu - R u| / gap + 1)
        have ht1 : 1 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
        have htpos : 0 < t := by linarith
        have ht2 : 2 * |C + Mu - R u| / gap < t := by
          have : 2 * |C + Mu - R u| / gap + 1 ≤ t := le_max_right _ _
          linarith
        have hdiv : (C + Mu - R u) / t < gap := by
          have h1 : (C + Mu - R u) / t ≤ |C + Mu - R u| / t :=
            div_le_div_of_nonneg_right (le_abs_self _) (le_of_lt htpos)
          have h2 : |C + Mu - R u| / t < gap := by
            rw [div_lt_iff₀ htpos]
            have h3 := (div_lt_iff₀ hgap).mp ht2
            nlinarith [abs_nonneg (C + Mu - R u)]
          linarith
        linarith [hRay t ht1]
      have hLval_le : Lval ≤ (S.sup' hS euclidNorm) * euclidNorm (v - u) := by
        apply Finset.sup'_le
        intro k hk
        calc euclidDot k (v - u)
            ≤ euclidNorm k * euclidNorm (v - u) := euclidDot_le_mul_euclidNorm k (v - u)
          _ ≤ (S.sup' hS euclidNorm) * euclidNorm (v - u) :=
              mul_le_mul_of_nonneg_right (Finset.le_sup' euclidNorm hk) (Real.sqrt_nonneg _)
      exact le_trans hLeLval hLval_le
    intro u v
    have h1 := hOneSide u v
    have h2 := hOneSide v u
    have hsym : euclidNorm (u - v) = euclidNorm (v - u) := by
      simp only [euclidNorm]
      congr 1; apply Finset.sum_congr rfl; intro i _; simp only [Pi.sub_apply]; ring
    rw [hsym] at h2
    exact abs_le.mpr ⟨by linarith, h1⟩
  · intro q r c ζ
    dsimp only
    rw [Polynomial.coeff_C_mul, norm_mul]
    have hbound := poly_prod_coeff_bound q ζ r
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
    calc (2 : ℝ)⁻¹ ^ q * (‖c‖ * ‖(∏ j : Fin q, (Polynomial.X - Polynomial.C (ζ j))).coeff r‖)
        ≤ (2 : ℝ)⁻¹ ^ q * (‖c‖ * ((2 : ℝ) ^ q * ∏ j : Fin q, max (1 : ℝ) ‖ζ j‖)) := by
          gcongr
      _ = ((2 : ℝ)⁻¹ ^ q * (2 : ℝ) ^ q) * (‖c‖ * ∏ j : Fin q, max (1 : ℝ) ‖ζ j‖) := by ring
      _ = ‖c‖ * ∏ j : Fin q, max (1 : ℝ) ‖ζ j‖ := by
          rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, one_mul]

private lemma subTiltMatrix_det {ι : Type*} {k : ℕ} (g : ι → ℝ) (A : Matrix ι ι ℂ)
    (r c : Fin k → ι) :
    (subTiltMatrix g A r c).det =
      Complex.exp (((∑ i : Fin k, g (r i) - ∑ j : Fin k, g (c j) : ℝ) : ℂ)) *
        (A.submatrix r c).det := by
  have hfac : subTiltMatrix g A r c =
      Matrix.diagonal (fun i : Fin k => Complex.exp (g (r i) : ℂ)) *
        A.submatrix r c *
        Matrix.diagonal (fun j : Fin k => Complex.exp (-(g (c j) : ℂ))) := by
    ext i j
    simp only [subTiltMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.submatrix_apply, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Complex.ofReal_sub, sub_eq_add_neg, Complex.exp_add]
    ring
  rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    ← Complex.exp_sum, ← Complex.exp_sum]
  have hexp :
      Complex.exp (∑ i : Fin k, (g (r i) : ℂ)) * (A.submatrix r c).det *
          Complex.exp (∑ j : Fin k, -(g (c j) : ℂ)) =
        Complex.exp ((∑ i : Fin k, (g (r i) : ℂ)) + ∑ j : Fin k, -(g (c j) : ℂ)) *
          (A.submatrix r c).det := by
    rw [Complex.exp_add]; ring
  rw [hexp]
  congr 2
  rw [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_neg_distrib,
    sub_eq_add_neg]

theorem tilted_minor_similarity_and_slope_identity_proof :
    (∀ {ι : Type*} {k : ℕ} (g : ι → ℝ) (A : Matrix ι ι ℂ) (r c : Fin k → ι),
      (subTiltMatrix g A r c).det =
        Complex.exp (((∑ i : Fin k, g (r i) - ∑ j : Fin k, g (c j) : ℝ) : ℂ)) *
          (A.submatrix r c).det) ∧
    (∀ {ι : Type*} [DecidableEq ι] (S HR HC : Finset ι) (g : ι → ℝ),
      HR ⊆ S → HC ⊆ S → HR.card = HC.card →
      let q : ι → ℝ := fun x => (if x ∈ HC then (1 : ℝ) else 0) - (if x ∈ HR then 1 else 0)
      (∑ x ∈ S, q x = 0) ∧
      (∑ x ∈ S \ HR, g x - ∑ x ∈ S \ HC, g x = ∑ x ∈ S, g x * q x)) ∧
    (∀ {ι : Type*} {k : ℕ} (g : ι → ℝ) (A : Matrix ι ι ℂ) (r c : Fin k → ι),
      (A.submatrix r c).det ≠ 0 →
      Real.log ‖(subTiltMatrix g A r c).det‖ =
        Real.log ‖(A.submatrix r c).det‖ + (∑ i : Fin k, g (r i) - ∑ j : Fin k, g (c j))) := by
  refine ⟨fun g A r c => subTiltMatrix_det g A r c, ?_, ?_⟩
  · intro ι _ S HR HC g hHR hHC hcard
    dsimp only
    constructor
    · rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
        Finset.inter_eq_right.mpr hHC, Finset.inter_eq_right.mpr hHR]
      simp [hcard]
    · have h1 : ∑ x ∈ S \ HR, g x + ∑ x ∈ HR, g x = ∑ x ∈ S, g x := Finset.sum_sdiff hHR
      have h2 : ∑ x ∈ S \ HC, g x + ∑ x ∈ HC, g x = ∑ x ∈ S, g x := Finset.sum_sdiff hHC
      have hrhs : ∑ x ∈ S, g x * ((if x ∈ HC then (1 : ℝ) else 0) - (if x ∈ HR then 1 else 0)) =
          ∑ x ∈ HC, g x - ∑ x ∈ HR, g x := by
        simp_rw [mul_sub, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
          Finset.inter_eq_right.mpr hHC, Finset.inter_eq_right.mpr hHR]
      rw [hrhs]
      linarith
  · intro ι k g A r c hne
    rw [subTiltMatrix_det g A r c, norm_mul, Complex.norm_exp_ofReal,
      Real.log_mul (ne_of_gt (Real.exp_pos _)) (norm_ne_zero_iff.mpr hne), Real.log_exp, add_comm]

theorem smooth_ronkin_ball_minimizer_and_current_exponents_proof :
    (∀ {d : ℕ} (S : (Fin d → ℝ) → ℝ) (v g : Fin d → ℝ) (V infR : ℝ),
      0 < V → euclidNorm v ≤ V → infR ≤ S v →
      (∀ w : Fin d → ℝ, euclidNorm w ≤ V → 0 ≤ euclidDot g (w - v)) →
      S v + euclidDot g (0 - v) ≤ S 0 →
      euclidDot v g ≤ 0 ∧ euclidNorm g ≤ (S 0 - infR) / V) ∧
    (∀ (d : ℕ), 2 ≤ d →
      let a : ℝ := 1 / ((d : ℝ) + 10)
      0 < a ∧ 0 < 1 - 8 * a ∧ 1 - ((d : ℝ) + 8) * a = 2 * a ∧
      (∀ L : ℝ, 0 < L →
        L ^ (2 * a) * L ^ (-4 * a) / L ^ (-a) = L ^ (-a))) ∧
    ((1 / 7 : ℝ) + (-3 / 7) - (-1 / 7) = -1 / 7 ∧ (6 / 7 : ℝ) < 7 / 8) := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro d S v g V infR hV hv hinf hopt hconv
    have h0norm : euclidNorm (0 : Fin d → ℝ) = 0 := by simp [euclidNorm]
    have h0opt : 0 ≤ euclidDot g (0 - v) := hopt 0 (by rw [h0norm]; exact le_of_lt hV)
    have hdot_sym : euclidDot g (0 - v) = -euclidDot v g := by
      simp only [euclidDot, Pi.sub_apply, Pi.zero_apply, zero_sub, mul_neg, Finset.sum_neg_distrib]
      congr 1; apply Finset.sum_congr rfl; intro i _; ring
    have hvg : euclidDot v g ≤ 0 := by linarith
    refine ⟨hvg, ?_⟩
    by_cases hg0 : euclidNorm g = 0
    · rw [hg0]
      exact div_nonneg (by linarith) (le_of_lt hV)
    · have hgpos : 0 < euclidNorm g := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hg0)
      set w : Fin d → ℝ := (-(V / euclidNorm g)) • g
      have hwnorm : euclidNorm w ≤ V := by
        have hsq : ∑ i : Fin d, (w i) ^ 2 = V ^ 2 := by
          have hgsq : ∑ i : Fin d, (g i) ^ 2 = (euclidNorm g) ^ 2 :=
            (Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (g i))).symm
          simp only [w, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hgsq]
          field_simp [ne_of_gt hgpos]
        rw [euclidNorm, hsq, Real.sqrt_sq (le_of_lt hV)]
      have hwopt := hopt w hwnorm
      have hgw : euclidDot g (w - v) = -(V * euclidNorm g) + euclidDot g (0 - v) := by
        have hgsq : ∑ i : Fin d, g i * g i = (euclidNorm g) ^ 2 := by
          have h0 : ∑ i : Fin d, (g i) ^ 2 = (euclidNorm g) ^ 2 :=
            (Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (g i))).symm
          simpa only [sq] using h0
        have h1 : euclidDot g (w - v) = (-(V / euclidNorm g)) * (∑ i : Fin d, g i * g i) + euclidDot g (0 - v) := by
          simp only [euclidDot, w, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
            zero_sub, mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
          have h2 : ∑ x : Fin d, g x * (-(V / euclidNorm g) * g x) =
              -(V / euclidNorm g) * ∑ x : Fin d, g x * g x := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
          linarith
        rw [h1, hgsq]
        field_simp [ne_of_gt hgpos]
      rw [hgw] at hwopt
      rw [le_div_iff₀ hV]
      linarith
  · intro d hd
    dsimp only
    have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hden : (0 : ℝ) < (d : ℝ) + 10 := by linarith
    refine ⟨by positivity, ?_, ?_, ?_⟩
    · have : 8 * (1 / ((d : ℝ) + 10)) < 1 := by
        rw [mul_one_div, div_lt_one hden]; linarith
      linarith
    · field_simp [ne_of_gt hden]; ring
    · intro L hL
      rw [← Real.rpow_add hL, ← Real.rpow_sub hL]
      congr 1; ring

theorem collar_capacity_and_radial_flow_conservation_proof :
    (∀ (d b k : ℕ) (CF r0 : ℝ),
      2 ≤ d → 1 ≤ b → 1 ≤ CF → 1 ≤ r0 →
      let CH := collarPortConst d b CF r0
      let cS := collarCellConst d CF
      100 * ((d : ℝ) + 1) * (CH + 1) / cS ≤ (k : ℝ) →
      3 * CH * (k : ℝ) ^ (d - 1) + 2 * (d : ℝ) < cS * (k : ℝ) ^ d) ∧
    (∀ (Hlay : ℕ) (sCol : ℝ), 1 ≤ Hlay →
      radialLayerFlow Hlay sCol 0 = sCol ∧
      radialLayerFlow Hlay sCol Hlay = 0 ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ Hlay →
        radialLayerFlow Hlay sCol (j - 1) - radialLayerFlow Hlay sCol j = sCol / (Hlay : ℝ)) := by
  refine ⟨?_, ?_⟩
  · intro d b k CF r0 hd hb hCF hr0
    dsimp only
    intro hk
    set CH := collarPortConst d b CF r0
    set cS := collarCellConst d CF
    have hcS_pos : 0 < cS := by unfold cS collarCellConst; positivity
    have hcS_le : cS ≤ 1 := by
      unfold cS collarCellConst
      have h1 : (1 : ℝ) ≤ (16 * CF) ^ d := one_le_pow₀ (by linarith)
      exact inv_le_one_of_one_le₀ h1
    have hCH_pos : 0 < CH := by
      unfold CH collarPortConst
      have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      positivity
    have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hck : 100 * ((d : ℝ) + 1) * (CH + 1) ≤ cS * (k : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hk (le_of_lt hcS_pos)
      rwa [mul_div_cancel₀ _ (ne_of_gt hcS_pos)] at h1
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by nlinarith
    have hkpow : (1 : ℝ) ≤ (k : ℝ) ^ (d - 1) := one_le_pow₀ hk_ge1
    have hpow_split : (k : ℝ) ^ d = (k : ℝ) * (k : ℝ) ^ (d - 1) := by
      conv_lhs => rw [show d = 1 + (d - 1) by omega, pow_add, pow_one]
    have hlin : 3 * CH + 2 * (d : ℝ) < cS * (k : ℝ) := by nlinarith
    rw [hpow_split, ← mul_assoc]
    calc 3 * CH * (k : ℝ) ^ (d - 1) + 2 * (d : ℝ)
        ≤ 3 * CH * (k : ℝ) ^ (d - 1) + 2 * (d : ℝ) * (k : ℝ) ^ (d - 1) := by nlinarith
      _ = (3 * CH + 2 * (d : ℝ)) * (k : ℝ) ^ (d - 1) := by ring
      _ < (cS * (k : ℝ)) * (k : ℝ) ^ (d - 1) := mul_lt_mul_of_pos_right hlin (by linarith)
  · intro Hlay sCol hH
    have hHne : (Hlay : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine ⟨?_, ?_, ?_⟩
    · simp [radialLayerFlow]
    · simp [radialLayerFlow, div_self hHne]
    · intro j hj1 hj2
      simp only [radialLayerFlow, Nat.cast_sub hj1, Nat.cast_one]
      field_simp [hHne]; ring

end AmoebaRonkin.Proofs.Section2GeometryTilts
end
