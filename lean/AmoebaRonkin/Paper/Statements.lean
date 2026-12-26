/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import AmoebaRonkin.Defs.Core
public import AmoebaRonkin.Defs.Inputs
import AmoebaRonkin.Proofs.Section2GeometryTilts
import AmoebaRonkin.Proofs.Section7DetRotation
import AmoebaRonkin.Proofs.Section5DPPAndFlow
import AmoebaRonkin.Proofs.Section8ExtBenchmarks
import AmoebaRonkin.Proofs.Headlines

/-! # Public Paper Theorem Statements for `AmoebaRonkin`

The 28 supporting declarations include five deductions from explicit input structures. -/

@[expose] public section
noncomputable section

namespace AmoebaRonkin

open Matrix Finset Polynomial Filter

theorem radial_bijection_bilipschitz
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
      ‖radialMapInv ρ x - radialMapInv ρ y‖ ≤ (3 / m + 2 * D / m ^ 2) * ‖x - y‖) :=
  Proofs.Section2GeometryTilts.radial_bijection_bilipschitz_proof ρ m M D hm hD hlo hhi hlip

theorem ronkin_convex_lipschitz_and_poly_root_bound :
    (∀ {d : ℕ} (R : (Fin d → ℝ) → ℝ) (S : Finset (Fin d → ℝ)) (hS : S.Nonempty) (C : ℝ),
      ConvexOn ℝ Set.univ R →
      (∀ u : Fin d → ℝ, R u ≤ C + S.sup' hS (fun k => euclidDot k u)) →
      ∀ u v : Fin d → ℝ, |R v - R u| ≤ (S.sup' hS euclidNorm) * euclidNorm (v - u)) ∧
    (∀ (q r : ℕ) (c : ℂ) (ζ : Fin q → ℂ),
      let p : Polynomial ℂ := Polynomial.C c * ∏ j : Fin q, (Polynomial.X - Polynomial.C (ζ j))
      (2 : ℝ)⁻¹ ^ q * ‖p.coeff r‖ ≤ ‖c‖ * ∏ j : Fin q, max (1 : ℝ) ‖ζ j‖) :=
  Proofs.Section2GeometryTilts.ronkin_convex_lipschitz_and_poly_root_bound_proof

theorem tilted_minor_similarity_and_slope_identity :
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
        Real.log ‖(A.submatrix r c).det‖ + (∑ i : Fin k, g (r i) - ∑ j : Fin k, g (c j))) :=
  Proofs.Section2GeometryTilts.tilted_minor_similarity_and_slope_identity_proof

theorem smooth_ronkin_ball_minimizer_and_current_exponents :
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
    ((1 / 7 : ℝ) + (-3 / 7) - (-1 / 7) = -1 / 7 ∧ (6 / 7 : ℝ) < 7 / 8) :=
  Proofs.Section2GeometryTilts.smooth_ronkin_ball_minimizer_and_current_exponents_proof

theorem collar_capacity_and_radial_flow_conservation :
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
        radialLayerFlow Hlay sCol (j - 1) - radialLayerFlow Hlay sCol j = sCol / (Hlay : ℝ)) :=
  Proofs.Section2GeometryTilts.collar_capacity_and_radial_flow_conservation_proof

theorem multiaffine_matched_coefficient_extraction :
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
        ‖ε‖ ^ m * ‖(A.submatrix (eR ∘ Sum.inl) (eC ∘ Sum.inl)).det‖) :=
  Proofs.Section7DetRotation.multiaffine_matched_coefficient_extraction_proof

theorem jensen_poly_lower_and_equicontinuity_limit :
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
      Tendsto (fun L => f L 0) atTop (nhds φ)) :=
  Proofs.Section7DetRotation.jensen_poly_lower_and_equicontinuity_limit_proof

theorem entrywise_log_clipping_and_continuity :
    (∀ (A0 B1 ξ : ℂ) (B0 : ℝ),
      1 ≤ B0 → max ‖A0‖ ‖B1‖ = 1 → ‖ξ‖ ≤ B0 → ‖B1‖ < 1 / (2 * B0) →
      (1 / 2 : ℝ) ≤ ‖A0 + B1 * ξ‖ ∧ ‖A0 + B1 * ξ‖ ≤ 1 + B0) ∧
    (∀ (t : ℝ) (z1 z2 : ℂ), 0 < t →
      |Real.log (max t ‖z1‖) - Real.log (max t ‖z2‖)| ≤ ‖z1 - z2‖ / t) ∧
    (∀ (A0 B1 ξ : ℂ) (B0 τ : ℝ),
      0 < |τ| → ‖B1‖ ≤ 1 → ‖ξ‖ ≤ B0 →
      |Real.log (max (Real.sqrt |τ|) ‖A0 + Complex.exp (Complex.I * (τ : ℂ)) * B1 * ξ‖) -
        Real.log (max (Real.sqrt |τ|) ‖A0 + B1 * ξ‖)| ≤ B0 * Real.sqrt |τ|) :=
  Proofs.Section7DetRotation.entrywise_log_clipping_and_continuity_proof

theorem subexponential_martingale_tail_optimization :
    (∀ x : ℝ, Real.exp x ≤ 1 + x + x ^ 2 * Real.exp |x|) ∧
    (∀ (φ s0 C1 C2 δ : ℝ) (N : ℕ → ℕ) (ELogP : ℕ → ℝ) (pFail : ℕ → ℝ → ℝ),
      0 < s0 → 0 < C1 → 0 < C2 → 0 < δ →
      (∀ L, 1 ≤ N L) →
      Tendsto (fun L => ELogP L / (N L : ℝ)) atTop (nhds φ) →
      (∀ L s, 0 < s → s ≤ s0 / 4 →
        pFail L δ ≤ Real.exp (-s * (ELogP L - (N L : ℝ) * (φ - δ)) + C1 * C2 * s ^ 2 * (N L : ℝ))) →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ L in atTop, pFail L δ ≤ Real.exp (-c * (N L : ℝ))) :=
  Proofs.Section7DetRotation.subexponential_martingale_tail_optimization_proof

theorem gaussian_truncation_and_tail_split :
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
          (1 + Real.log (1 + Real.sqrt (10 * Real.log (2 * (N L : ℝ)))))) atTop (nhds 0)) :=
  Proofs.Section7DetRotation.gaussian_truncation_and_tail_split_proof

theorem bernoulli_hoeffding_and_pgf_bound :
    (∀ (p t : ℝ), 0 ≤ p → p ≤ 1 →
      Real.log (1 - p + p * Real.exp t) ≤ p * t + t ^ 2 / 8) ∧
    (∀ {m : ℕ}, 1 ≤ m → ∀ (p : Fin m → ℝ) (s : ℝ),
      (∀ i, 0 ≤ p i ∧ p i ≤ 1) → 0 ≤ s →
      let t : ℝ := 4 * s / (m : ℝ)
      Real.exp (-t * s) * ∏ i : Fin m, (Real.exp (-p i * t) * (1 - p i + p i * Real.exp t)) ≤
        Real.exp (-2 * s ^ 2 / (m : ℝ))) :=
  Proofs.Section5DPPAndFlow.bernoulli_hoeffding_and_pgf_bound_proof

theorem hermitian_det_pgf_eigenvalue_product
    {m : ℕ} (U : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam : Fin m → ℂ) (z : ℂ) :
    let K : Matrix (Fin m) (Fin m) ℂ := U.val * Matrix.diagonal lam * U.inv
    ((1 : Matrix (Fin m) (Fin m) ℂ) + (z - 1) • K).det =
      ∏ i : Fin m, (1 - lam i + lam i * z) :=
  Proofs.Section5DPPAndFlow.hermitian_det_pgf_eigenvalue_product_proof U lam z

theorem surface_prefix_flow_conservation_and_load
    {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ) :
    let μ : ℝ := (∑ i : Fin n, a i) / (n : ℝ)
    prefixLineFlow a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = 0 ∧
    (∀ (k : ℕ) (hk : k < n),
      prefixLineFlow a ⟨k, hk⟩ -
        (if 0 < k then prefixLineFlow a ⟨k - 1, Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk⟩ else 0) =
        a ⟨k, hk⟩ - μ) ∧
    (∀ (M : ℝ), (∀ i : Fin n, |a i| ≤ M) →
      ∀ k : Fin n, |prefixLineFlow a k| ≤ 2 * (n : ℝ) * M) :=
  Proofs.Section5DPPAndFlow.surface_prefix_flow_conservation_and_load_proof hn a

theorem doubly_stochastic_hall_perfect_matching
    {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsDoublyStochastic P) :
    (∀ S : Finset (Fin n),
      S.card ≤ (S.biUnion fun i => Finset.univ.filter (fun j => 0 < P i j)).card) ∧
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, 0 < P i (σ i) :=
  Proofs.Section5DPPAndFlow.doubly_stochastic_hall_perfect_matching_proof P hP

theorem decoupled_twoband_ronkin_and_shift_contrast :
    (∀ (E : ℂ), E ≠ 0 →
      (∀ u1 : ℝ, 2 * max (0 : ℝ) (Real.log ‖E‖) ≤ decoupledTwoBandRonkin E u1) ∧
      decoupledTwoBandRonkin E 0 = 2 * max (0 : ℝ) (Real.log ‖E‖)) ∧
    (∀ (E : ℂ), 0 < ‖E‖ → ‖E‖ < 1 →
      decoupledTwoBandRonkin E 0 = 0 ∧ 2 * Real.log ‖E‖ < decoupledTwoBandRonkin E 0) ∧
    (∀ (E : ℂ), E ≠ 0 →
      (∀ u1 : ℝ, Real.log ‖E‖ ≤ max u1 (Real.log ‖E‖)) ∧
      max (Real.log ‖E‖) (Real.log ‖E‖) = Real.log ‖E‖) :=
  Proofs.Section8ExtBenchmarks.decoupled_twoband_ronkin_and_shift_contrast_proof

theorem convex_hull_zero_separation_dichotomy
    {d : ℕ} (S : Finset (Fin d → ℝ)) (hS : S.Nonempty) :
    ((0 : Fin d → ℝ) ∈ convexHull ℝ (S : Set (Fin d → ℝ)) →
      ∀ u : Fin d → ℝ, ∃ k ∈ S, 0 ≤ euclidDot k u) ∧
    ((0 : Fin d → ℝ) ∉ convexHull ℝ (S : Set (Fin d → ℝ)) →
      ∃ v : Fin d → ℝ, (∀ k ∈ S, euclidDot k v < 0) ∧
        ∀ C : ℝ, Tendsto (fun t : ℝ => C + S.sup' hS (fun k => euclidDot k (t • v)))
          atTop atBot) :=
  Proofs.Section8ExtBenchmarks.convex_hull_zero_separation_dichotomy_proof S hS

theorem one_dim_balanced_minor_markov_bound :
    (∀ {Ω : Type*} [Fintype Ω] (w Z : Ω → ℝ) (G : Finset Ω) (B : ℝ),
      (∀ ω, 0 ≤ w ω) → (∀ ω, 0 ≤ Z ω) →
      (∑ ω : Ω, w ω * Z ω ≤ B) →
      0 < ∑ ω ∈ G, w ω →
      ∃ ω ∈ G, Z ω ≤ B / (∑ ω' ∈ G, w ω')) ∧
    (∀ (φ pMin : ℝ) (R : ℝ → ℝ) (pG y : ℕ → ℝ) (errTilt : ℝ → ℕ → ℝ),
      0 < pMin →
      (∀ ε > 0, ∃ t : ℝ, R t ≤ φ + ε) →
      (∀ L, pMin ≤ pG L ∧ pG L ≤ 1) →
      (∀ t, Tendsto (errTilt t) atTop (nhds 0)) →
      (∀ t L, R t - (R t - φ) / pG L - errTilt t L ≤ y L) →
      ∀ ε > 0, ∀ᶠ L in atTop, φ - ε ≤ y L) :=
  Proofs.Section8ExtBenchmarks.one_dim_balanced_minor_markov_bound_proof

theorem multiband_crease_symmetry_and_forward_diff :
    (∀ {d m : ℕ}, 1 ≤ m → ∀ (R : (Fin d → ℝ) → ℝ)
      (g : Fin m → (Fin d → ℝ) → (Fin d → ℝ)) (u : Fin d → ℝ),
      ConvexOn ℝ Set.univ R →
      (∀ j : Fin m, R (g j u) = R u) →
      (∑ j : Fin m, g j u = 0) →
      R 0 ≤ R u) ∧
    (∀ {d : ℕ} (hd : 1 ≤ d) (RC : (Fin d → ℝ) → ℝ) (δ0 : ℝ),
      0 < δ0 → (∀ u, RC 0 ≤ RC u) → (∀ u, ‖u‖ ≤ δ0 → RC u = RC 0) →
      let RH : (Fin d → ℝ) → ℝ := fun u => |u ⟨0, hd⟩| + RC u
      let e0 : Fin d → ℝ := Pi.single ⟨0, hd⟩ 1
      (∀ u, RH 0 ≤ RH u) ∧
      (∀ t : ℝ, 0 < t → t ≤ δ0 → (RH (t • e0) - RH 0) / t = 1) ∧
      (∀ t : ℝ, -δ0 ≤ t → t < 0 → (RH (t • e0) - RH 0) / t = -1)) ∧
    (∀ {R : Type*} [CommRing R] (z1 z1Inv c2 c3 : R),
      (coupledH2 z1 z1Inv c2).det = -(1 - z1) * (1 - z1Inv) * c2 ∧
      (coupledH3 z1 z1Inv c3).det = (1 - z1) * (1 - z1Inv) * c3) ∧
    (∀ {R : Type*} [CommRing R] (m : ℕ) (p : Polynomial R),
      p.natDegree ≤ m →
      forwardDiffZero m (fun j => p.eval (j : R)) = ((Nat.factorial m : ℕ) : R) * p.coeff m) :=
  Proofs.Section8ExtBenchmarks.multiband_crease_symmetry_and_forward_diff_proof

theorem nv_amoeba_ronkin_input :
    Nonempty (AmoebaRonkinInput Unit) :=
  Proofs.Headlines.nv_amoeba_ronkin_input_proof

theorem nv_fixed_energy_input :
    Nonempty (FixedEnergyInput 2) :=
  Proofs.Headlines.nv_fixed_energy_input_proof

theorem nv_one_dim_end_disorder_input :
    Nonempty OneDimEndDisorderInput :=
  Proofs.Headlines.nv_one_dim_end_disorder_input_proof

theorem nv_gaussian_disorder_input :
    Nonempty GaussianDisorderInput :=
  Proofs.Headlines.nv_gaussian_disorder_input_proof

theorem nv_structural_control_input :
    Nonempty (StructuralControlInput 2) :=
  Proofs.Headlines.nv_structural_control_input_proof

theorem thm_1_amoeba_ronkin_spectral_law
    {Ω : Type} [MeasurableSpace Ω] (inp : AmoebaRonkinInput Ω) :
    Tendsto (fun L => inp.f L 0) atTop (nhds inp.φ) ∧
    Tendsto (fun L => inp.ELogP L / (inp.N L : ℝ)) atTop (nhds inp.φ) ∧
    (∀ δ > 0, ∃ c : ℝ, 0 < c ∧
      ∀ᶠ L in atTop,
        inp.μ {ω | inp.logDet L ω < (inp.N L : ℝ) * (inp.φ - δ)} ≤
          ENNReal.ofReal (Real.exp (-c * (inp.N L : ℝ)))) ∧
    (∀ᵐ ω ∂inp.μ, Tendsto (fun L => inp.logDet L ω / (inp.N L : ℝ)) atTop (nhds inp.φ)) :=
  Proofs.Headlines.thm_1_amoeba_ronkin_spectral_law_proof inp

theorem cor_9_1_every_fixed_energy_dichotomy
    {d : ℕ} (inp : FixedEnergyInput d) :
    ((0 : Fin d → ℝ) ∈ convexHull ℝ (inp.Sexp : Set (Fin d → ℝ)) →
      (∃ cMin : ℝ, 0 < cMin ∧ ∀ k ∈ inp.Sexp, cMin ≤ ‖inp.coeff k‖) ∧
      (∀ u : Fin d → ℝ, ∃ k ∈ inp.Sexp, 0 ≤ euclidDot k u)) ∧
    ((0 : Fin d → ℝ) ∉ convexHull ℝ (inp.Sexp : Set (Fin d → ℝ)) →
      ∃ v : Fin d → ℝ, Tendsto (fun t : ℝ => inp.R (t • v)) atTop atBot) :=
  Proofs.Headlines.cor_9_1_every_fixed_energy_dichotomy_proof inp

theorem cor_9_2_one_dim_fixed_width_ends
    (inp : OneDimEndDisorderInput) :
    (∀ ε > 0, ∀ᶠ L in atTop, inp.φ - ε ≤ inp.balLogD0 L / (inp.n L : ℝ)) ∧
    (∀ ε > 0, ∀ᶠ L in atTop,
      inp.φ - ε ≤ (inp.balLogD0 L + (inp.mEnd : ℝ) * Real.log (inp.eps L)) / (inp.n L : ℝ)) :=
  Proofs.Headlines.cor_9_2_one_dim_fixed_width_ends_proof inp

theorem cor_9_3_gaussian_disorder_extension
    (inp : GaussianDisorderInput) :
    (∀ L : ℕ,
      let T : ℝ := Real.sqrt (10 * Real.log (2 * (inp.N L : ℝ)))
      inp.Cent * (inp.N L : ℝ) * Real.exp (-T ^ 2 / 2) =
        (inp.Cent / 32) / ((inp.N L : ℝ) ^ (4 : ℕ))) ∧
    Tendsto (fun L =>
      (inp.w L / ((L + 1 : ℕ) : ℝ)) *
        (1 + Real.log (1 + Real.sqrt (10 * Real.log (2 * (inp.N L : ℝ)))))) atTop (nhds 0) :=
  Proofs.Headlines.cor_9_3_gaussian_disorder_extension_proof inp

theorem thm_structural_controls_and_crease_benchmarks
    {d : ℕ} (inp : StructuralControlInput d) :
    (decoupledTwoBandRonkin inp.E 0 = 0 ∧
      2 * Real.log ‖inp.E‖ < decoupledTwoBandRonkin inp.E 0) ∧
    (let RH : (Fin d → ℝ) → ℝ := fun u => |u ⟨0, inp.hd⟩| + inp.RC u
     let e0 : Fin d → ℝ := Pi.single ⟨0, inp.hd⟩ 1
     (∀ u, RH 0 ≤ RH u) ∧
     (∀ t : ℝ, 0 < t → t ≤ inp.δ0 → (RH (t • e0) - RH 0) / t = 1) ∧
     (∀ t : ℝ, -inp.δ0 ≤ t → t < 0 → (RH (t • e0) - RH 0) / t = -1)) :=
  Proofs.Headlines.thm_structural_controls_and_crease_benchmarks_proof inp

end AmoebaRonkin
end
