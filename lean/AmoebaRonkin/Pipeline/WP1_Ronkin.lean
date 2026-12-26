/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import AmoebaRonkin.Defs.Model
public import AmoebaRonkin.Paper.Statements

/-! # WP1: Lemma 2.1 (Uniform Logarithmic Tails, Convexity, Lipschitz, Measurability of `φ`)

Proves Lemma 2.1 directly on `charPolySymbol`, `torusProbMeasure`, `ronkinReal`, and
`amoebaPotentialReal`, generalized to any energy `E ∈ ℂ` whose characteristic Laurent polynomial
`P_E` has `0 ∈ conv(supp P_E)` (covering both nonexceptional energies `[z^0] P_E ≠ 0` in Theorem 1
and the finite-potential regime of Corollary 9.1). Also proves finiteness of `{E | [z^0] P_E = 0}`
and Borel measurability of `E ↦ amoebaPotentialReal H E`. -/

@[expose] public section
noncomputable section

namespace AmoebaRonkin.Pipeline.WP1_Ronkin

open Matrix Finset Filter MeasureTheory
open scoped Topology ENNReal

/-! ## 1. Torus Probability Measure and Periodic Translation Invariance -/

private def torusOneMeasure : Measure ℝ :=
  ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))

private lemma torusProbMeasure_eq_pi (d : ℕ) :
    torusProbMeasure d = Measure.pi (fun _ : Fin d => torusOneMeasure) := rfl

private instance torusOneMeasure_isProbability : IsProbabilityMeasure torusOneMeasure := by
  constructor
  simp only [torusOneMeasure, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc,
    sub_zero, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le),
    inv_mul_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one]

/-- `torusProbMeasure d` is a probability measure on `Fin d → ℝ`. -/
theorem torusProbMeasure_isProbability (d : ℕ) :
    IsProbabilityMeasure (torusProbMeasure d) := by
  rw [torusProbMeasure_eq_pi]
  infer_instance

private instance torusProbMeasure_instIsProbability (d : ℕ) :
    IsProbabilityMeasure (torusProbMeasure d) :=
  torusProbMeasure_isProbability d

private def wrap2Pi (c x : ℝ) : ℝ :=
  letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  (AddCircle.equivIoc (2 * Real.pi) 0
    ((x : AddCircle (2 * Real.pi)) + (c : AddCircle (2 * Real.pi)))).1

private lemma measurePreserving_wrap2Pi (c : ℝ) :
    MeasurePreserving (wrap2Pi c) torusOneMeasure torusOneMeasure := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have h0 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := zero_add _
  have h_mk : MeasurePreserving ((↑) : ℝ → AddCircle (2 * Real.pi))
      (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) volume := by
    simpa only [h0] using AddCircle.measurePreserving_mk (2 * Real.pi) 0
  have h_add : MeasurePreserving
      (fun z : AddCircle (2 * Real.pi) => z + (c : AddCircle (2 * Real.pi))) volume volume :=
    measurePreserving_add_right volume (c : AddCircle (2 * Real.pi))
  have h_eq : MeasurePreserving (AddCircle.equivIoc (2 * Real.pi) 0)
      volume (Measure.comap Subtype.val volume) :=
    AddCircle.measurePreserving_equivIoc (2 * Real.pi)
  have h_val : MeasurePreserving (Subtype.val : Set.Ioc (0 : ℝ) (0 + 2 * Real.pi) → ℝ)
      (Measure.comap Subtype.val volume) (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) := by
    refine ⟨measurable_subtype_coe, ?_⟩
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioc).map_comap, Subtype.range_coe, h0]
  have h_comp : MeasurePreserving (wrap2Pi c)
      (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))
      (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) :=
    (h_val.comp h_eq).comp (h_add.comp h_mk)
  exact h_comp.smul_measure (ENNReal.ofReal (2 * Real.pi)⁻¹)

private lemma wrap2Pi_sub_add (c x : ℝ) :
    ∃ m : ℤ, wrap2Pi c x = x + c + (m : ℝ) * (2 * Real.pi) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  set q := AddCircle.equivIoc (2 * Real.pi) 0
    ((x : AddCircle (2 * Real.pi)) + (c : AddCircle (2 * Real.pi)))
  have hq : ((q.1 : ℝ) : AddCircle (2 * Real.pi)) = ((x + c : ℝ) : AddCircle (2 * Real.pi)) := by
    have hinv := (AddCircle.equivIoc (2 * Real.pi) 0).symm_apply_apply
      ((x : AddCircle (2 * Real.pi)) + (c : AddCircle (2 * Real.pi)))
    have hsymm : (AddCircle.equivIoc (2 * Real.pi) 0).symm q = ((q.1 : ℝ) : AddCircle (2 * Real.pi)) := rfl
    rw [← hsymm, hinv, QuotientAddGroup.mk_add]
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hq
  rcases hq with ⟨m, hm⟩
  refine ⟨-m, ?_⟩
  have hm' : (m : ℝ) * (2 * Real.pi) = -(q.1 : ℝ) + (x + c) := by
    simpa [zsmul_eq_mul] using hm
  change q.1 = x + c + ((-m : ℤ) : ℝ) * (2 * Real.pi)
  push_cast
  linarith

private lemma integral_wrap2Pi {E_sp : Type*} [NormedAddCommGroup E_sp] [NormedSpace ℝ E_sp]
    (c : ℝ) {g : ℝ → E_sp} (hg : AEStronglyMeasurable g torusOneMeasure) :
    ∫ x, g (wrap2Pi c x) ∂torusOneMeasure = ∫ x, g x ∂torusOneMeasure := by
  have hmp := measurePreserving_wrap2Pi c
  calc ∫ x, g (wrap2Pi c x) ∂torusOneMeasure
      = ∫ y, g y ∂(torusOneMeasure.map (wrap2Pi c)) :=
          (integral_map hmp.aemeasurable (by rwa [hmp.map_eq])).symm
    _ = ∫ y, g y ∂torusOneMeasure := by rw [hmp.map_eq]

private def torusShift {d : ℕ} (α : Fin d → ℝ) (θ : Fin d → ℝ) : Fin d → ℝ :=
  fun j => wrap2Pi (α j) (θ j)

private lemma measurePreserving_torusShift {d : ℕ} (α : Fin d → ℝ) :
    MeasurePreserving (torusShift α) (torusProbMeasure d) (torusProbMeasure d) := by
  rw [torusProbMeasure_eq_pi]
  exact measurePreserving_pi _ _ (fun j => measurePreserving_wrap2Pi (α j))

private lemma integral_torusShift {d : ℕ} {E_sp : Type*} [NormedAddCommGroup E_sp]
    [NormedSpace ℝ E_sp] (α : Fin d → ℝ) {g : (Fin d → ℝ) → E_sp}
    (hg : AEStronglyMeasurable g (torusProbMeasure d)) :
    ∫ θ, g (torusShift α θ) ∂(torusProbMeasure d) = ∫ θ, g θ ∂(torusProbMeasure d) := by
  have hmp := measurePreserving_torusShift (d := d) α
  calc ∫ θ, g (torusShift α θ) ∂(torusProbMeasure d)
      = ∫ y, g y ∂((torusProbMeasure d).map (torusShift α)) :=
          (integral_map hmp.aemeasurable (by rwa [hmp.map_eq])).symm
    _ = ∫ y, g y ∂(torusProbMeasure d) := by rw [hmp.map_eq]

private def eExp {d : ℕ} (k : Fin d → ℤ) (u θ : Fin d → ℝ) : ℂ :=
  Complex.exp (∑ j : Fin d, ((k j : ℤ) : ℂ) * ((u j : ℂ) + Complex.I * (θ j : ℂ)))

private lemma exp_int_mul_two_pi_I (n : ℤ) :
    Complex.exp ((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 := by
  simp

private lemma eExp_torusShift {d : ℕ} (k : Fin d → ℤ) (u θ α : Fin d → ℝ) :
    eExp k u (torusShift α θ) = eExp k u (θ + α) := by
  unfold eExp torusShift
  have hterm : ∀ j : Fin d,
      Complex.exp (((k j : ℤ) : ℂ) * ((u j : ℂ) + Complex.I * (wrap2Pi (α j) (θ j) : ℂ))) =
        Complex.exp (((k j : ℤ) : ℂ) * ((u j : ℂ) + Complex.I * ((θ j + α j : ℝ) : ℂ))) := by
    intro j
    rcases wrap2Pi_sub_add (α j) (θ j) with ⟨m, hm⟩
    rw [hm]
    push_cast
    have hsplit :
        ((k j : ℤ) : ℂ) * ((u j : ℂ) + Complex.I * ((θ j : ℂ) + (α j : ℂ) + (m : ℂ) * (2 * (Real.pi : ℂ)))) =
          ((k j : ℤ) : ℂ) * ((u j : ℂ) + Complex.I * ((θ j : ℂ) + (α j : ℂ))) +
            (((k j * m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, exp_int_mul_two_pi_I (k j * m), mul_one]
  rw [Complex.exp_sum, Complex.exp_sum]
  exact Finset.prod_congr rfl (fun j _ => hterm j)

private lemma evalSymbolExp_torusShift {d b : ℕ} (H : Symbol d b) (u θ α : Fin d → ℝ) :
    evalSymbolExp H u (torusShift α θ) = evalSymbolExp H u (θ + α) := by
  unfold evalSymbolExp
  refine Finset.sum_congr rfl fun k _ => ?_
  exact congrArg (· • H k) (eExp_torusShift k u θ α)

private lemma charPolySymbol_torusShift {d b : ℕ} (H : Symbol d b) (E : ℂ) (u θ α : Fin d → ℝ) :
    charPolySymbol H E u (torusShift α θ) = charPolySymbol H E u (θ + α) := by
  simp only [charPolySymbol, evalSymbolExp_torusShift]

/-! ## 2. Finite Laurent Expansion and Constant-Term Zeros -/

private lemma norm_eExp {d : ℕ} (k : Fin d → ℤ) (u θ : Fin d → ℝ) :
    ‖eExp k u θ‖ = Real.exp (∑ j : Fin d, (k j : ℝ) * u j) := by
  unfold eExp
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.add_re]

private lemma integrable_eExp_zero {d : ℕ} (k : Fin d → ℤ) :
    Integrable (fun θ : Fin d → ℝ => eExp k 0 θ) (torusProbMeasure d) := by
  have hcont : Continuous (fun θ : Fin d → ℝ => eExp k 0 θ) := by
    unfold eExp
    fun_prop
  refine Integrable.of_bound hcont.aestronglyMeasurable 1 (Eventually.of_forall fun θ => ?_)
  simp [norm_eExp]

private lemma integral_eExp_zero {d : ℕ} (k : Fin d → ℤ) :
    ∫ θ : Fin d → ℝ, eExp k 0 θ ∂(torusProbMeasure d) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk
    have h1 : (fun θ : Fin d → ℝ => eExp 0 0 θ) = fun _ => (1 : ℂ) := by
      ext θ; simp [eExp]
    rw [h1, integral_const]
    simp
  · have ⟨j, hj⟩ : ∃ j : Fin d, k j ≠ 0 := Function.ne_iff.mp hk
    let α : Fin d → ℝ := Pi.single j (Real.pi / (k j : ℝ))
    have hshift_neg : ∀ θ : Fin d → ℝ, eExp k 0 (θ + α) = - eExp k 0 θ := by
      intro θ
      unfold eExp
      simp only [Pi.zero_apply, Complex.ofReal_zero]
      have hsum :
          (∑ i : Fin d, ((k i : ℤ) : ℂ) * ((0 : ℂ) + Complex.I * (((θ + α) i : ℝ) : ℂ))) =
            (∑ i : Fin d, ((k i : ℤ) : ℂ) * ((0 : ℂ) + Complex.I * (θ i : ℂ))) +
              (Real.pi : ℂ) * Complex.I := by
        have hsingle :
            ∑ i : Fin d, ((k i : ℤ) : ℂ) * (Complex.I * (α i : ℂ)) = (Real.pi : ℂ) * Complex.I := by
          rw [Fintype.sum_eq_single j]
          · simp only [α, Pi.single_eq_same, Complex.ofReal_div, Complex.ofReal_intCast]
            have hkj : ((k j : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hj
            field_simp [hkj]
          · intro i hij
            simp [α, Pi.single_eq_of_ne hij]
        calc (∑ i : Fin d, ((k i : ℤ) : ℂ) * ((0 : ℂ) + Complex.I * (((θ + α) i : ℝ) : ℂ)))
            = (∑ i : Fin d, ((k i : ℤ) : ℂ) * ((0 : ℂ) + Complex.I * (θ i : ℂ))) +
                ∑ i : Fin d, ((k i : ℤ) : ℂ) * (Complex.I * (α i : ℂ)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [Pi.add_apply, Complex.ofReal_add]
              ring
          _ = _ := by rw [hsingle]
      rw [hsum, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
    set I_val : ℂ := ∫ θ : Fin d → ℝ, eExp k 0 θ ∂(torusProbMeasure d)
    have hI : I_val = - I_val := by
      calc I_val
          = ∫ θ : Fin d → ℝ, eExp k 0 (torusShift α θ) ∂(torusProbMeasure d) := by
              symm
              exact integral_torusShift α (integrable_eExp_zero k).aestronglyMeasurable
        _ = ∫ θ : Fin d → ℝ, eExp k 0 (θ + α) ∂(torusProbMeasure d) := by
              congr 1; ext θ; exact eExp_torusShift k 0 θ α
        _ = ∫ θ : Fin d → ℝ, (- eExp k 0 θ) ∂(torusProbMeasure d) := by
              congr 1; ext θ; exact hshift_neg θ
        _ = - I_val := integral_neg _
    have h2 : (2 : ℂ) * I_val = 0 := by
      calc (2 : ℂ) * I_val = I_val + I_val := two_mul _
        _ = (- I_val) + I_val := by nth_rw 1 [hI]
        _ = 0 := neg_add_cancel _
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private def eExpMonoidHom {d : ℕ} (u θ : Fin d → ℝ) : Multiplicative (Fin d → ℤ) →* ℂ where
  toFun m := eExp (Multiplicative.toAdd m) u θ
  map_one' := by
    change eExp 0 u θ = 1
    simp [eExp]
  map_mul' x y := by
    change eExp (Multiplicative.toAdd x + Multiplicative.toAdd y) u θ =
      eExp (Multiplicative.toAdd x) u θ * eExp (Multiplicative.toAdd y) u θ
    unfold eExp
    rw [← Complex.exp_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply, Int.cast_add]
    ring

/-- Explicit finite Laurent polynomial expansion of `P_E(e^{u + i θ}) = det(H(e^{u + i θ}) - E I_b)`:
there exists a finite exponent set `S` and nonzero coefficients `c : (Fin d → ℤ) → ℂ` on `S` such
that `charPolySymbol H E u θ = ∑ k ∈ S, c k * exp(∑ j, k_j (u_j + i θ_j))`, with
`c 0 = constCoeffCharPoly H E`. -/
theorem charPolySymbol_laurent_expansion {d b : ℕ} (H : Symbol d b) (E : ℂ) :
    ∃ (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ),
      (∀ k ∈ S, c k ≠ 0) ∧
      (∀ k ∉ S, c k = 0) ∧
      (c 0 = constCoeffCharPoly H E) ∧
      (∀ u θ : Fin d → ℝ,
        charPolySymbol H E u θ =
          ∑ k ∈ S, c k * Complex.exp (∑ j : Fin d, ((k j : ℤ) : ℂ) * ((u j : ℂ) + Complex.I * (θ j : ℂ)))) := by
  let M : Matrix (Fin b) (Fin b) (AddMonoidAlgebra ℂ (Fin d → ℤ)) :=
    (∑ k ∈ H.support, Matrix.of (fun i j => AddMonoidAlgebra.single k (H k i j))) -
      Matrix.of (fun i j => AddMonoidAlgebra.single (0 : Fin d → ℤ)
        ((E • (1 : Matrix (Fin b) (Fin b) ℂ)) i j))
  let P : (Fin d → ℤ) →₀ ℂ := M.det.coeff
  let S : Finset (Fin d → ℤ) := P.support
  let c : (Fin d → ℤ) → ℂ := fun k => P k
  have hexp : ∀ u θ : Fin d → ℝ,
      charPolySymbol H E u θ = ∑ k ∈ S, c k * eExp k u θ := by
    intro u θ
    let φ : AddMonoidAlgebra ℂ (Fin d → ℤ) →+* ℂ :=
      AddMonoidAlgebra.liftNCRingHom (RingHom.id ℂ) (eExpMonoidHom u θ)
        (fun _ _ => Commute.all _ _)
    have hmap : φ.mapMatrix M = evalSymbolExp H u θ - E • (1 : Matrix (Fin b) (Fin b) ℂ) := by
      ext i j
      simp only [RingHom.mapMatrix_apply, M, Matrix.map_apply, Matrix.sub_apply, Matrix.sum_apply,
        Matrix.of_apply, map_sub, map_sum, φ, AddMonoidAlgebra.liftNCRingHom_single,
        RingHom.id_apply, eExpMonoidHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
        evalSymbolExp, Matrix.smul_apply, smul_eq_mul]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_comm]; rfl
      · have h0 : eExp (0 : Fin d → ℤ) u θ = 1 := by simp [eExp]
        rw [h0, mul_one]
    have hdet : charPolySymbol H E u θ = φ M.det := by
      unfold charPolySymbol
      rw [← hmap, ← φ.map_det M]
    rw [hdet]
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single M.det]
    rw [map_finsuppSum]
    simp only [Finsupp.sum, S, c, P, φ, AddMonoidAlgebra.liftNCRingHom_single,
      RingHom.id_apply, eExpMonoidHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  refine ⟨S, c, ?_, ?_, ?_, ?_⟩
  · intro k hk
    exact Finsupp.mem_support_iff.mp hk
  · intro k hk
    exact Finsupp.notMem_support_iff.mp hk
  · unfold constCoeffCharPoly
    have h0 : (fun θ : Fin d → ℝ => charPolySymbol H E 0 θ) =
        fun θ => ∑ k ∈ S, c k * eExp k 0 θ := by
      ext θ; exact hexp 0 θ
    rw [h0, integral_finsetSum _ (fun k _ => (integrable_eExp_zero k).const_mul (c k))]
    simp_rw [integral_const_mul, integral_eExp_zero]
    by_cases h0S : (0 : Fin d → ℤ) ∈ S
    · rw [Finset.sum_eq_single (0 : Fin d → ℤ)]
      · simp
      · intro k _ hk0; simp [hk0]
      · intro habs; exact (habs h0S).elim
    · rw [Finset.sum_eq_zero]
      · exact Finsupp.notMem_support_iff.mp h0S
      · intro k hk
        have hk0 : k ≠ 0 := fun h => h0S (h ▸ hk)
        simp [hk0]
  · intro u θ
    exact hexp u θ

/-- The constant-term coefficient `E ↦ constCoeffCharPoly H E` vanishes at only finitely many
complex energies `E ∈ ℂ` (since it is a polynomial in `E` with leading term `(-E)^b`). -/
theorem constCoeffCharPoly_zeros_finite {d b : ℕ} (H : Symbol d b) :
    {E : ℂ | constCoeffCharPoly H E = 0}.Finite := by
  let A : (Fin d → ℝ) → Matrix (Fin b) (Fin b) ℂ := fun θ => evalSymbolExp H 0 θ
  have hchar : ∀ (E : ℂ) (θ : Fin d → ℝ),
      charPolySymbol H E 0 θ =
        (-1 : ℂ) ^ b * ∑ m ∈ Finset.range (b + 1), ((A θ).charpoly.coeff m) * E ^ m := by
    intro E θ
    unfold charPolySymbol
    have hsub : A θ - E • (1 : Matrix (Fin b) (Fin b) ℂ) =
        (-1 : ℂ) • (Matrix.scalar (Fin b) E - A θ) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    have hdet : (A θ - E • (1 : Matrix (Fin b) (Fin b) ℂ)).det =
        (-1 : ℂ) ^ b * (A θ).charpoly.eval E := by
      rw [hsub, Matrix.det_smul, Fintype.card_fin, Matrix.eval_charpoly]
    rw [hdet]
    congr 1
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]))]
  have hcoeff_int : ∀ m : ℕ, Integrable (fun θ => (A θ).charpoly.coeff m) (torusProbMeasure d) := by
    intro m
    have h_entry_cont : ∀ i j : Fin b, Continuous (fun θ => A θ i j) := by
      intro i j
      simp only [A, evalSymbolExp, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      fun_prop
    have h_entry_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ (θ : Fin d → ℝ) (i j : Fin b), ‖A θ i j‖ ≤ B := by
      refine ⟨∑ k ∈ H.support, ∑ i : Fin b, ∑ j : Fin b, ‖H k i j‖,
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
          Finset.sum_nonneg (fun _ _ => norm_nonneg _))),
        fun θ i₀ j₀ => ?_⟩
      simp only [A, evalSymbolExp, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      calc ‖∑ k ∈ H.support, eExp k 0 θ * H k i₀ j₀‖
          ≤ ∑ k ∈ H.support, ‖eExp k 0 θ * H k i₀ j₀‖ := norm_sum_le _ _
        _ = ∑ k ∈ H.support, ‖H k i₀ j₀‖ := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [norm_mul, norm_eExp]; simp
        _ ≤ ∑ k ∈ H.support, ∑ i : Fin b, ∑ j : Fin b, ‖H k i j‖ := by
            refine Finset.sum_le_sum fun k _ => ?_
            exact Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun j _ => norm_nonneg _))
              (Finset.mem_univ i₀) |>.trans'
              (Finset.single_le_sum (fun j _ => norm_nonneg _) (Finset.mem_univ j₀))
    rcases h_entry_bdd with ⟨B, hB_nonneg, hB⟩
    have h_poly_eq : ∀ θ : Fin d → ℝ,
        (A θ).charpoly.coeff m =
          ∑ σ : Equiv.Perm (Fin b), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ((∏ i : Fin b, (charmatrix (A θ)) (σ i) i).coeff m) := by
      intro θ
      rw [Matrix.charpoly, Matrix.det_apply', Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    have h_charmat : ∀ (θ : Fin d → ℝ) (i j : Fin b) (r : ℕ),
        (charmatrix (A θ) i j).coeff r =
          (if i = j then if 1 = r then (1 : ℂ) else 0 else 0) -
            (if r = 0 then A θ i j else 0) := by
      intro θ i j r
      simp only [charmatrix, RingHom.mapMatrix_apply, Matrix.sub_apply, Matrix.map_apply,
        Polynomial.coeff_sub, Polynomial.coeff_C]
      by_cases hij : i = j
      · subst hij
        simp [Matrix.diagonal_apply_eq, Polynomial.coeff_X]
      · simp [hij]
    have h_prod_cont_bdd : ∀ (σ : Equiv.Perm (Fin b)) (s : Finset (Fin b)) (n : ℕ),
        Continuous (fun θ => (∏ i ∈ s, charmatrix (A θ) (σ i) i).coeff n) ∧
        ∃ C_s : ℝ, ∀ θ : Fin d → ℝ, ‖(∏ i ∈ s, charmatrix (A θ) (σ i) i).coeff n‖ ≤ C_s := by
      intro σ s
      induction s using Finset.cons_induction with
      | empty =>
        intro n
        simp only [Finset.prod_empty, Polynomial.coeff_one]
        refine ⟨continuous_const, 1, fun _ => ?_⟩
        split_ifs <;> simp
      | cons i₀ s hi₀ ih =>
        intro n
        have h_factor_cont : ∀ r : ℕ, Continuous (fun θ => (charmatrix (A θ) (σ i₀) i₀).coeff r) := by
          intro r
          simp_rw [h_charmat _ (σ i₀) i₀ r]
          refine continuous_const.sub ?_
          by_cases hr0 : r = 0
          · simp only [hr0, ↓reduceIte]; exact h_entry_cont (σ i₀) i₀
          · simp only [hr0, ↓reduceIte]; exact continuous_const
        have h_factor_bdd : ∀ r : ℕ, ∀ θ : Fin d → ℝ, ‖(charmatrix (A θ) (σ i₀) i₀).coeff r‖ ≤ 1 + B := by
          intro r θ
          rw [h_charmat θ (σ i₀) i₀ r]
          refine (norm_sub_le _ _).trans ?_
          have h1 : ‖(if σ i₀ = i₀ then if 1 = r then (1 : ℂ) else 0 else 0)‖ ≤ 1 := by
            split_ifs <;> simp
          have h2 : ‖(if r = 0 then A θ (σ i₀) i₀ else 0)‖ ≤ B := by
            split_ifs
            · exact hB θ (σ i₀) i₀
            · simpa using hB_nonneg
          linarith
        have h_mul : ∀ θ : Fin d → ℝ,
            (∏ i ∈ cons i₀ s hi₀, charmatrix (A θ) (σ i) i).coeff n =
              ∑ p ∈ Finset.antidiagonal n,
                (charmatrix (A θ) (σ i₀) i₀).coeff p.1 *
                  (∏ i ∈ s, charmatrix (A θ) (σ i) i).coeff p.2 := by
          intro θ
          rw [Finset.prod_cons, Polynomial.coeff_mul]
        simp_rw [h_mul]
        refine ⟨continuous_finsetSum _ fun p _ => (h_factor_cont p.1).mul (ih p.2).1, ?_⟩
        choose C_sub hC_sub using fun r => (ih r).2
        refine ⟨∑ p ∈ Finset.antidiagonal n, (1 + B) * C_sub p.2, fun θ => ?_⟩
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
        rw [norm_mul]
        exact mul_le_mul (h_factor_bdd p.1 θ) (hC_sub p.2 θ) (norm_nonneg _) (by linarith)
    have h_cont : Continuous (fun θ => (A θ).charpoly.coeff m) := by
      simp_rw [h_poly_eq]
      exact continuous_finsetSum _ fun σ _ => continuous_const.mul (h_prod_cont_bdd σ Finset.univ m).1
    choose C_σ hC_σ using fun σ => (h_prod_cont_bdd σ Finset.univ m).2
    refine Integrable.of_bound h_cont.aestronglyMeasurable
      (∑ σ : Equiv.Perm (Fin b), C_σ σ) (Eventually.of_forall fun θ => ?_)
    rw [h_poly_eq]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
    rw [norm_mul]
    have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign, one_mul]
    exact hC_σ σ θ
  let p : Polynomial ℂ :=
    ∑ m ∈ Finset.range (b + 1),
      Polynomial.C ((-1 : ℂ) ^ b * ∫ θ, (A θ).charpoly.coeff m ∂(torusProbMeasure d)) *
        Polynomial.X ^ m
  have hp_eval : ∀ E : ℂ, constCoeffCharPoly H E = p.eval E := by
    intro E
    unfold constCoeffCharPoly
    simp_rw [hchar E, Finset.mul_sum]
    rw [integral_finsetSum _ (fun m _ => ((hcoeff_int m).mul_const (E ^ m)).const_mul ((-1 : ℂ) ^ b))]
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_const_mul, integral_mul_const, mul_assoc]
  have hp_ne : p ≠ 0 := by
    intro hp0
    have hcb : p.coeff b = 0 := by simp [hp0]
    have hcb_eq : p.coeff b = (-1 : ℂ) ^ b := by
      simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single b]
      · simp only [↓reduceIte, mul_one]
        have hmonic : ∀ θ : Fin d → ℝ, (A θ).charpoly.coeff b = 1 := by
          intro θ
          have hdeg : (A θ).charpoly.natDegree = b := by
            rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
          have hlead := (Matrix.charpoly_monic (A θ)).coeff_natDegree
          rwa [hdeg] at hlead
        simp_rw [hmonic, integral_const]
        simp
      · intro m _ hmb
        simp [Ne.symm hmb]
      · intro hmem
        exact (hmem (Finset.mem_range.mpr (Nat.lt_succ_self b))).elim
    rw [hcb_eq] at hcb
    exact pow_ne_zero b (neg_ne_zero.mpr one_ne_zero) hcb
  refine Set.Finite.subset p.roots.toFinset.finite_toSet ?_
  intro E hE
  change constCoeffCharPoly H E = 0 at hE
  rw [hp_eval] at hE
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne]
  exact hE

/-! ## 3. Separating Integer Direction and Uniform Polynomial Sublevel Tail Bound -/

private lemma base_digit_zero : ∀ {d : ℕ} (B : ℤ), 1 ≤ B → ∀ (a : Fin d → ℤ),
    (∀ j : Fin d, |a j| < B) →
    (∑ j : Fin d, a j * B ^ (j : ℕ) = 0) →
    ∀ j : Fin d, a j = 0
  | 0, _, _, _, _, _, j => Fin.elim0 j
  | d + 1, B, hB, a, ha, hsum, j => by
    rw [Fin.sum_univ_succ] at hsum
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ'] at hsum
    have hsum' : a 0 + B * (∑ i : Fin d, a i.succ * B ^ (i : ℕ)) = 0 := by
      rw [Finset.mul_sum]
      convert hsum using 2
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hdvd : B ∣ a 0 := ⟨-(∑ i : Fin d, a i.succ * B ^ (i : ℕ)), by linarith⟩
    have ha0 : a 0 = 0 := Int.eq_zero_of_abs_lt_dvd hdvd (ha 0)
    have hB_ne : B ≠ 0 := by omega
    have htail : ∑ i : Fin d, a i.succ * B ^ (i : ℕ) = 0 := by
      rw [ha0, zero_add, mul_eq_zero] at hsum'
      exact hsum'.resolve_left hB_ne
    have ih := base_digit_zero B hB (fun i => a i.succ) (fun i => ha i.succ) htail
    refine Fin.cases ha0 ih j

private lemma exists_separating_int_vec {d : ℕ} (S : Finset (Fin d → ℤ)) :
    ∃ v : Fin d → ℤ, Set.InjOn (fun k => ∑ j : Fin d, k j * v j) (S : Set (Fin d → ℤ)) := by
  let M : ℕ := S.sup (fun k => Finset.univ.sup (fun j : Fin d => (k j).natAbs))
  let B : ℤ := 2 * (M : ℤ) + 1
  have hB : 1 ≤ B := by omega
  refine ⟨fun j => B ^ (j : ℕ), fun k₁ hk₁ k₂ hk₂ h_eq => ?_⟩
  have hbound : ∀ k ∈ S, ∀ j : Fin d, |k j| ≤ (M : ℤ) := by
    intro k hk j
    have h1 : (k j).natAbs ≤ Finset.univ.sup (fun i : Fin d => (k i).natAbs) :=
      Finset.le_sup (f := fun i : Fin d => (k i).natAbs) (Finset.mem_univ j)
    have h2 : Finset.univ.sup (fun i : Fin d => (k i).natAbs) ≤ M :=
      Finset.le_sup (f := fun k' : Fin d → ℤ => Finset.univ.sup (fun i : Fin d => (k' i).natAbs)) hk
    have h3 : ((k j).natAbs : ℤ) ≤ (M : ℤ) := Int.ofNat_le.mpr (h1.trans h2)
    rwa [Int.natCast_natAbs] at h3
  have hdiff_lt : ∀ j : Fin d, |k₁ j - k₂ j| < B := by
    intro j
    have h1 := hbound k₁ hk₁ j
    have h2 := hbound k₂ hk₂ j
    have htri : |k₁ j - k₂ j| ≤ |k₁ j| + |k₂ j| := abs_sub (k₁ j) (k₂ j)
    dsimp [B]
    linarith
  have hsum0 : ∑ j : Fin d, (k₁ j - k₂ j) * B ^ (j : ℕ) = 0 := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h_eq
  have hzero := base_digit_zero B hB (fun j => k₁ j - k₂ j) hdiff_lt hsum0
  ext j
  linarith [hzero j]

private lemma chord_lower_bound {x : ℝ} (hx : |x| ≤ Real.pi) :
    (2 / Real.pi) * |x| ≤ ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ := by
  have hexp : Complex.exp (Complex.I * (x : ℂ)) - 1 =
      ((Real.cos x - 1 : ℝ) : ℂ) + ((Real.sin x : ℝ) : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
    push_cast
    ring
  have hsq : ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ^ 2 = 2 - 2 * Real.cos x := by
    rw [hexp, Complex.sq_norm, Complex.normSq_add_mul_I]
    have hcs := Real.cos_sq_add_sin_sq x
    nlinarith
  have hcos := Real.cos_le_one_sub_mul_cos_sq hx
  have hsq_le : ((2 / Real.pi) * |x|) ^ 2 ≤ ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ^ 2 := by
    rw [hsq, mul_pow, sq_abs]
    have hpi : (2 / Real.pi) ^ 2 * x ^ 2 = 2 * (2 / Real.pi ^ 2 * x ^ 2) := by ring
    rw [hpi]
    linarith
  have hnonneg : 0 ≤ (2 / Real.pi) * |x| := by positivity
  nlinarith [norm_nonneg (Complex.exp (Complex.I * (x : ℂ)) - 1)]

private lemma torusOneMeasure_exp_sub_one_lt {ε : ℝ} (hε : 0 < ε) :
    torusOneMeasure {t : ℝ | ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ < ε} ≤
      ENNReal.ofReal (ε / 2) := by
  let S : Set ℝ := {t : ℝ | ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ < ε}
  let r : ℝ := Real.pi / 2 * ε
  have hr : 0 < r := by positivity
  have hsub : S ∩ Set.Ioc (0 : ℝ) (2 * Real.pi) ⊆
      Set.Ioc (0 : ℝ) r ∪ Set.Ioc (2 * Real.pi - r) (2 * Real.pi) := by
    intro t ⟨htS, ht0, ht2pi⟩
    change ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ < ε at htS
    by_cases htpi : t ≤ Real.pi
    · left
      have habs : |t| = t := abs_of_pos ht0
      have h1 : (2 / Real.pi) * t < ε := by
        have hc := chord_lower_bound (x := t) (by rw [habs]; exact htpi)
        rw [habs] at hc
        exact hc.trans_lt htS
      have h2 : t < r := by
        dsimp [r]
        have hpi_pos : 0 < Real.pi := Real.pi_pos
        calc t = (Real.pi / 2) * ((2 / Real.pi) * t) := by field_simp
          _ < (Real.pi / 2) * ε := mul_lt_mul_of_pos_left h1 (by positivity)
      exact ⟨ht0, h2.le⟩
    · right
      have htpi' : Real.pi < t := lt_of_not_ge htpi
      let x : ℝ := t - 2 * Real.pi
      have hx_abs : |x| = 2 * Real.pi - t := by
        dsimp [x]
        rw [abs_of_nonpos (by linarith)]
        ring
      have hx_le : |x| ≤ Real.pi := by rw [hx_abs]; linarith
      have hexp_eq : Complex.exp (Complex.I * (x : ℂ)) = Complex.exp (Complex.I * (t : ℂ)) := by
        dsimp [x]
        push_cast
        have hsplit : Complex.I * ((t : ℂ) - 2 * (Real.pi : ℂ)) =
            Complex.I * (t : ℂ) + ((-1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          push_cast; ring
        rw [hsplit, Complex.exp_add, exp_int_mul_two_pi_I (-1), mul_one]
      have h1 : (2 / Real.pi) * (2 * Real.pi - t) < ε := by
        have hc := chord_lower_bound hx_le
        rw [hx_abs, hexp_eq] at hc
        exact hc.trans_lt htS
      have h2 : 2 * Real.pi - t < r := by
        dsimp [r]
        have hpi_pos : 0 < Real.pi := Real.pi_pos
        calc 2 * Real.pi - t = (Real.pi / 2) * ((2 / Real.pi) * (2 * Real.pi - t)) := by field_simp
          _ < (Real.pi / 2) * ε := mul_lt_mul_of_pos_left h1 (by positivity)
      exact ⟨by linarith, ht2pi⟩
  simp only [torusOneMeasure, Measure.smul_apply, smul_eq_mul]
  rw [Measure.restrict_apply' measurableSet_Ioc]
  calc ENNReal.ofReal (2 * Real.pi)⁻¹ * volume (S ∩ Set.Ioc 0 (2 * Real.pi))
      ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ *
          volume (Set.Ioc 0 r ∪ Set.Ioc (2 * Real.pi - r) (2 * Real.pi)) := by
        gcongr
    _ ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ *
          (volume (Set.Ioc 0 r) + volume (Set.Ioc (2 * Real.pi - r) (2 * Real.pi))) := by
        gcongr
        exact measure_union_le _ _
    _ = ENNReal.ofReal (2 * Real.pi)⁻¹ * (ENNReal.ofReal r + ENNReal.ofReal r) := by
        rw [Real.volume_Ioc, Real.volume_Ioc, sub_zero]
        have hsub_r : 2 * Real.pi - (2 * Real.pi - r) = r := by ring
        rw [hsub_r]
    _ = ENNReal.ofReal (ε / 2) := by
        rw [← ENNReal.ofReal_add hr.le hr.le,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le)]
        congr 1
        dsimp [r]
        have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp
        ring

private lemma torusOneMeasure_exp_sub_lt (z : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    torusOneMeasure {t : ℝ | ‖Complex.exp (Complex.I * (t : ℂ)) - z‖ < δ} ≤
      ENNReal.ofReal δ := by
  by_cases hne : ∃ t₀ : ℝ, ‖Complex.exp (Complex.I * (t₀ : ℂ)) - z‖ < δ
  · rcases hne with ⟨t₀, ht₀⟩
    let U : Set ℝ := {u : ℝ | ‖Complex.exp (Complex.I * (u : ℂ)) - 1‖ < 2 * δ}
    have hU_meas : MeasurableSet U :=
      isOpen_lt (by fun_prop) continuous_const |>.measurableSet
    have hsub : {t : ℝ | ‖Complex.exp (Complex.I * (t : ℂ)) - z‖ < δ} ⊆
        (wrap2Pi (-t₀)) ⁻¹' U := by
      intro t ht
      change ‖Complex.exp (Complex.I * (t : ℂ)) - z‖ < δ at ht
      change ‖Complex.exp (Complex.I * (wrap2Pi (-t₀) t : ℂ)) - 1‖ < 2 * δ
      rcases wrap2Pi_sub_add (-t₀) t with ⟨m, hm⟩
      have hexp_wrap : Complex.exp (Complex.I * (wrap2Pi (-t₀) t : ℂ)) =
          Complex.exp (Complex.I * ((t - t₀ : ℝ) : ℂ)) := by
        rw [hm]
        push_cast
        have hsplit : Complex.I * ((t : ℂ) + -(t₀ : ℂ) + (m : ℂ) * (2 * (Real.pi : ℂ))) =
            Complex.I * ((t : ℂ) - (t₀ : ℂ)) + (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          ring
        rw [hsplit, Complex.exp_add, exp_int_mul_two_pi_I m, mul_one]
      rw [hexp_wrap]
      have hnorm1 : ‖Complex.exp (Complex.I * (t₀ : ℂ))‖ = 1 := by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      have hmul : ‖Complex.exp (Complex.I * ((t - t₀ : ℝ) : ℂ)) - 1‖ =
          ‖Complex.exp (Complex.I * (t : ℂ)) - Complex.exp (Complex.I * (t₀ : ℂ))‖ := by
        calc ‖Complex.exp (Complex.I * ((t - t₀ : ℝ) : ℂ)) - 1‖
            = ‖Complex.exp (Complex.I * (t₀ : ℂ))‖ *
                ‖Complex.exp (Complex.I * ((t - t₀ : ℝ) : ℂ)) - 1‖ := by
              rw [hnorm1, one_mul]
          _ = ‖Complex.exp (Complex.I * (t₀ : ℂ)) *
                (Complex.exp (Complex.I * ((t - t₀ : ℝ) : ℂ)) - 1)‖ := (norm_mul _ _).symm
          _ = ‖Complex.exp (Complex.I * (t : ℂ)) - Complex.exp (Complex.I * (t₀ : ℂ))‖ := by
              congr 1
              rw [mul_sub, mul_one, ← Complex.exp_add]
              congr 1
              push_cast
              ring_nf
      rw [hmul]
      have hsub_eq : Complex.exp (Complex.I * (t : ℂ)) - Complex.exp (Complex.I * (t₀ : ℂ)) =
          (Complex.exp (Complex.I * (t : ℂ)) - z) -
            (Complex.exp (Complex.I * (t₀ : ℂ)) - z) := by ring
      calc ‖Complex.exp (Complex.I * (t : ℂ)) - Complex.exp (Complex.I * (t₀ : ℂ))‖
          = ‖(Complex.exp (Complex.I * (t : ℂ)) - z) -
              (Complex.exp (Complex.I * (t₀ : ℂ)) - z)‖ := by rw [hsub_eq]
        _ ≤ ‖Complex.exp (Complex.I * (t : ℂ)) - z‖ +
              ‖Complex.exp (Complex.I * (t₀ : ℂ)) - z‖ := norm_sub_le _ _
        _ < δ + δ := add_lt_add ht ht₀
        _ = 2 * δ := by ring
    calc torusOneMeasure {t : ℝ | ‖Complex.exp (Complex.I * (t : ℂ)) - z‖ < δ}
        ≤ torusOneMeasure ((wrap2Pi (-t₀)) ⁻¹' U) := measure_mono hsub
      _ = torusOneMeasure U := (measurePreserving_wrap2Pi (-t₀)).measure_preimage hU_meas.nullMeasurableSet
      _ ≤ ENNReal.ofReal ((2 * δ) / 2) := torusOneMeasure_exp_sub_one_lt (by positivity)
      _ = ENNReal.ofReal δ := by ring_nf
  · have hempty : {t : ℝ | ‖Complex.exp (Complex.I * (t : ℂ)) - z‖ < δ} = ∅ := by
      ext t
      exact ⟨fun h => hne ⟨t, h⟩, False.elim⟩
    rw [hempty, measure_empty]
    exact zero_le

private lemma torusOneMeasure_root_factor_lt (ζ : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    torusOneMeasure {t : ℝ | ‖Complex.exp (Complex.I * (t : ℂ)) - ζ‖ / max (1 : ℝ) ‖ζ‖ < δ} ≤
      ENNReal.ofReal δ := by
  by_cases hζ : ‖ζ‖ ≤ 1
  · have hmax : max (1 : ℝ) ‖ζ‖ = 1 := max_eq_left hζ
    simp_rw [hmax, div_one]
    exact torusOneMeasure_exp_sub_lt ζ hδ
  · have hζ' : 1 < ‖ζ‖ := lt_of_not_ge hζ
    have hmax : max (1 : ℝ) ‖ζ‖ = ‖ζ‖ := max_eq_right hζ'.le
    have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hconj_ne : (starRingEnd ℂ) ζ ≠ 0 := star_ne_zero.mpr hζ_ne
    have heq : ∀ t : ℝ,
        ‖Complex.exp (Complex.I * (t : ℂ)) - ζ‖ / ‖ζ‖ =
          ‖Complex.exp (Complex.I * (t : ℂ)) - ((starRingEnd ℂ) ζ)⁻¹‖ := by
      intro t
      set w := Complex.exp (Complex.I * (t : ℂ))
      have hw_norm : ‖w‖ = 1 := by
        dsimp [w]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      have hw_mul_conj : w * (starRingEnd ℂ) w = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw_norm, one_pow, Complex.ofReal_one]
      have hid : (starRingEnd ℂ) w * (starRingEnd ℂ) ζ * (w - ((starRingEnd ℂ) ζ)⁻¹) =
          (starRingEnd ℂ) (ζ - w) := by
        calc (starRingEnd ℂ) w * (starRingEnd ℂ) ζ * (w - ((starRingEnd ℂ) ζ)⁻¹)
            = (w * (starRingEnd ℂ) w) * (starRingEnd ℂ) ζ -
                (starRingEnd ℂ) w * ((starRingEnd ℂ) ζ * ((starRingEnd ℂ) ζ)⁻¹) := by ring
          _ = 1 * (starRingEnd ℂ) ζ - (starRingEnd ℂ) w * 1 := by
              rw [hw_mul_conj, mul_inv_cancel₀ hconj_ne]
          _ = (starRingEnd ℂ) (ζ - w) := by simp [map_sub]
      have hnorm_id : ‖ζ‖ * ‖w - ((starRingEnd ℂ) ζ)⁻¹‖ = ‖w - ζ‖ := by
        have h1 := congrArg (‖·‖) hid
        simp only [norm_mul, Complex.norm_conj, hw_norm, one_mul, norm_sub_rev ζ w] at h1
        exact h1
      rw [← hnorm_id, mul_div_cancel_left₀ _ (by linarith)]
    simp_rw [hmax, heq]
    exact torusOneMeasure_exp_sub_lt ((starRingEnd ℂ) ζ)⁻¹ hδ

private lemma poly_unit_circle_sublevel_bound {q : ℕ} (hq : 1 ≤ q) (p : Polynomial ℂ)
    (hdeg : p.natDegree = q) {cMin : ℝ} (hcMin : 0 < cMin)
    (hcoeff : ∃ r : ℕ, cMin ≤ ‖p.coeff r‖) {s : ℝ} (hs : 0 < s) :
    torusOneMeasure {t : ℝ | ‖p.eval (Complex.exp (Complex.I * (t : ℂ)))‖ < s} ≤
      ENNReal.ofReal ((q : ℝ) * ((2 : ℝ)⁻¹ ^ q * cMin)⁻¹ ^ ((1 : ℝ) / (q : ℝ)) *
        s ^ ((1 : ℝ) / (q : ℝ))) := by
  have hp_ne : p ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at hdeg; omega
  have hsplits : p.Splits := IsAlgClosed.splits p
  have hcard : p.roots.card = q := by
    rw [← hsplits.natDegree_eq_card_roots, hdeg]
  obtain ⟨l, hl⟩ := Quotient.exists_rep p.roots
  have hl_eq : (l : Multiset ℂ) = p.roots := hl
  have hl_len : l.length = q := by
    rw [← Multiset.coe_card, hl_eq, hcard]
  let ζ : Fin q → ℂ := fun j => l.get (j.cast hl_len.symm)
  have h_ofFn : List.ofFn ζ = l := by
    apply List.ext_getElem
    · simp [hl_len]
    · intro i h1 h2
      simp [ζ]
  have hp_fac : p = Polynomial.C p.leadingCoeff *
      ∏ j : Fin q, (Polynomial.X - Polynomial.C (ζ j)) := by
    conv_lhs => rw [hsplits.eq_prod_roots, ← hl_eq, ← h_ofFn]
    congr 1
    simp only [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
    rfl
  rcases hcoeff with ⟨r, hr⟩
  have hroot_bd : (2 : ℝ)⁻¹ ^ q * cMin ≤
      ‖p.leadingCoeff‖ * ∏ j : Fin q, max (1 : ℝ) ‖ζ j‖ := by
    have h2 := AmoebaRonkin.ronkin_convex_lipschitz_and_poly_root_bound.2 q r p.leadingCoeff ζ
    dsimp only at h2
    rw [← hp_fac] at h2
    have hpos : 0 ≤ (2 : ℝ)⁻¹ ^ q := by positivity
    exact (mul_le_mul_of_nonneg_left hr hpos).trans h2
  let A₀ : ℝ := (2 : ℝ)⁻¹ ^ q * cMin
  have hA₀ : 0 < A₀ := by positivity
  let β : ℝ := (1 : ℝ) / (q : ℝ)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  let δ : ℝ := (s / A₀) ^ β
  have hδ : 0 < δ := Real.rpow_pos_of_pos (div_pos hs hA₀) β
  have hδ_pow : δ ^ q = s / A₀ := by
    dsimp [δ, β]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hs.le hA₀.le),
      one_div_mul_cancel hq_pos.ne', Real.rpow_one]
  have hsub : {t : ℝ | ‖p.eval (Complex.exp (Complex.I * (t : ℂ)))‖ < s} ⊆
      ⋃ j ∈ (Finset.univ : Finset (Fin q)),
        {t : ℝ | ‖Complex.exp (Complex.I * (t : ℂ)) - ζ j‖ / max (1 : ℝ) ‖ζ j‖ < δ} := by
    intro t ht
    change ‖p.eval (Complex.exp (Complex.I * (t : ℂ)))‖ < s at ht
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_const]
    by_contra h_none
    have h_all : ∀ j : Fin q, δ ≤ ‖Complex.exp (Complex.I * (t : ℂ)) - ζ j‖ / max (1 : ℝ) ‖ζ j‖ :=
      fun j => le_of_not_gt (fun hlt => h_none ⟨j, hlt⟩)
    set w := Complex.exp (Complex.I * (t : ℂ))
    have heval_prod : (∏ j : Fin q, (Polynomial.X - Polynomial.C (ζ j))).eval w =
        ∏ j : Fin q, (w - ζ j) := by
      rw [Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp
    have heval_norm : ‖p.eval w‖ =
        (‖p.leadingCoeff‖ * ∏ j : Fin q, max (1 : ℝ) ‖ζ j‖) *
          ∏ j : Fin q, (‖w - ζ j‖ / max (1 : ℝ) ‖ζ j‖) := by
      conv_lhs => rw [hp_fac]
      rw [Polynomial.eval_mul, Polynomial.eval_C, heval_prod, norm_mul, norm_prod,
        mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      have hm_pos : 0 < max (1 : ℝ) ‖ζ j‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      rw [mul_div_cancel₀ _ hm_pos.ne']
    have hprod_ge : δ ^ q ≤ ∏ j : Fin q, (‖w - ζ j‖ / max (1 : ℝ) ‖ζ j‖) := by
      have hcard_fin : ((Finset.univ : Finset (Fin q)).card : ℕ) = q := Finset.card_fin q
      calc δ ^ q = ∏ _j : Fin q, δ := by simp [Finset.prod_const, hcard_fin]
        _ ≤ ∏ j : Fin q, (‖w - ζ j‖ / max (1 : ℝ) ‖ζ j‖) :=
            Finset.prod_le_prod₀ (fun _ _ => hδ.le) (fun j _ => h_all j)
    have hge_s : s ≤ ‖p.eval w‖ := by
      calc s = A₀ * (s / A₀) := (mul_div_cancel₀ s hA₀.ne').symm
        _ = A₀ * δ ^ q := by rw [hδ_pow]
        _ ≤ (‖p.leadingCoeff‖ * ∏ j : Fin q, max (1 : ℝ) ‖ζ j‖) *
              ∏ j : Fin q, (‖w - ζ j‖ / max (1 : ℝ) ‖ζ j‖) :=
            mul_le_mul hroot_bd hprod_ge (by positivity) (by positivity)
        _ = ‖p.eval w‖ := heval_norm.symm
    linarith
  calc torusOneMeasure {t : ℝ | ‖p.eval (Complex.exp (Complex.I * (t : ℂ)))‖ < s}
      ≤ torusOneMeasure (⋃ j ∈ (Finset.univ : Finset (Fin q)),
          {t : ℝ | ‖Complex.exp (Complex.I * (t : ℂ)) - ζ j‖ / max (1 : ℝ) ‖ζ j‖ < δ}) :=
        measure_mono hsub
    _ ≤ ∑ j : Fin q,
          torusOneMeasure {t : ℝ | ‖Complex.exp (Complex.I * (t : ℂ)) - ζ j‖ / max (1 : ℝ) ‖ζ j‖ < δ} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _j : Fin q, ENNReal.ofReal δ :=
        Finset.sum_le_sum (fun j _ => torusOneMeasure_root_factor_lt (ζ j) hδ)
    _ = ENNReal.ofReal ((q : ℝ) * A₀⁻¹ ^ β * s ^ β) := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg q)]
        congr 1
        dsimp [δ]
        rw [div_eq_mul_inv, Real.mul_rpow hs.le (inv_nonneg.mpr hA₀.le)]
        ring

private lemma uniform_sublevel_tail_bound {d b : ℕ} (H : Symbol d b) (E : ℂ)
    (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (hS : S.Nonempty) (hc_ne : ∀ k ∈ S, c k ≠ 0)
    (hexp : ∀ u θ : Fin d → ℝ,
      charPolySymbol H E u θ = ∑ k ∈ S, c k * eExp k u θ)
    (hzero : (0 : Fin d → ℝ) ∈ convexHull ℝ ((S.image siteToReal : Finset (Fin d → ℝ)) : Set (Fin d → ℝ))) :
    ∃ (C β : ℝ), 0 < C ∧ 0 < β ∧
      ∀ (u : Fin d → ℝ) (s : ℝ), 0 < s → s ≤ 1 →
        torusProbMeasure d {θ : Fin d → ℝ | ‖charPolySymbol H E u θ‖ < s} ≤
          ENNReal.ofReal (C * s ^ β) := by
  let cMin : ℝ := S.inf' hS (fun k => ‖c k‖)
  have hcMin_pos : 0 < cMin :=
    (Finset.lt_inf'_iff hS).mpr (fun k hk => norm_pos_iff.mpr (hc_ne k hk))
  have hcMin_le : ∀ k ∈ S, cMin ≤ ‖c k‖ := fun k hk => Finset.inf'_le _ hk
  let S_real : Finset (Fin d → ℝ) := S.image siteToReal
  have hS_real : S_real.Nonempty := hS.image siteToReal
  have hdom : ∀ u : Fin d → ℝ, ∃ k_u ∈ S, 0 ≤ euclidDot (siteToReal k_u) u := by
    intro u
    obtain ⟨k', hk', hdot⟩ :=
      (AmoebaRonkin.convex_hull_zero_separation_dichotomy S_real hS_real).1 hzero u
    rcases Finset.mem_image.mp hk' with ⟨k_u, hk_u, rfl⟩
    exact ⟨k_u, hk_u, hdot⟩
  obtain ⟨v, hv_inj⟩ := exists_separating_int_vec S
  let m : (Fin d → ℤ) → ℤ := fun k => ∑ j : Fin d, k j * v j
  let m_min : ℤ := S.inf' hS m
  let m_max : ℤ := S.sup' hS m
  let q : ℕ := (m_max - m_min).toNat
  have hm_ge : ∀ k ∈ S, m_min ≤ m k := fun k hk => Finset.inf'_le m hk
  have hm_le : ∀ k ∈ S, m k ≤ m_max := fun k hk => Finset.le_sup' m hk
  have hdeg_inj : ∀ k₁ ∈ S, ∀ k₂ ∈ S,
      (m k₁ - m_min).toNat = (m k₂ - m_min).toNat → k₁ = k₂ := by
    intro k₁ hk₁ k₂ hk₂ heq
    have h1 : ((m k₁ - m_min).toNat : ℤ) = m k₁ - m_min :=
      Int.toNat_of_nonneg (sub_nonneg.mpr (hm_ge k₁ hk₁))
    have h2 : ((m k₂ - m_min).toNat : ℤ) = m k₂ - m_min :=
      Int.toNat_of_nonneg (sub_nonneg.mpr (hm_ge k₂ hk₂))
    have hm_eq : m k₁ = m k₂ := by
      have hcast : ((m k₁ - m_min).toNat : ℤ) = ((m k₂ - m_min).toNat : ℤ) :=
        congrArg Int.ofNat heq
      linarith
    exact hv_inj hk₁ hk₂ hm_eq
  by_cases hq0 : q = 0
  · refine ⟨max 1 (cMin⁻¹), 1, by positivity, zero_lt_one, fun u s hs _hs1 => ?_⟩
    obtain ⟨k_u, hk_u, hdot_u⟩ := hdom u
    have hS_eq : ∀ k ∈ S, k = k_u := by
      intro k hk
      apply hdeg_inj k hk k_u hk_u
      have hle1 : (m k - m_min).toNat ≤ q :=
        Int.toNat_le_toNat (sub_le_sub_right (hm_le k hk) m_min)
      have hle2 : (m k_u - m_min).toNat ≤ q :=
        Int.toNat_le_toNat (sub_le_sub_right (hm_le k_u hk_u) m_min)
      omega
    have hnorm_ge : ∀ θ : Fin d → ℝ, cMin ≤ ‖charPolySymbol H E u θ‖ := by
      intro θ
      rw [hexp u θ, Finset.sum_eq_single k_u
        (fun k hk hne => (hne (hS_eq k hk)).elim)
        (fun habs => (habs hk_u).elim), norm_mul, norm_eExp]
      have hexp_ge : (1 : ℝ) ≤ Real.exp (∑ j : Fin d, (k_u j : ℝ) * u j) :=
        Real.one_le_exp hdot_u
      calc cMin = cMin * 1 := (mul_one cMin).symm
        _ ≤ ‖c k_u‖ * Real.exp (∑ j : Fin d, (k_u j : ℝ) * u j) :=
            mul_le_mul (hcMin_le k_u hk_u) hexp_ge zero_le_one (norm_nonneg _)
    rw [Real.rpow_one]
    by_cases hsc : s ≤ cMin
    · have hempty : {θ : Fin d → ℝ | ‖charPolySymbol H E u θ‖ < s} = ∅ := by
        ext θ
        exact ⟨fun h => not_le_of_gt h (hsc.trans (hnorm_ge θ)), False.elim⟩
      rw [hempty, measure_empty]
      exact zero_le
    · have hsc' : cMin < s := lt_of_not_ge hsc
      have h1 : (1 : ℝ) ≤ max 1 (cMin⁻¹) * s := by
        calc (1 : ℝ) = cMin⁻¹ * cMin := (inv_mul_cancel₀ hcMin_pos.ne').symm
          _ ≤ max 1 (cMin⁻¹) * s :=
              mul_le_mul (le_max_right _ _) hsc'.le hcMin_pos.le (by positivity)
      calc torusProbMeasure d {θ : Fin d → ℝ | ‖charPolySymbol H E u θ‖ < s}
          ≤ torusProbMeasure d Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
        _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ ENNReal.ofReal (max 1 (cMin⁻¹) * s) := ENNReal.ofReal_le_ofReal h1
  · have hq_pos : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
    let β : ℝ := (1 : ℝ) / (q : ℝ)
    let C : ℝ := (q : ℝ) * ((2 : ℝ)⁻¹ ^ q * cMin)⁻¹ ^ β
    have hβ_pos : 0 < β := by positivity
    have hC_pos : 0 < C := by
      dsimp [C]
      exact mul_pos (Nat.cast_pos.mpr (by omega))
        (Real.rpow_pos_of_pos (inv_pos.mpr (by positivity)) β)
    refine ⟨C, β, hC_pos, hβ_pos, fun u s hs _hs1 => ?_⟩
    obtain ⟨k_u, hk_u, hdot_u⟩ := hdom u
    obtain ⟨k_max, hk_max, hm_kmax⟩ := S.exists_mem_eq_sup' hS m
    have h1D : ∀ θ₀ : Fin d → ℝ,
        torusOneMeasure {t : ℝ | ‖charPolySymbol H E u (θ₀ + t • siteToReal v)‖ < s} ≤
          ENNReal.ofReal (C * s ^ β) := by
      intro θ₀
      let p : Polynomial ℂ :=
        ∑ k ∈ S, Polynomial.C (c k * eExp k u θ₀) * Polynomial.X ^ ((m k - m_min).toNat)
      have hp_coeff : ∀ k₀ ∈ S, p.coeff ((m k₀ - m_min).toNat) = c k₀ * eExp k₀ u θ₀ := by
        intro k₀ hk₀
        simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [Finset.sum_eq_single k₀]
        · simp
        · intro k hk hne
          have hdeg_ne : (m k - m_min).toNat ≠ (m k₀ - m_min).toNat :=
            fun h => hne (hdeg_inj k hk k₀ hk₀ h)
          simp [Ne.symm hdeg_ne]
        · intro habs; exact (habs hk₀).elim
      have hp_deg : p.natDegree = q := by
        apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
        · refine Polynomial.natDegree_sum_le_of_forall_le S _ fun k hk => ?_
          refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
          exact Int.toNat_le_toNat (sub_le_sub_right (hm_le k hk) m_min)
        · have hq_eq : (m k_max - m_min).toNat = q := by
            dsimp [q, m_max]; rw [hm_kmax]
          rw [← hq_eq, hp_coeff k_max hk_max]
          exact mul_ne_zero (hc_ne k_max hk_max) (Complex.exp_ne_zero _)
      have hp_cMin : ∃ r : ℕ, cMin ≤ ‖p.coeff r‖ := by
        refine ⟨(m k_u - m_min).toNat, ?_⟩
        rw [hp_coeff k_u hk_u, norm_mul, norm_eExp]
        have hexp_ge : (1 : ℝ) ≤ Real.exp (∑ j : Fin d, (k_u j : ℝ) * u j) :=
          Real.one_le_exp hdot_u
        calc cMin = cMin * 1 := (mul_one cMin).symm
          _ ≤ ‖c k_u‖ * Real.exp (∑ j : Fin d, (k_u j : ℝ) * u j) :=
              mul_le_mul (hcMin_le k_u hk_u) hexp_ge zero_le_one (norm_nonneg _)
      have hp_eval_norm : ∀ t : ℝ,
          ‖charPolySymbol H E u (θ₀ + t • siteToReal v)‖ =
            ‖p.eval (Complex.exp (Complex.I * (t : ℂ)))‖ := by
        intro t
        have hid : Complex.exp (Complex.I * (t : ℂ) * (m_min : ℂ)) *
            p.eval (Complex.exp (Complex.I * (t : ℂ))) =
            charPolySymbol H E u (θ₀ + t • siteToReal v) := by
          rw [hexp]
          simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [← Complex.exp_nat_mul]
          have htoNat : (((m k - m_min).toNat : ℕ) : ℂ) = (m k : ℂ) - (m_min : ℂ) := by
            have h1 : (((m k - m_min).toNat : ℕ) : ℤ) = m k - m_min :=
              Int.toNat_of_nonneg (sub_nonneg.mpr (hm_ge k hk))
            exact_mod_cast h1
          rw [htoNat]
          have h_rearrange :
              Complex.exp (Complex.I * (t : ℂ) * (m_min : ℂ)) *
                (c k * eExp k u θ₀ * Complex.exp (((m k : ℂ) - (m_min : ℂ)) * (Complex.I * (t : ℂ)))) =
              c k * (eExp k u θ₀ * Complex.exp (Complex.I * (t : ℂ) * (m k : ℂ))) := by
            calc Complex.exp (Complex.I * (t : ℂ) * (m_min : ℂ)) *
                  (c k * eExp k u θ₀ * Complex.exp (((m k : ℂ) - (m_min : ℂ)) * (Complex.I * (t : ℂ))))
                = c k * (eExp k u θ₀ * (Complex.exp (Complex.I * (t : ℂ) * (m_min : ℂ)) *
                    Complex.exp (((m k : ℂ) - (m_min : ℂ)) * (Complex.I * (t : ℂ))))) := by ring
              _ = c k * (eExp k u θ₀ * Complex.exp (Complex.I * (t : ℂ) * (m k : ℂ))) := by
                  rw [← Complex.exp_add]
                  congr 3
                  ring
          rw [h_rearrange]
          congr 1
          unfold eExp
          rw [← Complex.exp_add]
          congr 1
          have hm_cast : (m k : ℂ) = ∑ j : Fin d, ((k j : ℤ) : ℂ) * ((v j : ℤ) : ℂ) := by
            dsimp [m]; push_cast; rfl
          rw [hm_cast, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [siteToReal, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add,
            Complex.ofReal_mul, Complex.ofReal_intCast]
          ring
        have hnorm1 : ‖Complex.exp (Complex.I * (t : ℂ) * (m_min : ℂ))‖ = 1 := by
          have hrw : Complex.I * (t : ℂ) * (m_min : ℂ) = (((t * (m_min : ℝ) : ℝ) : ℂ) * Complex.I) := by
            push_cast; ring
          rw [hrw, Complex.norm_exp_ofReal_mul_I]
        have h1 := congrArg (‖·‖) hid
        rw [norm_mul, hnorm1, one_mul] at h1
        exact h1.symm
      simp_rw [hp_eval_norm]
      exact poly_unit_circle_sublevel_bound hq_pos p hp_deg hcMin_pos hp_cMin hs
    let A_set : Set (Fin d → ℝ) := {θ : Fin d → ℝ | ‖charPolySymbol H E u θ‖ < s}
    have hcont_char : Continuous (fun θ : Fin d → ℝ => charPolySymbol H E u θ) := by
      have h_eq : (fun θ : Fin d → ℝ => charPolySymbol H E u θ) =
          fun θ => ∑ k ∈ S, c k * eExp k u θ := funext (hexp u)
      rw [h_eq]
      unfold eExp
      fun_prop
    have hA_meas : MeasurableSet A_set :=
      isOpen_lt hcont_char.norm continuous_const |>.measurableSet
    let F : ℝ → (Fin d → ℝ) → ℝ≥0∞ :=
      fun t θ => A_set.indicator (1 : (Fin d → ℝ) → ℝ≥0∞) (θ + t • siteToReal v)
    have hF_meas : Measurable (Function.uncurry F) := by
      have hadd_cont : Continuous (fun p : ℝ × (Fin d → ℝ) => p.2 + p.1 • siteToReal v) := by
        fun_prop
      exact (measurable_const.indicator hA_meas).comp hadd_cont.measurable
    have hswap := lintegral_lintegral_swap (μ := torusOneMeasure) (ν := torusProbMeasure d)
      hF_meas.aemeasurable
    have hlhs : (∫⁻ t, ∫⁻ θ, F t θ ∂(torusProbMeasure d) ∂torusOneMeasure) =
        torusProbMeasure d A_set := by
      have hinner : ∀ t : ℝ, (∫⁻ θ, F t θ ∂(torusProbMeasure d)) = torusProbMeasure d A_set := by
        intro t
        have hshift_eq : ∀ θ : Fin d → ℝ,
            F t θ = A_set.indicator (1 : (Fin d → ℝ) → ℝ≥0∞) (torusShift (t • siteToReal v) θ) := by
          intro θ
          dsimp [F, A_set]
          by_cases hmem : ‖charPolySymbol H E u (θ + t • siteToReal v)‖ < s
          · have hmem' : ‖charPolySymbol H E u (torusShift (t • siteToReal v) θ)‖ < s := by
              rwa [charPolySymbol_torusShift]
            simp [Set.indicator_of_mem, hmem, hmem']
          · have hmem' : ¬ ‖charPolySymbol H E u (torusShift (t • siteToReal v) θ)‖ < s := by
              rwa [charPolySymbol_torusShift]
            simp [Set.indicator_of_notMem, hmem, hmem']
        simp_rw [hshift_eq]
        have hpre : (fun θ => A_set.indicator (1 : (Fin d → ℝ) → ℝ≥0∞) (torusShift (t • siteToReal v) θ)) =
            ((torusShift (t • siteToReal v)) ⁻¹' A_set).indicator (1 : (Fin d → ℝ) → ℝ≥0∞) := rfl
        rw [hpre, lintegral_indicator_one ((measurePreserving_torusShift _).measurable hA_meas),
          (measurePreserving_torusShift (t • siteToReal v)).measure_preimage hA_meas.nullMeasurableSet]
      simp_rw [hinner, lintegral_const, measure_univ, mul_one]
    rw [← hlhs, hswap]
    have hrhs : ∀ θ₀ : Fin d → ℝ,
        (∫⁻ t, F t θ₀ ∂torusOneMeasure) ≤ ENNReal.ofReal (C * s ^ β) := by
      intro θ₀
      have hpre : (fun t : ℝ => F t θ₀) =
          {t : ℝ | ‖charPolySymbol H E u (θ₀ + t • siteToReal v)‖ < s}.indicator (1 : ℝ → ℝ≥0∞) := rfl
      have ht_meas : MeasurableSet {t : ℝ | ‖charPolySymbol H E u (θ₀ + t • siteToReal v)‖ < s} := by
        have ht_cont : Continuous (fun t : ℝ => θ₀ + t • siteToReal v) := by fun_prop
        exact hA_meas.preimage ht_cont.measurable
      rw [hpre, lintegral_indicator_one ht_meas]
      exact h1D θ₀
    calc ∫⁻ θ, ∫⁻ t, F t θ ∂torusOneMeasure ∂(torusProbMeasure d)
        ≤ ∫⁻ _θ, ENNReal.ofReal (C * s ^ β) ∂(torusProbMeasure d) :=
          lintegral_mono hrhs
      _ = ENNReal.ofReal (C * s ^ β) := by
          rw [lintegral_const, measure_univ, mul_one]

/-! ## 4. Integrability, Lower/Upper Bounds, Subharmonic Convexity, and Lipschitz Bound -/

private lemma torusOneMeasure_integral_eq_interval {g : ℝ → ℝ} :
    ∫ t, g t ∂torusOneMeasure = (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), g t := by
  simp only [torusOneMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr Real.two_pi_pos.le), smul_eq_mul,
    intervalIntegral.integral_of_le Real.two_pi_pos.le]

private lemma torusOneMeasure_integral_circleAverage {h : ℂ → ℝ} (c : ℂ) (r : ℝ) :
    ∫ t, h (circleMap c r t) ∂torusOneMeasure = Real.circleAverage h c r := by
  rw [torusOneMeasure_integral_eq_interval, Real.circleAverage_def, smul_eq_mul]

private lemma integral_cos_torusOneMeasure :
    ∫ t, Real.cos t ∂torusOneMeasure = 0 := by
  have h_int : Integrable Real.cos torusOneMeasure :=
    Integrable.of_bound Real.continuous_cos.aestronglyMeasurable 1
      (Eventually.of_forall fun t => by simpa using Real.abs_cos_le_one t)
  have h_shift : ∀ t : ℝ, Real.cos (wrap2Pi Real.pi t) = -Real.cos t := by
    intro t
    rcases wrap2Pi_sub_add Real.pi t with ⟨m, hm⟩
    rw [hm]
    have hper : Real.cos (t + Real.pi + (m : ℝ) * (2 * Real.pi)) = Real.cos (t + Real.pi) :=
      Real.cos_periodic.int_mul m (t + Real.pi)
    rw [hper, Real.cos_add_pi]
  set I_c := ∫ t, Real.cos t ∂torusOneMeasure
  have hI : I_c = -I_c := by
    calc I_c = ∫ t, Real.cos (wrap2Pi Real.pi t) ∂torusOneMeasure :=
          (integral_wrap2Pi Real.pi h_int.aestronglyMeasurable).symm
      _ = ∫ t, (-Real.cos t) ∂torusOneMeasure := by congr 1; ext t; exact h_shift t
      _ = -I_c := integral_neg _
  linarith

private lemma integral_cos_sq_torusOneMeasure :
    ∫ t, (Real.cos t) ^ 2 ∂torusOneMeasure = 1 / 2 := by
  have h_cos2_int : Integrable (fun t => (Real.cos t) ^ 2) torusOneMeasure :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [Real.cos_sq_add_sin_sq t, sq_nonneg (Real.sin t)])
  have h_sin2_int : Integrable (fun t => (Real.sin t) ^ 2) torusOneMeasure :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [Real.cos_sq_add_sin_sq t, sq_nonneg (Real.cos t)])
  have h_shift : ∀ t : ℝ, (Real.cos (wrap2Pi (Real.pi / 2) t)) ^ 2 = (Real.sin t) ^ 2 := by
    intro t
    rcases wrap2Pi_sub_add (Real.pi / 2) t with ⟨m, hm⟩
    rw [hm]
    have hper : Real.cos (t + Real.pi / 2 + (m : ℝ) * (2 * Real.pi)) =
        Real.cos (t + Real.pi / 2) :=
      Real.cos_periodic.int_mul m (t + Real.pi / 2)
    rw [hper, Real.cos_add_pi_div_two, neg_sq]
  have heq : ∫ t, (Real.cos t) ^ 2 ∂torusOneMeasure =
      ∫ t, (Real.sin t) ^ 2 ∂torusOneMeasure := by
    calc ∫ t, (Real.cos t) ^ 2 ∂torusOneMeasure
        = ∫ t, (Real.cos (wrap2Pi (Real.pi / 2) t)) ^ 2 ∂torusOneMeasure :=
            (integral_wrap2Pi (Real.pi / 2) h_cos2_int.aestronglyMeasurable).symm
      _ = ∫ t, (Real.sin t) ^ 2 ∂torusOneMeasure := by congr 1; ext t; exact h_shift t
  have hsum : ∫ t, (Real.cos t) ^ 2 ∂torusOneMeasure +
      ∫ t, (Real.sin t) ^ 2 ∂torusOneMeasure = 1 := by
    rw [← integral_add h_cos2_int h_sin2_int]
    simp_rw [Real.cos_sq_add_sin_sq]
    rw [integral_const]
    simp
  linarith

private lemma submean_1d_convex {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hsub : ∀ (x r : ℝ), 0 < r → f x ≤ ∫ t, f (x + r * Real.cos t) ∂torusOneMeasure) :
    ConvexOn ℝ Set.univ f := by
  have hseg : ∀ (a b : ℝ), a < b → ∀ x ∈ Set.Icc a b,
      f x ≤ f a + ((f b - f a) / (b - a)) * (x - a) := by
    intro a b hab x hx
    let L : ℝ → ℝ := fun y => f a + ((f b - f a) / (b - a)) * (y - a)
    suffices h_eps : ∀ ε : ℝ, 0 < ε → f x - L x + ε * ((x - a) * (x - b)) ≤ 0 by
      apply le_of_forall_pos_lt_add
      intro δ hδ
      have hdenom : 0 < (x - a) * (b - x) + 1 := by
        have h1 : 0 ≤ x - a := sub_nonneg.mpr hx.1
        have h2 : 0 ≤ b - x := sub_nonneg.mpr hx.2
        nlinarith
      let ε : ℝ := δ / ((x - a) * (b - x) + 1)
      have hε : 0 < ε := div_pos hδ hdenom
      have h_le := h_eps ε hε
      have hprod : ε * ((x - a) * (b - x)) < δ := by
        dsimp [ε]
        rw [div_mul_eq_mul_div, div_lt_iff₀ hdenom]
        linarith
      linarith
    intro ε hε
    let Q : ℝ → ℝ := fun y => (y - a) * (y - b)
    let g : ℝ → ℝ := fun y => f y - L y + ε * Q y
    have hg_cont : Continuous g := by
      dsimp [g, L, Q]
      fun_prop
    obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨a, Set.left_mem_Icc.mpr hab.le⟩ hg_cont.continuousOn
    have hga : g a = 0 := by dsimp [g, L, Q]; ring
    have hgb : g b = 0 := by
      dsimp [g, L, Q]
      have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
      field_simp [hba]
      ring
    have hg_x₀_le : g x₀ ≤ 0 := by
      by_contra hpos'
      have hpos : 0 < g x₀ := lt_of_not_ge hpos'
      have hx₀_ne_a : x₀ ≠ a := fun h => by rw [h, hga] at hpos; exact lt_irrefl 0 hpos
      have hx₀_ne_b : x₀ ≠ b := fun h => by rw [h, hgb] at hpos; exact lt_irrefl 0 hpos
      have ha_lt : a < x₀ := lt_of_le_of_ne hx₀_mem.1 hx₀_ne_a.symm
      have hlt_b : x₀ < b := lt_of_le_of_ne hx₀_mem.2 hx₀_ne_b
      let r : ℝ := min (x₀ - a) (b - x₀)
      have hr : 0 < r := lt_min (sub_pos.mpr ha_lt) (sub_pos.mpr hlt_b)
      have h_in_Icc : ∀ t : ℝ, x₀ + r * Real.cos t ∈ Set.Icc a b := by
        intro t
        have hc := Real.abs_cos_le_one t
        rw [abs_le] at hc
        have hr1 : r ≤ x₀ - a := min_le_left _ _
        have hr2 : r ≤ b - x₀ := min_le_right _ _
        constructor <;> nlinarith
      have h_f_int : Integrable (fun t => f (x₀ + r * Real.cos t)) torusOneMeasure := by
        obtain ⟨y_max, _, hy_max⟩ :=
          isCompact_Icc.exists_isMaxOn ⟨a, Set.left_mem_Icc.mpr hab.le⟩
            hf_cont.norm.continuousOn
        refine Integrable.of_bound (by fun_prop) ‖f y_max‖ (Eventually.of_forall fun t => ?_)
        exact hy_max (h_in_Icc t)
      have h_cos_int : Integrable Real.cos torusOneMeasure :=
        Integrable.of_bound Real.continuous_cos.aestronglyMeasurable 1
          (Eventually.of_forall fun t => by simpa using Real.abs_cos_le_one t)
      have h_cos2_int : Integrable (fun t => (Real.cos t) ^ 2) torusOneMeasure :=
        Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith [Real.cos_sq_add_sin_sq t, sq_nonneg (Real.sin t)])
      have h_L_eq : ∀ t : ℝ,
          L (x₀ + r * Real.cos t) = L x₀ + (((f b - f a) / (b - a)) * r) * Real.cos t := by
        intro t; dsimp [L]; ring
      have h_Q_eq : ∀ t : ℝ,
          Q (x₀ + r * Real.cos t) =
            Q x₀ + ((2 * x₀ - a - b) * r) * Real.cos t + r ^ 2 * (Real.cos t) ^ 2 := by
        intro t; dsimp [Q]; ring
      have h_L_int : Integrable (fun t => L (x₀ + r * Real.cos t)) torusOneMeasure := by
        simp_rw [h_L_eq]
        exact (integrable_const _).add (h_cos_int.const_mul _)
      have h_Q_int : Integrable (fun t => Q (x₀ + r * Real.cos t)) torusOneMeasure := by
        simp_rw [h_Q_eq]
        exact ((integrable_const _).add (h_cos_int.const_mul _)).add (h_cos2_int.const_mul _)
      have h_g_int : Integrable (fun t => g (x₀ + r * Real.cos t)) torusOneMeasure :=
        (h_f_int.sub h_L_int).add (h_Q_int.const_mul ε)
      have h_int_L : ∫ t, L (x₀ + r * Real.cos t) ∂torusOneMeasure = L x₀ := by
        simp_rw [h_L_eq]
        rw [integral_add (integrable_const _) (h_cos_int.const_mul _),
          integral_const, integral_const_mul, integral_cos_torusOneMeasure]
        simp
      have h_int_Q : ∫ t, Q (x₀ + r * Real.cos t) ∂torusOneMeasure = Q x₀ + r ^ 2 / 2 := by
        have h1 : (fun t : ℝ => Q (x₀ + r * Real.cos t)) =
            fun t => (Q x₀ + ((2 * x₀ - a - b) * r) * Real.cos t) + r ^ 2 * (Real.cos t) ^ 2 :=
          funext h_Q_eq
        rw [h1,
          integral_add (f := fun t => Q x₀ + ((2 * x₀ - a - b) * r) * Real.cos t)
            (g := fun t => r ^ 2 * (Real.cos t) ^ 2)
            ((integrable_const _).add (h_cos_int.const_mul _)) (h_cos2_int.const_mul _),
          integral_add (f := fun _ => Q x₀) (g := fun t => ((2 * x₀ - a - b) * r) * Real.cos t)
            (integrable_const _) (h_cos_int.const_mul _),
          integral_const, integral_const_mul, integral_cos_torusOneMeasure,
          integral_const_mul, integral_cos_sq_torusOneMeasure]
        simp
        ring
      have h_int_le : ∫ t, g (x₀ + r * Real.cos t) ∂torusOneMeasure ≤ g x₀ := by
        calc ∫ t, g (x₀ + r * Real.cos t) ∂torusOneMeasure
            ≤ ∫ _t, g x₀ ∂torusOneMeasure :=
              integral_mono h_g_int (integrable_const _) (fun t => hx₀_max (h_in_Icc t))
          _ = g x₀ := by rw [integral_const]; simp
      have h_int_gt : g x₀ < ∫ t, g (x₀ + r * Real.cos t) ∂torusOneMeasure := by
        have h_int_g : ∫ t, g (x₀ + r * Real.cos t) ∂torusOneMeasure =
            (∫ t, f (x₀ + r * Real.cos t) ∂torusOneMeasure) - L x₀ +
              ε * (Q x₀ + r ^ 2 / 2) := by
          have hg_def : (fun t => g (x₀ + r * Real.cos t)) =
              fun t => (f (x₀ + r * Real.cos t) - L (x₀ + r * Real.cos t)) +
                ε * Q (x₀ + r * Real.cos t) := rfl
          rw [hg_def,
            integral_add (f := fun t => f (x₀ + r * Real.cos t) - L (x₀ + r * Real.cos t))
              (g := fun t => ε * Q (x₀ + r * Real.cos t))
              (h_f_int.sub h_L_int) (h_Q_int.const_mul ε),
            integral_sub (f := fun t => f (x₀ + r * Real.cos t))
              (g := fun t => L (x₀ + r * Real.cos t)) h_f_int h_L_int,
            integral_const_mul, h_int_L, h_int_Q]
        rw [h_int_g]
        have hf_sub := hsub x₀ r hr
        have h_pos_term : 0 < ε * (r ^ 2 / 2) := by positivity
        dsimp [g]
        linarith
      linarith
    exact (hx₀_max hx).trans hg_x₀_le
  refine ⟨convex_univ, fun x _ y _ α β hα hβ hαβ => ?_⟩
  simp only [smul_eq_mul]
  have hα_eq : α = 1 - β := by linarith
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hmem : α * x + β * y ∈ Set.Icc x y := by
      rw [hα_eq]
      constructor <;> nlinarith
    have h1 := hseg x y hxy (α * x + β * y) hmem
    have hlin : f x + ((f y - f x) / (y - x)) * ((α * x + β * y) - x) = α * f x + β * f y := by
      have hyx_ne : y - x ≠ 0 := sub_ne_zero.mpr hxy.ne'
      rw [hα_eq]
      field_simp [hyx_ne]
      ring
    linarith
  · have hcomb : α * x + β * x = x := by rw [hα_eq]; ring
    rw [hcomb, hα_eq]
    linarith
  · have hmem : β * y + α * x ∈ Set.Icc y x := by
      rw [hα_eq]
      constructor <;> nlinarith
    have h1 := hseg y x hyx (β * y + α * x) hmem
    have hlin : f y + ((f x - f y) / (x - y)) * ((β * y + α * x) - y) = β * f y + α * f x := by
      have hxy_ne : x - y ≠ 0 := sub_ne_zero.mpr hyx.ne'
      rw [hα_eq]
      field_simp [hxy_ne]
      ring
    rw [add_comm (α * x) (β * y)]
    linarith

private lemma jensen_log_norm_le_circleAverage {h : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h Set.univ) (c : ℂ) {r : ℝ} (hr : 0 < r) (hc : h c ≠ 0) :
    Real.log ‖h c‖ ≤ Real.circleAverage (fun z => Real.log ‖h z‖) c r := by
  have hh_cb : AnalyticOnNhd ℂ h (Metric.closedBall c |r|) := hh.mono (Set.subset_univ _)
  rw [AnalyticOnNhd.circleAverage_log_norm hr.ne' hh_cb hc]
  suffices hsum_nonneg :
      0 ≤ ∑ᶠ u, (MeromorphicOn.divisor h (Metric.closedBall c |r|) u : ℝ) *
        Real.log (r * ‖c - u‖⁻¹) by
    linarith
  apply finsum_nonneg
  intro u
  by_cases hu_cb : u ∈ Metric.closedBall c |r|
  · by_cases huc : u = c
    · subst huc
      have hdiv0 : MeromorphicOn.divisor h (Metric.closedBall u |r|) u = 0 := by
        rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hh_cb (by simp),
          (hh_cb u (by simp)).analyticOrderAt_eq_zero.mpr hc]
        simp
      simp [hdiv0]
    · have hdiv_nn : (0 : ℝ) ≤ (MeromorphicOn.divisor h (Metric.closedBall c |r|) u : ℝ) := by
        exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hh_cb u
      refine mul_nonneg hdiv_nn ?_
      apply Real.log_nonneg
      rw [Metric.mem_closedBall, dist_eq_norm', abs_of_pos hr] at hu_cb
      have hnorm_pos : 0 < ‖c - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm huc))
      rwa [← div_eq_mul_inv, one_le_div hnorm_pos]
  · simp [hu_cb]

private lemma jensen_clipped_submean {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g Set.univ)
    {ε : ℝ} (hε : 0 < ε) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    Real.log (max ε ‖g c‖) ≤
      ∫ t, Real.log (max ε ‖g (circleMap c r t)‖) ∂torusOneMeasure := by
  have hg_cont : Continuous g :=
    continuousOn_univ.mp (AnalyticOnNhd.continuousOn hg)
  have hclip_cont : Continuous (fun z : ℂ => Real.log (max ε ‖g z‖)) := by
    refine Continuous.log (continuous_const.max hg_cont.norm) ?_
    intro z
    exact (lt_of_lt_of_le hε (le_max_left _ _)).ne'
  rw [torusOneMeasure_integral_circleAverage (h := fun z => Real.log (max ε ‖g z‖))]
  by_cases hgc : ‖g c‖ ≤ ε
  · rw [max_eq_left hgc]
    have h_const : Real.log ε = Real.circleAverage (fun _ => Real.log ε) c r :=
      (Real.circleAverage_const (Real.log ε) c r).symm
    rw [h_const]
    refine Real.circleAverage_mono (intervalIntegrable_const) ?_ ?_
    · exact (hclip_cont.comp (continuous_circleMap c r)).intervalIntegrable 0 (2 * Real.pi)
    · intro z _
      exact Real.log_le_log hε (le_max_left _ _)
  · have hgc' : ε < ‖g c‖ := lt_of_not_ge hgc
    rw [max_eq_right hgc'.le]
    let h : ℂ → ℂ := fun z => ((ε⁻¹ : ℝ) : ℂ) * g z
    have hh : AnalyticOnNhd ℂ h Set.univ := by
      have hg_diff : Differentiable ℂ g :=
        differentiableOn_univ.mp (AnalyticOnNhd.differentiableOn hg)
      exact (hg_diff.const_mul _).differentiableOn.analyticOnNhd isOpen_univ
    have hh_norm : ∀ z : ℂ, ‖h z‖ = ε⁻¹ * ‖g z‖ := by
      intro z
      dsimp [h]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
    have hhc_ne : h c ≠ 0 := by
      apply norm_ne_zero_iff.mp
      rw [hh_norm c]
      exact mul_ne_zero (inv_ne_zero hε.ne') (by linarith)
    have hjensen := jensen_log_norm_le_circleAverage hh c hr hhc_ne
    have hh_cb : AnalyticOnNhd ℂ h (Metric.closedBall c |r|) := hh.mono (Set.subset_univ _)
    have h_ci_log : CircleIntegrable (fun z => Real.log ‖h z‖) c r :=
      (AnalyticOnNhd.meromorphicOn (hh_cb.mono Metric.sphere_subset_closedBall)).circleIntegrable_log_norm
    have h_max1_eq : ∀ z : ℂ, Real.log (max 1 ‖h z‖) = Real.log (max ε ‖g z‖) - Real.log ε := by
      intro z
      rw [hh_norm z]
      have hm : max (1 : ℝ) (ε⁻¹ * ‖g z‖) = ε⁻¹ * max ε ‖g z‖ := by
        rw [mul_max_of_nonneg _ _ (inv_nonneg.mpr hε.le), inv_mul_cancel₀ hε.ne']
      rw [hm, Real.log_mul (inv_ne_zero hε.ne') (lt_of_lt_of_le hε (le_max_left _ _)).ne',
        Real.log_inv]
      ring
    have h_ci_clip : CircleIntegrable (fun z => Real.log (max ε ‖g z‖)) c r :=
      (hclip_cont.comp (continuous_circleMap c r)).intervalIntegrable 0 (2 * Real.pi)
    have h_ci_max1 : CircleIntegrable (fun z => Real.log (max 1 ‖h z‖)) c r := by
      have hcont1 : Continuous (fun z : ℂ => Real.log (max 1 ‖h z‖)) := by
        simp_rw [h_max1_eq]
        exact hclip_cont.sub continuous_const
      exact (hcont1.comp (continuous_circleMap c r)).intervalIntegrable 0 (2 * Real.pi)
    have h_mono : Real.circleAverage (fun z => Real.log ‖h z‖) c r ≤
        Real.circleAverage (fun z => Real.log (max 1 ‖h z‖)) c r := by
      refine Real.circleAverage_mono h_ci_log h_ci_max1 fun z _ => ?_
      by_cases hhz : h z = 0
      · simp [hhz]
      · exact Real.log_le_log (norm_pos_iff.mpr hhz) (le_max_right 1 ‖h z‖)
    have h_avg_split : Real.circleAverage (fun z => Real.log (max 1 ‖h z‖)) c r =
        Real.circleAverage (fun z => Real.log (max ε ‖g z‖)) c r - Real.log ε := by
      have hfun : (fun z : ℂ => Real.log (max 1 ‖h z‖)) =
          fun z => Real.log (max ε ‖g z‖) - Real.log ε := funext h_max1_eq
      rw [hfun, Real.circleAverage_def, Real.circleAverage_def, smul_eq_mul, smul_eq_mul]
      rw [intervalIntegral.integral_sub h_ci_clip intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      have h2pi : (2 * Real.pi)⁻¹ * (2 * Real.pi * Real.log ε) = Real.log ε := by
        have hne : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
        field_simp [hne]
      linarith
    have h_log_hc : Real.log ‖h c‖ = Real.log ‖g c‖ - Real.log ε := by
      rw [hh_norm c, Real.log_mul (inv_ne_zero hε.ne') (by linarith), Real.log_inv]
      ring
    linarith

private lemma ronkin_clipped_integrable {d b : ℕ} (H : Symbol d b) (E : ℂ)
    (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (hexp' : ∀ u θ : Fin d → ℝ, charPolySymbol H E u θ = ∑ k ∈ S, c k * eExp k u θ)
    {ε : ℝ} (hε : 0 < ε) (u : Fin d → ℝ) :
    Integrable (fun θ : Fin d → ℝ => Real.log (max ε ‖charPolySymbol H E u θ‖))
      (torusProbMeasure d) := by
  have hchar_u : Continuous (fun θ : Fin d → ℝ => charPolySymbol H E u θ) := by
    have h_eq : (fun θ : Fin d → ℝ => charPolySymbol H E u θ) =
        fun θ => ∑ k ∈ S, c k * eExp k u θ := funext (hexp' u)
    rw [h_eq]; unfold eExp; fun_prop
  have hc_u : Continuous (fun θ : Fin d → ℝ => Real.log (max ε ‖charPolySymbol H E u θ‖)) :=
    (continuous_const.max hchar_u.norm).log
      (fun _ => (lt_of_lt_of_le hε (le_max_left _ _)).ne')
  let M_top : ℝ := ∑ k ∈ S, ‖c k‖ * Real.exp (∑ j : Fin d, (k j : ℝ) * u j) + 1
  have hM_ge_one : 1 ≤ M_top := by
    dsimp [M_top]
    have hsum_nn : 0 ≤ ∑ k ∈ S, ‖c k‖ * Real.exp (∑ j : Fin d, (k j : ℝ) * u j) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    linarith
  let B_u : ℝ := Real.log (max ε M_top) + |Real.log ε|
  refine Integrable.of_bound hc_u.aestronglyMeasurable B_u (Eventually.of_forall fun θ => ?_)
  have hnorm_le : ‖charPolySymbol H E u θ‖ ≤ M_top := by
    rw [hexp' u θ]
    have h1 : ‖∑ k ∈ S, c k * eExp k u θ‖ ≤
        ∑ k ∈ S, ‖c k‖ * Real.exp (∑ j : Fin d, (k j : ℝ) * u j) := by
      refine (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum fun k _ => ?_
      rw [norm_mul, norm_eExp]
    dsimp [M_top]
    linarith
  have h_lo : Real.log ε ≤ Real.log (max ε ‖charPolySymbol H E u θ‖) :=
    Real.log_le_log hε (le_max_left _ _)
  have h_hi : Real.log (max ε ‖charPolySymbol H E u θ‖) ≤ Real.log (max ε M_top) :=
    Real.log_le_log (lt_of_lt_of_le hε (le_max_left _ _)) (max_le_max_left ε hnorm_le)
  have h_hi_nn : 0 ≤ Real.log (max ε M_top) :=
    Real.log_nonneg (hM_ge_one.trans (le_max_right ε M_top))
  rw [Real.norm_eq_abs, abs_le]
  dsimp [B_u]
  constructor
  · linarith [neg_abs_le (Real.log ε)]
  · linarith [abs_nonneg (Real.log ε)]

private lemma ronkin_clipped_continuous {d b : ℕ} (H : Symbol d b) (E : ℂ)
    (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (hexp' : ∀ u θ : Fin d → ℝ, charPolySymbol H E u θ = ∑ k ∈ S, c k * eExp k u θ)
    {ε : ℝ} (hε : 0 < ε) :
    Continuous
      (fun u : Fin d → ℝ => ∫ θ, Real.log (max ε ‖charPolySymbol H E u θ‖) ∂(torusProbMeasure d)) := by
  let R_clip : (Fin d → ℝ) → ℝ :=
    fun u => ∫ θ, Real.log (max ε ‖charPolySymbol H E u θ‖) ∂(torusProbMeasure d)
  rw [continuous_iff_continuousAt]
  intro u₀
  rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff]
  let D_fn : (Fin d → ℝ) → ℝ := fun u =>
    (∑ k ∈ S, ‖c k‖ * |Real.exp (∑ j : Fin d, (k j : ℝ) * u j) -
      Real.exp (∑ j : Fin d, (k j : ℝ) * u₀ j)|) / ε
  have hD_cont : Continuous D_fn := by
    dsimp [D_fn]
    fun_prop
  have hD_zero : D_fn u₀ = 0 := by
    dsimp [D_fn]
    simp
  have h_bound : ∀ u : Fin d → ℝ, ‖R_clip u - R_clip u₀‖ ≤ D_fn u := by
    intro u
    have h_pt : ∀ θ : Fin d → ℝ,
        ‖Real.log (max ε ‖charPolySymbol H E u θ‖) -
          Real.log (max ε ‖charPolySymbol H E u₀ θ‖)‖ ≤ D_fn u := by
      intro θ
      rw [Real.norm_eq_abs]
      have hclip := AmoebaRonkin.entrywise_log_clipping_and_continuity.2.1
        ε (charPolySymbol H E u θ) (charPolySymbol H E u₀ θ) hε
      refine hclip.trans ?_
      dsimp [D_fn]
      gcongr
      rw [hexp' u θ, hexp' u₀ θ, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [← mul_sub, norm_mul]
      gcongr
      have he_split : ∀ w : Fin d → ℝ,
          eExp k w θ = ((Real.exp (∑ j : Fin d, (k j : ℝ) * w j) : ℝ) : ℂ) * eExp k 0 θ := by
        intro w
        unfold eExp
        rw [Complex.ofReal_exp, ← Complex.exp_add]
        congr 1
        push_cast
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Pi.zero_apply, Complex.ofReal_zero]
        ring
      rw [he_split u, he_split u₀, ← sub_mul, norm_mul, norm_eExp]
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, Real.exp_zero, mul_one]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    dsimp [R_clip]
    rw [← integral_sub (ronkin_clipped_integrable H E S c hexp' hε u)
      (ronkin_clipped_integrable H E S c hexp' hε u₀)]
    calc ‖∫ θ, (Real.log (max ε ‖charPolySymbol H E u θ‖) -
            Real.log (max ε ‖charPolySymbol H E u₀ θ‖)) ∂(torusProbMeasure d)‖
        ≤ ∫ θ, ‖Real.log (max ε ‖charPolySymbol H E u θ‖) -
            Real.log (max ε ‖charPolySymbol H E u₀ θ‖)‖ ∂(torusProbMeasure d) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _θ, D_fn u ∂(torusProbMeasure d) :=
          integral_mono (((ronkin_clipped_integrable H E S c hexp' hε u).sub
            (ronkin_clipped_integrable H E S c hexp' hε u₀)).norm)
            (integrable_const _) h_pt
      _ = D_fn u := by rw [integral_const]; simp
  exact squeeze_zero_norm h_bound (hD_zero ▸ hD_cont.continuousAt)

private lemma ronkin_clipped_convex {d b : ℕ} (H : Symbol d b) (E : ℂ)
    (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (hexp' : ∀ u θ : Fin d → ℝ, charPolySymbol H E u θ = ∑ k ∈ S, c k * eExp k u θ)
    {ε : ℝ} (hε : 0 < ε) :
    ConvexOn ℝ Set.univ
      (fun u : Fin d → ℝ => ∫ θ, Real.log (max ε ‖charPolySymbol H E u θ‖) ∂(torusProbMeasure d)) := by
  let R_clip : (Fin d → ℝ) → ℝ :=
    fun u => ∫ θ, Real.log (max ε ‖charPolySymbol H E u θ‖) ∂(torusProbMeasure d)
  have hR_clip_cont : Continuous R_clip := ronkin_clipped_continuous H E S c hexp' hε
  have hchar_cont_θ : ∀ u : Fin d → ℝ, Continuous (fun θ : Fin d → ℝ => charPolySymbol H E u θ) := by
    intro u
    have h_eq : (fun θ : Fin d → ℝ => charPolySymbol H E u θ) =
        fun θ => ∑ k ∈ S, c k * eExp k u θ := funext (hexp' u)
    rw [h_eq]; unfold eExp; fun_prop
  have h1D_conv : ∀ u v' : Fin d → ℝ, ConvexOn ℝ Set.univ (fun x : ℝ => R_clip (u + x • v')) := by
    intro u v'
    have h_line_cont : Continuous (fun x : ℝ => u + x • v') :=
      continuous_const.add (continuous_id.smul continuous_const)
    refine submean_1d_convex (hR_clip_cont.comp h_line_cont) fun x r hr => ?_
    let g_entire : (Fin d → ℝ) → ℂ → ℂ := fun θ z =>
      ∑ k ∈ S, c k * Complex.exp (∑ j : Fin d,
        ((k j : ℤ) : ℂ) * ((u j : ℂ) + z * (v' j : ℂ) + Complex.I * (θ j : ℂ)))
    have hg_anal : ∀ θ : Fin d → ℝ, AnalyticOnNhd ℂ (g_entire θ) Set.univ := by
      intro θ
      have hdiff : Differentiable ℂ (g_entire θ) := by
        dsimp only [g_entire]
        fun_prop
      exact hdiff.differentiableOn.analyticOnNhd isOpen_univ
    have hg_center : ∀ θ : Fin d → ℝ, g_entire θ (x : ℂ) = charPolySymbol H E (u + x • v') θ := by
      intro θ
      rw [hexp']
      dsimp [g_entire, eExp]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 2
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Complex.ofReal_add, Complex.ofReal_mul]
    have hg_circle : ∀ (θ : Fin d → ℝ) (t : ℝ),
        g_entire θ (circleMap (x : ℂ) r t) =
          charPolySymbol H E (u + (x + r * Real.cos t) • v') (θ + (r * Real.sin t) • v') := by
      intro θ t
      rw [hexp']
      dsimp [g_entire, eExp]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 2
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [circleMap, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.ofReal_add, Complex.ofReal_mul]
      ring
    let Φ : (Fin d → ℝ) → ℝ → ℝ :=
      fun θ t => Real.log (max ε ‖charPolySymbol H E
        (u + (x + r * Real.cos t) • v') (θ + (r * Real.sin t) • v')‖)
    have hΦ_cont : Continuous (Function.uncurry Φ) := by
      have hchar_pair : Continuous (fun p : (Fin d → ℝ) × ℝ =>
          charPolySymbol H E (u + (x + r * Real.cos p.2) • v') (p.1 + (r * Real.sin p.2) • v')) := by
        have h_eq : (fun p : (Fin d → ℝ) × ℝ =>
            charPolySymbol H E (u + (x + r * Real.cos p.2) • v') (p.1 + (r * Real.sin p.2) • v')) =
            fun p => ∑ k ∈ S, c k * eExp k
              (u + (x + r * Real.cos p.2) • v') (p.1 + (r * Real.sin p.2) • v') :=
          funext (fun p => hexp' _ _)
        rw [h_eq]; unfold eExp; fun_prop
      exact (continuous_const.max hchar_pair.norm).log
        (fun _ => (lt_of_lt_of_le hε (le_max_left _ _)).ne')
    have hΦ_int : Integrable (Function.uncurry Φ) ((torusProbMeasure d).prod torusOneMeasure) := by
      let M_coeff : ℝ := max 1 (∑ k ∈ S, ‖c k‖)
      have hM_ge_one : 1 ≤ M_coeff := le_max_left _ _
      let B_exp : ℝ := Real.log M_coeff +
        ∑ k ∈ S, ∑ j : Fin d, |(k j : ℝ)| * (|u j| + (|x| + r) * |v' j|)
      let B_Φ : ℝ := Real.log (max ε (Real.exp B_exp)) + |Real.log ε|
      refine Integrable.of_bound hΦ_cont.aestronglyMeasurable B_Φ (Eventually.of_forall fun p => ?_)
      have h_u_bd : ‖charPolySymbol H E
          (u + (x + r * Real.cos p.2) • v') (p.1 + (r * Real.sin p.2) • v')‖ ≤
          Real.exp B_exp := by
        rw [hexp']
        have h_k_le : ∀ k ∈ S,
            ∑ j : Fin d, (k j : ℝ) * (u j + (x + r * Real.cos p.2) * v' j) ≤
              ∑ k' ∈ S, ∑ j : Fin d, |(k' j : ℝ)| * (|u j| + (|x| + r) * |v' j|) := by
          intro k hk
          have h1 : ∑ j : Fin d, (k j : ℝ) * (u j + (x + r * Real.cos p.2) * v' j) ≤
              ∑ j : Fin d, |(k j : ℝ)| * (|u j| + (|x| + r) * |v' j|) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have h_coord : |u j + (x + r * Real.cos p.2) * v' j| ≤
                |u j| + (|x| + r) * |v' j| := by
              have hc : |Real.cos p.2| ≤ 1 := Real.abs_cos_le_one p.2
              calc |u j + (x + r * Real.cos p.2) * v' j|
                  ≤ |u j| + |(x + r * Real.cos p.2) * v' j| := abs_add_le _ _
                _ = |u j| + |x + r * Real.cos p.2| * |v' j| := by rw [abs_mul]
                _ ≤ |u j| + (|x| + |r * Real.cos p.2|) * |v' j| := by
                    gcongr; exact abs_add_le _ _
                _ = |u j| + (|x| + r * |Real.cos p.2|) * |v' j| := by
                    rw [abs_mul, abs_of_pos hr]
                _ ≤ |u j| + (|x| + r * 1) * |v' j| := by gcongr
                _ = |u j| + (|x| + r) * |v' j| := by ring
            calc (k j : ℝ) * (u j + (x + r * Real.cos p.2) * v' j)
                ≤ |(k j : ℝ) * (u j + (x + r * Real.cos p.2) * v' j)| := le_abs_self _
              _ = |(k j : ℝ)| * |u j + (x + r * Real.cos p.2) * v' j| := abs_mul _ _
              _ ≤ |(k j : ℝ)| * (|u j| + (|x| + r) * |v' j|) :=
                  mul_le_mul_of_nonneg_left h_coord (abs_nonneg _)
          exact h1.trans (Finset.single_le_sum
            (f := fun k' : Fin d → ℤ => ∑ j : Fin d, |(k' j : ℝ)| * (|u j| + (|x| + r) * |v' j|))
            (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)) hk)
        calc ‖∑ k ∈ S, c k * eExp k (u + (x + r * Real.cos p.2) • v') (p.1 + (r * Real.sin p.2) • v')‖
            ≤ ∑ k ∈ S, ‖c k * eExp k (u + (x + r * Real.cos p.2) • v') (p.1 + (r * Real.sin p.2) • v')‖ :=
              norm_sum_le _ _
          _ = ∑ k ∈ S, ‖c k‖ * Real.exp (∑ j : Fin d, (k j : ℝ) * (u j + (x + r * Real.cos p.2) * v' j)) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [norm_mul, norm_eExp]; rfl
          _ ≤ ∑ k ∈ S, ‖c k‖ * Real.exp (∑ k' ∈ S, ∑ j : Fin d, |(k' j : ℝ)| * (|u j| + (|x| + r) * |v' j|)) := by
              refine Finset.sum_le_sum fun k hk =>
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (h_k_le k hk)) (norm_nonneg _)
          _ ≤ M_coeff * Real.exp (∑ k' ∈ S, ∑ j : Fin d, |(k' j : ℝ)| * (|u j| + (|x| + r) * |v' j|)) := by
              rw [← Finset.sum_mul]
              exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
          _ = Real.exp B_exp := by
              dsimp [B_exp]
              rw [Real.exp_add, Real.exp_log (lt_of_lt_of_le zero_lt_one hM_ge_one)]
      have h_lo : Real.log ε ≤ Φ p.1 p.2 := Real.log_le_log hε (le_max_left _ _)
      have h_hi : Φ p.1 p.2 ≤ Real.log (max ε (Real.exp B_exp)) :=
        Real.log_le_log (lt_of_lt_of_le hε (le_max_left _ _)) (max_le_max_left ε h_u_bd)
      have h_hi_pos : 0 ≤ Real.log (max ε (Real.exp B_exp)) := by
        apply Real.log_nonneg
        refine le_trans ?_ (le_max_right ε _)
        apply Real.one_le_exp
        dsimp [B_exp]
        exact add_nonneg (Real.log_nonneg hM_ge_one)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
      rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_le]
      dsimp [B_Φ]
      constructor
      · linarith [neg_abs_le (Real.log ε)]
      · linarith [abs_nonneg (Real.log ε)]
    have h_pt_jensen : ∀ θ : Fin d → ℝ,
        Real.log (max ε ‖charPolySymbol H E (u + x • v') θ‖) ≤
          ∫ t, Φ θ t ∂torusOneMeasure := by
      intro θ
      have hj := jensen_clipped_submean (hg_anal θ) hε (x : ℂ) hr
      rw [hg_center θ] at hj
      simpa only [hg_circle θ] using hj
    have h_lhs_int : Integrable (fun θ => Real.log (max ε ‖charPolySymbol H E (u + x • v') θ‖))
        (torusProbMeasure d) :=
      ronkin_clipped_integrable H E S c hexp' hε (u + x • v')
    have h_rhs_int : Integrable (fun θ => ∫ t, Φ θ t ∂torusOneMeasure) (torusProbMeasure d) :=
      hΦ_int.integral_prod_left
    calc R_clip (u + x • v')
        ≤ ∫ θ, (∫ t, Φ θ t ∂torusOneMeasure) ∂(torusProbMeasure d) :=
          integral_mono h_lhs_int h_rhs_int h_pt_jensen
      _ = ∫ t, (∫ θ, Φ θ t ∂(torusProbMeasure d)) ∂torusOneMeasure :=
          integral_integral_swap hΦ_int
      _ = ∫ t, R_clip (u + (x + r * Real.cos t) • v') ∂torusOneMeasure := by
          congr 1; ext t
          let α_t : Fin d → ℝ := (r * Real.sin t) • v'
          have hc_ut : Continuous (fun θ =>
              Real.log (max ε ‖charPolySymbol H E (u + (x + r * Real.cos t) • v') θ‖)) :=
            (continuous_const.max (hchar_cont_θ _).norm).log
              (fun _ => (lt_of_lt_of_le hε (le_max_left _ _)).ne')
          have hshift_eq : ∀ θ : Fin d → ℝ,
              Φ θ t = Real.log (max ε ‖charPolySymbol H E
                (u + (x + r * Real.cos t) • v') (torusShift α_t θ)‖) := by
            intro θ
            dsimp [Φ, α_t]
            rw [charPolySymbol_torusShift]
          simp_rw [hshift_eq]
          exact integral_torusShift α_t hc_ut.aestronglyMeasurable
  refine ⟨convex_univ, fun u₁ _ u₂ _ α β' hα hβ' hαβ' => ?_⟩
  have hconv1 := (h1D_conv u₁ (u₂ - u₁)).2 (x := 0) trivial (y := 1) trivial hα hβ' hαβ'
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hconv1
  have h1 : u₁ + (0 : ℝ) • (u₂ - u₁) = u₁ := by simp
  have h2 : u₁ + (1 : ℝ) • (u₂ - u₁) = u₂ := by simp
  have h3 : u₁ + β' • (u₂ - u₁) = α • u₁ + β' • u₂ := by
    have hα_eq : α = 1 - β' := by linarith
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hα_eq]
    ring
  rwa [h1, h2, h3] at hconv1

/-- **Lemma 2.1** (generalized to any `E` with `0 ∈ conv(supp P_E)`):
If `P_E` has nonempty exponent support `S` with `0 ∈ convexHull ℝ (S.image siteToReal)` (in
particular whenever `constCoeffCharPoly H E ≠ 0`), then:
1. Uniform logarithmic sublevel tails: `∃ C > 0, ∃ β > 0, ∀ u, ∀ s ∈ (0, 1], m{|P_E(e^{u+iθ})| < s} ≤ C s^β`.
2. `θ ↦ log ‖P_E(e^{u+iθ})‖` is integrable on `𝕋^d` for every `u ∈ ℝ^d`.
3. `ronkinReal H E` is bounded below on `ℝ^d`.
4. `ronkinReal H E` is convex on `ℝ^d`.
5. `ronkinReal H E` is globally Euclidean Lipschitz with constant `max_{k ∈ S} ‖k‖_2`. -/
theorem lemma_2_1_ronkin_properties {d b : ℕ} (H : Symbol d b) (E : ℂ)
    (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (hS : S.Nonempty) (hc_ne : ∀ k ∈ S, c k ≠ 0)
    (hexp : ∀ u θ : Fin d → ℝ,
      charPolySymbol H E u θ =
        ∑ k ∈ S, c k * Complex.exp (∑ j : Fin d, ((k j : ℤ) : ℂ) * ((u j : ℂ) + Complex.I * (θ j : ℂ))))
    (hzero : (0 : Fin d → ℝ) ∈ convexHull ℝ ((S.image siteToReal : Finset (Fin d → ℝ)) : Set (Fin d → ℝ))) :
    (∃ (C β : ℝ), 0 < C ∧ 0 < β ∧
      ∀ (u : Fin d → ℝ) (s : ℝ), 0 < s → s ≤ 1 →
        torusProbMeasure d {θ : Fin d → ℝ | ‖charPolySymbol H E u θ‖ < s} ≤
          ENNReal.ofReal (C * s ^ β)) ∧
    (∀ u : Fin d → ℝ, Integrable (fun θ => Real.log ‖charPolySymbol H E u θ‖) (torusProbMeasure d)) ∧
    BddBelow (Set.range (ronkinReal H E)) ∧
    ConvexOn ℝ Set.univ (ronkinReal H E) ∧
    (∀ u v : Fin d → ℝ,
      |ronkinReal H E v - ronkinReal H E u| ≤
        ((S.image siteToReal).sup' (hS.image siteToReal) euclidNorm) * euclidNorm (v - u)) := by
  have hexp' : ∀ u θ : Fin d → ℝ, charPolySymbol H E u θ = ∑ k ∈ S, c k * eExp k u θ := hexp
  obtain ⟨C, β, hC_pos, hβ_pos, htail⟩ :=
    uniform_sublevel_tail_bound H E S c hS hc_ne hexp' hzero
  have hchar_cont_θ : ∀ u : Fin d → ℝ, Continuous (fun θ : Fin d → ℝ => charPolySymbol H E u θ) := by
    intro u
    have h_eq : (fun θ : Fin d → ℝ => charPolySymbol H E u θ) =
        fun θ => ∑ k ∈ S, c k * eExp k u θ := funext (hexp' u)
    rw [h_eq]; unfold eExp; fun_prop
  have hzero_meas : ∀ u : Fin d → ℝ,
      torusProbMeasure d {θ : Fin d → ℝ | charPolySymbol H E u θ = 0} = 0 := by
    intro u
    apply nonpos_iff_eq_zero.mp
    have h_le : ∀ n : ℕ,
        torusProbMeasure d {θ : Fin d → ℝ | charPolySymbol H E u θ = 0} ≤
          ENNReal.ofReal (C * (((n + 1 : ℕ) : ℝ)⁻¹) ^ β) := by
      intro n
      let s : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹
      have hs_pos : 0 < s := inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))
      have hs_le : s ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
      refine (measure_mono fun θ hθ => ?_).trans (htail u s hs_pos hs_le)
      change charPolySymbol H E u θ = 0 at hθ
      change ‖charPolySymbol H E u θ‖ < s
      rw [hθ, norm_zero]
      exact hs_pos
    have h_tendsto : Tendsto (fun n : ℕ => ENNReal.ofReal (C * (((n + 1 : ℕ) : ℝ)⁻¹) ^ β))
        atTop (nhds 0) := by
      have h_inv : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ)⁻¹)) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      have h_rpow : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ)⁻¹) ^ β) atTop (nhds 0) := by
        simpa [Real.zero_rpow hβ_pos.ne'] using (h_inv.rpow_const (Or.inr hβ_pos.le))
      have h_mul : Tendsto (fun n : ℕ => C * (((n + 1 : ℕ) : ℝ)⁻¹) ^ β) atTop (nhds 0) := by
        simpa using h_rpow.const_mul C
      simpa using ENNReal.tendsto_ofReal h_mul
    exact ge_of_tendsto' h_tendsto h_le
  let S_real : Finset (Fin d → ℝ) := S.image siteToReal
  have hS_real : S_real.Nonempty := hS.image siteToReal
  let M_coeff : ℝ := max 1 (∑ k ∈ S, ‖c k‖)
  have hM_ge_one : 1 ≤ M_coeff := le_max_left _ _
  let U : (Fin d → ℝ) → ℝ :=
    fun u => Real.log M_coeff + S_real.sup' hS_real (fun k' => euclidDot k' u)
  have hU_nonneg : ∀ u : Fin d → ℝ, 0 ≤ U u := by
    intro u
    obtain ⟨k', hk', hdot⟩ :=
      (AmoebaRonkin.convex_hull_zero_separation_dichotomy S_real hS_real).1 hzero u
    have hsup : 0 ≤ S_real.sup' hS_real (fun k'' => euclidDot k'' u) :=
      hdot.trans (Finset.le_sup' (fun k'' => euclidDot k'' u) hk')
    have hlog : 0 ≤ Real.log M_coeff := Real.log_nonneg hM_ge_one
    dsimp [U]
    linarith
  have h_norm_le_exp_U : ∀ u θ : Fin d → ℝ, ‖charPolySymbol H E u θ‖ ≤ Real.exp (U u) := by
    intro u θ
    rw [hexp' u θ]
    calc ‖∑ k ∈ S, c k * eExp k u θ‖
        ≤ ∑ k ∈ S, ‖c k * eExp k u θ‖ := norm_sum_le _ _
      _ = ∑ k ∈ S, ‖c k‖ * Real.exp (euclidDot (siteToReal k) u) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [norm_mul, norm_eExp]; rfl
      _ ≤ ∑ k ∈ S, ‖c k‖ * Real.exp (S_real.sup' hS_real (fun k' => euclidDot k' u)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
          exact Finset.le_sup' (fun k' => euclidDot k' u) (Finset.mem_image_of_mem siteToReal hk)
      _ = (∑ k ∈ S, ‖c k‖) * Real.exp (S_real.sup' hS_real (fun k' => euclidDot k' u)) := by
          rw [← Finset.sum_mul]
      _ ≤ M_coeff * Real.exp (S_real.sup' hS_real (fun k' => euclidDot k' u)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
      _ = Real.exp (U u) := by
          dsimp [U]
          rw [Real.exp_add, Real.exp_log (lt_of_lt_of_le zero_lt_one hM_ge_one)]
  have h_log_le_U : ∀ u θ : Fin d → ℝ, Real.log ‖charPolySymbol H E u θ‖ ≤ U u := by
    intro u θ
    by_cases hz : charPolySymbol H E u θ = 0
    · rw [hz, norm_zero, Real.log_zero]
      exact hU_nonneg u
    · rw [Real.log_le_iff_le_exp (norm_pos_iff.mpr hz)]
      exact h_norm_le_exp_U u θ
  let r_exp : ℝ := Real.exp (-β)
  have hr_nonneg : 0 ≤ r_exp := Real.exp_nonneg _
  have hr_lt_one : r_exp < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let C_neg : ℝ := C * (1 - r_exp)⁻¹
  have h_neg_part : ∀ u : Fin d → ℝ,
      Integrable (fun θ => max (0 : ℝ) (-Real.log ‖charPolySymbol H E u θ‖)) (torusProbMeasure d) ∧
      ∫ θ, max (0 : ℝ) (-Real.log ‖charPolySymbol H E u θ‖) ∂(torusProbMeasure d) ≤ C_neg := by
    intro u
    let g_neg : (Fin d → ℝ) → ℝ := fun θ => max (0 : ℝ) (-Real.log ‖charPolySymbol H E u θ‖)
    let A : ℕ → Set (Fin d → ℝ) :=
      fun n => {θ : Fin d → ℝ | ‖charPolySymbol H E u θ‖ < Real.exp (-(n : ℝ))}
    have hA_meas : ∀ n : ℕ, MeasurableSet (A n) := fun n =>
      isOpen_lt (hchar_cont_θ u).norm continuous_const |>.measurableSet
    have hpt : ∀ θ : Fin d → ℝ,
        ENNReal.ofReal (g_neg θ) ≤ ∑' n : ℕ, (A n).indicator (fun _ => (1 : ℝ≥0∞)) θ := by
      intro θ
      by_cases hz : charPolySymbol H E u θ = 0
      · simp [g_neg, hz]
      · by_cases hge1 : 1 ≤ ‖charPolySymbol H E u θ‖
        · have hlog : 0 ≤ Real.log ‖charPolySymbol H E u θ‖ := Real.log_nonneg hge1
          have h0 : g_neg θ = 0 := max_eq_left (by linarith)
          simp [h0]
        · have hlt1 : ‖charPolySymbol H E u θ‖ < 1 := lt_of_not_ge hge1
          have hpos_norm : 0 < ‖charPolySymbol H E u θ‖ := norm_pos_iff.mpr hz
          let y : ℝ := -Real.log ‖charPolySymbol H E u θ‖
          have hy_pos : 0 < y := neg_pos.mpr (Real.log_neg hpos_norm hlt1)
          have hg_eq : g_neg θ = y := max_eq_right hy_pos.le
          rw [hg_eq]
          have h_in_A : ∀ n ∈ Finset.range (Nat.ceil y), θ ∈ A n := by
            intro n hn
            rw [Finset.mem_range, Nat.lt_ceil] at hn
            change ‖charPolySymbol H E u θ‖ < Real.exp (-(n : ℝ))
            have hlog_lt : Real.log ‖charPolySymbol H E u θ‖ < -(n : ℝ) := by
              dsimp [y] at hn; linarith
            calc ‖charPolySymbol H E u θ‖
                = Real.exp (Real.log ‖charPolySymbol H E u θ‖) := (Real.exp_log hpos_norm).symm
              _ < Real.exp (-(n : ℝ)) := Real.exp_lt_exp.mpr hlog_lt
          calc ENNReal.ofReal y
              ≤ ENNReal.ofReal ((Nat.ceil y : ℕ) : ℝ) := ENNReal.ofReal_le_ofReal (Nat.le_ceil y)
            _ = (Nat.ceil y : ℝ≥0∞) := ENNReal.ofReal_natCast (Nat.ceil y)
            _ = ∑ n ∈ Finset.range (Nat.ceil y), (A n).indicator (fun _ => (1 : ℝ≥0∞)) θ := by
                trans (∑ _n ∈ Finset.range (Nat.ceil y), (1 : ℝ≥0∞))
                · simp
                · refine Finset.sum_congr rfl fun n hn => ?_
                  rw [Set.indicator_of_mem (h_in_A n hn)]
            _ ≤ ∑' n : ℕ, (A n).indicator (fun _ => (1 : ℝ≥0∞)) θ :=
                ENNReal.sum_le_tsum (Finset.range (Nat.ceil y))
    have hsum_geom : Summable (fun n : ℕ => C * r_exp ^ n) :=
      (summable_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left C
    have htsum_eq : (∑' n : ℕ, C * r_exp ^ n) = C_neg := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg hr_lt_one]
    have hlint : (∫⁻ θ, ENNReal.ofReal (g_neg θ) ∂(torusProbMeasure d)) ≤
        ENNReal.ofReal C_neg := by
      calc ∫⁻ θ, ENNReal.ofReal (g_neg θ) ∂(torusProbMeasure d)
          ≤ ∫⁻ θ, (∑' n : ℕ, (A n).indicator (fun _ => (1 : ℝ≥0∞)) θ) ∂(torusProbMeasure d) :=
            lintegral_mono hpt
        _ = ∑' n : ℕ, ∫⁻ θ, (A n).indicator (fun _ => (1 : ℝ≥0∞)) θ ∂(torusProbMeasure d) :=
            lintegral_tsum (fun n => (measurable_const.indicator (hA_meas n)).aemeasurable)
        _ = ∑' n : ℕ, torusProbMeasure d (A n) := by
            congr 1; ext n; exact lintegral_indicator_one (hA_meas n)
        _ ≤ ∑' n : ℕ, ENNReal.ofReal (C * r_exp ^ n) := by
            refine ENNReal.tsum_le_tsum fun n => ?_
            have hs_pos : 0 < Real.exp (-(n : ℝ)) := Real.exp_pos _
            have hs_le : Real.exp (-(n : ℝ)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))
            have h1 := htail u (Real.exp (-(n : ℝ))) hs_pos hs_le
            have hrpow : (Real.exp (-(n : ℝ))) ^ β = r_exp ^ n := by
              rw [← Real.exp_mul]
              dsimp [r_exp]
              rw [← Real.exp_nat_mul]
              congr 1
              ring
            rwa [hrpow] at h1
        _ = ENNReal.ofReal (∑' n : ℕ, C * r_exp ^ n) := by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum_geom]
        _ = ENNReal.ofReal C_neg := by rw [htsum_eq]
    have hg_meas : Measurable g_neg :=
      measurable_const.max (Real.measurable_log.comp (hchar_cont_θ u).norm.measurable).neg
    have hg_int : Integrable g_neg (torusProbMeasure d) := by
      refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun θ => le_max_left 0 _)]
      exact hlint.trans_lt ENNReal.ofReal_lt_top
    have hg_int_le : ∫ θ, g_neg θ ∂(torusProbMeasure d) ≤ C_neg := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun θ => le_max_left 0 _)
        hg_meas.aestronglyMeasurable]
      have hC_neg_nonneg : 0 ≤ C_neg := mul_nonneg hC_pos.le (inv_nonneg.mpr (by linarith))
      calc (∫⁻ θ, ENNReal.ofReal (g_neg θ) ∂(torusProbMeasure d)).toReal
          ≤ (ENNReal.ofReal C_neg).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
        _ = C_neg := ENNReal.toReal_ofReal hC_neg_nonneg
    exact ⟨hg_int, hg_int_le⟩
  have h_pos_int : ∀ u : Fin d → ℝ,
      Integrable (fun θ => max (0 : ℝ) (Real.log ‖charPolySymbol H E u θ‖))
        (torusProbMeasure d) := by
    intro u
    have hmeas : Measurable (fun θ => max (0 : ℝ) (Real.log ‖charPolySymbol H E u θ‖)) :=
      measurable_const.max (Real.measurable_log.comp (hchar_cont_θ u).norm.measurable)
    refine Integrable.of_bound hmeas.aestronglyMeasurable (U u) (Eventually.of_forall fun θ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
    exact max_le (hU_nonneg u) (h_log_le_U u θ)
  have h_decomp : ∀ u θ : Fin d → ℝ,
      Real.log ‖charPolySymbol H E u θ‖ =
        max (0 : ℝ) (Real.log ‖charPolySymbol H E u θ‖) -
          max (0 : ℝ) (-Real.log ‖charPolySymbol H E u θ‖) := by
    intro u θ
    rcases le_or_gt 0 (Real.log ‖charPolySymbol H E u θ‖) with h | h
    · rw [max_eq_right h, max_eq_left (by linarith), sub_zero]
    · rw [max_eq_left h.le, max_eq_right (by linarith), zero_sub, neg_neg]
  have h_int_log : ∀ u : Fin d → ℝ,
      Integrable (fun θ => Real.log ‖charPolySymbol H E u θ‖) (torusProbMeasure d) := by
    intro u
    have h_eq : (fun θ => Real.log ‖charPolySymbol H E u θ‖) =
        fun θ => max (0 : ℝ) (Real.log ‖charPolySymbol H E u θ‖) -
          max (0 : ℝ) (-Real.log ‖charPolySymbol H E u θ‖) := funext (h_decomp u)
    rw [h_eq]
    exact (h_pos_int u).sub (h_neg_part u).1
  have h_bdd_below : BddBelow (Set.range (ronkinReal H E)) := by
    refine ⟨-C_neg, ?_⟩
    rintro _ ⟨u, rfl⟩
    unfold ronkinReal
    have h_eq : (fun θ => Real.log ‖charPolySymbol H E u θ‖) =
        fun θ => max (0 : ℝ) (Real.log ‖charPolySymbol H E u θ‖) -
          max (0 : ℝ) (-Real.log ‖charPolySymbol H E u θ‖) := funext (h_decomp u)
    rw [h_eq, integral_sub (h_pos_int u) (h_neg_part u).1]
    have hpos_ge : 0 ≤ ∫ θ, max (0 : ℝ) (Real.log ‖charPolySymbol H E u θ‖) ∂(torusProbMeasure d) :=
      integral_nonneg (fun _ => le_max_left 0 _)
    linarith [(h_neg_part u).2]
  have h_ronkin_le_U : ∀ u : Fin d → ℝ, ronkinReal H E u ≤ U u := by
    intro u
    unfold ronkinReal
    calc ∫ θ, Real.log ‖charPolySymbol H E u θ‖ ∂(torusProbMeasure d)
        ≤ ∫ _θ, U u ∂(torusProbMeasure d) :=
          integral_mono (h_int_log u) (integrable_const _) (h_log_le_U u)
      _ = U u := by rw [integral_const]; simp
  let R_clip : ℝ → (Fin d → ℝ) → ℝ :=
    fun ε u => ∫ θ, Real.log (max ε ‖charPolySymbol H E u θ‖) ∂(torusProbMeasure d)
  have hR_clip_tendsto : ∀ u : Fin d → ℝ,
      Tendsto (fun n : ℕ => R_clip (((n + 1 : ℕ) : ℝ)⁻¹) u) atTop (nhds (ronkinReal H E u)) := by
    intro u
    unfold ronkinReal
    refine tendsto_integral_of_dominated_convergence
      (fun θ => |Real.log ‖charPolySymbol H E u θ‖|) ?_ (h_int_log u).abs ?_ ?_
    · intro n
      have hε_pos : 0 < (((n + 1 : ℕ) : ℝ)⁻¹) := inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))
      have hc : Continuous (fun θ => Real.log (max (((n + 1 : ℕ) : ℝ)⁻¹) ‖charPolySymbol H E u θ‖)) :=
        (continuous_const.max (hchar_cont_θ u).norm).log
          (fun _ => (lt_of_lt_of_le hε_pos (le_max_left _ _)).ne')
      exact hc.aestronglyMeasurable
    · intro n
      have hae_ne : ∀ᵐ θ ∂(torusProbMeasure d), charPolySymbol H E u θ ≠ 0 :=
        ae_iff.mpr (by simpa using hzero_meas u)
      filter_upwards [hae_ne] with θ hθ
      rw [Real.norm_eq_abs]
      let ε_n : ℝ := (((n + 1 : ℕ) : ℝ)⁻¹)
      have hε_pos : 0 < ε_n := inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))
      have hε_le : ε_n ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
      by_cases hlt : ‖charPolySymbol H E u θ‖ < ε_n
      · rw [max_eq_left hlt.le]
        have hlog_ε : Real.log ε_n ≤ 0 := Real.log_nonpos hε_pos.le hε_le
        have hlog_x : Real.log ‖charPolySymbol H E u θ‖ < Real.log ε_n :=
          Real.log_lt_log (norm_pos_iff.mpr hθ) hlt
        rw [abs_of_nonpos hlog_ε, abs_of_neg (hlog_x.trans_le hlog_ε)]
        linarith
      · rw [max_eq_right (le_of_not_gt hlt)]
    · have hae_ne : ∀ᵐ θ ∂(torusProbMeasure d), charPolySymbol H E u θ ≠ 0 :=
        ae_iff.mpr (by simpa using hzero_meas u)
      filter_upwards [hae_ne] with θ hθ
      have h_inv : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ)⁻¹)) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      have h_max : Tendsto (fun n : ℕ => max (((n + 1 : ℕ) : ℝ)⁻¹) ‖charPolySymbol H E u θ‖)
          atTop (nhds (max 0 ‖charPolySymbol H E u θ‖)) :=
        h_inv.max tendsto_const_nhds
      rw [max_eq_right (norm_nonneg _)] at h_max
      exact (Real.continuousAt_log (norm_ne_zero_iff.mpr hθ)).tendsto.comp h_max
  have h_convex : ConvexOn ℝ Set.univ (ronkinReal H E) := by
    refine ⟨convex_univ, fun u₁ _ u₂ _ α β' hα hβ' hαβ' => ?_⟩
    have h_step : ∀ n : ℕ,
        R_clip (((n + 1 : ℕ) : ℝ)⁻¹) (α • u₁ + β' • u₂) ≤
          α * R_clip (((n + 1 : ℕ) : ℝ)⁻¹) u₁ + β' * R_clip (((n + 1 : ℕ) : ℝ)⁻¹) u₂ := by
      intro n
      have hε_pos : 0 < (((n + 1 : ℕ) : ℝ)⁻¹) := inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))
      exact (ronkin_clipped_convex H E S c hexp' hε_pos).2 trivial trivial hα hβ' hαβ'
    exact le_of_tendsto_of_tendsto
      (hR_clip_tendsto (α • u₁ + β' • u₂))
      (((hR_clip_tendsto u₁).const_mul α).add ((hR_clip_tendsto u₂).const_mul β'))
      (Eventually.of_forall h_step)
  have h_lip : ∀ u v : Fin d → ℝ,
      |ronkinReal H E v - ronkinReal H E u| ≤
        (S_real.sup' hS_real euclidNorm) * euclidNorm (v - u) :=
    AmoebaRonkin.ronkin_convex_lipschitz_and_poly_root_bound.1
      (ronkinReal H E) S_real hS_real (Real.log M_coeff) h_convex h_ronkin_le_U
  exact ⟨⟨C, β, hC_pos, hβ_pos, htail⟩, h_int_log, h_bdd_below, h_convex, h_lip⟩

/-! ## 5. Nonexceptional Energy Corollary and Borel Measurability of `amoebaPotentialReal` -/

/-- Corollary of Lemma 2.1 for nonexceptional energies `[z^0] P_E ≠ 0`. -/
theorem lemma_2_1_of_constCoeff_ne_zero {d b : ℕ} (H : Symbol d b) (E : ℂ)
    (hE : constCoeffCharPoly H E ≠ 0) :
    (∃ (C β : ℝ), 0 < C ∧ 0 < β ∧
      ∀ (u : Fin d → ℝ) (s : ℝ), 0 < s → s ≤ 1 →
        torusProbMeasure d {θ : Fin d → ℝ | ‖charPolySymbol H E u θ‖ < s} ≤
          ENNReal.ofReal (C * s ^ β)) ∧
    (∀ u : Fin d → ℝ, Integrable (fun θ => Real.log ‖charPolySymbol H E u θ‖) (torusProbMeasure d)) ∧
    BddBelow (Set.range (ronkinReal H E)) ∧
    ConvexOn ℝ Set.univ (ronkinReal H E) ∧
    (∃ L_lip : ℝ, 0 ≤ L_lip ∧
      ∀ u v : Fin d → ℝ, |ronkinReal H E v - ronkinReal H E u| ≤ L_lip * euclidNorm (v - u)) := by
  obtain ⟨S, c, hc_ne, hc_out, hc0, hexp⟩ := charPolySymbol_laurent_expansion H E
  have h0S : (0 : Fin d → ℤ) ∈ S := by
    by_contra hnot
    exact hE (hc0 ▸ hc_out 0 hnot)
  have hS : S.Nonempty := ⟨0, h0S⟩
  have hsite0 : siteToReal (0 : Fin d → ℤ) = (0 : Fin d → ℝ) := by
    ext j; simp [siteToReal]
  have h0_img : (0 : Fin d → ℝ) ∈ (S.image siteToReal : Finset (Fin d → ℝ)) := by
    rw [← hsite0]
    exact Finset.mem_image_of_mem siteToReal h0S
  have hzero : (0 : Fin d → ℝ) ∈
      convexHull ℝ ((S.image siteToReal : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) :=
    subset_convexHull ℝ _ h0_img
  obtain ⟨h1, h2, h3, h4, h5⟩ := lemma_2_1_ronkin_properties H E S c hS hc_ne hexp hzero
  refine ⟨h1, h2, h3, h4, (S.image siteToReal).sup' (hS.image siteToReal) euclidNorm, ?_, h5⟩
  have h0_norm : 0 ≤ euclidNorm (0 : Fin d → ℝ) := Real.sqrt_nonneg _
  exact h0_norm.trans (Finset.le_sup' euclidNorm h0_img)

private lemma measurable_of_eq_outside_finset :
    ∀ (F : Finset ℂ) {f g : ℂ → ℝ},
      Measurable g → (∀ E : ℂ, E ∉ (F : Set ℂ) → f E = g E) → Measurable f := by
  intro F
  induction F using Finset.cons_induction with
  | empty =>
    intro f g hg hfg
    have heq : f = g := funext fun E => hfg E (by simp)
    rwa [heq]
  | cons z₀ F hz₀ ih =>
    intro f g hg hfg
    let g' : ℂ → ℝ := fun E => if E = z₀ then f z₀ else g E
    have hg'_meas : Measurable g' :=
      Measurable.ite (measurableSet_singleton z₀) measurable_const hg
    refine ih hg'_meas fun E hE => ?_
    dsimp [g']
    by_cases hEz : E = z₀
    · subst hEz; simp
    · simp only [hEz, ↓reduceIte]
      apply hfg E
      simp [hEz, hE]

/-- Borel measurability of `E ↦ amoebaPotentialReal H E` on `ℂ` (Section 8: `R_E(u)` is
continuous in `u`, so the infimum equals the countable infimum over `Fin d → ℚ`). -/
theorem measurable_amoebaPotentialReal {d b : ℕ} (H : Symbol d b) :
    Measurable (fun E : ℂ => amoebaPotentialReal H E) := by
  -- 1. For every fixed `u : Fin d → ℝ`, `E ↦ ronkinReal H E u` is measurable
  have h_meas_ronkin : ∀ u : Fin d → ℝ, Measurable (fun E : ℂ => ronkinReal H E u) := by
    intro u
    unfold ronkinReal
    let f : ℂ → (Fin d → ℝ) → ℝ := fun E θ => Real.log ‖charPolySymbol H E u θ‖
    have hcont_char : Continuous (Function.uncurry (fun E (θ : Fin d → ℝ) => charPolySymbol H E u θ)) := by
      -- Expand `det(evalSymbolExp H u θ - E • 1)` via Leibniz
      have h_eq : Function.uncurry (fun E (θ : Fin d → ℝ) => charPolySymbol H E u θ) =
          fun p : ℂ × (Fin d → ℝ) =>
            ∑ σ : Equiv.Perm (Fin b), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              ∏ i : Fin b, ((evalSymbolExp H u p.2 - p.1 • (1 : Matrix (Fin b) (Fin b) ℂ)) (σ i) i) := by
        ext ⟨E', θ'⟩
        simp only [Function.uncurry_apply_pair, charPolySymbol]
        rw [Matrix.det_apply']
      rw [h_eq]
      refine continuous_finsetSum _ fun σ _ => continuous_const.mul ?_
      refine continuous_finsetProd _ fun i _ => ?_
      simp only [evalSymbolExp, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      fun_prop
    have hf_meas : Measurable (Function.uncurry f) :=
      Real.measurable_log.comp hcont_char.norm.measurable
    exact hf_meas.stronglyMeasurable.integral_prod_right.measurable
  -- 2. Countable infimum over `Fin d → ℚ` is measurable
  let castQ : (Fin d → ℚ) → (Fin d → ℝ) := fun q j => (q j : ℝ)
  let g : ℂ → ℝ := fun E => ⨅ q : Fin d → ℚ, ronkinReal H E (castQ q)
  have hg_meas : Measurable g := Measurable.iInf (fun q => h_meas_ronkin (castQ q))
  -- 3. On `{E | constCoeffCharPoly H E ≠ 0}`, `amoebaPotentialReal H E = g E`
  have hZ : {E : ℂ | constCoeffCharPoly H E = 0}.Finite := constCoeffCharPoly_zeros_finite H
  refine measurable_of_eq_outside_finset hZ.toFinset hg_meas fun E hE_not => ?_
  have hE : constCoeffCharPoly H E ≠ 0 := by
    intro h0
    exact hE_not (hZ.mem_toFinset.mpr h0)
  obtain ⟨_, _, h_bdd, _, L_lip, hL_nonneg, h_lip⟩ := lemma_2_1_of_constCoeff_ne_zero H E hE
  unfold amoebaPotentialReal
  dsimp [g]
  have h_bdd_q : BddBelow (Set.range (fun q : Fin d → ℚ => ronkinReal H E (castQ q))) := by
    refine h_bdd.mono ?_
    rintro _ ⟨q, rfl⟩
    exact ⟨castQ q, rfl⟩
  apply le_antisymm
  · refine le_ciInf fun q => csInf_le h_bdd ⟨castQ q, rfl⟩
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨u, rfl⟩
    apply le_of_forall_pos_lt_add
    intro ε hε
    let δ : ℝ := ε / ((L_lip + 1) * (Real.sqrt (d : ℝ) + 1))
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      exact div_pos hε (mul_pos (by linarith) (by positivity))
    choose q hq_lo hq_hi using fun j : Fin d =>
      exists_rat_btwn (by linarith : u j - δ < u j + δ)
    have hq_dist : ∀ j : Fin d, |(q j : ℝ) - u j| < δ := by
      intro j
      rw [abs_sub_lt_iff]
      constructor <;> linarith [hq_lo j, hq_hi j]
    have h_enorm : euclidNorm (castQ q - u) ≤ Real.sqrt (d : ℝ) * δ := by
      unfold euclidNorm
      have hsum_le : ∑ j : Fin d, (castQ q j - u j) ^ 2 ≤ (d : ℝ) * δ ^ 2 := by
        calc ∑ j : Fin d, (castQ q j - u j) ^ 2
            = ∑ j : Fin d, |(q j : ℝ) - u j| ^ 2 := by
                refine Finset.sum_congr rfl fun j _ => (sq_abs _).symm
          _ ≤ ∑ _j : Fin d, δ ^ 2 :=
                Finset.sum_le_sum fun j _ =>
                  pow_le_pow_left₀ (abs_nonneg _) (hq_dist j).le 2
          _ = (d : ℝ) * δ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      calc Real.sqrt (∑ j : Fin d, (castQ q j - u j) ^ 2)
          ≤ Real.sqrt ((d : ℝ) * δ ^ 2) := Real.sqrt_le_sqrt hsum_le
        _ = Real.sqrt (d : ℝ) * Real.sqrt (δ ^ 2) := Real.sqrt_mul (Nat.cast_nonneg d) _
        _ = Real.sqrt (d : ℝ) * δ := by rw [Real.sqrt_sq hδ_pos.le]
    have h_diff : ronkinReal H E (castQ q) - ronkinReal H E u < ε := by
      have h1 := (le_abs_self _).trans (h_lip u (castQ q))
      have h2 : L_lip * euclidNorm (castQ q - u) ≤ L_lip * (Real.sqrt (d : ℝ) * δ) :=
        mul_le_mul_of_nonneg_left h_enorm hL_nonneg
      have h3 : L_lip * (Real.sqrt (d : ℝ) * δ) < ε := by
        dsimp [δ]
        have hden : 0 < (L_lip + 1) * (Real.sqrt (d : ℝ) + 1) :=
          mul_pos (by linarith) (by positivity)
        calc L_lip * (Real.sqrt (d : ℝ) * (ε / ((L_lip + 1) * (Real.sqrt (d : ℝ) + 1))))
            = ε * ((L_lip * Real.sqrt (d : ℝ)) / ((L_lip + 1) * (Real.sqrt (d : ℝ) + 1))) := by
              ring
          _ < ε * 1 := by
              refine mul_lt_mul_of_pos_left ?_ hε
              rw [div_lt_one hden]
              nlinarith [Real.sqrt_nonneg (d : ℝ)]
          _ = ε := mul_one ε
      linarith
    calc (⨅ q' : Fin d → ℚ, ronkinReal H E (castQ q'))
        ≤ ronkinReal H E (castQ q) := ciInf_le h_bdd_q q
      _ < ronkinReal H E u + ε := by linarith

end AmoebaRonkin.Pipeline.WP1_Ronkin
end
