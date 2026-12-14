/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import AmoebaRonkin.Defs.Core
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Sections 5 & 6 Proofs: Projection DPP Hoeffding/PGF & Surface Flow / Hall Matching -/

@[expose] public section
noncomputable section

namespace AmoebaRonkin.Proofs.Section5DPPAndFlow

open Matrix Finset

private lemma bernoulli_mgf_pos {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 < 1 - p + p * Real.exp t := by
  have hexp : 0 < Real.exp t := Real.exp_pos t
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · norm_num
  · have hmul : 0 < p * Real.exp t := mul_pos hp_pos hexp
    linarith

private lemma bernoulli_hoeffding_log_mgf (p t : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.log (1 - p + p * Real.exp t) ≤ p * t + t ^ 2 / 8 := by
  let denom : ℝ → ℝ := fun x => 1 - p + p * Real.exp x
  let q : ℝ → ℝ := fun x => p * Real.exp x / denom x
  let g : ℝ → ℝ := fun x => p * x + x ^ 2 / 8 - Real.log (denom x)
  let g' : ℝ → ℝ := fun x => p + x / 4 - q x
  have hden_pos : ∀ x : ℝ, 0 < denom x := fun x => bernoulli_mgf_pos hp0 hp1
  have hq_nonneg : ∀ x : ℝ, 0 ≤ q x := fun x =>
    div_nonneg (mul_nonneg hp0 (le_of_lt (Real.exp_pos x))) (le_of_lt (hden_pos x))
  have hq_le_one : ∀ x : ℝ, q x ≤ 1 := fun x => by
    rw [div_le_one (hden_pos x)]
    change p * Real.exp x ≤ 1 - p + p * Real.exp x
    linarith
  have hderiv_den : ∀ x : ℝ, HasDerivAt denom (p * Real.exp x) x := fun x => by
    have h2 : HasDerivAt (fun y : ℝ => p * Real.exp y) (p * Real.exp x) x :=
      (Real.hasDerivAt_exp x).const_mul p
    exact h2.const_add (1 - p)
  have hderiv_g : ∀ x : ℝ, HasDerivAt g (g' x) x := fun x => by
    have h1 : HasDerivAt (fun y : ℝ => p * y) (p * 1) x := (hasDerivAt_id x).const_mul p
    have h2 : HasDerivAt (fun y : ℝ => y ^ 2 / 8) (((2 : ℕ) : ℝ) * x ^ (2 - 1) / 8) x :=
      ((hasDerivAt_pow 2 x).div_const 8)
    have h3 : HasDerivAt (fun y : ℝ => Real.log (denom y)) (p * Real.exp x / denom x) x :=
      (hderiv_den x).log (ne_of_gt (hden_pos x))
    have hcomb := (h1.add h2).sub h3
    convert hcomb using 1
    simp only [g', q]
    ring
  have hderiv_q : ∀ x : ℝ, HasDerivAt q (q x * (1 - q x)) x := fun x => by
    have hnum : HasDerivAt (fun y : ℝ => p * Real.exp y) (p * Real.exp x) x :=
      (Real.hasDerivAt_exp x).const_mul p
    have hdiv := hnum.div (hderiv_den x) (ne_of_gt (hden_pos x))
    convert hdiv using 1
    have hdne : 1 - p + p * Real.exp x ≠ 0 := ne_of_gt (hden_pos x)
    simp only [q, denom]
    field_simp [hdne]
  have hderiv_g' : ∀ x : ℝ, HasDerivAt g' (1 / 4 - q x * (1 - q x)) x := fun x => by
    have h1 : HasDerivAt (fun _ : ℝ => p) 0 x := hasDerivAt_const x p
    have h2 : HasDerivAt (fun y : ℝ => y / 4) (1 / 4) x := (hasDerivAt_id x).div_const 4
    have hcomb := (h1.add h2).sub (hderiv_q x)
    convert hcomb using 1
    ring
  have hg'_mono : Monotone g' := by
    apply monotone_of_deriv_nonneg
    · exact fun x => (hderiv_g' x).differentiableAt
    · intro x
      rw [(hderiv_g' x).deriv]
      have hsq : 1 / 4 - q x * (1 - q x) = (q x - 1 / 2) ^ 2 := by ring
      rw [hsq]
      exact sq_nonneg _
  have hg'0 : g' 0 = 0 := by
    simp [g', q, denom]
  have hg0 : g 0 = 0 := by
    simp [g, denom]
  have hgt : 0 ≤ g t := by
    rcases le_total 0 t with ht | ht
    · have hmono : MonotoneOn g (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact (continuous_iff_continuousAt.mpr
            fun x => (hderiv_g x).differentiableAt.continuousAt).continuousOn
        · exact fun x _ => (hderiv_g x).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [(hderiv_g x).deriv]
          have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
          rw [← hg'0]
          exact hg'_mono hx0
      rw [← hg0]
      exact hmono (Set.mem_Ici.mpr (le_refl 0)) ht ht
    · have hanti : AntitoneOn g (Set.Iic 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Iic 0)
        · exact (continuous_iff_continuousAt.mpr
            fun x => (hderiv_g x).differentiableAt.continuousAt).continuousOn
        · exact fun x _ => (hderiv_g x).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [(hderiv_g x).deriv]
          have hx0 : x ≤ 0 := le_of_lt (by simpa [interior_Iic] using hx)
          rw [← hg'0]
          exact hg'_mono hx0
      rw [← hg0]
      exact hanti ht (Set.mem_Iic.mpr (le_refl 0)) ht
  have hgt' : 0 ≤ p * t + t ^ 2 / 8 - Real.log (1 - p + p * Real.exp t) := hgt
  linarith

theorem bernoulli_hoeffding_and_pgf_bound_proof :
    (∀ (p t : ℝ), 0 ≤ p → p ≤ 1 →
      Real.log (1 - p + p * Real.exp t) ≤ p * t + t ^ 2 / 8) ∧
    (∀ {m : ℕ}, 1 ≤ m → ∀ (p : Fin m → ℝ) (s : ℝ),
      (∀ i, 0 ≤ p i ∧ p i ≤ 1) → 0 ≤ s →
      let t : ℝ := 4 * s / (m : ℝ)
      Real.exp (-t * s) * ∏ i : Fin m, (Real.exp (-p i * t) * (1 - p i + p i * Real.exp t)) ≤
        Real.exp (-2 * s ^ 2 / (m : ℝ))) := by
  refine ⟨fun p t hp0 hp1 => bernoulli_hoeffding_log_mgf p t hp0 hp1, ?_⟩
  intro m hm p s hp hs
  dsimp only
  set t : ℝ := 4 * s / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hfactor : ∀ i : Fin m,
      Real.exp (-p i * t) * (1 - p i + p i * Real.exp t) ≤ Real.exp (t ^ 2 / 8) := by
    intro i
    have hpos : 0 < 1 - p i + p i * Real.exp t := bernoulli_mgf_pos (hp i).1 (hp i).2
    have hlog := bernoulli_hoeffding_log_mgf (p i) t (hp i).1 (hp i).2
    have hexp_le : 1 - p i + p i * Real.exp t ≤ Real.exp (p i * t + t ^ 2 / 8) := by
      have h1 := Real.exp_le_exp.mpr hlog
      rwa [Real.exp_log hpos] at h1
    calc Real.exp (-p i * t) * (1 - p i + p i * Real.exp t)
        ≤ Real.exp (-p i * t) * Real.exp (p i * t + t ^ 2 / 8) :=
          mul_le_mul_of_nonneg_left hexp_le (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-p i * t + (p i * t + t ^ 2 / 8)) := (Real.exp_add _ _).symm
      _ = Real.exp (t ^ 2 / 8) := by ring_nf
  have hprod_le :
      ∏ i : Fin m, (Real.exp (-p i * t) * (1 - p i + p i * Real.exp t)) ≤
        Real.exp ((m : ℝ) * (t ^ 2 / 8)) := by
    calc ∏ i : Fin m, (Real.exp (-p i * t) * (1 - p i + p i * Real.exp t))
        ≤ ∏ _i : Fin m, Real.exp (t ^ 2 / 8) := by
          apply Finset.prod_le_prod₀
          · intro i _
            exact mul_nonneg (le_of_lt (Real.exp_pos _))
              (le_of_lt (bernoulli_mgf_pos (hp i).1 (hp i).2))
          · intro i _
            exact hfactor i
      _ = (Real.exp (t ^ 2 / 8)) ^ m := by
          simp [Finset.prod_const, Finset.card_univ]
      _ = Real.exp ((m : ℝ) * (t ^ 2 / 8)) := (Real.exp_nat_mul (t ^ 2 / 8) m).symm
  calc Real.exp (-t * s) * ∏ i : Fin m, (Real.exp (-p i * t) * (1 - p i + p i * Real.exp t))
      ≤ Real.exp (-t * s) * Real.exp ((m : ℝ) * (t ^ 2 / 8)) :=
        mul_le_mul_of_nonneg_left hprod_le (le_of_lt (Real.exp_pos _))
    _ = Real.exp (-t * s + (m : ℝ) * (t ^ 2 / 8)) := (Real.exp_add _ _).symm
    _ = Real.exp (-2 * s ^ 2 / (m : ℝ)) := by
        congr 1
        simp only [t]
        field_simp [hm_ne]
        ring

theorem hermitian_det_pgf_eigenvalue_product_proof
    {m : ℕ} (U : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam : Fin m → ℂ) (z : ℂ) :
    let K : Matrix (Fin m) (Fin m) ℂ := U.val * Matrix.diagonal lam * U.inv
    ((1 : Matrix (Fin m) (Fin m) ℂ) + (z - 1) • K).det =
      ∏ i : Fin m, (1 - lam i + lam i * z) := by
  dsimp only
  have hconj :
      (1 : Matrix (Fin m) (Fin m) ℂ) + (z - 1) • (U.val * Matrix.diagonal lam * U.inv) =
        U.val * Matrix.diagonal (fun i => 1 - lam i + lam i * z) * U.inv := by
    have h1 : (1 : Matrix (Fin m) (Fin m) ℂ) = U.val * (1 : Matrix (Fin m) (Fin m) ℂ) * U.inv := by
      simp
    have h2 : (z - 1) • (U.val * Matrix.diagonal lam * U.inv) =
        U.val * ((z - 1) • Matrix.diagonal lam) * U.inv := by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    have hdiag : (1 : Matrix (Fin m) (Fin m) ℂ) + (z - 1) • Matrix.diagonal lam =
        Matrix.diagonal (fun i => 1 - lam i + lam i * z) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
        ring
      · simp [hij]
    rw [h1, h2, ← Matrix.add_mul, ← Matrix.mul_add, hdiag]
  rw [hconj, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hUdet : U.val.det * U.inv.det = 1 := by
    rw [← Matrix.det_mul, U.val_inv, Matrix.det_one]
  calc U.val.det * (∏ i : Fin m, (1 - lam i + lam i * z)) * U.inv.det
      = (U.val.det * U.inv.det) * (∏ i : Fin m, (1 - lam i + lam i * z)) := by ring
    _ = ∏ i : Fin m, (1 - lam i + lam i * z) := by rw [hUdet, one_mul]

theorem surface_prefix_flow_conservation_and_load_proof
    {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ) :
    let μ : ℝ := (∑ i : Fin n, a i) / (n : ℝ)
    prefixLineFlow a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = 0 ∧
    (∀ (k : ℕ) (hk : k < n),
      prefixLineFlow a ⟨k, hk⟩ -
        (if 0 < k then prefixLineFlow a ⟨k - 1, Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk⟩ else 0) =
        a ⟨k, hk⟩ - μ) ∧
    (∀ (M : ℝ), (∀ i : Fin n, |a i| ≤ M) →
      ∀ k : Fin n, |prefixLineFlow a k| ≤ 2 * (n : ℝ) * M) := by
  dsimp only
  set μ : ℝ := (∑ i : Fin n, a i) / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: terminal flow is zero
    unfold prefixLineFlow
    have hfilt :
        Finset.univ.filter (fun i : Fin n => i ≤ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) =
          Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
      have := i.isLt
      omega
    rw [hfilt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hn_ne]
    ring
  · -- Part 2: discrete divergence at every k < n
    intro k hk
    by_cases hk0 : 0 < k
    · simp only [hk0, ↓reduceIte]
      unfold prefixLineFlow
      have hfilt :
          Finset.univ.filter (fun i : Fin n => i ≤ ⟨k, hk⟩) =
            insert ⟨k, hk⟩
              (Finset.univ.filter
                (fun i : Fin n => i ≤ ⟨k - 1, Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk⟩)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.le_def, Fin.ext_iff]
        omega
      have hnotmem :
          (⟨k, hk⟩ : Fin n) ∉
            Finset.univ.filter
              (fun i : Fin n => i ≤ ⟨k - 1, Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk⟩) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
        omega
      rw [hfilt, Finset.sum_insert hnotmem]
      ring
    · simp only [hk0, ↓reduceIte, sub_zero]
      unfold prefixLineFlow
      have hfilt :
          Finset.univ.filter (fun i : Fin n => i ≤ ⟨k, hk⟩) = {⟨k, hk⟩} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.le_def, Fin.ext_iff]
        omega
      rw [hfilt, Finset.sum_singleton]
  · -- Part 3: uniform load bound |prefixLineFlow a k| ≤ 2 * n * M
    intro M hM k
    have hM0 : 0 ≤ M := le_trans (abs_nonneg (a ⟨0, hn⟩)) (hM ⟨0, hn⟩)
    have hμ : |μ| ≤ M := by
      simp only [μ, abs_div, abs_of_pos hn_pos]
      rw [div_le_iff₀ hn_pos]
      calc |∑ i : Fin n, a i|
          ≤ ∑ i : Fin n, |a i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, M := Finset.sum_le_sum (fun i _ => hM i)
        _ = (n : ℝ) * M := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = M * (n : ℝ) := mul_comm _ _
    have hterm : ∀ i : Fin n, |a i - μ| ≤ 2 * M := fun i => by
      calc |a i - μ| ≤ |a i| + |μ| := abs_sub (a i) μ
        _ ≤ M + M := add_le_add (hM i) hμ
        _ = 2 * M := by ring
    unfold prefixLineFlow
    set S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i ≤ k)
    have hcard : (S.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by simpa [Fintype.card_fin] using Finset.card_le_univ S : S.card ≤ n)
    calc |∑ i ∈ S, (a i - μ)|
        ≤ ∑ i ∈ S, |a i - μ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ S, (2 * M) := Finset.sum_le_sum (fun i _ => hterm i)
      _ = (S.card : ℝ) * (2 * M) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (2 * M) := mul_le_mul_of_nonneg_right hcard (by linarith)
      _ = 2 * (n : ℝ) * M := by ring

theorem doubly_stochastic_hall_perfect_matching_proof
    {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsDoublyStochastic P) :
    (∀ S : Finset (Fin n),
      S.card ≤ (S.biUnion fun i => Finset.univ.filter (fun j => 0 < P i j)).card) ∧
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, 0 < P i (σ i) := by
  have hHall : ∀ S : Finset (Fin n),
      S.card ≤ (S.biUnion fun i => Finset.univ.filter (fun j => 0 < P i j)).card := by
    intro S
    set T : Finset (Fin n) := S.biUnion fun i => Finset.univ.filter (fun j => 0 < P i j)
    have hreal : (S.card : ℝ) ≤ (T.card : ℝ) := by
      have hS_eq : (S.card : ℝ) = ∑ i ∈ S, ∑ j ∈ T, P i j := by
        calc (S.card : ℝ)
            = ∑ _i ∈ S, (1 : ℝ) := by simp [Finset.sum_const]
          _ = ∑ i ∈ S, ∑ j : Fin n, P i j := by
                refine Finset.sum_congr rfl fun i _ => (hP.2.1 i).symm
          _ = ∑ i ∈ S, ∑ j ∈ T, P i j := by
                refine Finset.sum_congr rfl fun i hi => ?_
                symm
                apply Finset.sum_subset (Finset.subset_univ T)
                intro j _ hjT
                have hle : P i j ≤ 0 := by
                  by_contra hlt
                  push Not at hlt
                  exact hjT (Finset.mem_biUnion.mpr ⟨i, hi,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩⟩)
                exact le_antisymm hle (hP.1 i j)
      rw [hS_eq, Finset.sum_comm (f := fun i j => P i j)]
      calc ∑ j ∈ T, ∑ i ∈ S, P i j
          ≤ ∑ j ∈ T, ∑ i : Fin n, P i j := by
            refine Finset.sum_le_sum fun j _ => ?_
            exact Finset.sum_le_univ_sum_of_nonneg (fun i => hP.1 i j)
        _ = ∑ _j ∈ T, (1 : ℝ) := Finset.sum_congr rfl fun j _ => hP.2.2 j
        _ = (T.card : ℝ) := by simp [Finset.sum_const]
    exact_mod_cast hreal
  refine ⟨hHall, ?_⟩
  rcases (Finset.all_card_le_biUnion_card_iff_exists_injective
    (t := fun i : Fin n => Finset.univ.filter (fun j => 0 < P i j))).mp hHall with
    ⟨f, hf_inj, hf_mem⟩
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), ?_⟩
  intro i
  exact (Finset.mem_filter.mp (hf_mem i)).2

end AmoebaRonkin.Proofs.Section5DPPAndFlow
end
