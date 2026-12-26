/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import AmoebaRonkin.Defs.Model
public import AmoebaRonkin.Paper.Statements
public import AmoebaRonkin.Foundations.WeylSingularValues
public import AmoebaRonkin.Pipeline.WP1_Ronkin
public import AmoebaRonkin.Pipeline.WP3_LocalVolume
public import AmoebaRonkin.Pipeline.WP4_TorusCutting
public import AmoebaRonkin.Pipeline.WP8a_EntrywiseAndRotation
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # WP8b: Lemma 7.1 (Uniform Upper Estimate) & Matching Coefficient Extraction `Q(0) = ±ε^{m_*} D_0`

Proves:
1. **Lemma 7.1** (`lemma_7_1_clipped_trace_upper`): For EVERY `H : Symbol d b`, EVERY `E : ℂ`
   (including `P_E ≡ 0` and `0 ∉ conv S` for Corollary 9.1!), EVERY fixed finite tilt `u ∈ ℝ^d`,
   and EVERY clipping threshold `Q' > 0`, uniformly over all bounded entry values `‖z_e‖ ≤ B0`:
   `N_L⁻¹ log |det(X_L(z) - E I)| ≤ (∫_𝕋^d max(-Q', log |P_E(e^{u + iθ})|) dm(θ)) + o(1)`.
   Also includes the Gaussian-collar variant with growing truncation bound `T_L` (`(w/L) log(1+T_L) → 0`).
2. **Fourier coefficient upper bound for `Q`** (`fourier_matched_coeff_norm_le`): Since `B0 ≥ 1`,
   `‖Q(u)‖ ≤ sup_{‖z_m‖ = 1} ‖P(z_m, u)‖`, transferring the uniform upper bound from `P` to `Q`.
3. **Matching coefficient extraction** (`matching_coeff_extraction_Q0`): Extracting the linear
   term in all `m_*` matched collar variables `eMatch` from `P(z) = det(X_L(z) - E I)` gives a
   multiaffine polynomial `Q` in the unmatched variables with `‖Q(0)‖ = (ε L)^{m_*} * ‖D_0‖`.
4. **Uniform operator norm / spectral radius bound** (`perturbedMatrix_eigenvalue_bound`): For
   bounded disorder (`‖z_e‖ ≤ B0`) and bounded `ε_L`, all eigenvalues of `X_L(z)` lie in a common
   compact disk `{|λ| ≤ R_spec}` (used in Section 8). -/

@[expose] public section
noncomputable section

namespace AmoebaRonkin.Pipeline.WP8b_UpperBoundAndMatching

open Matrix Finset Filter MeasureTheory BigOperators
open scoped Topology Matrix InnerProductSpace
open AmoebaRonkin.Foundations.WeylSingularValues
open AmoebaRonkin.Pipeline.WP3_LocalVolume
open AmoebaRonkin.Pipeline.WP4_TorusCutting
open AmoebaRonkin.Pipeline.WP8a_EntrywiseAndRotation

/-! ### Part 1: Multiaffine, determinant, and row/column helpers -/

private lemma sum_finset_alt_succ {m : ℕ} (f : (Fin (m + 1) → ℂ) → ℂ) :
    (∑ s : Finset (Fin (m + 1)),
      ((-1 : ℂ) ^ (m + 1 - s.card)) *
        f (fun i => if i ∈ s then (1 : ℂ) else 0)) =
    ∑ s' : Finset (Fin m),
      ((-1 : ℂ) ^ (m - s'.card)) *
        (f (Fin.cons (α := fun _ => ℂ) 1 (fun i => if i ∈ s' then (1 : ℂ) else 0)) -
         f (Fin.cons (α := fun _ => ℂ) 0 (fun i => if i ∈ s' then (1 : ℂ) else 0))) := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin (m + 1))))
    (fun s => (0 : Fin (m + 1)) ∈ s)]
  have h1 :
      (∑ s ∈ (Finset.univ : Finset (Finset (Fin (m + 1)))).filter (fun s => (0 : Fin (m + 1)) ∈ s),
        ((-1 : ℂ) ^ (m + 1 - s.card)) * f (fun i => if i ∈ s then (1 : ℂ) else 0)) =
      ∑ s' : Finset (Fin m),
        ((-1 : ℂ) ^ (m - s'.card)) *
          f (Fin.cons (α := fun _ => ℂ) 1 (fun i => if i ∈ s' then (1 : ℂ) else 0)) := by
    refine (Finset.sum_nbij (fun s' : Finset (Fin m) => insert (0 : Fin (m + 1)) (s'.map (Fin.succEmb m)))
      ?_ ?_ ?_ ?_).symm
    · intro s' _
      simp
    · intro a _ b _ hab
      dsimp only at hab
      ext i
      have hmem : Fin.succ i ∈ insert (0 : Fin (m + 1)) (a.map (Fin.succEmb m)) ↔
          Fin.succ i ∈ insert (0 : Fin (m + 1)) (b.map (Fin.succEmb m)) := by rw [hab]
      simpa [Fin.succ_ne_zero] using hmem
    · intro s hs
      have h0 : (0 : Fin (m + 1)) ∈ s := (Finset.mem_filter.mp hs).2
      refine ⟨Finset.univ.filter (fun i : Fin m => Fin.succ i ∈ s), Finset.mem_univ _, ?_⟩
      ext j
      refine Fin.cases ?_ ?_ j
      · simp [h0]
      · intro i
        simp [Fin.succ_ne_zero]
    · intro s' _
      have h0not : (0 : Fin (m + 1)) ∉ s'.map (Fin.succEmb m) := by simp
      have hcard : (insert (0 : Fin (m + 1)) (s'.map (Fin.succEmb m))).card = s'.card + 1 := by
        rw [Finset.card_insert_of_notMem h0not, Finset.card_map]
      have hfun :
          (fun i : Fin (m + 1) => if i ∈ insert (0 : Fin (m + 1)) (s'.map (Fin.succEmb m)) then (1 : ℂ) else 0) =
          Fin.cons (α := fun _ => ℂ) 1 (fun i => if i ∈ s' then (1 : ℂ) else 0) := by
        ext j
        refine Fin.cases ?_ ?_ j
        · simp
        · intro i
          simp [Fin.succ_ne_zero]
      rw [hcard, hfun]
      congr 2
      omega
  have h2 :
      (∑ s ∈ (Finset.univ : Finset (Finset (Fin (m + 1)))).filter (fun s => (0 : Fin (m + 1)) ∉ s),
        ((-1 : ℂ) ^ (m + 1 - s.card)) * f (fun i => if i ∈ s then (1 : ℂ) else 0)) =
      ∑ s' : Finset (Fin m),
        - (((-1 : ℂ) ^ (m - s'.card)) *
          f (Fin.cons (α := fun _ => ℂ) 0 (fun i => if i ∈ s' then (1 : ℂ) else 0))) := by
    refine (Finset.sum_nbij (fun s' : Finset (Fin m) => s'.map (Fin.succEmb m)) ?_ ?_ ?_ ?_).symm
    · intro s' _
      simp
    · intro a _ b _ hab
      dsimp only at hab
      ext i
      have hmem : Fin.succ i ∈ a.map (Fin.succEmb m) ↔ Fin.succ i ∈ b.map (Fin.succEmb m) := by rw [hab]
      simpa using hmem
    · intro s hs
      have h0 : (0 : Fin (m + 1)) ∉ s := (Finset.mem_filter.mp hs).2
      refine ⟨Finset.univ.filter (fun i : Fin m => Fin.succ i ∈ s), Finset.mem_univ _, ?_⟩
      ext j
      refine Fin.cases ?_ ?_ j
      · simp [h0]
      · intro i
        simp
    · intro s' _
      have hcard : (s'.map (Fin.succEmb m)).card = s'.card := Finset.card_map _
      have hle : s'.card ≤ m := by
        simpa using Finset.card_le_univ s'
      have hexp : m + 1 - s'.card = (m - s'.card) + 1 := by omega
      have hfun :
          (fun i : Fin (m + 1) => if i ∈ s'.map (Fin.succEmb m) then (1 : ℂ) else 0) =
          Fin.cons (α := fun _ => ℂ) 0 (fun i => if i ∈ s' then (1 : ℂ) else 0) := by
        ext j
        refine Fin.cases ?_ ?_ j
        · simp
        · intro i
          simp
      rw [hcard, hexp, pow_succ, hfun]
      ring
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s' _ => ?_
  ring

private lemma det_single_entry_affine {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M0 : Matrix ι ι ℂ) (r0 c0 : ι) (bval : ℂ) :
    ∃ (A0 B1 : ℂ), ∀ t : ℂ,
      (Matrix.of fun r c => M0 r c + if r = r0 ∧ c = c0 then bval * t else 0).det = A0 + B1 * t := by
  have hterm : ∀ σ : Equiv.Perm ι,
      ∃ (a b : ℂ), ∀ t : ℂ,
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i : ι, (M0 (σ i) i + if σ i = r0 ∧ i = c0 then bval * t else 0) = a + b * t := by
    intro σ
    by_cases hσ : σ c0 = r0
    · refine ⟨((Equiv.Perm.sign σ : ℤ) : ℂ) * (M0 r0 c0 * ∏ i ∈ Finset.univ.erase c0, M0 (σ i) i),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * (bval * ∏ i ∈ Finset.univ.erase c0, M0 (σ i) i), fun t => ?_⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c0)]
      have hrest :
          ∏ i ∈ Finset.univ.erase c0, (M0 (σ i) i + if σ i = r0 ∧ i = c0 then bval * t else 0) =
          ∏ i ∈ Finset.univ.erase c0, M0 (σ i) i := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ c0 := Finset.ne_of_mem_erase hi
        simp [hne]
      rw [hrest, hσ]
      simp only [and_self, ↓reduceIte]
      ring
    · refine ⟨((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : ι, M0 (σ i) i, 0, fun t => ?_⟩
      have hall :
          ∏ i : ι, (M0 (σ i) i + if σ i = r0 ∧ i = c0 then bval * t else 0) =
          ∏ i : ι, M0 (σ i) i := by
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hi : i = c0
        · subst hi; simp [hσ]
        · simp [hi]
      rw [hall]
      ring
  choose a b hab using hterm
  refine ⟨∑ σ : Equiv.Perm ι, a σ, ∑ σ : Equiv.Perm ι, b σ, fun t => ?_⟩
  simp only [Matrix.det_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
  have hsum :
      (∑ σ : Equiv.Perm ι,
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i : ι, (M0 (σ i) i + if σ i = r0 ∧ i = c0 then bval * t else 0)) =
      ∑ σ : Equiv.Perm ι, (a σ + b σ * t) :=
    Finset.sum_congr rfl fun σ _ => hab σ t
  rw [hsum, Finset.sum_add_distrib, ← Finset.sum_mul]

private lemma multiaffine_diag_poly :
    ∀ {m : ℕ} (f : (Fin m → ℂ) → ℂ),
      IsMultiaffine f →
      ∃ p : Polynomial ℂ,
        p.natDegree ≤ m ∧
        (∀ t : ℂ, p.eval t = f (fun _ => t)) ∧
        p.coeff m =
          ∑ s : Finset (Fin m),
            ((-1 : ℂ) ^ (m - s.card)) * f (fun i => if i ∈ s then (1 : ℂ) else 0)
  | 0, f, _ => by
      refine ⟨Polynomial.C (f Fin.elim0), by simp, ?_, ?_⟩
      · intro t
        simp only [Polynomial.eval_C]
        congr 1; ext i; exact i.elim0
      · simp only [Polynomial.coeff_C_zero, Nat.zero_sub]
        rw [Fintype.sum_unique]
        have hdef : (default : Finset (Fin 0)) = ∅ := Subsingleton.elim _ _
        rw [hdef]
        simp only [pow_zero, one_mul]
        congr 1; ext i; exact i.elim0
  | m + 1, f, hf => by
      let f0 : (Fin m → ℂ) → ℂ := fun x => f (Fin.cons (α := fun _ => ℂ) 0 x)
      let f1 : (Fin m → ℂ) → ℂ :=
        fun x => f (Fin.cons (α := fun _ => ℂ) 1 x) - f (Fin.cons (α := fun _ => ℂ) 0 x)
      have hdecomp : ∀ (t : ℂ) (x : Fin m → ℂ),
          f (Fin.cons (α := fun _ => ℂ) t x) = f0 x + t * f1 x := by
        intro t x
        obtain ⟨A0, B1, hAB⟩ := hf 0 (Fin.cons (α := fun _ => ℂ) 0 x)
        have hupd : ∀ c : ℂ,
            Function.update (Fin.cons (α := fun _ => ℂ) 0 x) 0 c =
              Fin.cons (α := fun _ => ℂ) c x := by
          intro c; ext j; refine Fin.cases ?_ ?_ j <;> simp
        have h0 : f (Fin.cons (α := fun _ => ℂ) 0 x) = A0 := by
          have := hAB 0; rw [hupd 0] at this; simpa using this
        have h1 : f (Fin.cons (α := fun _ => ℂ) 1 x) = A0 + B1 := by
          have := hAB 1; rw [hupd 1] at this; simpa using this
        have ht : f (Fin.cons (α := fun _ => ℂ) t x) = A0 + B1 * t := by
          have := hAB t; rw [hupd t] at this; exact this
        have hB1 : f1 x = B1 := by simp [f1, h0, h1]
        have hf0x : f0 x = A0 := h0
        rw [ht, hf0x, hB1]; ring
      have hma_cons : ∀ c : ℂ,
          IsMultiaffine (fun x : Fin m → ℂ => f (Fin.cons (α := fun _ => ℂ) c x)) := by
        intro c j x
        obtain ⟨A0, B1, hAB⟩ := hf j.succ (Fin.cons (α := fun _ => ℂ) c x)
        refine ⟨A0, B1, fun t => ?_⟩
        dsimp only
        have hupd :
            Function.update (Fin.cons (α := fun _ => ℂ) c x) j.succ t =
              Fin.cons (α := fun _ => ℂ) c (Function.update x j t) := by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp [(Fin.succ_ne_zero j).symm]
          · intro k
            by_cases hk : k = j
            · subst hk; simp
            · simp [hk, Fin.succ_inj.not.mpr hk]
        rw [← hupd]
        exact hAB t
      have hf0 : IsMultiaffine f0 := hma_cons 0
      have hf1 : IsMultiaffine f1 := by
        intro j x
        obtain ⟨A0, B1, hAB⟩ := hma_cons 1 j x
        obtain ⟨A0', B1', hAB'⟩ := hma_cons 0 j x
        refine ⟨A0 - A0', B1 - B1', fun t => ?_⟩
        simp only [f1, hAB t, hAB' t]
        ring
      obtain ⟨p0, hdeg0, heval0, _⟩ := multiaffine_diag_poly f0 hf0
      obtain ⟨p1, hdeg1, heval1, hcoeff1⟩ := multiaffine_diag_poly f1 hf1
      refine ⟨p0 + Polynomial.X * p1, ?_, ?_, ?_⟩
      · calc
          (p0 + Polynomial.X * p1).natDegree ≤ max p0.natDegree (Polynomial.X * p1).natDegree :=
            Polynomial.natDegree_add_le _ _
          _ ≤ m + 1 := by
            refine max_le (by omega) ?_
            calc
              (Polynomial.X * p1).natDegree ≤ Polynomial.X.natDegree + p1.natDegree :=
                Polynomial.natDegree_mul_le
              _ ≤ 1 + m := by simp; omega
              _ = m + 1 := by omega
      · intro t
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, heval0 t, heval1 t]
        have hcons : Fin.cons (α := fun _ => ℂ) t (fun _ : Fin m => t) = (fun _ : Fin (m + 1) => t) := by
          ext i; refine Fin.cases ?_ ?_ i <;> simp
        rw [← hcons, hdecomp t]
      · rw [Polynomial.coeff_add, Polynomial.coeff_X_mul]
        have hzero : p0.coeff (m + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hzero, zero_add, hcoeff1, sum_finset_alt_succ]

private lemma norm_det_submatrix_equiv_eq {α β : Type*} {k : ℕ}
    (M : Matrix α β ℂ) (e1 e2 : Fin k ≃ α) (f1 f2 : Fin k ≃ β) :
    ‖(M.submatrix e1 f1).det‖ = ‖(M.submatrix e2 f2).det‖ := by
  let σ : Equiv.Perm (Fin k) := e1.trans e2.symm
  let τ : Equiv.Perm (Fin k) := f1.trans f2.symm
  have hsub : M.submatrix e1 f1 = ((M.submatrix e2 f2).submatrix σ id).submatrix id τ := by
    ext i j
    simp [σ, τ]
  have hsign : ∀ π : Equiv.Perm (Fin k), |((Equiv.Perm.sign π : ℤ) : ℝ)| = 1 := by
    intro π
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  rw [hsub, Matrix.det_permute', Matrix.det_permute]
  simp [hsign]

private lemma minorDetNorm_zero_eq {d b : ℕ} (H : Symbol d b) (E : ℂ)
    {P : RadialProfile d} {r0 : ℕ} {w : ℕ → ℝ} {L : ℕ}
    (I : AllowedCoreMinor P r0 w L b)
    (eR : Fin (Finset.univ \ I.HR : Finset (Orbital (coreCells P w L) b)).card ≃
      {x // x ∈ (Finset.univ \ I.HR : Finset (Orbital (coreCells P w L) b))})
    (eC : Fin (Finset.univ \ I.HR : Finset (Orbital (coreCells P w L) b)).card ≃
      {y // y ∈ (Finset.univ \ I.HC : Finset (Orbital (coreCells P w L) b))}) :
    minorDetNorm H E I 0 =
      ‖((cleanMatrix H (coreCells P w L) -
          E • (1 : Matrix (Orbital (coreCells P w L) b) (Orbital (coreCells P w L) b) ℂ)).submatrix
        (fun i => (eR i).1) (fun j => (eC j).1)).det‖ := by
  unfold minorDetNorm
  dsimp only
  let retR : Finset (Orbital (coreCells P w L) b) := Finset.univ \ I.HR
  let retC : Finset (Orbital (coreCells P w L) b) := Finset.univ \ I.HC
  let A_mat := cleanMatrix H (coreCells P w L) -
    E • (1 : Matrix (Orbital (coreCells P w L) b) (Orbital (coreCells P w L) b) ℂ)
  let M_core : Matrix {x // x ∈ retR} {y // y ∈ retC} ℂ :=
    A_mat.submatrix (fun x => x.1) (fun y => y.1)
  have htilt : ∀ (fR : Fin retR.card ≃ {x // x ∈ retR}) (fC : Fin retR.card ≃ {y // y ∈ retC}),
      subTiltMatrix (fun orb => euclidDot 0 (siteToReal orb.1.1)) A_mat
        (fun i => (fR i).1) (fun j => (fC j).1) = M_core.submatrix fR fC := by
    intro fR fC
    ext i j
    simp [subTiltMatrix, euclidDot, M_core]
  rw [htilt]
  have hrhs : A_mat.submatrix (fun i => (eR i).1) (fun j => (eC j).1) = M_core.submatrix eR eC := rfl
  rw [hrhs]
  exact norm_det_submatrix_equiv_eq M_core _ eR _ eC

private lemma maxDistInt_symm {d : ℕ} (x y : Fin d → ℤ) :
    maxDistInt x y = maxDistInt y x := by
  unfold maxDistInt
  refine Finset.sup_congr rfl fun i _ => ?_
  rw [← Int.natAbs_neg, neg_sub]

private lemma row_sum_clean_le {d b : ℕ} (H : Symbol d b) (cells : Finset (Fin d → ℤ))
    (u : Orbital cells b) :
    (∑ v : Orbital cells b, ‖H (u.1.1 - v.1.1) u.2 v.2‖) ≤
      ∑ k ∈ H.support, ∑ α : Fin b, ∑ β : Fin b, ‖H k α β‖ := by
  have hle1 :
      (∑ v : Orbital cells b, ‖H (u.1.1 - v.1.1) u.2 v.2‖) ≤
        ∑ p ∈ H.support ×ˢ (Finset.univ : Finset (Fin b)), ‖H p.1 u.2 p.2‖ := by
    let S := (Finset.univ : Finset (Orbital cells b)).filter (fun v => u.1.1 - v.1.1 ∈ H.support)
    have hfilt :
        (∑ v : Orbital cells b, ‖H (u.1.1 - v.1.1) u.2 v.2‖) =
          ∑ v ∈ S, ‖H (u.1.1 - v.1.1) u.2 v.2‖ := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : Orbital cells b => u.1.1 - v.1.1 ∈ H.support)]
      have h0 : ∑ v ∈ Finset.univ.filter (fun v : Orbital cells b => u.1.1 - v.1.1 ∉ H.support),
          ‖H (u.1.1 - v.1.1) u.2 v.2‖ = 0 := by
        refine Finset.sum_eq_zero fun v hv => ?_
        have hnot : u.1.1 - v.1.1 ∉ H.support := (Finset.mem_filter.mp hv).2
        have hHz : H (u.1.1 - v.1.1) = 0 := Finsupp.notMem_support_iff.mp hnot
        simp [hHz]
      rw [h0, add_zero]
    rw [hfilt]
    let g : Orbital cells b → (Fin d → ℤ) × Fin b := fun v => (u.1.1 - v.1.1, v.2)
    have hginj : Function.Injective g := by
      intro v1 v2 hv
      rcases Prod.mk.inj hv with ⟨h1, h2⟩
      have h1' : v1.1.1 = v2.1.1 := by
        ext j
        have := congrFun h1 j
        dsimp at this
        omega
      exact Prod.ext (Subtype.ext h1') h2
    have hsub : S.image g ⊆ H.support ×ˢ (Finset.univ : Finset (Fin b)) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨v, hv, rfl⟩
      exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hv).2, Finset.mem_univ _⟩
    calc
      ∑ v ∈ S, ‖H (u.1.1 - v.1.1) u.2 v.2‖
          = ∑ p ∈ S.image g, ‖H p.1 u.2 p.2‖ :=
            (Finset.sum_image (f := fun p : (Fin d → ℤ) × Fin b => ‖H p.1 u.2 p.2‖)
              (fun v1 _ v2 _ h => hginj h)).symm
      _ ≤ ∑ p ∈ H.support ×ˢ (Finset.univ : Finset (Fin b)), ‖H p.1 u.2 p.2‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
  calc
    (∑ v : Orbital cells b, ‖H (u.1.1 - v.1.1) u.2 v.2‖)
        ≤ ∑ p ∈ H.support ×ˢ (Finset.univ : Finset (Fin b)), ‖H p.1 u.2 p.2‖ := hle1
    _ = ∑ k ∈ H.support, ∑ β : Fin b, ‖H k u.2 β‖ := Finset.sum_product _ _ _
    _ ≤ ∑ k ∈ H.support, ∑ α : Fin b, ∑ β : Fin b, ‖H k α β‖ := by
      refine Finset.sum_le_sum fun k _ => ?_
      exact Finset.single_le_sum (fun α _ => Finset.sum_nonneg fun β _ => norm_nonneg _) (Finset.mem_univ u.2)

private lemma col_sum_clean_le {d b : ℕ} (H : Symbol d b) (cells : Finset (Fin d → ℤ))
    (v : Orbital cells b) :
    (∑ u : Orbital cells b, ‖H (u.1.1 - v.1.1) u.2 v.2‖) ≤
      ∑ k ∈ H.support, ∑ α : Fin b, ∑ β : Fin b, ‖H k α β‖ := by
  have hle1 :
      (∑ u : Orbital cells b, ‖H (u.1.1 - v.1.1) u.2 v.2‖) ≤
        ∑ p ∈ H.support ×ˢ (Finset.univ : Finset (Fin b)), ‖H p.1 p.2 v.2‖ := by
    let S := (Finset.univ : Finset (Orbital cells b)).filter (fun u => u.1.1 - v.1.1 ∈ H.support)
    have hfilt :
        (∑ u : Orbital cells b, ‖H (u.1.1 - v.1.1) u.2 v.2‖) =
          ∑ u ∈ S, ‖H (u.1.1 - v.1.1) u.2 v.2‖ := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : Orbital cells b => u.1.1 - v.1.1 ∈ H.support)]
      have h0 : ∑ u ∈ Finset.univ.filter (fun u : Orbital cells b => u.1.1 - v.1.1 ∉ H.support),
          ‖H (u.1.1 - v.1.1) u.2 v.2‖ = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        have hnot : u.1.1 - v.1.1 ∉ H.support := (Finset.mem_filter.mp hu).2
        have hHz : H (u.1.1 - v.1.1) = 0 := Finsupp.notMem_support_iff.mp hnot
        simp [hHz]
      rw [h0, add_zero]
    rw [hfilt]
    let g : Orbital cells b → (Fin d → ℤ) × Fin b := fun u => (u.1.1 - v.1.1, u.2)
    have hginj : Function.Injective g := by
      intro u1 u2 hu
      rcases Prod.mk.inj hu with ⟨h1, h2⟩
      have h1' : u1.1.1 = u2.1.1 := by
        ext j
        have := congrFun h1 j
        dsimp at this
        omega
      exact Prod.ext (Subtype.ext h1') h2
    have hsub : S.image g ⊆ H.support ×ˢ (Finset.univ : Finset (Fin b)) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨u, hu, rfl⟩
      exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hu).2, Finset.mem_univ _⟩
    calc
      ∑ u ∈ S, ‖H (u.1.1 - v.1.1) u.2 v.2‖
          = ∑ p ∈ S.image g, ‖H p.1 p.2 v.2‖ :=
            (Finset.sum_image (f := fun p : (Fin d → ℤ) × Fin b => ‖H p.1 p.2 v.2‖)
              (fun u1 _ u2 _ h => hginj h)).symm
      _ ≤ ∑ p ∈ H.support ×ˢ (Finset.univ : Finset (Fin b)), ‖H p.1 p.2 v.2‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
  calc
    (∑ u : Orbital cells b, ‖H (u.1.1 - v.1.1) u.2 v.2‖)
        ≤ ∑ p ∈ H.support ×ˢ (Finset.univ : Finset (Fin b)), ‖H p.1 p.2 v.2‖ := hle1
    _ = ∑ k ∈ H.support, ∑ α : Fin b, ‖H k α v.2‖ := Finset.sum_product _ _ _
    _ ≤ ∑ k ∈ H.support, ∑ α : Fin b, ∑ β : Fin b, ‖H k α β‖ := by
      refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun α _ => ?_
      exact Finset.single_le_sum (fun β _ => norm_nonneg _) (Finset.mem_univ v.2)

private lemma card_orbitals_within_dist_le {d b : ℕ} (cells : Finset (Fin d → ℤ)) (K : ℕ)
    (x : Fin d → ℤ) :
    ((Finset.univ : Finset (Orbital cells b)).filter (fun v => maxDistInt x v.1.1 ≤ K)).card ≤
      (2 * K + 1) ^ d * b := by
  let box : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(K : ℤ)) (K : ℤ))
  let g : Orbital cells b → (Fin d → ℤ) × Fin b := fun v => (x - v.1.1, v.2)
  have hginj : Function.Injective g := by
    intro v1 v2 hv
    rcases Prod.mk.inj hv with ⟨h1, h2⟩
    have h1' : v1.1.1 = v2.1.1 := by
      ext j
      have := congrFun h1 j
      dsimp at this
      omega
    exact Prod.ext (Subtype.ext h1') h2
  let S := (Finset.univ : Finset (Orbital cells b)).filter (fun v => maxDistInt x v.1.1 ≤ K)
  have hsub : S.image g ⊆ box ×ˢ (Finset.univ : Finset (Fin b)) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨v, hv, rfl⟩
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
    rw [Fintype.mem_piFinset]
    intro j
    have hdist : (x j - v.1.1 j).natAbs ≤ K :=
      le_trans (Finset.le_sup (f := fun i : Fin d => (x i - v.1.1 i).natAbs) (Finset.mem_univ j))
        (Finset.mem_filter.mp hv).2
    rw [Finset.mem_Icc]
    have habs : |x j - v.1.1 j| ≤ (K : ℤ) := by
      rw [← Int.natCast_natAbs]; exact_mod_cast hdist
    exact abs_le.mp habs
  have hbox_card : box.card = (2 * K + 1) ^ d := by
    rw [Fintype.card_piFinset]
    simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    omega
  calc
    S.card = (S.image g).card := (Finset.card_image_of_injective S hginj).symm
    _ ≤ (box ×ˢ (Finset.univ : Finset (Fin b))).card := Finset.card_le_card hsub
    _ = box.card * b := by simp
    _ = (2 * K + 1) ^ d * b := by rw [hbox_card]

/-! ### Part 2: Schur test, singular-value Weyl perturbation, and trace-moment helpers -/

private lemma norm_sq_apply_eq_sum_sv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (x : EuclideanSpace ℂ ι) :
    let hn : Module.finrank ℂ (EuclideanSpace ℂ ι) = Fintype.card ι := finrank_euclideanSpace
    let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn
    ‖T x‖ ^ 2 = ∑ i : Fin (Fintype.card ι), (T.singularValues i ^ 2) * ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
  intro hn b
  have hx_repr : x = ∑ i : Fin (Fintype.card ι), ⟪b i, x⟫_ℂ • b i := (b.sum_repr' x).symm
  have hnorm_inner : ((‖T x‖ ^ 2 : ℝ) : ℂ) = ⟪x, (LinearMap.adjoint T ∘ₗ T) x⟫_ℂ := by
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    simp
  have hTx : (LinearMap.adjoint T ∘ₗ T) x =
      ∑ i : Fin (Fintype.card ι), (⟪b i, x⟫_ℂ * ((T.singularValues i ^ 2 : ℝ) : ℂ)) • b i := by
    conv_lhs => rw [hx_repr]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    change ⟪b i, x⟫_ℂ • ((LinearMap.adjoint T ∘ₗ T) (T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn i)) = _
    rw [T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis hn i,
      ← T.sq_singularValues_fin hn i, smul_smul]
    rfl
  have hinner : ⟪x, (LinearMap.adjoint T ∘ₗ T) x⟫_ℂ =
      ((∑ i : Fin (Fintype.card ι), (T.singularValues i ^ 2) * ‖⟪b i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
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

private lemma schur_test_op_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hrow : ∀ i : ι, ∑ j : ι, ‖A i j‖ ≤ M)
    (hcol : ∀ j : ι, ∑ i : ι, ‖A i j‖ ≤ M)
    (x : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanLin A x‖ ≤ M * ‖x‖ := by
  have hsq : ‖Matrix.toEuclideanLin A x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
    have h1 : ∀ i : ι,
        ‖(Matrix.toEuclideanLin A x) i‖ ^ 2 ≤ M * ∑ j : ι, ‖A i j‖ * ‖x j‖ ^ 2 := by
      intro i
      have hentry : (Matrix.toEuclideanLin A x) i = ∑ j : ι, A i j * x j := rfl
      rw [hentry]
      have htri : ‖∑ j : ι, A i j * x j‖ ≤ ∑ j : ι, ‖A i j‖ * ‖x j‖ := by
        calc
          ‖∑ j : ι, A i j * x j‖ ≤ ∑ j : ι, ‖A i j * x j‖ := norm_sum_le _ _
          _ = ∑ j : ι, ‖A i j‖ * ‖x j‖ := Finset.sum_congr rfl fun j _ => norm_mul _ _
      have hcs : (∑ j : ι, ‖A i j‖ * ‖x j‖) ^ 2 ≤
          (∑ j : ι, ‖A i j‖) * (∑ j : ι, ‖A i j‖ * ‖x j‖ ^ 2) := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
          (fun j => Real.sqrt ‖A i j‖) (fun j => Real.sqrt ‖A i j‖ * ‖x j‖)
        have hlhs : (∑ j : ι, Real.sqrt ‖A i j‖ * (Real.sqrt ‖A i j‖ * ‖x j‖)) =
            ∑ j : ι, ‖A i j‖ * ‖x j‖ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
        have hrhs1 : (∑ j : ι, Real.sqrt ‖A i j‖ ^ 2) = ∑ j : ι, ‖A i j‖ :=
          Finset.sum_congr rfl fun j _ => Real.sq_sqrt (norm_nonneg _)
        have hrhs2 : (∑ j : ι, (Real.sqrt ‖A i j‖ * ‖x j‖) ^ 2) = ∑ j : ι, ‖A i j‖ * ‖x j‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
        rwa [hlhs, hrhs1, hrhs2] at h
      calc
        ‖∑ j : ι, A i j * x j‖ ^ 2 ≤ (∑ j : ι, ‖A i j‖ * ‖x j‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ (∑ j : ι, ‖A i j‖) * (∑ j : ι, ‖A i j‖ * ‖x j‖ ^ 2) := hcs
        _ ≤ M * (∑ j : ι, ‖A i j‖ * ‖x j‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (hrow i) (Finset.sum_nonneg fun j _ => by positivity)
    calc
      ∑ i : ι, ‖(Matrix.toEuclideanLin A x) i‖ ^ 2
          ≤ ∑ i : ι, M * ∑ j : ι, ‖A i j‖ * ‖x j‖ ^ 2 := Finset.sum_le_sum fun i _ => h1 i
      _ = M * ∑ i : ι, ∑ j : ι, ‖A i j‖ * ‖x j‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = M * ∑ j : ι, (∑ i : ι, ‖A i j‖) * ‖x j‖ ^ 2 := by
          congr 1; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      _ ≤ M * ∑ j : ι, M * ‖x j‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hM
          exact mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)
      _ = M ^ 2 * ∑ j : ι, ‖x j‖ ^ 2 := by
          rw [← Finset.mul_sum]; ring
  nlinarith [norm_nonneg (Matrix.toEuclideanLin A x), mul_nonneg hM (norm_nonneg x)]

private lemma singularValues_le_of_op_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) {M : ℝ} (hM : 0 ≤ M)
    (hT : ∀ x : EuclideanSpace ℂ ι, ‖T x‖ ≤ M * ‖x‖) (j : ℕ) :
    T.singularValues j ≤ M := by
  let N := Fintype.card ι
  have hn : Module.finrank ℂ (EuclideanSpace ℂ ι) = N := finrank_euclideanSpace
  by_cases hj : N ≤ j
  · rw [T.singularValues_of_finrank_le (by omega : Module.finrank ℂ (EuclideanSpace ℂ ι) ≤ j)]
    exact hM
  · push Not at hj
    let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn
    let idx : Fin N := ⟨j, hj⟩
    have hsq := norm_sq_apply_eq_sum_sv T (b idx)
    dsimp only at hsq
    have hunit : ‖b idx‖ = 1 := b.orthonormal.1 idx
    have hsum : (∑ i : Fin N, T.singularValues i ^ 2 * ‖⟪b i, b idx⟫_ℂ‖ ^ 2) =
        T.singularValues j ^ 2 := by
      rw [Finset.sum_eq_single idx]
      · rw [inner_self_eq_norm_sq_to_K, hunit]
        simp [idx]
      · intro i _ hne
        rw [b.orthonormal.2 hne]
        simp
      · intro h; exact absurd (Finset.mem_univ idx) h
    have hbound : ‖T (b idx)‖ ≤ M := by
      simpa [hunit] using hT (b idx)
    have hsq_le : T.singularValues j ^ 2 ≤ M ^ 2 := by
      rw [← hsum, ← hsq]
      exact pow_le_pow_left₀ (norm_nonneg _) hbound 2
    nlinarith [T.singularValues_nonneg j]

private lemma weyl_singularValues_add_op_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hB : ∀ x : EuclideanSpace ℂ ι, ‖Matrix.toEuclideanLin B x‖ ≤ δ * ‖x‖) (j : ℕ) :
    (Matrix.toEuclideanLin (A + B)).singularValues j ≤
      (Matrix.toEuclideanLin A).singularValues j + δ := by
  let T := Matrix.toEuclideanLin (A + B)
  let TA := Matrix.toEuclideanLin A
  let TB := Matrix.toEuclideanLin B
  have hT_eq : T = TA + TB := by simp [T, TA, TB, map_add]
  let N := Fintype.card ι
  have hn : Module.finrank ℂ (EuclideanSpace ℂ ι) = N := finrank_euclideanSpace
  by_cases hj : N ≤ j
  · rw [T.singularValues_of_finrank_le (by omega : Module.finrank ℂ (EuclideanSpace ℂ ι) ≤ j)]
    exact add_nonneg (TA.singularValues_nonneg j) hδ
  push Not at hj
  let eA := TA.isSymmetric_adjoint_comp_self.eigenvectorBasis hn
  let S_A : Finset (Fin N) := Finset.univ.filter fun i : Fin N => i.1 < j
  let W0 : Submodule ℂ (EuclideanSpace ℂ ι) :=
    Submodule.span ℂ (Set.range (fun i : {i : Fin N // i ∈ S_A} => eA i.1))
  let W : Submodule ℂ (EuclideanSpace ℂ ι) := W0ᗮ
  have hW0_dim : Module.finrank ℂ W0 ≤ j := by
    have hlin : LinearIndependent ℂ (fun i : {i : Fin N // i ∈ S_A} => eA i.1) :=
      eA.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
    have h1 : Module.finrank ℂ W0 = S_A.card := by
      rw [finrank_span_eq_card hlin, Fintype.card_coe]
    have h3 : S_A.card ≤ j := by
      have hsub : S_A.image Fin.val ⊆ Finset.range j := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      calc
        S_A.card = (S_A.image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.range j).card := Finset.card_le_card hsub
        _ = j := Finset.card_range j
    omega
  have hW_dim : N - j ≤ Module.finrank ℂ W := by
    have horth := Submodule.finrank_add_finrank_orthogonal W0
    change N - j ≤ Module.finrank ℂ W0ᗮ
    omega
  let eT := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn
  let S_T : Finset (Fin N) := Finset.univ.filter fun i : Fin N => i.1 ≤ j
  let U : Submodule ℂ (EuclideanSpace ℂ ι) := Submodule.span ℂ (eT '' (S_T : Set (Fin N)))
  have hU_dim : j + 1 ≤ Module.finrank ℂ U := by
    have hlin : LinearIndependent ℂ (fun i : {i : Fin N // i ∈ S_T} => eT i.1) :=
      eT.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
    have hspan_eq : Submodule.span ℂ (Set.range (fun i : {i : Fin N // i ∈ S_T} => eT i.1)) = U := by
      congr 1; ext x; simp
    rw [← hspan_eq, finrank_span_eq_card hlin, Fintype.card_coe]
    have hcard : S_T.card = j + 1 := by
      have himg : S_T.image Fin.val = Finset.range (j + 1) := by
        ext a
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range, S_T]
        constructor
        · rintro ⟨i, hi, rfl⟩; omega
        · intro ha; exact ⟨⟨a, by omega⟩, by simp; omega, rfl⟩
      rw [← Finset.card_image_of_injective S_T Fin.val_injective, himg, Finset.card_range]
    omega
  have hUW_dim : 1 ≤ Module.finrank ℂ (U ⊓ W : Submodule ℂ (EuclideanSpace ℂ ι)) := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq U W
    have hle : Module.finrank ℂ (U ⊔ W : Submodule ℂ (EuclideanSpace ℂ ι)) ≤ N := by
      rw [← hn]; exact Submodule.finrank_le _
    omega
  have hne_bot : (U ⊓ W : Submodule ℂ (EuclideanSpace ℂ ι)) ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hUW_dim; omega
  obtain ⟨x, ⟨hxU, hxW⟩, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hTA_ub : ‖TA x‖ ≤ TA.singularValues j * ‖x‖ := by
    have hsqA : ‖TA x‖ ^ 2 ≤ (TA.singularValues j * ‖x‖) ^ 2 := by
      rw [mul_pow]
      have hsq := norm_sq_apply_eq_sum_sv TA x
      dsimp only at hsq
      rw [hsq]
      have hx_norm : ‖x‖ ^ 2 = ∑ i : Fin N, ‖⟪eA i, x⟫_ℂ‖ ^ 2 := by
        simpa [eA] using (eA.sum_sq_norm_inner_right x).symm
      rw [hx_norm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      change TA.singularValues i ^ 2 * ‖⟪eA i, x⟫_ℂ‖ ^ 2 ≤ TA.singularValues j ^ 2 * ‖⟪eA i, x⟫_ℂ‖ ^ 2
      by_cases hij : i.1 < j
      · have hiW0 : eA i ∈ W0 := Submodule.subset_span
          ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩, rfl⟩
        have hinner0 : ⟪eA i, x⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal hiW0 hxW
        simp [hinner0]
      · have hle : TA.singularValues i ≤ TA.singularValues j :=
          TA.singularValues_antitone (Nat.le_of_not_lt hij)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (TA.singularValues_nonneg _) hle 2) (sq_nonneg _)
    nlinarith [norm_nonneg (TA x), mul_nonneg (TA.singularValues_nonneg j) (norm_nonneg x)]
  have hT_lb : T.singularValues j * ‖x‖ ≤ ‖T x‖ := by
    have hsqT : (T.singularValues j * ‖x‖) ^ 2 ≤ ‖T x‖ ^ 2 := by
      rw [mul_pow]
      have hsq := norm_sq_apply_eq_sum_sv T x
      dsimp only at hsq
      rw [hsq]
      have hx_norm : ‖x‖ ^ 2 = ∑ i : Fin N, ‖⟪eT i, x⟫_ℂ‖ ^ 2 := by
        simpa [eT] using (eT.sum_sq_norm_inner_right x).symm
      rw [hx_norm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      change T.singularValues j ^ 2 * ‖⟪eT i, x⟫_ℂ‖ ^ 2 ≤ T.singularValues i ^ 2 * ‖⟪eT i, x⟫_ℂ‖ ^ 2
      by_cases hij : i.1 ≤ j
      · have hle : T.singularValues j ≤ T.singularValues i := T.singularValues_antitone hij
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (T.singularValues_nonneg _) hle 2) (sq_nonneg _)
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
    nlinarith [norm_nonneg (T x), mul_nonneg (T.singularValues_nonneg j) (norm_nonneg x)]
  have htri : ‖T x‖ ≤ (TA.singularValues j + δ) * ‖x‖ := by
    calc
      ‖T x‖ = ‖TA x + TB x‖ := by rw [hT_eq, LinearMap.add_apply]
      _ ≤ ‖TA x‖ + ‖TB x‖ := norm_add_le _ _
      _ ≤ TA.singularValues j * ‖x‖ + δ * ‖x‖ := add_le_add hTA_ub (hB x)
      _ = (TA.singularValues j + δ) * ‖x‖ := by ring
  exact le_of_mul_le_mul_right (hT_lb.trans htri) (norm_pos_iff.mpr hx_ne)

private lemma clipLog_eq_log_max {Q x : ℝ} (hx : 0 ≤ x) :
    clipLog Q x = Real.log (max (Real.exp (-Q)) x) := by
  unfold clipLog
  by_cases hx0 : x ≤ 0
  · have hx_eq : x = 0 := le_antisymm hx0 hx
    subst hx_eq
    have hmax : max (Real.exp (-Q)) 0 = Real.exp (-Q) := max_eq_left (Real.exp_pos _).le
    simp [hmax]
  · have hxpos : 0 < x := lt_of_not_ge hx0
    simp only [hx0, ↓reduceIte]
    by_cases hle : x ≤ Real.exp (-Q)
    · rw [max_eq_left hle, Real.log_exp]
      exact max_eq_left ((Real.log_le_iff_le_exp hxpos).mpr hle)
    · push Not at hle
      rw [max_eq_right hle.le]
      exact max_eq_right (le_of_lt ((Real.lt_log_iff_exp_lt hxpos).mpr hle))

private lemma clipLog_add_le {Q s δ : ℝ} (hs : 0 ≤ s) (hδ : 0 ≤ δ) :
    clipLog Q (s + δ) ≤ clipLog Q s + Real.exp Q * δ := by
  rw [clipLog_eq_log_max (add_nonneg hs hδ), clipLog_eq_log_max hs]
  set a := max (Real.exp (-Q)) s
  have ha_ge : Real.exp (-Q) ≤ a := le_max_left _ _
  have ha_pos : 0 < a := lt_of_lt_of_le (Real.exp_pos _) ha_ge
  have hb_pos : 0 < max (Real.exp (-Q)) (s + δ) := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  have h1 : max (Real.exp (-Q)) (s + δ) ≤ a + δ := by
    refine max_le ?_ ?_
    · linarith
    · have : s ≤ a := le_max_right _ _
      linarith
  have h2 : a + δ ≤ a * (1 + Real.exp Q * δ) := by
    have hmul : 1 ≤ Real.exp Q * a := by
      have := mul_le_mul_of_nonneg_left ha_ge (Real.exp_pos Q).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      exact this
    have : δ ≤ (Real.exp Q * a) * δ := le_mul_of_one_le_left hδ hmul
    nlinarith
  have hpos_rhs : 0 < 1 + Real.exp Q * δ := by positivity
  calc
    Real.log (max (Real.exp (-Q)) (s + δ))
        ≤ Real.log (a * (1 + Real.exp Q * δ)) := Real.log_le_log hb_pos (h1.trans h2)
    _ = Real.log a + Real.log (1 + Real.exp Q * δ) := Real.log_mul ha_pos.ne' hpos_rhs.ne'
    _ ≤ Real.log a + Real.exp Q * δ := by
        have := Real.log_le_sub_one_of_pos hpos_rhs
        linarith

private lemma clipLog_eq_half_log_sq {Q σ : ℝ} (hσ : 0 ≤ σ) :
    clipLog Q σ = (1 / 2 : ℝ) * Real.log (max (Real.exp (-2 * Q)) (σ ^ 2)) := by
  rw [clipLog_eq_log_max hσ]
  have hmax_sq : (max (Real.exp (-Q)) σ) ^ 2 = max (Real.exp (-2 * Q)) (σ ^ 2) := by
    have hsq_exp : (Real.exp (-Q)) ^ 2 = Real.exp (-2 * Q) := by
      rw [sq, ← Real.exp_add]; ring_nf
    by_cases h : σ ≤ Real.exp (-Q)
    · have h2 : σ ^ 2 ≤ Real.exp (-2 * Q) := by
        rw [← hsq_exp]; exact pow_le_pow_left₀ hσ h 2
      rw [max_eq_left h, max_eq_left h2, hsq_exp]
    · push Not at h
      have h2 : Real.exp (-2 * Q) ≤ σ ^ 2 := by
        rw [← hsq_exp]; exact pow_le_pow_left₀ (Real.exp_pos _).le h.le 2
      rw [max_eq_right h.le, max_eq_right h2]
  rw [← hmax_sq, Real.log_pow]
  ring

private lemma toEuclideanLin_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) :
    Matrix.toEuclideanLin (A * B) = Matrix.toEuclideanLin A ∘ₗ Matrix.toEuclideanLin B := by
  ext x i
  change ((A * B) *ᵥ x.ofLp) i = (A *ᵥ (B *ᵥ x.ofLp)) i
  rw [Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Matrix.toEuclideanLin (1 : Matrix ι ι ℂ) = LinearMap.id := by
  ext x i
  change ((1 : Matrix ι ι ℂ) *ᵥ x.ofLp) i = x.ofLp i
  rw [Matrix.one_mulVec]

private lemma toEuclideanLin_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (k : ℕ) :
    Matrix.toEuclideanLin (A ^ k) = (Matrix.toEuclideanLin A) ^ k := by
  induction k with
  | zero => exact toEuclideanLin_one
  | succ k ih =>
    rw [pow_succ, toEuclideanLin_mul, ih, pow_succ]
    rfl

private lemma trace_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    LinearMap.trace ℂ (EuclideanSpace ℂ ι) (Matrix.toEuclideanLin A) = Matrix.trace A := by
  let eL : (ι → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ ι := (EuclideanSpace.equiv ι ℂ).symm.toLinearEquiv
  have hconj : Matrix.toEuclideanLin A = eL.conj (Matrix.toLin' A) := by
    ext x i
    rfl
  rw [hconj, LinearMap.trace_conj', Matrix.trace_toLin'_eq]

private lemma trace_pow_conjTranspose_mul_eq_sum_sv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (k : ℕ) :
    Matrix.trace ((Aᴴ * A) ^ k) =
      ∑ j ∈ Finset.range (Fintype.card ι),
        ((((Matrix.toEuclideanLin A).singularValues j) ^ 2 : ℝ) : ℂ) ^ k := by
  let T := Matrix.toEuclideanLin A
  let N := Fintype.card ι
  have hn : Module.finrank ℂ (EuclideanSpace ℂ ι) = N := finrank_euclideanSpace
  let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn
  have hconj : LinearMap.adjoint T ∘ₗ T = Matrix.toEuclideanLin (Aᴴ * A) := by
    apply LinearMap.ext; intro x
    apply ext_inner_left ℂ; intro y
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    change (A *ᵥ x.ofLp) ⬝ᵥ star (A *ᵥ y.ofLp) = ((Aᴴ * A) *ᵥ x.ofLp) ⬝ᵥ star y.ofLp
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Pi.star_apply, star_sum, star_mul',
      conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j1 _ => ?_
    refine Finset.sum_congr rfl fun i1 _ => ?_
    ring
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
  have hmat_pow :
      LinearMap.toMatrix b.toBasis b.toBasis ((LinearMap.adjoint T ∘ₗ T) ^ k) =
        Matrix.diagonal (fun i : Fin N => (((T.singularValues i ^ 2 : ℝ) : ℂ)) ^ k) := by
    have h1 : LinearMap.toMatrix b.toBasis b.toBasis ((LinearMap.adjoint T ∘ₗ T) ^ k) =
        (LinearMap.toMatrix b.toBasis b.toBasis (LinearMap.adjoint T ∘ₗ T)) ^ k := by
      exact map_pow (LinearMap.toMatrixAlgEquiv b.toBasis) (LinearMap.adjoint T ∘ₗ T) k
    rw [h1, hmat_diag, Matrix.diagonal_pow]
    rfl
  calc
    Matrix.trace ((Aᴴ * A) ^ k)
        = LinearMap.trace ℂ (EuclideanSpace ℂ ι) (Matrix.toEuclideanLin ((Aᴴ * A) ^ k)) :=
          (trace_toEuclideanLin _).symm
    _ = LinearMap.trace ℂ (EuclideanSpace ℂ ι) ((LinearMap.adjoint T ∘ₗ T) ^ k) := by
          rw [toEuclideanLin_pow, ← hconj]
    _ = Matrix.trace (LinearMap.toMatrix b.toBasis b.toBasis ((LinearMap.adjoint T ∘ₗ T) ^ k)) :=
          LinearMap.trace_eq_matrix_trace ℂ b.toBasis _
    _ = Matrix.trace (Matrix.diagonal (fun i : Fin N => (((T.singularValues i ^ 2 : ℝ) : ℂ)) ^ k)) := by
          rw [hmat_pow]
    _ = ∑ i : Fin N, (((T.singularValues i ^ 2 : ℝ) : ℂ)) ^ k := Matrix.trace_diagonal _
    _ = ∑ j ∈ Finset.range N, (((T.singularValues j ^ 2 : ℝ) : ℂ)) ^ k :=
          Fin.sum_univ_eq_sum_range (fun j => (((T.singularValues j ^ 2 : ℝ) : ℂ)) ^ k) N

private lemma sum_poly_eval_sv_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (p : Polynomial ℝ) :
    (∑ j ∈ Finset.range (Fintype.card ι),
      p.eval (((Matrix.toEuclideanLin A).singularValues j) ^ 2)) =
    ∑ k ∈ Finset.range (p.natDegree + 1),
      p.coeff k * (Matrix.trace ((Aᴴ * A) ^ k)).re := by
  have heval : ∀ x : ℝ, p.eval x = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * x ^ k := by
    intro x
    rw [Polynomial.eval_eq_sum_range]
  simp_rw [heval]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [trace_pow_conjTranspose_mul_eq_sum_sv A k, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  norm_cast

/-! ### Part 3: Symbol algebra, Fourier orthogonality, and Følner trace convergence -/

private def torus1DMeasure : Measure ℝ :=
  ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))

private instance torus1DMeasure_isProb : IsProbabilityMeasure torus1DMeasure := by
  refine ⟨?_⟩
  simp only [torus1DMeasure, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc,
    sub_zero, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (by positivity)]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  rw [inv_mul_cancel₀ hpi, ENNReal.ofReal_one]

private lemma torusProbMeasure_isProb (d : ℕ) : IsProbabilityMeasure (torusProbMeasure d) := by
  unfold torusProbMeasure
  change IsProbabilityMeasure (Measure.pi (fun _ : Fin d => torus1DMeasure))
  exact Measure.pi.instIsProbabilityMeasure _

private lemma integral_torus1D_exp (n : ℤ) :
    ∫ t : ℝ, Complex.exp (((n : ℤ) : ℂ) * (Complex.I * (t : ℂ))) ∂torus1DMeasure =
      if n = 0 then (1 : ℂ) else 0 := by
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := hpi_pos.ne'
  rw [torus1DMeasure, MeasureTheory.integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity),
    ← intervalIntegral.integral_of_le hpi_pos.le]
  by_cases hn : n = 0
  · subst hn
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, ↓reduceIte,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    push_cast
    field_simp [hpi_ne]
  · simp only [hn, ↓reduceIte]
    have hc : ((n : ℤ) : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hn) Complex.I_ne_zero
    have hrew : (fun t : ℝ => Complex.exp (((n : ℤ) : ℂ) * (Complex.I * (t : ℂ)))) =
        fun t : ℝ => Complex.exp ((((n : ℤ) : ℂ) * Complex.I) * (t : ℂ)) := by
      ext t; ring_nf
    rw [hrew, integral_exp_mul_complex hc]
    have h2pi : Complex.exp ((((n : ℤ) : ℂ) * Complex.I) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have : (((n : ℤ) : ℂ) * Complex.I) * ((2 * Real.pi : ℝ) : ℂ) =
          (n : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [this]
      exact Complex.exp_int_mul_two_pi_mul_I n
    rw [h2pi]
    simp

private lemma integral_torus_exp {d : ℕ} (k : Fin d → ℤ) :
    ∫ θ : Fin d → ℝ,
      Complex.exp (∑ j : Fin d, ((k j : ℤ) : ℂ) * (Complex.I * (θ j : ℂ)))
      ∂(torusProbMeasure d) =
    if k = 0 then (1 : ℂ) else 0 := by
  have : ∀ _ : Fin d, IsProbabilityMeasure torus1DMeasure := fun _ => torus1DMeasure_isProb
  let f : Fin d → ℝ → ℂ := fun j t => Complex.exp (((k j : ℤ) : ℂ) * (Complex.I * (t : ℂ)))
  have hrew :
      (fun θ : Fin d → ℝ => Complex.exp (∑ j : Fin d, ((k j : ℤ) : ℂ) * (Complex.I * (θ j : ℂ)))) =
      fun θ : Fin d → ℝ => ∏ j : Fin d, f j (θ j) := by
    ext θ; exact Complex.exp_sum _ _
  rw [hrew]
  change ∫ θ : Fin d → ℝ, ∏ j : Fin d, f j (θ j) ∂(Measure.pi (fun _ : Fin d => torus1DMeasure)) = _
  rw [MeasureTheory.integral_fintype_prod_eq_prod f]
  simp_rw [f, integral_torus1D_exp]
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    have hex : ∃ j : Fin d, k j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hk (funext hall)
    rcases hex with ⟨j0, hj0⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j0) (by simp [hj0])

private def symbolTilt {d b : ℕ} (H : Symbol d b) (u : Fin d → ℝ) : Symbol d b :=
  ∑ k ∈ H.support,
    Finsupp.single k (Complex.exp (∑ j : Fin d, ((k j : ℤ) : ℂ) * (u j : ℂ)) • H k)

private lemma symbolTilt_apply {d b : ℕ} (H : Symbol d b) (u : Fin d → ℝ) (k : Fin d → ℤ) :
    symbolTilt H u k = Complex.exp (∑ j : Fin d, ((k j : ℤ) : ℂ) * (u j : ℂ)) • H k := by
  unfold symbolTilt
  rw [Finsupp.finsetSum_apply]
  by_cases hk : k ∈ H.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hne; simp [Finsupp.single_eq_of_ne (Ne.symm hne)]
    · intro h; exact absurd hk h
  · have hHk : H k = 0 := Finsupp.notMem_support_iff.mp hk
    rw [hHk, smul_zero]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hne : m ≠ k := fun h => hk (h ▸ hm)
    simp [Finsupp.single_eq_of_ne (Ne.symm hne)]

private def symbolAdj {d b : ℕ} (F : Symbol d b) : Symbol d b :=
  ∑ k ∈ F.support, Finsupp.single (-k) (F k)ᴴ

private lemma symbolAdj_apply {d b : ℕ} (F : Symbol d b) (k : Fin d → ℤ) :
    symbolAdj F k = (F (-k))ᴴ := by
  unfold symbolAdj
  rw [Finsupp.finsetSum_apply]
  by_cases hk : -k ∈ F.support
  · rw [Finset.sum_eq_single (-k)]
    · simp
    · intro m _ hne
      have hne' : -m ≠ k := fun h => hne (by rw [← h, neg_neg])
      simp [Finsupp.single_eq_of_ne (Ne.symm hne')]
    · intro h; exact absurd hk h
  · have hFk : F (-k) = 0 := Finsupp.notMem_support_iff.mp hk
    rw [hFk, Matrix.conjTranspose_zero]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hne : -m ≠ k := fun h => hk (by rw [← h, neg_neg]; exact hm)
    simp [Finsupp.single_eq_of_ne (Ne.symm hne)]

private def symbolMul {d b : ℕ} (F G : Symbol d b) : Symbol d b :=
  ∑ k1 ∈ F.support, ∑ k2 ∈ G.support, Finsupp.single (k1 + k2) (F k1 * G k2)

private lemma symbolMul_apply {d b : ℕ} (F G : Symbol d b) (k : Fin d → ℤ) :
    symbolMul F G k = ∑ k1 ∈ F.support, F k1 * G (k - k1) := by
  unfold symbolMul
  simp only [Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun k1 _ => ?_
  by_cases h2 : k - k1 ∈ G.support
  · rw [Finset.sum_eq_single (k - k1)]
    · simp [add_sub_cancel]
    · intro k2 _ hne
      have hne' : k1 + k2 ≠ k := fun h => hne (by rw [← h, add_sub_cancel_left])
      simp [Finsupp.single_eq_of_ne (Ne.symm hne')]
    · intro h; exact absurd h2 h
  · have hGz : G (k - k1) = 0 := Finsupp.notMem_support_iff.mp h2
    rw [hGz, mul_zero]
    refine Finset.sum_eq_zero fun k2 hk2 => ?_
    have hne' : k1 + k2 ≠ k := fun h => h2 (by rw [← h, add_sub_cancel_left]; exact hk2)
    simp [Finsupp.single_eq_of_ne (Ne.symm hne')]

private def symbolOne (d b : ℕ) : Symbol d b :=
  Finsupp.single 0 (1 : Matrix (Fin b) (Fin b) ℂ)

private def symPowAlt {d b : ℕ} (F : Symbol d b) : ℕ → Symbol d b
  | 0 => symbolOne d b
  | k + 1 => symbolMul (symbolAdj F) (symbolMul F (symPowAlt F k))

private lemma evalSymbolExp_eq_sum_superset {d b : ℕ} (F : Symbol d b) (u θ : Fin d → ℝ)
    (S : Finset (Fin d → ℤ)) (hS : F.support ⊆ S) :
    evalSymbolExp F u θ =
      ∑ k ∈ S, Complex.exp (∑ j : Fin d, ((k j : ℤ) : ℂ) * ((u j : ℂ) + Complex.I * (θ j : ℂ))) • F k := by
  unfold evalSymbolExp
  refine Finset.sum_subset hS fun k _ hk => ?_
  have hFk : F k = 0 := Finsupp.notMem_support_iff.mp hk
  simp [hFk]

private lemma evalSymbolExp_zero_add {d b : ℕ} (F G : Symbol d b) (θ : Fin d → ℝ) :
    evalSymbolExp (F + G) 0 θ = evalSymbolExp F 0 θ + evalSymbolExp G 0 θ := by
  let S := F.support ∪ G.support
  rw [evalSymbolExp_eq_sum_superset (F + G) 0 θ S (Finsupp.support_add),
    evalSymbolExp_eq_sum_superset F 0 θ S Finset.subset_union_left,
    evalSymbolExp_eq_sum_superset G 0 θ S Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Finsupp.add_apply, smul_add]

private lemma evalSymbolExp_zero_sub {d b : ℕ} (F G : Symbol d b) (θ : Fin d → ℝ) :
    evalSymbolExp (F - G) 0 θ = evalSymbolExp F 0 θ - evalSymbolExp G 0 θ := by
  let S := F.support ∪ G.support
  rw [evalSymbolExp_eq_sum_superset (F - G) 0 θ S (Finsupp.support_sub),
    evalSymbolExp_eq_sum_superset F 0 θ S Finset.subset_union_left,
    evalSymbolExp_eq_sum_superset G 0 θ S Finset.subset_union_right,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Finsupp.sub_apply, smul_sub]

private lemma evalSymbolExp_zero_single {d b : ℕ} (k0 : Fin d → ℤ) (A : Matrix (Fin b) (Fin b) ℂ)
    (θ : Fin d → ℝ) :
    evalSymbolExp (Finsupp.single k0 A) 0 θ =
      Complex.exp (∑ j : Fin d, ((k0 j : ℤ) : ℂ) * (Complex.I * (θ j : ℂ))) • A := by
  rw [evalSymbolExp_eq_sum_superset (Finsupp.single k0 A) 0 θ {k0} Finsupp.support_single_subset]
  simp

private lemma evalSymbolExp_zero_adj {d b : ℕ} (F : Symbol d b) (θ : Fin d → ℝ) :
    evalSymbolExp (symbolAdj F) 0 θ = (evalSymbolExp F 0 θ)ᴴ := by
  let S := F.support.image (fun k => -k)
  have hsub : (symbolAdj F).support ⊆ S := by
    intro k hk
    have hne : (F (-k))ᴴ ≠ 0 := by rwa [Finsupp.mem_support_iff, symbolAdj_apply] at hk
    have hFne : F (-k) ≠ 0 := fun h => hne (by simp [h])
    refine Finset.mem_image.mpr ⟨-k, Finsupp.mem_support_iff.mpr hFne, neg_neg k⟩
  rw [evalSymbolExp_eq_sum_superset (symbolAdj F) 0 θ S hsub]
  unfold evalSymbolExp
  rw [Matrix.conjTranspose_sum]
  rw [Finset.sum_image (fun a _ b _ h => neg_injective h)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [symbolAdj_apply, neg_neg, Matrix.conjTranspose_smul]
  congr 1
  simp only [RCLike.star_def, ← Complex.exp_conj]
  congr 1
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.conj_ofReal]

private lemma evalSymbolExp_zero_mul {d b : ℕ} (F G : Symbol d b) (θ : Fin d → ℝ) :
    evalSymbolExp (symbolMul F G) 0 θ = evalSymbolExp F 0 θ * evalSymbolExp G 0 θ := by
  have hsum : ∀ (s : Finset (Fin d → ℤ)) (f : (Fin d → ℤ) → Symbol d b),
      evalSymbolExp (∑ k ∈ s, f k) 0 θ = ∑ k ∈ s, evalSymbolExp (f k) 0 θ := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp [evalSymbolExp]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, evalSymbolExp_zero_add, ih, Finset.sum_insert ha]
  unfold symbolMul
  rw [hsum]
  simp_rw [hsum, evalSymbolExp_zero_single]
  unfold evalSymbolExp
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k1 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k2 _ => ?_
  rw [smul_mul_smul_comm]
  congr 1
  rw [← Complex.exp_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.zero_apply, Complex.ofReal_zero, zero_add, Pi.add_apply, Int.cast_add]
  ring

private lemma evalSymbolExp_symPowAlt {d b : ℕ} (F : Symbol d b) (k : ℕ) (θ : Fin d → ℝ) :
    evalSymbolExp (symPowAlt F k) 0 θ = ((evalSymbolExp F 0 θ)ᴴ * evalSymbolExp F 0 θ) ^ k := by
  induction k with
  | zero =>
    simp [symPowAlt, symbolOne, evalSymbolExp_zero_single]
  | succ k ih =>
    simp only [symPowAlt, evalSymbolExp_zero_mul, evalSymbolExp_zero_adj, ih, pow_succ']
    rw [Matrix.mul_assoc]

private lemma trace_evalSymbolExp_zero {d b : ℕ} (G : Symbol d b) (θ : Fin d → ℝ) :
    Matrix.trace (evalSymbolExp G 0 θ) =
      ∑ k ∈ G.support,
        Complex.exp (∑ j : Fin d, ((k j : ℤ) : ℂ) * (Complex.I * (θ j : ℂ))) * Matrix.trace (G k) := by
  unfold evalSymbolExp
  rw [Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Matrix.trace_smul]

private lemma norm_exp_imag_sum_eq_one {d : ℕ} (k : Fin d → ℤ) (θ : Fin d → ℝ) :
    ‖Complex.exp (∑ j : Fin d, ((k j : ℤ) : ℂ) * (Complex.I * (θ j : ℂ)))‖ = 1 := by
  have : ∑ j : Fin d, ((k j : ℤ) : ℂ) * (Complex.I * (θ j : ℂ)) =
      ((∑ j : Fin d, (k j : ℝ) * θ j : ℝ) : ℂ) * Complex.I := by
    push_cast; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

private lemma continuous_trace_evalSymbolExp {d b : ℕ} (G : Symbol d b) :
    Continuous (fun θ : Fin d → ℝ => Matrix.trace (evalSymbolExp G 0 θ)) := by
  simp_rw [trace_evalSymbolExp_zero]
  fun_prop

private lemma norm_trace_evalSymbolExp_le {d b : ℕ} (G : Symbol d b) (θ : Fin d → ℝ) :
    ‖Matrix.trace (evalSymbolExp G 0 θ)‖ ≤ ∑ k ∈ G.support, ‖Matrix.trace (G k)‖ := by
  rw [trace_evalSymbolExp_zero]
  calc
    ‖∑ k ∈ G.support,
        Complex.exp (∑ j : Fin d, ((k j : ℤ) : ℂ) * (Complex.I * (θ j : ℂ))) * Matrix.trace (G k)‖
        ≤ ∑ k ∈ G.support,
            ‖Complex.exp (∑ j : Fin d, ((k j : ℤ) : ℂ) * (Complex.I * (θ j : ℂ))) * Matrix.trace (G k)‖ :=
          norm_sum_le _ _
    _ = ∑ k ∈ G.support, ‖Matrix.trace (G k)‖ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [norm_mul, norm_exp_imag_sum_eq_one, one_mul]

private lemma integral_trace_evalSymbolExp {d b : ℕ} (G : Symbol d b) :
    ∫ θ : Fin d → ℝ, Matrix.trace (evalSymbolExp G 0 θ) ∂(torusProbMeasure d) =
      Matrix.trace (G 0) := by
  have : IsProbabilityMeasure (torusProbMeasure d) := torusProbMeasure_isProb d
  simp_rw [trace_evalSymbolExp_zero]
  rw [MeasureTheory.integral_finsetSum]
  · simp_rw [MeasureTheory.integral_mul_const, integral_torus_exp]
    by_cases h0 : (0 : Fin d → ℤ) ∈ G.support
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hne; simp [hne]
      · intro h; exact absurd h0 h
    · have hG0 : G 0 = 0 := Finsupp.notMem_support_iff.mp h0
      rw [hG0, Matrix.trace_zero]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hne : k ≠ 0 := fun h => h0 (h ▸ hk)
      simp [hne]
  · intro k _
    have hcont : Continuous (fun θ : Fin d → ℝ =>
        Complex.exp (∑ j : Fin d, ((k j : ℤ) : ℂ) * (Complex.I * (θ j : ℂ))) * Matrix.trace (G k)) := by
      fun_prop
    refine Integrable.of_bound hcont.aestronglyMeasurable ‖Matrix.trace (G k)‖ ?_
    refine Filter.Eventually.of_forall fun θ => ?_
    rw [norm_mul, norm_exp_imag_sum_eq_one, one_mul]

private lemma cleanMatrix_conjTranspose {d b : ℕ} (F : Symbol d b) (cells : Finset (Fin d → ℤ)) :
    (cleanMatrix F cells)ᴴ = cleanMatrix (symbolAdj F) cells := by
  ext p q
  simp only [conjTranspose_apply, cleanMatrix, Matrix.of_apply, symbolAdj_apply]
  have hneg : -(p.1.1 - q.1.1) = q.1.1 - p.1.1 := by abel
  rw [hneg]

private lemma cleanMatrix_mul_row_eq {d b : ℕ} (G1 G2 : Symbol d b) (cells : Finset (Fin d → ℤ))
    (r1 : ℕ) (hr1 : ∀ k ∈ G1.support, ∀ j : Fin d, (k j).natAbs ≤ r1)
    (M : Matrix (Orbital cells b) (Orbital cells b) ℂ)
    (x : {x : Fin d → ℤ // x ∈ cells})
    (hint : ∀ δ ∈ Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(r1 : ℤ)) (r1 : ℤ)),
      x.1 + δ ∈ cells)
    (hM : ∀ (y : {y : Fin d → ℤ // y ∈ cells}), maxDistInt x.1 y.1 ≤ r1 →
      ∀ (β : Fin b) (q : Orbital cells b), M (y, β) q = cleanMatrix G2 cells (y, β) q)
    (α : Fin b) (q : Orbital cells b) :
    (cleanMatrix G1 cells * M) (x, α) q = cleanMatrix (symbolMul G1 G2) cells (x, α) q := by
  simp only [Matrix.mul_apply, cleanMatrix, Matrix.of_apply, symbolMul_apply]
  rw [Fintype.sum_prod_type]
  have hstep1 :
      (∑ y : {y : Fin d → ℤ // y ∈ cells}, ∑ β : Fin b, G1 (x.1 - y.1) α β * M (y, β) q) =
      ∑ y : {y : Fin d → ℤ // y ∈ cells}, (G1 (x.1 - y.1) * G2 (y.1 - q.1.1)) α q.2 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hmem : x.1 - y.1 ∈ G1.support
    · have hdist : maxDistInt x.1 y.1 ≤ r1 :=
        Finset.sup_le fun j _ => hr1 (x.1 - y.1) hmem j
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hM y hdist β q]
      rfl
    · have h0 : G1 (x.1 - y.1) = 0 := Finsupp.notMem_support_iff.mp hmem
      simp [h0]
  rw [hstep1, Matrix.sum_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : {y : Fin d → ℤ // y ∈ cells} => x.1 - y.1 ∈ G1.support)]
  have hzero :
      ∑ y ∈ Finset.univ.filter (fun y : {y : Fin d → ℤ // y ∈ cells} => x.1 - y.1 ∉ G1.support),
        (G1 (x.1 - y.1) * G2 (y.1 - q.1.1)) α q.2 = 0 := by
    refine Finset.sum_eq_zero fun y hy => ?_
    have h0 : G1 (x.1 - y.1) = 0 := Finsupp.notMem_support_iff.mp (Finset.mem_filter.mp hy).2
    simp [h0]
  rw [hzero, add_zero]
  refine Finset.sum_nbij (fun y : {y : Fin d → ℤ // y ∈ cells} => x.1 - y.1) ?_ ?_ ?_ ?_
  · intro y hy; exact (Finset.mem_filter.mp hy).2
  · intro y1 _ y2 _ hy
    apply Subtype.ext; ext j
    have := congrFun hy j; dsimp at this; omega
  · intro k1 hk1
    have hneg_mem : (-k1) ∈ Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(r1 : ℤ)) (r1 : ℤ)) := by
      rw [Fintype.mem_piFinset]
      intro j
      rw [Finset.mem_Icc]
      have h1 : (k1 j).natAbs ≤ r1 := hr1 k1 hk1 j
      have habs : |-(k1 j)| ≤ (r1 : ℤ) := by
        rw [abs_neg, ← Int.natCast_natAbs]; exact_mod_cast h1
      exact abs_le.mp habs
    have hy_mem : x.1 - k1 ∈ cells := by
      simpa [sub_eq_add_neg] using hint (-k1) hneg_mem
    refine ⟨⟨x.1 - k1, hy_mem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hk1⟩, ?_⟩
    simp
  · intro y _
    have hdiff : y.1 - q.1.1 = (x.1 - q.1.1) - (x.1 - y.1) := by abel
    rw [hdiff]

private lemma pow_cleanMatrix_row_eq_on_interior {d b : ℕ} (F : Symbol d b)
    (cells : Finset (Fin d → ℤ)) (r : ℕ)
    (hr : ∀ k ∈ F.support, ∀ j : Fin d, (k j).natAbs ≤ r) :
    ∀ (k : ℕ) (x : {x : Fin d → ℤ // x ∈ cells}),
      (∀ δ ∈ Fintype.piFinset (fun _ : Fin d => Finset.Icc (-((2 * k * r : ℕ) : ℤ)) ((2 * k * r : ℕ) : ℤ)),
        x.1 + δ ∈ cells) →
      ∀ (α : Fin b) (q : Orbital cells b),
        (((cleanMatrix F cells)ᴴ * cleanMatrix F cells) ^ k) (x, α) q =
          cleanMatrix (symPowAlt F k) cells (x, α) q := by
  intro k
  have hr_adj : ∀ m ∈ (symbolAdj F).support, ∀ j : Fin d, (m j).natAbs ≤ r := by
    intro m hm j
    have hne : (F (-m))ᴴ ≠ 0 := by rwa [Finsupp.mem_support_iff, symbolAdj_apply] at hm
    have hFmem : -m ∈ F.support := Finsupp.mem_support_iff.mpr (fun h => hne (by simp [h]))
    simpa [Int.natAbs_neg] using hr (-m) hFmem j
  induction k with
  | zero =>
    intro x _ α q
    simp only [pow_zero, symPowAlt, symbolOne, cleanMatrix, Matrix.of_apply, Matrix.one_apply]
    by_cases hxq : x.1 - q.1.1 = 0
    · have hx_eq : x = q.1 := Subtype.ext (sub_eq_zero.mp hxq)
      rw [hxq, Finsupp.single_eq_same, Matrix.one_apply]
      by_cases hα : α = q.2
      · subst hα; simp [hx_eq]
      · have hne : (x, α) ≠ q := fun h => hα (congrArg Prod.snd h)
        simp [hα, hne]
    · have hne : (x, α) ≠ q := fun h => hxq (by rw [congrArg (fun p => p.1.1) h, sub_self])
      simp only [hne, ↓reduceIte]
      rw [Finsupp.single_eq_of_ne hxq]
      rfl
  | succ k ih =>
    intro x hint α q
    have hpow :
        ((cleanMatrix F cells)ᴴ * cleanMatrix F cells) ^ (k + 1) =
          cleanMatrix (symbolAdj F) cells *
            (cleanMatrix F cells * ((cleanMatrix F cells)ᴴ * cleanMatrix F cells) ^ k) := by
      rw [pow_succ', cleanMatrix_conjTranspose, Matrix.mul_assoc]
    rw [hpow]
    have hint_r : ∀ δ ∈ Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(r : ℤ)) (r : ℤ)),
        x.1 + δ ∈ cells := by
      intro δ hδ
      apply hint δ
      rw [Fintype.mem_piFinset] at hδ ⊢
      intro j
      have hmem := Finset.mem_Icc.mp (hδ j)
      rw [Finset.mem_Icc]
      have hle : (r : ℤ) ≤ ((2 * (k + 1) * r : ℕ) : ℤ) := by
        exact_mod_cast (show r ≤ 2 * (k + 1) * r by nlinarith)
      exact ⟨by linarith, by linarith⟩
    refine cleanMatrix_mul_row_eq (symbolAdj F) (symbolMul F (symPowAlt F k)) cells r hr_adj _ x hint_r ?_ α q
    intro y hxy β q'
    have hy_int_r : ∀ δ ∈ Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(r : ℤ)) (r : ℤ)),
        y.1 + δ ∈ cells := by
      intro δ hδ
      have hsum : y.1 + δ = x.1 + ((y.1 - x.1) + δ) := by abel
      rw [hsum]
      apply hint
      rw [Fintype.mem_piFinset] at hδ ⊢
      intro j
      have hδj := Finset.mem_Icc.mp (hδ j)
      have hxyj : |y.1 j - x.1 j| ≤ (r : ℤ) := by
        have h1 : (y.1 j - x.1 j).natAbs ≤ r := by
          rw [← Int.natAbs_neg, neg_sub]
          exact le_trans (Finset.le_sup (f := fun i : Fin d => (x.1 i - y.1 i).natAbs) (Finset.mem_univ j)) hxy
        rw [← Int.natCast_natAbs]; exact_mod_cast h1
      have hxyj' := abs_le.mp hxyj
      rw [Finset.mem_Icc]
      have hle : 2 * (r : ℤ) ≤ ((2 * (k + 1) * r : ℕ) : ℤ) := by
        exact_mod_cast (show 2 * r ≤ 2 * (k + 1) * r by nlinarith)
      simp only [Pi.add_apply, Pi.sub_apply]
      exact ⟨by linarith, by linarith⟩
    refine cleanMatrix_mul_row_eq F (symPowAlt F k) cells r hr _ y hy_int_r ?_ β q'
    intro z hyz γ q''
    refine ih z ?_ γ q''
    intro δ hδ
    have hsum : z.1 + δ = x.1 + ((z.1 - y.1) + (y.1 - x.1) + δ) := by abel
    rw [hsum]
    apply hint
    rw [Fintype.mem_piFinset] at hδ ⊢
    intro j
    have hδj := Finset.mem_Icc.mp (hδ j)
    have hxyj : |y.1 j - x.1 j| ≤ (r : ℤ) := by
      have h1 : (y.1 j - x.1 j).natAbs ≤ r := by
        rw [← Int.natAbs_neg, neg_sub]
        exact le_trans (Finset.le_sup (f := fun i : Fin d => (x.1 i - y.1 i).natAbs) (Finset.mem_univ j)) hxy
      rw [← Int.natCast_natAbs]; exact_mod_cast h1
    have hyzj : |z.1 j - y.1 j| ≤ (r : ℤ) := by
      have h1 : (z.1 j - y.1 j).natAbs ≤ r := by
        rw [← Int.natAbs_neg, neg_sub]
        exact le_trans (Finset.le_sup (f := fun i : Fin d => (y.1 i - z.1 i).natAbs) (Finset.mem_univ j)) hyz
      rw [← Int.natCast_natAbs]; exact_mod_cast h1
    have hxyj' := abs_le.mp hxyj
    have hyzj' := abs_le.mp hyzj
    rw [Finset.mem_Icc]
    have heq : ((2 * (k + 1) * r : ℕ) : ℤ) = ((2 * k * r : ℕ) : ℤ) + 2 * (r : ℤ) := by
      push_cast; ring
    simp only [Pi.add_apply, Pi.sub_apply]
    exact ⟨by linarith, by linarith⟩

private lemma op_bound_pow_conjTranspose_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ x : EuclideanSpace ℂ ι, ‖Matrix.toEuclideanLin A x‖ ≤ M * ‖x‖)
    (hAadj : ∀ x : EuclideanSpace ℂ ι, ‖Matrix.toEuclideanLin Aᴴ x‖ ≤ M * ‖x‖)
    (k : ℕ) (x : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanLin ((Aᴴ * A) ^ k) x‖ ≤ (M ^ 2) ^ k * ‖x‖ := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [pow_succ', toEuclideanLin_mul, LinearMap.comp_apply, toEuclideanLin_mul, LinearMap.comp_apply,
      pow_succ']
    calc
      ‖Matrix.toEuclideanLin Aᴴ (Matrix.toEuclideanLin A (Matrix.toEuclideanLin ((Aᴴ * A) ^ k) x))‖
          ≤ M * ‖Matrix.toEuclideanLin A (Matrix.toEuclideanLin ((Aᴴ * A) ^ k) x)‖ := hAadj _
      _ ≤ M * (M * ‖Matrix.toEuclideanLin ((Aᴴ * A) ^ k) x‖) :=
          mul_le_mul_of_nonneg_left (hA _) hM
      _ ≤ M * (M * ((M ^ 2) ^ k * ‖x‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih hM) hM
      _ = M ^ 2 * (M ^ 2) ^ k * ‖x‖ := by ring

private lemma diag_entry_norm_le_of_op_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) {M : ℝ}
    (hB : ∀ x : EuclideanSpace ℂ ι, ‖Matrix.toEuclideanLin B x‖ ≤ M * ‖x‖) (p : ι) :
    ‖B p p‖ ≤ M := by
  let e : EuclideanSpace ℂ ι := EuclideanSpace.single p (1 : ℂ)
  have he_norm : ‖e‖ = 1 := by simp [e]
  have hcoord : (Matrix.toEuclideanLin B e) p = B p p := by
    change ∑ q : ι, B p q * (Pi.single (M := fun _ : ι => ℂ) p (1 : ℂ) q) = B p p
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ p) h
  calc
    ‖B p p‖ = ‖(Matrix.toEuclideanLin B e) p‖ := by rw [hcoord]
    _ ≤ ‖Matrix.toEuclideanLin B e‖ := PiLp.norm_apply_le (Matrix.toEuclideanLin B e) p
    _ ≤ M * ‖e‖ := hB e
    _ = M := by rw [he_norm, mul_one]

/-! ### Part 4: Modular stages of Lemma 7.1 (clean Szegő limit & diagonal tilt decomposition) -/

private lemma clean_symbol_op_bounds {d b : ℕ} (F : Symbol d b) :
    let M_clean : ℝ := 1 + ∑ k ∈ F.support, ∑ α : Fin b, ∑ β : Fin b, ‖F k α β‖
    1 ≤ M_clean ∧
    (∀ (cells : Finset (Fin d → ℤ)) (x : EuclideanSpace ℂ (Orbital cells b)),
      ‖Matrix.toEuclideanLin (cleanMatrix F cells) x‖ ≤ M_clean * ‖x‖) ∧
    (∀ (cells : Finset (Fin d → ℤ)) (x : EuclideanSpace ℂ (Orbital cells b)),
      ‖Matrix.toEuclideanLin (cleanMatrix F cells)ᴴ x‖ ≤ M_clean * ‖x‖) ∧
    (∀ (θ : Fin d → ℝ) (x : EuclideanSpace ℂ (Fin b)),
      ‖Matrix.toEuclideanLin (evalSymbolExp F 0 θ) x‖ ≤ M_clean * ‖x‖) := by
  intro M_clean
  have hM_ge : 1 ≤ M_clean := by
    have hnn : 0 ≤ ∑ k ∈ F.support, ∑ α : Fin b, ∑ β : Fin b, ‖F k α β‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hM_nn : 0 ≤ M_clean := by linarith
  refine ⟨hM_ge, ?_, ?_, ?_⟩
  · intro cells x
    refine schur_test_op_bound (cleanMatrix F cells) hM_nn ?_ ?_ x
    · intro p
      have := row_sum_clean_le F cells p
      simp only [cleanMatrix, Matrix.of_apply]
      dsimp only [M_clean]; linarith
    · intro q
      have := col_sum_clean_le F cells q
      simp only [cleanMatrix, Matrix.of_apply]
      dsimp only [M_clean]; linarith
  · intro cells x
    refine schur_test_op_bound (cleanMatrix F cells)ᴴ hM_nn ?_ ?_ x
    · intro p
      have := col_sum_clean_le F cells p
      have heq : (∑ q : Orbital cells b, ‖(cleanMatrix F cells)ᴴ p q‖) =
          ∑ q : Orbital cells b, ‖F (q.1.1 - p.1.1) q.2 p.2‖ :=
        Finset.sum_congr rfl fun q _ => by simp [conjTranspose_apply, cleanMatrix]
      rw [heq]; dsimp only [M_clean]; linarith
    · intro q
      have := row_sum_clean_le F cells q
      have heq : (∑ p : Orbital cells b, ‖(cleanMatrix F cells)ᴴ p q‖) =
          ∑ p : Orbital cells b, ‖F (q.1.1 - p.1.1) q.2 p.2‖ :=
        Finset.sum_congr rfl fun p _ => by simp [conjTranspose_apply, cleanMatrix]
      rw [heq]; dsimp only [M_clean]; linarith
  · intro θ x
    have hentry : ∀ α β : Fin b, ‖evalSymbolExp F 0 θ α β‖ ≤ ∑ k ∈ F.support, ‖F k α β‖ := by
      intro α β
      unfold evalSymbolExp
      rw [Matrix.sum_apply]
      calc
        ‖∑ k ∈ F.support,
            (Complex.exp (∑ j : Fin d, ((k j : ℤ) : ℂ) * ((0 : ℝ) + Complex.I * (θ j : ℂ))) • F k) α β‖
            ≤ ∑ k ∈ F.support,
                ‖(Complex.exp (∑ j : Fin d, ((k j : ℤ) : ℂ) * ((0 : ℝ) + Complex.I * (θ j : ℂ))) • F k) α β‖ :=
              norm_sum_le _ _
        _ = ∑ k ∈ F.support, ‖F k α β‖ := by
              refine Finset.sum_congr rfl fun k _ => ?_
              simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.ofReal_zero, zero_add]
              rw [norm_exp_imag_sum_eq_one, one_mul]
    refine schur_test_op_bound (evalSymbolExp F 0 θ) hM_nn ?_ ?_ x
    · intro α
      calc
        ∑ β : Fin b, ‖evalSymbolExp F 0 θ α β‖
            ≤ ∑ β : Fin b, ∑ k ∈ F.support, ‖F k α β‖ := Finset.sum_le_sum fun β _ => hentry α β
        _ = ∑ k ∈ F.support, ∑ β : Fin b, ‖F k α β‖ := Finset.sum_comm
        _ ≤ ∑ k ∈ F.support, ∑ α' : Fin b, ∑ β : Fin b, ‖F k α' β‖ :=
            Finset.sum_le_sum fun k _ =>
              Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ α)
        _ ≤ M_clean := by dsimp only [M_clean]; linarith
    · intro β
      calc
        ∑ α : Fin b, ‖evalSymbolExp F 0 θ α β‖
            ≤ ∑ α : Fin b, ∑ k ∈ F.support, ‖F k α β‖ := Finset.sum_le_sum fun α _ => hentry α β
        _ = ∑ k ∈ F.support, ∑ α : Fin b, ‖F k α β‖ := Finset.sum_comm
        _ ≤ ∑ k ∈ F.support, ∑ α : Fin b, ∑ β' : Fin b, ‖F k α β'‖ :=
            Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun α _ =>
              Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ β)
        _ ≤ M_clean := by dsimp only [M_clean]; linarith

private lemma clean_trace_moment_tendsto {d b : ℕ} (F : Symbol d b)
    (cells : ℕ → Finset (Fin d → ℤ))
    (hcells_pos : ∀ᶠ L : ℕ in atTop, 1 ≤ (cells L).card)
    (hfolner : ∀ r : ℕ,
      Tendsto (fun L : ℕ =>
        (((cells L).filter fun x => ∃ δ ∈ Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(r : ℤ)) (r : ℤ)),
            x + δ ∉ cells L).card : ℝ) / ((cells L).card : ℝ))
        atTop (nhds 0))
    (k : ℕ) :
    Tendsto (fun L : ℕ =>
      ((cells L).card : ℝ)⁻¹ *
        (Matrix.trace (((cleanMatrix F (cells L))ᴴ * cleanMatrix F (cells L)) ^ k)).re)
      atTop
      (nhds (∫ θ : Fin d → ℝ,
        (Matrix.trace (((evalSymbolExp F 0 θ)ᴴ * evalSymbolExp F 0 θ) ^ k)).re
        ∂(torusProbMeasure d))) := by
  have : IsProbabilityMeasure (torusProbMeasure d) := torusProbMeasure_isProb d
  obtain ⟨hM_ge, hclean_op, hclean_adj_op, _⟩ := clean_symbol_op_bounds F
  set M_clean : ℝ := 1 + ∑ m ∈ F.support, ∑ α : Fin b, ∑ β : Fin b, ‖F m α β‖
  have hM_nn : 0 ≤ M_clean := by linarith
  have hrhs_eq :
      (∫ θ : Fin d → ℝ,
        (Matrix.trace (((evalSymbolExp F 0 θ)ᴴ * evalSymbolExp F 0 θ) ^ k)).re
        ∂(torusProbMeasure d)) =
      (Matrix.trace (symPowAlt F k 0)).re := by
    have hrew : (fun θ : Fin d → ℝ => Matrix.trace (((evalSymbolExp F 0 θ)ᴴ * evalSymbolExp F 0 θ) ^ k)) =
        fun θ : Fin d → ℝ => Matrix.trace (evalSymbolExp (symPowAlt F k) 0 θ) := by
      ext θ; rw [evalSymbolExp_symPowAlt]
    have hint_int : Integrable (fun θ : Fin d → ℝ =>
        Matrix.trace (((evalSymbolExp F 0 θ)ᴴ * evalSymbolExp F 0 θ) ^ k)) (torusProbMeasure d) := by
      rw [hrew]
      exact Integrable.of_bound (continuous_trace_evalSymbolExp (symPowAlt F k)).aestronglyMeasurable
        (∑ m ∈ (symPowAlt F k).support, ‖Matrix.trace (symPowAlt F k m)‖)
        (Filter.Eventually.of_forall fun θ => norm_trace_evalSymbolExp_le (symPowAlt F k) θ)
    have hcomp := ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_int
    have hre_lhs :
        (∫ θ : Fin d → ℝ, (Matrix.trace (((evalSymbolExp F 0 θ)ᴴ * evalSymbolExp F 0 θ) ^ k)).re
          ∂(torusProbMeasure d)) =
        (∫ θ : Fin d → ℝ, Matrix.trace (((evalSymbolExp F 0 θ)ᴴ * evalSymbolExp F 0 θ) ^ k)
          ∂(torusProbMeasure d)).re := by
      simpa [Complex.reCLM_apply] using hcomp
    rw [hre_lhs, hrew, integral_trace_evalSymbolExp (symPowAlt F k)]
  rw [hrhs_eq]
  let rF : ℕ := symbolRange F
  have hrF : ∀ m ∈ F.support, ∀ j : Fin d, (m j).natAbs ≤ rF := by
    intro m hm j
    have h1 : (m j).natAbs ≤ Finset.univ.sup (fun i : Fin d => (m i).natAbs) :=
      Finset.le_sup (f := fun i : Fin d => (m i).natAbs) (Finset.mem_univ j)
    have h2 : Finset.univ.sup (fun i : Fin d => (m i).natAbs) ≤
        F.support.sup (fun m' => Finset.univ.sup (fun i : Fin d => (m' i).natAbs)) :=
      Finset.le_sup (f := fun m' => Finset.univ.sup (fun i : Fin d => (m' i).natAbs)) hm
    dsimp only [rF, symbolRange]; omega
  let rad := 2 * k * rF
  let C_bd : ℝ := (b : ℝ) * (M_clean ^ 2) ^ k + ‖Matrix.trace (symPowAlt F k 0)‖
  have hfol_lim : Tendsto (fun L : ℕ =>
      C_bd * ((((cells L).filter fun x =>
        ∃ δ ∈ Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(rad : ℤ)) (rad : ℤ)),
          x + δ ∉ cells L).card : ℝ) / ((cells L).card : ℝ))) atTop (nhds 0) := by
    simpa using (hfolner rad).const_mul C_bd
  rw [Metric.tendsto_atTop] at hfol_lim ⊢
  intro ε_tol hε_tol
  obtain ⟨L1, hL1⟩ := hfol_lim ε_tol hε_tol
  obtain ⟨L2, hL2⟩ := Filter.eventually_atTop.mp hcells_pos
  refine ⟨max L1 L2, fun L hL => ?_⟩
  have hcard_pos : (0 : ℝ) < ((cells L).card : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hL2 L (le_trans (le_max_right L1 L2) hL)))
  let B := ((cleanMatrix F (cells L))ᴴ * cleanMatrix F (cells L)) ^ k
  let bdry := (cells L).filter fun x =>
    ∃ δ ∈ Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(rad : ℤ)) (rad : ℤ)), x + δ ∉ cells L
  have htr_split :
      Matrix.trace B - ((cells L).card : ℂ) * Matrix.trace (symPowAlt F k 0) =
      ∑ x ∈ (Finset.univ : Finset {x : Fin d → ℤ // x ∈ cells L}).filter (fun x => x.1 ∈ bdry),
        ((∑ α : Fin b, B (x, α) (x, α)) - Matrix.trace (symPowAlt F k 0)) := by
    have h1 : Matrix.trace B =
        ∑ x : {x : Fin d → ℤ // x ∈ cells L}, ∑ α : Fin b, B (x, α) (x, α) := by
      unfold Matrix.trace Matrix.diag
      exact Fintype.sum_prod_type _
    have h2 : ((cells L).card : ℂ) * Matrix.trace (symPowAlt F k 0) =
        ∑ _x : {x : Fin d → ℤ // x ∈ cells L}, Matrix.trace (symPowAlt F k 0) := by
      simp
    rw [h1, h2, ← Finset.sum_sub_distrib,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : {x : Fin d → ℤ // x ∈ cells L} => x.1 ∈ bdry)]
    have hint_zero :
        ∑ x ∈ Finset.univ.filter (fun x : {x : Fin d → ℤ // x ∈ cells L} => x.1 ∉ bdry),
          ((∑ α : Fin b, B (x, α) (x, α)) - Matrix.trace (symPowAlt F k 0)) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hnot : x.1 ∉ bdry := (Finset.mem_filter.mp hx).2
      have hint : ∀ δ ∈ Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(rad : ℤ)) (rad : ℤ)),
          x.1 + δ ∈ cells L := by
        intro δ hδ
        by_contra hmem
        exact hnot (Finset.mem_filter.mpr ⟨x.2, ⟨δ, hδ, hmem⟩⟩)
      have hrow : ∀ α : Fin b, B (x, α) (x, α) = symPowAlt F k 0 α α := fun α => by
        simpa [B, cleanMatrix] using pow_cleanMatrix_row_eq_on_interior F (cells L) rF hrF k x hint α (x, α)
      simp [hrow, Matrix.trace, Matrix.diag]
    rw [hint_zero, add_zero]
  have hre_diff :
      ((cells L).card : ℝ)⁻¹ * (Matrix.trace B).re - (Matrix.trace (symPowAlt F k 0)).re =
      ((cells L).card : ℝ)⁻¹ * (Matrix.trace B - ((cells L).card : ℂ) * Matrix.trace (symPowAlt F k 0)).re := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      zero_mul, sub_zero]
    field_simp [hcard_pos.ne']
  have hcard_filt :
      ((Finset.univ : Finset {x : Fin d → ℤ // x ∈ cells L}).filter (fun x => x.1 ∈ bdry)).card =
      bdry.card := by
    have himg : ((Finset.univ : Finset {x : Fin d → ℤ // x ∈ cells L}).filter (fun x => x.1 ∈ bdry)).image
        Subtype.val = bdry := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
      constructor
      · rintro ⟨_, _, h, rfl⟩; exact h
      · intro hx; exact ⟨x, (Finset.mem_filter.mp hx).1, hx, rfl⟩
    conv_rhs => rw [← himg]
    exact (Finset.card_image_of_injective _ Subtype.val_injective).symm
  have hnorm_sum :
      ‖Matrix.trace B - ((cells L).card : ℂ) * Matrix.trace (symPowAlt F k 0)‖ ≤
      (bdry.card : ℝ) * C_bd := by
    rw [htr_split]
    calc
      ‖∑ x ∈ (Finset.univ : Finset {x : Fin d → ℤ // x ∈ cells L}).filter (fun x => x.1 ∈ bdry),
          ((∑ α : Fin b, B (x, α) (x, α)) - Matrix.trace (symPowAlt F k 0))‖
          ≤ ∑ x ∈ (Finset.univ : Finset {x : Fin d → ℤ // x ∈ cells L}).filter (fun x => x.1 ∈ bdry),
              ‖(∑ α : Fin b, B (x, α) (x, α)) - Matrix.trace (symPowAlt F k 0)‖ := norm_sum_le _ _
      _ ≤ ∑ _x ∈ (Finset.univ : Finset {x : Fin d → ℤ // x ∈ cells L}).filter (fun x => x.1 ∈ bdry),
            C_bd := by
            refine Finset.sum_le_sum fun x _ => ?_
            have hdiag : ∀ α : Fin b, ‖B (x, α) (x, α)‖ ≤ (M_clean ^ 2) ^ k := fun α =>
              diag_entry_norm_le_of_op_bound B
                (op_bound_pow_conjTranspose_mul (cleanMatrix F (cells L)) hM_nn
                  (hclean_op (cells L)) (hclean_adj_op (cells L)) k) (x, α)
            have hsum_bd : ∑ α : Fin b, ‖B (x, α) (x, α)‖ ≤ (b : ℝ) * (M_clean ^ 2) ^ k := by
              calc
                ∑ α : Fin b, ‖B (x, α) (x, α)‖ ≤ ∑ _α : Fin b, (M_clean ^ 2) ^ k :=
                  Finset.sum_le_sum fun α _ => hdiag α
                _ = (b : ℝ) * (M_clean ^ 2) ^ k := by simp
            calc
              ‖(∑ α : Fin b, B (x, α) (x, α)) - Matrix.trace (symPowAlt F k 0)‖
                  ≤ ‖∑ α : Fin b, B (x, α) (x, α)‖ + ‖Matrix.trace (symPowAlt F k 0)‖ := norm_sub_le _ _
              _ ≤ (∑ α : Fin b, ‖B (x, α) (x, α)‖) + ‖Matrix.trace (symPowAlt F k 0)‖ := by gcongr; exact norm_sum_le _ _
              _ ≤ C_bd := by dsimp only [C_bd]; linarith
      _ = (bdry.card : ℝ) * C_bd := by rw [Finset.sum_const, nsmul_eq_mul, hcard_filt]
  have hdiff_le :
      |((cells L).card : ℝ)⁻¹ * (Matrix.trace B).re - (Matrix.trace (symPowAlt F k 0)).re| ≤
      C_bd * ((bdry.card : ℝ) / ((cells L).card : ℝ)) := by
    rw [hre_diff, abs_mul, abs_of_pos (inv_pos.mpr hcard_pos)]
    calc
      ((cells L).card : ℝ)⁻¹ *
          |(Matrix.trace B - ((cells L).card : ℂ) * Matrix.trace (symPowAlt F k 0)).re|
          ≤ ((cells L).card : ℝ)⁻¹ * ((bdry.card : ℝ) * C_bd) :=
            mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hnorm_sum) (inv_nonneg.mpr hcard_pos.le)
      _ = C_bd * ((bdry.card : ℝ) / ((cells L).card : ℝ)) := by ring
  have hbd_lt := hL1 L (le_trans (le_max_left L1 L2) hL)
  rw [Real.dist_eq, sub_zero] at hbd_lt
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hdiff_le.trans (le_abs_self _)) hbd_lt

private lemma clean_clipped_sv_tendsto {d b : ℕ} (hb : 1 ≤ b) (F : Symbol d b)
    (cells : ℕ → Finset (Fin d → ℤ))
    (hcells_pos : ∀ᶠ L : ℕ in atTop, 1 ≤ (cells L).card)
    (hfolner : ∀ r : ℕ,
      Tendsto (fun L : ℕ =>
        (((cells L).filter fun x => ∃ δ ∈ Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(r : ℤ)) (r : ℤ)),
            x + δ ∉ cells L).card : ℝ) / ((cells L).card : ℝ))
        atTop (nhds 0))
    (Q' : ℝ) (hQ' : 0 < Q') :
    Tendsto (fun L : ℕ =>
      ((cells L).card : ℝ)⁻¹ *
        ∑ j ∈ Finset.range (Fintype.card (Orbital (cells L) b)),
          clipLog Q' ((Matrix.toEuclideanLin (cleanMatrix F (cells L))).singularValues j))
      atTop
      (nhds (∫ θ : Fin d → ℝ,
        (∑ i : Fin b, clipLog Q' ((Matrix.toEuclideanLin (evalSymbolExp F 0 θ)).singularValues i))
        ∂(torusProbMeasure d))) := by
  have : IsProbabilityMeasure (torusProbMeasure d) := torusProbMeasure_isProb d
  obtain ⟨hM_ge, hclean_op, _, hZ_op⟩ := clean_symbol_op_bounds F
  set M_clean : ℝ := 1 + ∑ m ∈ F.support, ∑ α : Fin b, ∑ β : Fin b, ‖F m α β‖
  have hM_nn : 0 ≤ M_clean := by linarith
  have hclean_sv_le : ∀ (L j : ℕ),
      (Matrix.toEuclideanLin (cleanMatrix F (cells L))).singularValues j ≤ M_clean :=
    fun L j => singularValues_le_of_op_bound _ hM_nn (hclean_op (cells L)) j
  have hZ_sv_le : ∀ (θ : Fin d → ℝ) (j : ℕ),
      (Matrix.toEuclideanLin (evalSymbolExp F 0 θ)).singularValues j ≤ M_clean :=
    fun θ j => singularValues_le_of_op_bound _ hM_nn (hZ_op θ) j
  let g : ℝ → ℝ := fun s => (1 / 2 : ℝ) * Real.log (max (Real.exp (-2 * Q')) s)
  have hg_cont : Continuous g := by
    refine continuous_const.mul (Continuous.log ?_ ?_)
    · exact continuous_const.max continuous_id
    · intro s; exact (lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)).ne'
  let targetFn : (Fin d → ℝ) → ℝ := fun θ =>
    ∑ i : Fin b, clipLog Q' ((Matrix.toEuclideanLin (evalSymbolExp F 0 θ)).singularValues i)
  have htarget_eq_g : ∀ θ : Fin d → ℝ,
      targetFn θ = ∑ j ∈ Finset.range b,
        g (((Matrix.toEuclideanLin (evalSymbolExp F 0 θ)).singularValues j) ^ 2) := by
    intro θ
    dsimp only [targetFn]
    rw [Fin.sum_univ_eq_sum_range (fun j => clipLog Q' ((Matrix.toEuclideanLin (evalSymbolExp F 0 θ)).singularValues j)) b]
    refine Finset.sum_congr rfl fun j _ =>
      clipLog_eq_half_log_sq ((Matrix.toEuclideanLin (evalSymbolExp F 0 θ)).singularValues_nonneg j)
  have hpoly_cont : ∀ p : Polynomial ℝ,
      Continuous (fun θ : Fin d → ℝ =>
        ∑ j ∈ Finset.range b, p.eval (((Matrix.toEuclideanLin (evalSymbolExp F 0 θ)).singularValues j) ^ 2)) := by
    intro p
    have heq : (fun θ : Fin d → ℝ =>
        ∑ j ∈ Finset.range b, p.eval (((Matrix.toEuclideanLin (evalSymbolExp F 0 θ)).singularValues j) ^ 2)) =
      fun θ : Fin d → ℝ =>
        ∑ k ∈ Finset.range (p.natDegree + 1),
          p.coeff k * (Matrix.trace (((evalSymbolExp F 0 θ)ᴴ * evalSymbolExp F 0 θ) ^ k)).re := by
      ext θ; simpa using sum_poly_eval_sv_sq (evalSymbolExp F 0 θ) p
    rw [heq]
    refine continuous_finsetSum _ fun k _ => continuous_const.mul (Complex.continuous_re.comp ?_)
    have hrew : (fun θ : Fin d → ℝ => Matrix.trace (((evalSymbolExp F 0 θ)ᴴ * evalSymbolExp F 0 θ) ^ k)) =
        fun θ : Fin d → ℝ => Matrix.trace (evalSymbolExp (symPowAlt F k) 0 θ) := by
      ext θ; rw [evalSymbolExp_symPowAlt]
    rw [hrew]
    exact continuous_trace_evalSymbolExp (symPowAlt F k)
  have htarget_cont : Continuous targetFn := by
    have happrox : ∀ n : ℕ, ∃ p : Polynomial ℝ,
        ∀ s ∈ Set.Icc (0 : ℝ) (M_clean ^ 2), |p.eval s - g s| < ((n + 1 : ℕ) : ℝ)⁻¹ :=
      fun n => exists_polynomial_near_of_continuousOn 0 (M_clean ^ 2) g hg_cont.continuousOn
        ((n + 1 : ℕ) : ℝ)⁻¹ (by positivity)
    choose pn hpn using happrox
    let fn : ℕ → (Fin d → ℝ) → ℝ := fun n θ =>
      ∑ j ∈ Finset.range b, (pn n).eval (((Matrix.toEuclideanLin (evalSymbolExp F 0 θ)).singularValues j) ^ 2)
    have hunif : TendstoUniformly fn targetFn atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε_tol hε_tol
      have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hb)
      obtain ⟨N0, hN0⟩ := exists_nat_gt ((b : ℝ) / ε_tol)
      refine Filter.eventually_atTop.mpr ⟨N0, fun n hn θ => ?_⟩
      rw [Real.dist_eq, htarget_eq_g θ, abs_sub_comm]
      dsimp only [fn]
      rw [← Finset.sum_sub_distrib]
      have h1 : |∑ j ∈ Finset.range b,
          ((pn n).eval (((Matrix.toEuclideanLin (evalSymbolExp F 0 θ)).singularValues j) ^ 2) -
           g (((Matrix.toEuclideanLin (evalSymbolExp F 0 θ)).singularValues j) ^ 2))| ≤
          ∑ j ∈ Finset.range b,
            |(pn n).eval (((Matrix.toEuclideanLin (evalSymbolExp F 0 θ)).singularValues j) ^ 2) -
             g (((Matrix.toEuclideanLin (evalSymbolExp F 0 θ)).singularValues j) ^ 2)| :=
        Finset.abs_sum_le_sum_abs _ _
      have h2 : ∑ j ∈ Finset.range b,
            |(pn n).eval (((Matrix.toEuclideanLin (evalSymbolExp F 0 θ)).singularValues j) ^ 2) -
             g (((Matrix.toEuclideanLin (evalSymbolExp F 0 θ)).singularValues j) ^ 2)| ≤
          (b : ℝ) * ((n + 1 : ℕ) : ℝ)⁻¹ := by
        calc
          _ ≤ ∑ _j ∈ Finset.range b, ((n + 1 : ℕ) : ℝ)⁻¹ := by
            refine Finset.sum_le_sum fun j _ => le_of_lt (hpn n _ ?_)
            exact ⟨sq_nonneg _, pow_le_pow_left₀
              ((Matrix.toEuclideanLin (evalSymbolExp F 0 θ)).singularValues_nonneg j) (hZ_sv_le θ j) 2⟩
          _ = (b : ℝ) * ((n + 1 : ℕ) : ℝ)⁻¹ := by simp
      have h3 : (b : ℝ) * ((n + 1 : ℕ) : ℝ)⁻¹ < ε_tol := by
        have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hlt : (b : ℝ) / ε_tol < ((n + 1 : ℕ) : ℝ) := by
          have : (N0 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          push_cast; linarith
        rw [div_lt_iff₀ hε_tol] at hlt
        rw [← div_eq_mul_inv, div_lt_iff₀ hn_pos]
        linarith
      exact lt_of_le_of_lt (h1.trans h2) h3
    exact hunif.continuous ((Filter.Eventually.of_forall fun n => hpoly_cont (pn n)).frequently)
  have htarget_int : Integrable targetFn (torusProbMeasure d) := by
    refine Integrable.of_bound htarget_cont.aestronglyMeasurable
      ((b : ℝ) * max Q' (Real.log M_clean)) (Filter.Eventually.of_forall fun θ => ?_)
    dsimp only [targetFn]
    calc
      ‖∑ i : Fin b, clipLog Q' ((Matrix.toEuclideanLin (evalSymbolExp F 0 θ)).singularValues i)‖
          ≤ ∑ i : Fin b, ‖clipLog Q' ((Matrix.toEuclideanLin (evalSymbolExp F 0 θ)).singularValues i)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ _i : Fin b, max Q' (Real.log M_clean) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [Real.norm_eq_abs, abs_le]
            exact ⟨by linarith [clipLog_ge_neg Q' ((Matrix.toEuclideanLin (evalSymbolExp F 0 θ)).singularValues i),
                le_max_left Q' (Real.log M_clean)],
              (clipLog_le_log hQ'.le hM_ge (hZ_sv_le θ i)).trans (le_max_right Q' (Real.log M_clean))⟩
      _ = (b : ℝ) * max Q' (Real.log M_clean) := by simp
  rw [Metric.tendsto_atTop]
  intro ε_tol hε_tol
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hb)
  let η : ℝ := ε_tol / (3 * (b : ℝ))
  have hη_pos : 0 < η := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 (M_clean ^ 2) g hg_cont.continuousOn η hη_pos
  let P_L : ℕ → ℝ := fun L =>
    ∑ k ∈ Finset.range (p.natDegree + 1),
      p.coeff k * (((cells L).card : ℝ)⁻¹ *
        (Matrix.trace (((cleanMatrix F (cells L))ᴴ * cleanMatrix F (cells L)) ^ k)).re)
  let P_lim : ℝ :=
    ∑ k ∈ Finset.range (p.natDegree + 1),
      p.coeff k * (∫ θ : Fin d → ℝ,
        (Matrix.trace (((evalSymbolExp F 0 θ)ᴴ * evalSymbolExp F 0 θ) ^ k)).re
        ∂(torusProbMeasure d))
  have hPL_tendsto : Tendsto P_L atTop (nhds P_lim) :=
    tendsto_finsetSum _ fun k _ => (clean_trace_moment_tendsto F cells hcells_pos hfolner k).const_mul (p.coeff k)
  have hPL_eq : ∀ L : ℕ,
      P_L L = ((cells L).card : ℝ)⁻¹ *
        ∑ j ∈ Finset.range (Fintype.card (Orbital (cells L) b)),
          p.eval (((Matrix.toEuclideanLin (cleanMatrix F (cells L))).singularValues j) ^ 2) := by
    intro L
    rw [sum_poly_eval_sv_sq (cleanMatrix F (cells L)) p, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hPlim_eq :
      P_lim = ∫ θ : Fin d → ℝ,
        (∑ j ∈ Finset.range b,
          p.eval (((Matrix.toEuclideanLin (evalSymbolExp F 0 θ)).singularValues j) ^ 2))
        ∂(torusProbMeasure d) := by
    have hint_k : ∀ k : ℕ, Integrable (fun θ : Fin d → ℝ =>
        p.coeff k * (Matrix.trace (((evalSymbolExp F 0 θ)ᴴ * evalSymbolExp F 0 θ) ^ k)).re)
        (torusProbMeasure d) := by
      intro k
      have hrew : (fun θ : Fin d → ℝ => Matrix.trace (((evalSymbolExp F 0 θ)ᴴ * evalSymbolExp F 0 θ) ^ k)) =
          fun θ : Fin d → ℝ => Matrix.trace (evalSymbolExp (symPowAlt F k) 0 θ) := by
        ext θ; rw [evalSymbolExp_symPowAlt]
      have hcont : Continuous (fun θ : Fin d → ℝ =>
          p.coeff k * (Matrix.trace (((evalSymbolExp F 0 θ)ᴴ * evalSymbolExp F 0 θ) ^ k)).re) := by
        refine continuous_const.mul (Complex.continuous_re.comp ?_)
        rw [hrew]; exact continuous_trace_evalSymbolExp (symPowAlt F k)
      refine Integrable.of_bound hcont.aestronglyMeasurable
          (|p.coeff k| * ∑ m ∈ (symPowAlt F k).support, ‖Matrix.trace (symPowAlt F k m)‖)
          (Filter.Eventually.of_forall fun θ => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) (abs_nonneg _)
      rw [← evalSymbolExp_symPowAlt]
      exact norm_trace_evalSymbolExp_le (symPowAlt F k) θ
    have hrew : (fun θ : Fin d → ℝ =>
        ∑ j ∈ Finset.range b,
          p.eval (((Matrix.toEuclideanLin (evalSymbolExp F 0 θ)).singularValues j) ^ 2)) =
        fun θ : Fin d → ℝ =>
          ∑ k ∈ Finset.range (p.natDegree + 1),
            p.coeff k * (Matrix.trace (((evalSymbolExp F 0 θ)ᴴ * evalSymbolExp F 0 θ) ^ k)).re := by
      ext θ; simpa using sum_poly_eval_sv_sq (evalSymbolExp F 0 θ) p
    rw [hrew, MeasureTheory.integral_finsetSum _ (fun k _ => hint_k k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MeasureTheory.integral_const_mul]
  have hpoly_int : Integrable (fun θ : Fin d → ℝ =>
      ∑ j ∈ Finset.range b,
        p.eval (((Matrix.toEuclideanLin (evalSymbolExp F 0 θ)).singularValues j) ^ 2))
      (torusProbMeasure d) := by
    refine Integrable.of_bound (hpoly_cont p).aestronglyMeasurable
      ((b : ℝ) * (max Q' (Real.log M_clean) + η)) (Filter.Eventually.of_forall fun θ => ?_)
    calc
      ‖∑ j ∈ Finset.range b,
          p.eval (((Matrix.toEuclideanLin (evalSymbolExp F 0 θ)).singularValues j) ^ 2)‖
          ≤ ∑ j ∈ Finset.range b,
              ‖p.eval (((Matrix.toEuclideanLin (evalSymbolExp F 0 θ)).singularValues j) ^ 2)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range b, (max Q' (Real.log M_clean) + η) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hsv := (Matrix.toEuclideanLin (evalSymbolExp F 0 θ)).singularValues_nonneg j
            have hpj := hp _ ⟨sq_nonneg _, pow_le_pow_left₀ hsv (hZ_sv_le θ j) 2⟩
            have hgj : |g (((Matrix.toEuclideanLin (evalSymbolExp F 0 θ)).singularValues j) ^ 2)| ≤
                max Q' (Real.log M_clean) := by
              dsimp only [g]
              rw [← clipLog_eq_half_log_sq hsv, abs_le]
              exact ⟨by linarith [clipLog_ge_neg Q' ((Matrix.toEuclideanLin (evalSymbolExp F 0 θ)).singularValues j),
                  le_max_left Q' (Real.log M_clean)],
                (clipLog_le_log hQ'.le hM_ge (hZ_sv_le θ j)).trans (le_max_right Q' (Real.log M_clean))⟩
            rw [Real.norm_eq_abs]
            have htri := abs_sub_abs_le_abs_sub
              (p.eval (((Matrix.toEuclideanLin (evalSymbolExp F 0 θ)).singularValues j) ^ 2))
              (g (((Matrix.toEuclideanLin (evalSymbolExp F 0 θ)).singularValues j) ^ 2))
            linarith
      _ = (b : ℝ) * (max Q' (Real.log M_clean) + η) := by simp; ring
  have hI_diff : |(∫ θ, targetFn θ ∂(torusProbMeasure d)) - P_lim| ≤ (b : ℝ) * η := by
    rw [hPlim_eq, ← MeasureTheory.integral_sub htarget_int hpoly_int]
    calc
      |∫ θ, (targetFn θ - ∑ j ∈ Finset.range b,
          p.eval (((Matrix.toEuclideanLin (evalSymbolExp F 0 θ)).singularValues j) ^ 2))
          ∂(torusProbMeasure d)|
          ≤ ∫ θ, |targetFn θ - ∑ j ∈ Finset.range b,
              p.eval (((Matrix.toEuclideanLin (evalSymbolExp F 0 θ)).singularValues j) ^ 2)|
              ∂(torusProbMeasure d) := abs_integral_le_integral_abs
      _ ≤ ∫ _θ, ((b : ℝ) * η) ∂(torusProbMeasure d) := by
            refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
              (integrable_const _) (Filter.Eventually.of_forall fun θ => ?_)
            dsimp only
            rw [htarget_eq_g θ, ← Finset.sum_sub_distrib]
            calc
              |∑ j ∈ Finset.range b,
                  (g (((Matrix.toEuclideanLin (evalSymbolExp F 0 θ)).singularValues j) ^ 2) -
                   p.eval (((Matrix.toEuclideanLin (evalSymbolExp F 0 θ)).singularValues j) ^ 2))|
                  ≤ ∑ j ∈ Finset.range b,
                      |g (((Matrix.toEuclideanLin (evalSymbolExp F 0 θ)).singularValues j) ^ 2) -
                       p.eval (((Matrix.toEuclideanLin (evalSymbolExp F 0 θ)).singularValues j) ^ 2)| :=
                    Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _j ∈ Finset.range b, η := by
                    refine Finset.sum_le_sum fun j _ => ?_
                    rw [abs_sub_comm]
                    exact le_of_lt (hp _ ⟨sq_nonneg _, pow_le_pow_left₀
                      ((Matrix.toEuclideanLin (evalSymbolExp F 0 θ)).singularValues_nonneg j) (hZ_sv_le θ j) 2⟩)
              _ = (b : ℝ) * η := by simp
      _ = (b : ℝ) * η := by simp
  rw [Metric.tendsto_atTop] at hPL_tendsto
  obtain ⟨L1, hL1⟩ := hPL_tendsto ((b : ℝ) * η) (by positivity)
  obtain ⟨L2, hL2⟩ := Filter.eventually_atTop.mp hcells_pos
  refine ⟨max L1 L2, fun L hL => ?_⟩
  have hcard_pos : (0 : ℝ) < ((cells L).card : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hL2 L (le_trans (le_max_right L1 L2) hL)))
  have hS_diff :
      |((cells L).card : ℝ)⁻¹ *
          ∑ j ∈ Finset.range (Fintype.card (Orbital (cells L) b)),
            clipLog Q' ((Matrix.toEuclideanLin (cleanMatrix F (cells L))).singularValues j) -
        P_L L| ≤ (b : ℝ) * η := by
    rw [hPL_eq L, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hcard_pos),
      ← Finset.sum_sub_distrib]
    have hcard_orb : Fintype.card (Orbital (cells L) b) = (cells L).card * b := by simp [Orbital]
    calc
      ((cells L).card : ℝ)⁻¹ *
          |∑ j ∈ Finset.range (Fintype.card (Orbital (cells L) b)),
            (clipLog Q' ((Matrix.toEuclideanLin (cleanMatrix F (cells L))).singularValues j) -
             p.eval (((Matrix.toEuclideanLin (cleanMatrix F (cells L))).singularValues j) ^ 2))|
          ≤ ((cells L).card : ℝ)⁻¹ *
            ∑ j ∈ Finset.range (Fintype.card (Orbital (cells L) b)),
              |clipLog Q' ((Matrix.toEuclideanLin (cleanMatrix F (cells L))).singularValues j) -
               p.eval (((Matrix.toEuclideanLin (cleanMatrix F (cells L))).singularValues j) ^ 2)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hcard_pos.le)
      _ ≤ ((cells L).card : ℝ)⁻¹ * ∑ _j ∈ Finset.range (Fintype.card (Orbital (cells L) b)), η := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (inv_nonneg.mpr hcard_pos.le)
            have hsv := (Matrix.toEuclideanLin (cleanMatrix F (cells L))).singularValues_nonneg j
            rw [clipLog_eq_half_log_sq hsv, abs_sub_comm]
            exact le_of_lt (hp _ ⟨sq_nonneg _, pow_le_pow_left₀ hsv (hclean_sv_le L j) 2⟩)
      _ = ((cells L).card : ℝ)⁻¹ * (((cells L).card * b : ℕ) : ℝ) * η := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hcard_orb]; ring
      _ = (b : ℝ) * η := by push_cast; field_simp [hcard_pos.ne']
  have hmid := hL1 L (le_trans (le_max_left L1 L2) hL)
  rw [Real.dist_eq] at hmid ⊢
  have h3 : 3 * ((b : ℝ) * η) = ε_tol := by
    dsimp only [η]; field_simp [hb_pos.ne']
  have htri :
      |((cells L).card : ℝ)⁻¹ *
          ∑ j ∈ Finset.range (Fintype.card (Orbital (cells L) b)),
            clipLog Q' ((Matrix.toEuclideanLin (cleanMatrix F (cells L))).singularValues j) -
        ∫ θ, targetFn θ ∂(torusProbMeasure d)| ≤
      |((cells L).card : ℝ)⁻¹ *
          ∑ j ∈ Finset.range (Fintype.card (Orbital (cells L) b)),
            clipLog Q' ((Matrix.toEuclideanLin (cleanMatrix F (cells L))).singularValues j) -
        P_L L| + |P_L L - P_lim| + |(∫ θ, targetFn θ ∂(torusProbMeasure d)) - P_lim| := by
    have h1 := abs_sub_le
      (((cells L).card : ℝ)⁻¹ *
        ∑ j ∈ Finset.range (Fintype.card (Orbital (cells L) b)),
          clipLog Q' ((Matrix.toEuclideanLin (cleanMatrix F (cells L))).singularValues j))
      (P_L L) (∫ θ, targetFn θ ∂(torusProbMeasure d))
    have h2 := abs_sub_le (P_L L) P_lim (∫ θ, targetFn θ ∂(torusProbMeasure d))
    rw [abs_sub_comm P_lim _] at h2
    linarith
  linarith

private lemma tilt_pert_decomp {d b : ℕ} (H : Symbol d b) (E : ℂ) (K : ℕ)
    (cells : Finset (Fin d → ℤ))
    (activePairs : Finset (((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b)))
    (hactive_range : ∀ p ∈ activePairs, p.1.1 ∈ cells ∧ p.2.1 ∈ cells ∧ maxDistInt p.1.1 p.2.1 ≤ K)
    (ε T : ℝ) (hε_pos : 0 < ε) (hT_nn : 0 ≤ T)
    (u : Fin d → ℝ)
    (z : ((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b) → ℂ)
    (hz : ∀ e ∈ activePairs, ‖z e‖ ≤ T) :
    let F : Symbol d b := symbolTilt H u - Finsupp.single 0 (E • (1 : Matrix (Fin b) (Fin b) ℂ))
    let C_u : ℝ := Real.exp ((K : ℝ) * ∑ j : Fin d, |u j|) * (((2 * K + 1) ^ d * b : ℕ) : ℝ)
    ∃ ΔY : Matrix (Orbital cells b) (Orbital cells b) ℂ,
      (cleanMatrix F cells + ΔY).det =
        (perturbedMatrix H cells activePairs ε z - E • (1 : Matrix _ _ ℂ)).det ∧
      (∀ x : EuclideanSpace ℂ (Orbital cells b),
        ‖Matrix.toEuclideanLin ΔY x‖ ≤ (C_u * (ε * T)) * ‖x‖) ∧
      (∀ p q : Orbital cells b, ΔY p q ≠ 0 →
        p.1.1 ∈ activePairs.image (fun e => e.1.1)) := by
  intro F C_u
  let w_u : (Fin d → ℤ) → ℂ := fun x => Complex.exp (∑ j : Fin d, ((x j : ℤ) : ℂ) * (u j : ℂ))
  let Du : Matrix (Orbital cells b) (Orbital cells b) ℂ := Matrix.diagonal (fun p => w_u p.1.1)
  let DuInv : Matrix (Orbital cells b) (Orbital cells b) ℂ := Matrix.diagonal (fun p => (w_u p.1.1)⁻¹)
  let ΔY : Matrix (Orbital cells b) (Orbital cells b) ℂ :=
    Matrix.of fun p q =>
      if ((p.1.1, p.2), (q.1.1, q.2)) ∈ activePairs then
        Complex.exp (∑ j : Fin d, (((p.1.1 j - q.1.1 j : ℤ) : ℂ)) * (u j : ℂ)) *
          (ε : ℂ) * z ((p.1.1, p.2), (q.1.1, q.2))
      else 0
  have hw_mul : ∀ x y : Fin d → ℤ,
      w_u x * (w_u y)⁻¹ = Complex.exp (∑ j : Fin d, (((x j - y j : ℤ) : ℂ)) * (u j : ℂ)) := by
    intro x y
    simp only [w_u, ← Complex.exp_neg, ← Complex.exp_add, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  have hmat_eq : Du * (perturbedMatrix H cells activePairs ε z - E • (1 : Matrix _ _ ℂ)) * DuInv =
      cleanMatrix F cells + ΔY := by
    ext p q
    simp only [Du, DuInv, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.sub_apply,
      perturbedMatrix, Matrix.of_apply, Matrix.add_apply, cleanMatrix, F, Finsupp.sub_apply,
      symbolTilt_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ΔY]
    have h1 : w_u p.1.1 * (H (p.1.1 - q.1.1) p.2 q.2 +
        (if ((p.1.1, p.2), (q.1.1, q.2)) ∈ activePairs then
          (ε : ℂ) * z ((p.1.1, p.2), (q.1.1, q.2)) else 0) -
        E * (if p = q then 1 else 0)) * (w_u q.1.1)⁻¹ =
      (w_u p.1.1 * (w_u q.1.1)⁻¹) * H (p.1.1 - q.1.1) p.2 q.2 -
      (w_u p.1.1 * (w_u q.1.1)⁻¹) * (E * (if p = q then 1 else 0)) +
      (if ((p.1.1, p.2), (q.1.1, q.2)) ∈ activePairs then
        (w_u p.1.1 * (w_u q.1.1)⁻¹) * (ε : ℂ) * z ((p.1.1, p.2), (q.1.1, q.2)) else 0) := by
      split_ifs <;> ring
    rw [h1, hw_mul]
    have hdiag_term :
        Complex.exp (∑ j : Fin d, (((p.1.1 j - q.1.1 j : ℤ) : ℂ)) * (u j : ℂ)) *
          (E * (if p = q then 1 else 0)) =
        Finsupp.single (0 : Fin d → ℤ) (E • (1 : Matrix (Fin b) (Fin b) ℂ)) (p.1.1 - q.1.1) p.2 q.2 := by
      by_cases hpq : p = q
      · subst hpq; simp
      · simp only [hpq, ↓reduceIte, mul_zero]
        by_cases hsite : p.1.1 - q.1.1 = 0
        · have h1' : p.1 = q.1 := Subtype.ext (sub_eq_zero.mp hsite)
          have h2' : p.2 ≠ q.2 := fun h => hpq (Prod.ext h1' h)
          rw [hsite, Finsupp.single_eq_same]
          simp [Matrix.one_apply_ne h2']
        · rw [Finsupp.single_eq_of_ne hsite]; rfl
    rw [hdiag_term]
    simp only [Pi.sub_apply]
  have hdet_eq : (cleanMatrix F cells + ΔY).det =
      (perturbedMatrix H cells activePairs ε z - E • (1 : Matrix _ _ ℂ)).det := by
    rw [← hmat_eq, Matrix.det_mul, Matrix.det_mul]
    have hprod : Du.det * DuInv.det = 1 := by
      rw [← Matrix.det_mul]
      have h1 : Du * DuInv = 1 := by
        ext p q
        simp only [Du, DuInv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs with h
        · exact mul_inv_cancel₀ (Complex.exp_ne_zero _)
        · rfl
      rw [h1, Matrix.det_one]
    calc
      Du.det * (perturbedMatrix H cells activePairs ε z - E • 1).det * DuInv.det
          = (Du.det * DuInv.det) * (perturbedMatrix H cells activePairs ε z - E • 1).det := by ring
      _ = (perturbedMatrix H cells activePairs ε z - E • 1).det := by rw [hprod, one_mul]
  have hentry_bd : ∀ p q : Orbital cells b,
      ((p.1.1, p.2), (q.1.1, q.2)) ∈ activePairs →
      ‖ΔY p q‖ ≤ Real.exp ((K : ℝ) * ∑ j : Fin d, |u j|) * (ε * T) := by
    intro p q hmem
    simp only [ΔY, Matrix.of_apply, hmem, ↓reduceIte, norm_mul, Complex.norm_exp,
      Complex.norm_real, Real.norm_of_nonneg hε_pos.le]
    have hre : (∑ j : Fin d, (((p.1.1 j - q.1.1 j : ℤ) : ℂ)) * (u j : ℂ)).re ≤
        (K : ℝ) * ∑ j : Fin d, |u j| := by
      rw [Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hre_j : ((((p.1.1 j - q.1.1 j : ℤ) : ℂ)) * (u j : ℂ)).re =
          ((p.1.1 j - q.1.1 j : ℤ) : ℝ) * u j := by simp
      rw [hre_j]
      have hdist : (p.1.1 j - q.1.1 j).natAbs ≤ K :=
        le_trans (Finset.le_sup (f := fun i : Fin d => (p.1.1 i - q.1.1 i).natAbs) (Finset.mem_univ j))
          (hactive_range _ hmem).2.2
      have habs : |((p.1.1 j - q.1.1 j : ℤ) : ℝ)| ≤ (K : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast hdist
      calc
        ((p.1.1 j - q.1.1 j : ℤ) : ℝ) * u j
            ≤ |((p.1.1 j - q.1.1 j : ℤ) : ℝ) * u j| := le_abs_self _
        _ = |((p.1.1 j - q.1.1 j : ℤ) : ℝ)| * |u j| := abs_mul _ _
        _ ≤ (K : ℝ) * |u j| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
    rw [mul_assoc]
    exact mul_le_mul (Real.exp_le_exp.mpr hre)
      (mul_le_mul_of_nonneg_left (hz _ hmem) hε_pos.le)
      (by positivity) (Real.exp_pos _).le
  have hΔY_op : ∀ x : EuclideanSpace ℂ (Orbital cells b),
      ‖Matrix.toEuclideanLin ΔY x‖ ≤ (C_u * (ε * T)) * ‖x‖ := by
    intro x
    refine schur_test_op_bound ΔY (by positivity) ?_ ?_ x
    · intro p
      let S := (Finset.univ : Finset (Orbital cells b)).filter (fun q => maxDistInt p.1.1 q.1.1 ≤ K)
      calc
        ∑ q : Orbital cells b, ‖ΔY p q‖
            = ∑ q ∈ S, ‖ΔY p q‖ := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Orbital cells b => maxDistInt p.1.1 q.1.1 ≤ K)]
              have h0 : ∑ q ∈ Finset.univ.filter (fun q : Orbital cells b => ¬ maxDistInt p.1.1 q.1.1 ≤ K),
                  ‖ΔY p q‖ = 0 := by
                refine Finset.sum_eq_zero fun q hq => ?_
                have hnot : ((p.1.1, p.2), (q.1.1, q.2)) ∉ activePairs :=
                  fun hm => (Finset.mem_filter.mp hq).2 (hactive_range _ hm).2.2
                simp [ΔY, hnot]
              rw [h0, add_zero]
        _ ≤ ∑ _q ∈ S, (Real.exp ((K : ℝ) * ∑ j : Fin d, |u j|) * (ε * T)) := by
              refine Finset.sum_le_sum fun q _ => ?_
              by_cases hm : ((p.1.1, p.2), (q.1.1, q.2)) ∈ activePairs
              · exact hentry_bd p q hm
              · simp only [ΔY, Matrix.of_apply, hm, ↓reduceIte, norm_zero]; positivity
        _ = (S.card : ℝ) * (Real.exp ((K : ℝ) * ∑ j : Fin d, |u j|) * (ε * T)) := by simp
        _ ≤ (((2 * K + 1) ^ d * b : ℕ) : ℝ) * (Real.exp ((K : ℝ) * ∑ j : Fin d, |u j|) * (ε * T)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast card_orbitals_within_dist_le cells K p.1.1
        _ = C_u * (ε * T) := by dsimp only [C_u]; ring
    · intro q
      let S := (Finset.univ : Finset (Orbital cells b)).filter (fun p => maxDistInt q.1.1 p.1.1 ≤ K)
      calc
        ∑ p : Orbital cells b, ‖ΔY p q‖
            = ∑ p ∈ S, ‖ΔY p q‖ := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Orbital cells b => maxDistInt q.1.1 p.1.1 ≤ K)]
              have h0 : ∑ p ∈ Finset.univ.filter (fun p : Orbital cells b => ¬ maxDistInt q.1.1 p.1.1 ≤ K),
                  ‖ΔY p q‖ = 0 := by
                refine Finset.sum_eq_zero fun p hp => ?_
                have hnot : ((p.1.1, p.2), (q.1.1, q.2)) ∉ activePairs :=
                  fun hm => (Finset.mem_filter.mp hp).2 (by rw [maxDistInt_symm]; exact (hactive_range _ hm).2.2)
                simp [ΔY, hnot]
              rw [h0, add_zero]
        _ ≤ ∑ _p ∈ S, (Real.exp ((K : ℝ) * ∑ j : Fin d, |u j|) * (ε * T)) := by
              refine Finset.sum_le_sum fun p _ => ?_
              by_cases hm : ((p.1.1, p.2), (q.1.1, q.2)) ∈ activePairs
              · exact hentry_bd p q hm
              · simp only [ΔY, Matrix.of_apply, hm, ↓reduceIte, norm_zero]; positivity
        _ = (S.card : ℝ) * (Real.exp ((K : ℝ) * ∑ j : Fin d, |u j|) * (ε * T)) := by simp
        _ ≤ (((2 * K + 1) ^ d * b : ℕ) : ℝ) * (Real.exp ((K : ℝ) * ∑ j : Fin d, |u j|) * (ε * T)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast card_orbitals_within_dist_le cells K q.1.1
        _ = C_u * (ε * T) := by dsimp only [C_u]; ring
  refine ⟨ΔY, hdet_eq, hΔY_op, ?_⟩
  intro p q hne
  by_cases hm : ((p.1.1, p.2), (q.1.1, q.2)) ∈ activePairs
  · exact Finset.mem_image.mpr ⟨((p.1.1, p.2), (q.1.1, q.2)), hm, rfl⟩
  · exact absurd (by simp [ΔY, hm]) hne

private lemma rank_le_of_row_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (R : Finset ι) (hsupp : ∀ i j, M i j ≠ 0 → i ∈ R) :
    M.rank ≤ R.card := by
  let S_zero : Submodule ℂ (ι → ℂ) :=
    { carrier := {v | ∀ i, i ∉ R → v i = 0}
      add_mem' := fun ha hb i hi => by simp [ha i hi, hb i hi]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun _ _ hx i hi => by simp [hx i hi] }
  have hrange_le : LinearMap.range M.mulVecLin ≤ S_zero := by
    rintro v ⟨x, rfl⟩ i hi
    change (M *ᵥ x) i = 0
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h0 : M i j = 0 := by
      by_contra hne
      exact hi (hsupp i j hne)
    simp [h0]
  let eS : S_zero ≃ₗ[ℂ] ({p : ι // p ∈ R} → ℂ) :=
    { toFun := fun v p => v.1 p.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun w => ⟨fun i => if hi : i ∈ R then w ⟨i, hi⟩ else 0,
        fun i hi => dite_eq_right_iff.mpr (fun h => absurd h hi)⟩
      left_inv := fun v => by
        apply Subtype.ext; ext i
        by_cases hi : i ∈ R
        · simp [hi]
        · simp [hi, v.2 i hi]
      right_inv := fun w => by ext p; simp [p.2] }
  calc
    M.rank = Module.finrank ℂ (LinearMap.range M.mulVecLin) := rfl
    _ ≤ Module.finrank ℂ S_zero := Submodule.finrank_mono hrange_le
    _ = Module.finrank ℂ ({p : ι // p ∈ R} → ℂ) := eS.finrank_eq
    _ = Fintype.card {p : ι // p ∈ R} := Module.finrank_pi ℂ
    _ = R.card := Fintype.card_coe R

private lemma log_norm_det_le_sum_clipLog {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q' : ℝ) (M : Matrix ι ι ℂ) (hMne : M.det ≠ 0) :
    Real.log ‖M.det‖ ≤
      ∑ j ∈ Finset.range (Fintype.card ι), clipLog Q' ((Matrix.toEuclideanLin M).singularValues j) := by
  rw [norm_det_eq_prod_singularValues M]
  have hprod_pos : 0 < ∏ j ∈ Finset.range (Fintype.card ι), (Matrix.toEuclideanLin M).singularValues j := by
    rw [← norm_det_eq_prod_singularValues M]
    exact norm_pos_iff.mpr hMne
  have hsv_pos : ∀ j ∈ Finset.range (Fintype.card ι),
      0 < (Matrix.toEuclideanLin M).singularValues j := by
    intro j hj
    by_contra hle
    have h0 : (Matrix.toEuclideanLin M).singularValues j = 0 :=
      le_antisymm (not_lt.mp hle) ((Matrix.toEuclideanLin M).singularValues_nonneg j)
    have hp0 := Finset.prod_eq_zero hj h0
    linarith
  rw [Real.log_prod (fun j hj => (hsv_pos j hj).ne')]
  refine Finset.sum_le_sum fun j hj => ?_
  unfold clipLog
  have hnot : ¬ (Matrix.toEuclideanLin M).singularValues j ≤ 0 := not_le.mpr (hsv_pos j hj)
  simp only [hnot, ↓reduceIte]
  exact le_max_right _ _

/-- **Lemma 7.1** (Uniform clipped-potential upper bound for ALL `E ∈ ℂ`, ALL `u ∈ ℝ^d`, ALL `Q' > 0`):
Applies uniformly to `‖z_e‖ ≤ T L` where in the bounded case `T L = B0` (constant) and in the
Gaussian collar case `T L = √(10 log(2 N_L))` (with `(w/L) log(1 + T L) → 0`), and in the bulk
case `ε L * T L → 0`. Works for EVERY `d ≥ 1` (covering both `d ≥ 2` and `d = 1` via arbitrary
Følner cell family `cells L` with `|∂_{r0} cells L| / |cells L| → 0` and perturbation support
cells whose volume satisfies `|support_L| * (1 + log(1 + T L)) / |cells L| → 0` in collar mode). -/
theorem lemma_7_1_clipped_trace_upper
    {d b : ℕ} (hd : 1 ≤ d) (hb : 1 ≤ b)
    (H : Symbol d b) (E : ℂ) (K : ℕ)
    (cells : ℕ → Finset (Fin d → ℤ))
    (hcells_pos : ∀ᶠ L : ℕ in atTop, 1 ≤ (cells L).card)
    (hfolner : ∀ r : ℕ,
      Tendsto (fun L : ℕ =>
        (((cells L).filter fun x => ∃ δ ∈ Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(r : ℤ)) (r : ℤ)),
            x + δ ∉ cells L).card : ℝ) / ((cells L).card : ℝ))
        atTop (nhds 0))
    (activePairs : ℕ → Finset (((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b)))
    (hactive_range : ∀ L p, p ∈ activePairs L →
      p.1.1 ∈ cells L ∧ p.2.1 ∈ cells L ∧ maxDistInt p.1.1 p.2.1 ≤ K)
    (isBulk : Bool) (ε T : ℕ → ℝ)
    (hε_pos : ∀ L, 0 < ε L) (hT_ge : ∀ L, 1 ≤ T L)
    (hpert_small :
      if isBulk then
        Tendsto (fun L => ε L * T L) atTop (nhds 0)
      else
        (∃ C : ℝ, ∀ L, ε L ≤ C) ∧
        Tendsto (fun L =>
          ((((activePairs L).image (fun p => p.1.1) ∪ (activePairs L).image (fun p => p.2.1)).card : ℝ) /
            ((cells L).card : ℝ)) * (1 + Real.log (1 + T L)))
          atTop (nhds 0))
    (u : Fin d → ℝ) (Q' : ℝ) (hQ' : 0 < Q') :
    ∃ err : ℕ → ℝ, Tendsto err atTop (nhds 0) ∧
      ∀ᶠ L : ℕ in atTop,
        ∀ z : ((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b) → ℂ,
          (∀ e ∈ activePairs L, ‖z e‖ ≤ T L) →
          let D := (perturbedMatrix H (cells L) (activePairs L) (ε L) z - E • (1 : Matrix _ _ ℂ)).det
          D ≠ 0 →
          ((cells L).card : ℝ)⁻¹ * Real.log ‖D‖ ≤
            (∫ θ, (∑ i : Fin b,
              clipLog Q' ((Matrix.toEuclideanLin
                (evalSymbolExp H u θ - E • (1 : Matrix (Fin b) (Fin b) ℂ))).singularValues i))
              ∂(torusProbMeasure d)) + err L := by
  have _ := hd
  let F : Symbol d b := symbolTilt H u - Finsupp.single 0 (E • (1 : Matrix (Fin b) (Fin b) ℂ))
  have hZ_eq : ∀ θ : Fin d → ℝ,
      evalSymbolExp F 0 θ = evalSymbolExp H u θ - E • (1 : Matrix (Fin b) (Fin b) ℂ) := by
    intro θ
    rw [evalSymbolExp_zero_sub, evalSymbolExp_zero_single]
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, Complex.exp_zero,
      one_smul]
    congr 1
    have hsupp : (symbolTilt H u).support ⊆ H.support := by
      intro k hk
      rw [Finsupp.mem_support_iff, symbolTilt_apply] at hk
      rw [Finsupp.mem_support_iff]
      intro h0
      exact hk (by simp [h0])
    rw [evalSymbolExp_eq_sum_superset (symbolTilt H u) 0 θ H.support hsupp]
    unfold evalSymbolExp
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [symbolTilt_apply, smul_smul, ← Complex.exp_add, ← Finset.sum_add_distrib]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.zero_apply, Complex.ofReal_zero, zero_add]
    ring
  obtain ⟨hM_clean_ge, hclean_op, _, _⟩ := clean_symbol_op_bounds F
  set M_clean : ℝ := 1 + ∑ k ∈ F.support, ∑ α : Fin b, ∑ β : Fin b, ‖F k α β‖
  have hM_clean_pos : 0 < M_clean := by linarith
  have hclean_sv_le : ∀ (L j : ℕ),
      (Matrix.toEuclideanLin (cleanMatrix F (cells L))).singularValues j ≤ M_clean :=
    fun L j => singularValues_le_of_op_bound _ hM_clean_pos.le (hclean_op (cells L)) j
  let S_clean : ℕ → ℝ := fun L =>
    ((cells L).card : ℝ)⁻¹ *
      ∑ j ∈ Finset.range (Fintype.card (Orbital (cells L) b)),
        clipLog Q' ((Matrix.toEuclideanLin (cleanMatrix F (cells L))).singularValues j)
  let I_lim : ℝ :=
    ∫ θ : Fin d → ℝ,
      (∑ i : Fin b, clipLog Q' ((Matrix.toEuclideanLin (evalSymbolExp F 0 θ)).singularValues i))
      ∂(torusProbMeasure d)
  have hS_clean_tendsto : Tendsto S_clean atTop (nhds I_lim) :=
    clean_clipped_sv_tendsto hb F cells hcells_pos hfolner Q' hQ'
  have hI_lim_eq :
      I_lim =
        ∫ θ, (∑ i : Fin b,
          clipLog Q' ((Matrix.toEuclideanLin
            (evalSymbolExp H u θ - E • (1 : Matrix (Fin b) (Fin b) ℂ))).singularValues i))
          ∂(torusProbMeasure d) := by
    dsimp only [I_lim]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    simp_rw [← hZ_eq θ]
  let C_u : ℝ := Real.exp ((K : ℝ) * ∑ j : Fin d, |u j|) * (((2 * K + 1) ^ d * b : ℕ) : ℝ)
  have hC_u_nonneg : 0 ≤ C_u := by positivity
  cases isBulk
  · -- Collar mode (isBulk = false)
    simp only [Bool.false_eq_true, ↓reduceIte] at hpert_small
    rcases hpert_small with ⟨⟨C_ε, hCε⟩, hcollar_tendsto⟩
    have hCε_nn : 0 ≤ C_ε := le_trans (hε_pos 0).le (hCε 0)
    let C_log : ℝ := 1 + Q' + |Real.log (M_clean + C_u * C_ε)|
    let err_pert : ℕ → ℝ := fun L =>
      (b : ℝ) * C_log *
        (((((activePairs L).image (fun p => p.1.1) ∪ (activePairs L).image (fun p => p.2.1)).card : ℝ) /
          ((cells L).card : ℝ)) * (1 + Real.log (1 + T L)))
    let err : ℕ → ℝ := fun L => |S_clean L - I_lim| + err_pert L
    refine ⟨err, ?_, ?_⟩
    · have h1 : Tendsto (fun L => |S_clean L - I_lim|) atTop (nhds 0) := by
        simpa using tendsto_iff_norm_sub_tendsto_zero.mp hS_clean_tendsto
      have h2 : Tendsto err_pert atTop (nhds 0) := by
        simpa [err_pert] using hcollar_tendsto.const_mul ((b : ℝ) * C_log)
      simpa [err] using h1.add h2
    · filter_upwards [hcells_pos] with L hLpos z hz D hDne
      have hcard_pos : (0 : ℝ) < ((cells L).card : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hLpos)
      obtain ⟨ΔY, hdet_eq, hΔY_op, hΔY_supp⟩ :=
        tilt_pert_decomp H E K (cells L) (activePairs L) (hactive_range L)
          (ε L) (T L) (hε_pos L) (by linarith [hT_ge L]) u z hz
      set A_L := cleanMatrix F (cells L)
      set pertSites := (activePairs L).image (fun p => p.1.1) ∪ (activePairs L).image (fun p => p.2.1)
      have hrank : ((A_L + ΔY) - A_L).rank ≤ b * pertSites.card := by
        rw [add_sub_cancel_left]
        let R_orbs : Finset (Orbital (cells L) b) :=
          Finset.univ.filter (fun p => p.1.1 ∈ pertSites)
        have hcard_R : R_orbs.card ≤ b * pertSites.card := by
          let g : Orbital (cells L) b → (Fin d → ℤ) × Fin b := fun p => (p.1.1, p.2)
          have hginj : Function.Injective g := by
            intro p1 p2 h; rcases Prod.mk.inj h with ⟨h1, h2⟩
            exact Prod.ext (Subtype.ext h1) h2
          have hsub : R_orbs.image g ⊆ pertSites ×ˢ (Finset.univ : Finset (Fin b)) := by
            intro p hp
            rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
            exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hq).2, Finset.mem_univ _⟩
          calc
            R_orbs.card = (R_orbs.image g).card := (Finset.card_image_of_injective _ hginj).symm
            _ ≤ (pertSites ×ˢ (Finset.univ : Finset (Fin b))).card := Finset.card_le_card hsub
            _ = b * pertSites.card := by simp [mul_comm]
        exact (rank_le_of_row_support ΔY R_orbs fun i j hne =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_union_left _ (hΔY_supp i j hne)⟩).trans hcard_R
      let M_op : ℝ := M_clean + C_u * C_ε * (1 + T L)
      have hM_op_ge : 1 ≤ M_op := by
        have : 0 ≤ C_u * C_ε * (1 + T L) := by have := hT_ge L; positivity
        linarith
      have hY_sv : ∀ j : ℕ, (Matrix.toEuclideanLin (A_L + ΔY)).singularValues j ≤ M_op := by
        intro j
        refine singularValues_le_of_op_bound _ (by linarith) (fun x => ?_) j
        have htri : ‖Matrix.toEuclideanLin (A_L + ΔY) x‖ ≤
            ‖Matrix.toEuclideanLin A_L x‖ + ‖Matrix.toEuclideanLin ΔY x‖ := by
          rw [map_add, LinearMap.add_apply]; exact norm_add_le _ _
        have h1 := hclean_op (cells L) x
        have h2 := hΔY_op x
        have h3 : C_u * (ε L * T L) ≤ C_u * C_ε * (1 + T L) := by
          have hT1 : T L ≤ 1 + T L := by linarith
          have hεT : ε L * T L ≤ C_ε * (1 + T L) :=
            mul_le_mul (hCε L) hT1 (by linarith [hT_ge L]) hCε_nn
          nlinarith
        nlinarith [norm_nonneg x]
      have hA_sv : ∀ j : ℕ, (Matrix.toEuclideanLin A_L).singularValues j ≤ M_op := by
        intro j
        refine (hclean_sv_le L j).trans ?_
        have : 0 ≤ C_u * C_ε * (1 + T L) := by have := hT_ge L; positivity
        linarith
      have hpert_diff := clipped_log_singularValues_rank_pert (A_L + ΔY) A_L hrank hQ'.le hM_op_ge hY_sv hA_sv
      have hlog_bound : Q' + Real.log M_op ≤ C_log * (1 + Real.log (1 + T L)) := by
        have hT1_ge : 1 ≤ 1 + T L := by linarith [hT_ge L]
        have hlogT_nn : 0 ≤ Real.log (1 + T L) := Real.log_nonneg hT1_ge
        have hM_le : M_op ≤ (M_clean + C_u * C_ε) * (1 + T L) := by
          dsimp only [M_op]; nlinarith [hT_ge L, hM_clean_pos]
        have hlogM : Real.log M_op ≤ Real.log (M_clean + C_u * C_ε) + Real.log (1 + T L) := by
          rw [← Real.log_mul (by positivity) (by linarith)]
          exact Real.log_le_log (by linarith) hM_le
        have hClog_ge : 1 ≤ C_log := by dsimp only [C_log]; linarith [abs_nonneg (Real.log (M_clean + C_u * C_ε))]
        have h1 : Q' + Real.log (M_clean + C_u * C_ε) ≤ C_log := by
          dsimp only [C_log]; linarith [le_abs_self (Real.log (M_clean + C_u * C_ε))]
        nlinarith
      have hstep1 : ((cells L).card : ℝ)⁻¹ * Real.log ‖D‖ ≤
          ((cells L).card : ℝ)⁻¹ *
            ∑ j ∈ Finset.range (Fintype.card (Orbital (cells L) b)),
              clipLog Q' ((Matrix.toEuclideanLin (A_L + ΔY)).singularValues j) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hcard_pos.le)
        dsimp only [D] at hDne ⊢
        rw [← hdet_eq]
        exact log_norm_det_le_sum_clipLog Q' (A_L + ΔY) (by rw [hdet_eq]; exact hDne)
      have hstep2 :
          ((cells L).card : ℝ)⁻¹ *
              ∑ j ∈ Finset.range (Fintype.card (Orbital (cells L) b)),
                clipLog Q' ((Matrix.toEuclideanLin (A_L + ΔY)).singularValues j) ≤
            S_clean L + err_pert L := by
        have hle := (abs_le.mp hpert_diff).2
        have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hcard_pos.le)
        have hpert_le : ((cells L).card : ℝ)⁻¹ * (((b * pertSites.card : ℕ) : ℝ) * (Q' + Real.log M_op)) ≤
            err_pert L := by
          push_cast
          dsimp only [err_pert, pertSites]
          have h1 : ((cells L).card : ℝ)⁻¹ * ((b : ℝ) * (pertSites.card : ℝ) * (Q' + Real.log M_op)) =
              ((b : ℝ) * ((pertSites.card : ℝ) / ((cells L).card : ℝ))) * (Q' + Real.log M_op) := by ring
          rw [h1]
          calc
            ((b : ℝ) * ((pertSites.card : ℝ) / ((cells L).card : ℝ))) * (Q' + Real.log M_op)
                ≤ ((b : ℝ) * ((pertSites.card : ℝ) / ((cells L).card : ℝ))) * (C_log * (1 + Real.log (1 + T L))) :=
                  mul_le_mul_of_nonneg_left hlog_bound (by positivity)
            _ = (b : ℝ) * C_log * (((pertSites.card : ℝ) / ((cells L).card : ℝ)) * (1 + Real.log (1 + T L))) := by ring
        dsimp only [S_clean]
        linarith
      rw [← hI_lim_eq]
      have hclean_le : S_clean L ≤ I_lim + |S_clean L - I_lim| := by
        linarith [le_abs_self (S_clean L - I_lim)]
      dsimp only [err]
      linarith
  · -- Bulk mode (isBulk = true)
    simp only [↓reduceIte] at hpert_small
    let err_pert : ℕ → ℝ := fun L => (b : ℝ) * Real.exp Q' * C_u * (ε L * T L)
    let err : ℕ → ℝ := fun L => |S_clean L - I_lim| + err_pert L
    refine ⟨err, ?_, ?_⟩
    · have h1 : Tendsto (fun L => |S_clean L - I_lim|) atTop (nhds 0) := by
        simpa using tendsto_iff_norm_sub_tendsto_zero.mp hS_clean_tendsto
      have h2 : Tendsto err_pert atTop (nhds 0) := by
        simpa [err_pert] using hpert_small.const_mul ((b : ℝ) * Real.exp Q' * C_u)
      simpa [err] using h1.add h2
    · filter_upwards [hcells_pos] with L hLpos z hz D hDne
      have hcard_pos : (0 : ℝ) < ((cells L).card : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hLpos)
      obtain ⟨ΔY, hdet_eq, hΔY_op, _⟩ :=
        tilt_pert_decomp H E K (cells L) (activePairs L) (hactive_range L)
          (ε L) (T L) (hε_pos L) (by linarith [hT_ge L]) u z hz
      set A_L := cleanMatrix F (cells L)
      have hstep1 : ((cells L).card : ℝ)⁻¹ * Real.log ‖D‖ ≤
          ((cells L).card : ℝ)⁻¹ *
            ∑ j ∈ Finset.range (Fintype.card (Orbital (cells L) b)),
              clipLog Q' ((Matrix.toEuclideanLin (A_L + ΔY)).singularValues j) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hcard_pos.le)
        dsimp only [D] at hDne ⊢
        rw [← hdet_eq]
        exact log_norm_det_le_sum_clipLog Q' (A_L + ΔY) (by rw [hdet_eq]; exact hDne)
      have hstep2 :
          ((cells L).card : ℝ)⁻¹ *
              ∑ j ∈ Finset.range (Fintype.card (Orbital (cells L) b)),
                clipLog Q' ((Matrix.toEuclideanLin (A_L + ΔY)).singularValues j) ≤
            S_clean L + err_pert L := by
        have hδ_nn : 0 ≤ C_u * (ε L * T L) := by
          have := hε_pos L; have := hT_ge L; positivity
        have hsum_le :
            ∑ j ∈ Finset.range (Fintype.card (Orbital (cells L) b)),
              clipLog Q' ((Matrix.toEuclideanLin (A_L + ΔY)).singularValues j) ≤
            (∑ j ∈ Finset.range (Fintype.card (Orbital (cells L) b)),
              clipLog Q' ((Matrix.toEuclideanLin A_L).singularValues j)) +
            ((Fintype.card (Orbital (cells L) b) : ℕ) : ℝ) * (Real.exp Q' * (C_u * (ε L * T L))) := by
          have hterm : ∀ j : ℕ,
              clipLog Q' ((Matrix.toEuclideanLin (A_L + ΔY)).singularValues j) ≤
                clipLog Q' ((Matrix.toEuclideanLin A_L).singularValues j) +
                  Real.exp Q' * (C_u * (ε L * T L)) := fun j =>
            (clipLog_mono Q' (weyl_singularValues_add_op_le A_L ΔY hδ_nn hΔY_op j)).trans
              (clipLog_add_le ((Matrix.toEuclideanLin A_L).singularValues_nonneg j) hδ_nn)
          calc
            _ ≤ ∑ j ∈ Finset.range (Fintype.card (Orbital (cells L) b)),
                  (clipLog Q' ((Matrix.toEuclideanLin A_L).singularValues j) +
                    Real.exp Q' * (C_u * (ε L * T L))) := Finset.sum_le_sum fun j _ => hterm j
            _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hcard_orb : Fintype.card (Orbital (cells L) b) = (cells L).card * b := by
          rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
        have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcard_pos.le)
        rw [mul_add] at hmul
        have hsimpl : ((cells L).card : ℝ)⁻¹ * (((Fintype.card (Orbital (cells L) b) : ℕ) : ℝ) * (Real.exp Q' * (C_u * (ε L * T L)))) =
            err_pert L := by
          rw [hcard_orb]; push_cast; dsimp only [err_pert]; field_simp [hcard_pos.ne']
        dsimp only [S_clean]
        linarith
      rw [← hI_lim_eq]
      have hclean_le : S_clean L ≤ I_lim + |S_clean L - I_lim| := by
        linarith [le_abs_self (S_clean L - I_lim)]
      dsimp only [err]
      linarith

/-- **Uniform upper bound for `P` and its matched-variable Fourier coefficient `Q`** (Lemma 7.1):
Given a multiaffine polynomial `P : (Fin M_m ⊕ Fin M_u → ℂ) → ℂ` and its matched-variable linear
coefficient `Q(u) = ∑_{s ⊆ Fin M_m} (-1)^{M_m - |s|} P(1_s, u)`, for any `B0 ≥ 1` and any
`u : Fin M_u → ℂ` with `∀ j, ‖u j‖ ≤ B0`,
`‖Q u‖ ≤ sSup {‖P (Sum.elim z_m u)‖ | ∀ i, ‖z_m i‖ = 1}`
(hence if `∀ z, (∀ e, ‖z e‖ ≤ B0) → log ‖P z‖ ≤ U`, then `∀ u, (∀ j, ‖u j‖ ≤ B0) → log ‖Q u‖ ≤ U`). -/
theorem fourier_matched_coeff_norm_le {M_m M_u : ℕ}
    (P : (Fin M_m ⊕ Fin M_u → ℂ) → ℂ)
    (hP_ma : ∀ (j : Fin M_m ⊕ Fin M_u) (z : Fin M_m ⊕ Fin M_u → ℂ),
      ∃ (A0 B1 : ℂ), ∀ t : ℂ, P (Function.update z j t) = A0 + B1 * t)
    (B0 : ℝ) (hB0 : 1 ≤ B0) (U : ℝ) (hU_pos : 0 ≤ U)
    (hP_ub : ∀ z : Fin M_m ⊕ Fin M_u → ℂ, (∀ i, ‖z i‖ ≤ B0) → ‖P z‖ ≤ U)
    (u : Fin M_u → ℂ) (hu : ∀ j, ‖u j‖ ≤ B0) :
    ‖∑ s : Finset (Fin M_m),
      ((-1 : ℂ) ^ (M_m - s.card)) *
        P (Sum.elim (fun i => if i ∈ s then (1 : ℂ) else 0) u)‖ ≤ U := by
  induction M_m with
  | zero =>
      have _ := hU_pos
      rw [Fintype.sum_unique]
      have hdef : (default : Finset (Fin 0)) = ∅ := Subsingleton.elim _ _
      rw [hdef]
      simp only [Nat.zero_sub, pow_zero, one_mul]
      refine hP_ub _ fun i => ?_
      cases i with
      | inl k => exact k.elim0
      | inr j => exact hu j
  | succ M_m ih =>
      let lift : ℂ → (Fin M_m ⊕ Fin M_u → ℂ) → (Fin (M_m + 1) ⊕ Fin M_u → ℂ) :=
        fun c z => Sum.elim (Fin.cons (α := fun _ => ℂ) c (z ∘ Sum.inl)) (z ∘ Sum.inr)
      let P' : (Fin M_m ⊕ Fin M_u → ℂ) → ℂ :=
        fun z => (1 / 2 : ℂ) * (P (lift 1 z) - P (lift (-1) z))
      have hP'_ma : ∀ (j : Fin M_m ⊕ Fin M_u) (z : Fin M_m ⊕ Fin M_u → ℂ),
          ∃ (A0 B1 : ℂ), ∀ t : ℂ, P' (Function.update z j t) = A0 + B1 * t := by
        intro j z
        have hlift_upd : ∀ (c : ℂ) (t : ℂ),
            lift c (Function.update z j t) =
              Function.update (lift c z) (Sum.map Fin.succ id j) t := by
          intro c t
          ext x
          cases j with
          | inl j0 =>
            cases x with
            | inl i =>
              refine Fin.cases ?_ ?_ i
              · simp [lift, (Fin.succ_ne_zero j0).symm]
              · intro k
                by_cases hk : k = j0
                · subst hk; simp [lift]
                · simp [lift, hk, Fin.succ_inj.not.mpr hk]
            | inr r => simp [lift]
          | inr j1 =>
            cases x with
            | inl i =>
              refine Fin.cases ?_ ?_ i <;> simp [lift]
            | inr r =>
              by_cases hr : r = j1
              · subst hr; simp [lift]
              · simp [lift, hr]
        obtain ⟨A1, B1, h1⟩ := hP_ma (Sum.map Fin.succ id j) (lift 1 z)
        obtain ⟨A2, B2, h2⟩ := hP_ma (Sum.map Fin.succ id j) (lift (-1) z)
        refine ⟨(1 / 2 : ℂ) * (A1 - A2), (1 / 2 : ℂ) * (B1 - B2), fun t => ?_⟩
        simp only [P', hlift_upd, h1 t, h2 t]
        ring
      have hP'_ub : ∀ z : Fin M_m ⊕ Fin M_u → ℂ, (∀ i, ‖z i‖ ≤ B0) → ‖P' z‖ ≤ U := by
        intro z hz
        have hbound : ∀ c : ℂ, ‖c‖ ≤ B0 → ∀ i, ‖lift c z i‖ ≤ B0 := by
          intro c hc i
          cases i with
          | inl k =>
            refine Fin.cases ?_ ?_ k
            · simpa [lift] using hc
            · intro k'; simpa [lift] using hz (Sum.inl k')
          | inr r => simpa [lift] using hz (Sum.inr r)
        have h1 : ‖P (lift 1 z)‖ ≤ U := hP_ub _ (hbound 1 (by simpa using hB0))
        have h2 : ‖P (lift (-1) z)‖ ≤ U := hP_ub _ (hbound (-1) (by simpa using hB0))
        have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
        calc
          ‖P' z‖ = ‖(1 / 2 : ℂ)‖ * ‖P (lift 1 z) - P (lift (-1) z)‖ := norm_mul _ _
          _ ≤ (1 / 2 : ℝ) * (‖P (lift 1 z)‖ + ‖P (lift (-1) z)‖) := by
            rw [hhalf]
            gcongr
            exact norm_sub_le _ _
          _ ≤ (1 / 2 : ℝ) * (U + U) := by linarith
          _ = U := by ring
      have heq_sum :
          (∑ s : Finset (Fin (M_m + 1)),
            ((-1 : ℂ) ^ (M_m + 1 - s.card)) *
              P (Sum.elim (fun i => if i ∈ s then (1 : ℂ) else 0) u)) =
          ∑ s' : Finset (Fin M_m),
            ((-1 : ℂ) ^ (M_m - s'.card)) *
              P' (Sum.elim (fun i => if i ∈ s' then (1 : ℂ) else 0) u) := by
        rw [sum_finset_alt_succ (fun x => P (Sum.elim x u))]
        refine Finset.sum_congr rfl fun s' _ => ?_
        congr 1
        let z' : Fin M_m ⊕ Fin M_u → ℂ := Sum.elim (fun i => if i ∈ s' then (1 : ℂ) else 0) u
        have hlift_eq : ∀ c : ℂ,
            Sum.elim (Fin.cons (α := fun _ => ℂ) c (fun i => if i ∈ s' then (1 : ℂ) else 0)) u = lift c z' := by
          intro c; ext x; cases x <;> rfl
        have hupd : ∀ c : ℂ, Function.update (lift 0 z') (Sum.inl 0) c = lift c z' := by
          intro c; ext x
          cases x with
          | inl k => refine Fin.cases ?_ ?_ k <;> simp [lift]
          | inr r => simp [lift]
        obtain ⟨A0, B1, hAB⟩ := hP_ma (Sum.inl 0) (lift 0 z')
        have hval : ∀ c : ℂ, P (lift c z') = A0 + B1 * c := by
          intro c; rw [← hupd c]; exact hAB c
        rw [hlift_eq 1, hlift_eq 0]
        change P (lift 1 z') - P (lift 0 z') = (1 / 2 : ℂ) * (P (lift 1 z') - P (lift (-1) z'))
        rw [hval 1, hval 0, hval (-1)]
        ring
      rw [heq_sum]
      exact ih P' hP'_ma hP'_ub

/-- **Matching coefficient extraction** (`Q(0) = ± ε_L^{m_*} D_0`, Section 7):
For any allowed core minor `I` and any collar matching `eMatch : UR ≃ UC` whose matched edges
all lie inside `activePairs`, writing `P(z) = det(perturbedMatrix H Λ activePairs ε z - E I)`
as a multiaffine function of matched edges `Fin m_*` and unmatched edges `Fin M_unm`, its
matched-variable linear coefficient `Q` evaluated at `0` satisfies `‖Q(0)‖ = |ε|^{m_*} * minorDetNorm H E I 0`. -/
theorem matching_coeff_extraction_Q0 {d b : ℕ} (H : Symbol d b) (E : ℂ)
    (P : RadialProfile d) (r0 : ℕ) (w : ℕ → ℝ) (L : ℕ)
    (activePairs : Finset (((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b)))
    (I : AllowedCoreMinor P r0 w L b)
    (UR UC : Finset (Orbital (latticeCells P L) b))
    (hUR : UR = Finset.univ.filter fun u =>
      u.1.1 ∉ coreCells P w L ∨ ∃ h : u.1.1 ∈ coreCells P w L, (⟨u.1.1, h⟩, u.2) ∈ I.HR)
    (hUC : UC = Finset.univ.filter fun v =>
      v.1.1 ∉ coreCells P w L ∨ ∃ h : v.1.1 ∈ coreCells P w L, (⟨v.1.1, h⟩, v.2) ∈ I.HC)
    (eMatch : {u // u ∈ UR} ≃ {v // v ∈ UC})
    (hMatch_active : ∀ u : {u // u ∈ UR},
      ((u.1.1.1, u.1.2), ((eMatch u).1.1.1, (eMatch u).1.2)) ∈ activePairs)
    (ε : ℝ) :
    let matchedEdges : Finset (((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b)) :=
      Finset.univ.image fun u : {u // u ∈ UR} =>
        ((u.1.1.1, u.1.2), ((eMatch u).1.1.1, (eMatch u).1.2))
    let unmatchedEdges := activePairs \ matchedEdges
    let eM : Fin matchedEdges.card ≃ {e // e ∈ matchedEdges} :=
      (Fintype.equivFinOfCardEq (by simp)).symm
    let eU : Fin unmatchedEdges.card ≃ {e // e ∈ unmatchedEdges} :=
      (Fintype.equivFinOfCardEq (by simp)).symm
    let evalMat : (Fin matchedEdges.card ⊕ Fin unmatchedEdges.card → ℂ) →
        Matrix (Orbital (latticeCells P L) b) (Orbital (latticeCells P L) b) ℂ :=
      fun z =>
        perturbedMatrix H (latticeCells P L) activePairs ε (fun edge =>
          if hm : edge ∈ matchedEdges then z (Sum.inl (eM.symm ⟨edge, hm⟩))
          else if hu : edge ∈ unmatchedEdges then z (Sum.inr (eU.symm ⟨edge, hu⟩))
          else 0)
    let Ppoly : (Fin matchedEdges.card ⊕ Fin unmatchedEdges.card → ℂ) → ℂ :=
      fun z => (evalMat z - E • (1 : Matrix _ _ ℂ)).det
    let Qpoly : (Fin unmatchedEdges.card → ℂ) → ℂ := fun u =>
      ∑ s : Finset (Fin matchedEdges.card),
        ((-1 : ℂ) ^ (matchedEdges.card - s.card)) *
          Ppoly (Sum.elim (fun i => if i ∈ s then (1 : ℂ) else 0) u)
    matchedEdges.card = UR.card ∧
    (∀ (j : Fin matchedEdges.card ⊕ Fin unmatchedEdges.card) (z : Fin matchedEdges.card ⊕ Fin unmatchedEdges.card → ℂ),
      ∃ (A0 B1 : ℂ), ∀ t : ℂ, Ppoly (Function.update z j t) = A0 + B1 * t) ∧
    IsMultiaffine Qpoly ∧
    ‖Qpoly 0‖ = |ε| ^ matchedEdges.card * minorDetNorm H E I 0 := by
  intro matchedEdges unmatchedEdges eM eU evalMat Ppoly Qpoly
  -- 1. matchedEdges.card = UR.card
  let edgeOf : {u // u ∈ UR} → ((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b) :=
    fun u => ((u.1.1.1, u.1.2), ((eMatch u).1.1.1, (eMatch u).1.2))
  have hedgeOf_inj : Function.Injective edgeOf := by
    intro u1 u2 h
    rcases Prod.mk.inj (Prod.mk.inj h).1 with ⟨h1, h2⟩
    exact Subtype.ext (Prod.ext (Subtype.ext h1) h2)
  have hcard_matched : matchedEdges.card = UR.card := by
    change (Finset.univ.image edgeOf).card = UR.card
    rw [Finset.card_image_of_injective _ hedgeOf_inj, Finset.card_univ, Fintype.card_coe]
  -- 2. Multiaffinity of Ppoly
  have hPpoly_ma :
      ∀ (j : Fin matchedEdges.card ⊕ Fin unmatchedEdges.card)
        (z : Fin matchedEdges.card ⊕ Fin unmatchedEdges.card → ℂ),
        ∃ (A0 B1 : ℂ), ∀ t : ℂ, Ppoly (Function.update z j t) = A0 + B1 * t := by
    intro j z
    let targetEdge : ((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b) :=
      match j with
      | Sum.inl i => (eM i).1
      | Sum.inr i => (eU i).1
    let orbPair : Orbital (latticeCells P L) b × Orbital (latticeCells P L) b →
        ((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b) :=
      fun p => ((p.1.1.1, p.1.2), (p.2.1.1, p.2.2))
    have horbPair_inj : Function.Injective orbPair := by
      intro p1 p2 h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      rcases Prod.mk.inj h1 with ⟨h1a, h1b⟩
      rcases Prod.mk.inj h2 with ⟨h2a, h2b⟩
      exact Prod.ext (Prod.ext (Subtype.ext h1a) h1b) (Prod.ext (Subtype.ext h2a) h2b)
    let M0 : Matrix (Orbital (latticeCells P L) b) (Orbital (latticeCells P L) b) ℂ :=
      evalMat (Function.update z j 0) - E • (1 : Matrix (Orbital (latticeCells P L) b) (Orbital (latticeCells P L) b) ℂ)
    have hcoeff : ∀ (r c : Orbital (latticeCells P L) b) (t : ℂ),
        (evalMat (Function.update z j t) -
          E • (1 : Matrix (Orbital (latticeCells P L) b) (Orbital (latticeCells P L) b) ℂ)) r c =
          M0 r c + if orbPair (r, c) = targetEdge then (ε : ℂ) * t else 0 := by
      intro r c t
      set e := orbPair (r, c)
      have he_eq : ∀ (w' : Fin matchedEdges.card ⊕ Fin unmatchedEdges.card → ℂ),
          (evalMat w' - E • (1 : Matrix (Orbital (latticeCells P L) b) (Orbital (latticeCells P L) b) ℂ)) r c =
            (H (r.1.1 - c.1.1) r.2 c.2 -
              (E • (1 : Matrix (Orbital (latticeCells P L) b) (Orbital (latticeCells P L) b) ℂ)) r c) +
              if e ∈ activePairs then
                (ε : ℂ) * (if hm : e ∈ matchedEdges then w' (Sum.inl (eM.symm ⟨e, hm⟩))
                           else if hu : e ∈ unmatchedEdges then w' (Sum.inr (eU.symm ⟨e, hu⟩))
                           else 0)
              else 0 := by
        intro w'
        change (H (r.1.1 - c.1.1) r.2 c.2 +
          if e ∈ activePairs then
            (ε : ℂ) * (if hm : e ∈ matchedEdges then w' (Sum.inl (eM.symm ⟨e, hm⟩))
                       else if hu : e ∈ unmatchedEdges then w' (Sum.inr (eU.symm ⟨e, hu⟩))
                       else 0)
          else 0) -
          (E • (1 : Matrix (Orbital (latticeCells P L) b) (Orbital (latticeCells P L) b) ℂ)) r c = _
        ring
      dsimp only [M0]
      rw [he_eq (Function.update z j t), he_eq (Function.update z j 0)]
      cases j with
      | inl i =>
        have htarget_mem : targetEdge ∈ matchedEdges := (eM i).2
        have htarget_act : targetEdge ∈ activePairs := by
          rcases Finset.mem_image.mp htarget_mem with ⟨u, _, hu⟩
          rw [← hu]; exact hMatch_active u
        by_cases hhit : e = targetEdge
        · rw [hhit]
          have heM_symm : eM.symm ⟨targetEdge, htarget_mem⟩ = i := by
            apply eM.injective; simp [targetEdge]
          simp [htarget_act, htarget_mem, heM_symm]
        · have hnot : ∀ hm : e ∈ matchedEdges,
              Sum.inl (eM.symm ⟨e, hm⟩) ≠ (Sum.inl i : Fin matchedEdges.card ⊕ Fin unmatchedEdges.card) := by
            intro hm heq
            have h1 : eM.symm ⟨e, hm⟩ = i := Sum.inl.inj heq
            have h2 : (⟨e, hm⟩ : {x // x ∈ matchedEdges}) = eM i := by
              rw [← h1, Equiv.apply_symm_apply]
            exact hhit (congrArg Subtype.val h2)
          simp only [hhit, ↓reduceIte, add_zero]
          split_ifs with hact hm hu
          · simp [Function.update_of_ne (hnot hm)]
          · simp [Function.update_of_ne]
          · rfl
          · rfl
      | inr i =>
        have htarget_unm : targetEdge ∈ unmatchedEdges := (eU i).2
        have htarget_act : targetEdge ∈ activePairs := (Finset.mem_sdiff.mp htarget_unm).1
        have htarget_nmat : targetEdge ∉ matchedEdges := (Finset.mem_sdiff.mp htarget_unm).2
        by_cases hhit : e = targetEdge
        · rw [hhit]
          have heU_symm : eU.symm ⟨targetEdge, htarget_unm⟩ = i := by
            apply eU.injective; simp [targetEdge]
          simp [htarget_act, htarget_nmat, htarget_unm, heU_symm]
        · have hnot : ∀ hu : e ∈ unmatchedEdges,
              Sum.inr (eU.symm ⟨e, hu⟩) ≠ (Sum.inr i : Fin matchedEdges.card ⊕ Fin unmatchedEdges.card) := by
            intro hu heq
            have h1 : eU.symm ⟨e, hu⟩ = i := Sum.inr.inj heq
            have h2 : (⟨e, hu⟩ : {x // x ∈ unmatchedEdges}) = eU i := by
              rw [← h1, Equiv.apply_symm_apply]
            exact hhit (congrArg Subtype.val h2)
          simp only [hhit, ↓reduceIte, add_zero]
          split_ifs with hact hm hu
          · simp [Function.update_of_ne]
          · simp [Function.update_of_ne (hnot hu)]
          · rfl
          · rfl
    by_cases hex : ∃ p : Orbital (latticeCells P L) b × Orbital (latticeCells P L) b, orbPair p = targetEdge
    · rcases hex with ⟨⟨r0, c0⟩, hp0⟩
      obtain ⟨A0, B1, hAB⟩ := det_single_entry_affine M0 r0 c0 (ε : ℂ)
      refine ⟨A0, B1, fun t => ?_⟩
      have hmat : evalMat (Function.update z j t) - E • (1 : Matrix _ _ ℂ) =
          Matrix.of fun r c => M0 r c + if r = r0 ∧ c = c0 then (ε : ℂ) * t else 0 := by
        ext r c
        rw [hcoeff r c t, Matrix.of_apply]
        have hiff : orbPair (r, c) = targetEdge ↔ r = r0 ∧ c = c0 := by
          rw [← hp0, horbPair_inj.eq_iff, Prod.mk.injEq]
        simp [hiff]
      simp only [Ppoly, hmat]
      exact hAB t
    · refine ⟨M0.det, 0, fun t => ?_⟩
      have hmat : evalMat (Function.update z j t) - E • (1 : Matrix _ _ ℂ) = M0 := by
        ext r c
        rw [hcoeff r c t]
        have hne : orbPair (r, c) ≠ targetEdge := fun h => hex ⟨(r, c), h⟩
        simp [hne]
      simp [Ppoly, hmat]
  -- 3. IsMultiaffine Qpoly
  have hQpoly_ma : IsMultiaffine Qpoly := by
    intro j u
    have hterm : ∀ s : Finset (Fin matchedEdges.card),
        ∃ (A0 B1 : ℂ), ∀ t : ℂ,
          ((-1 : ℂ) ^ (matchedEdges.card - s.card)) *
            Ppoly (Sum.elim (fun i => if i ∈ s then (1 : ℂ) else 0) (Function.update u j t)) =
          A0 + B1 * t := by
      intro s
      obtain ⟨A0, B1, hAB⟩ := hPpoly_ma (Sum.inr j) (Sum.elim (fun i => if i ∈ s then (1 : ℂ) else 0) u)
      refine ⟨((-1 : ℂ) ^ (matchedEdges.card - s.card)) * A0,
        ((-1 : ℂ) ^ (matchedEdges.card - s.card)) * B1, fun t => ?_⟩
      have hupd : Sum.elim (fun i => if i ∈ s then (1 : ℂ) else 0) (Function.update u j t) =
          Function.update (Sum.elim (fun i => if i ∈ s then (1 : ℂ) else 0) u) (Sum.inr j) t := by
        ext x
        cases x with
        | inl i => simp
        | inr k =>
          by_cases hk : k = j
          · subst hk; simp
          · simp [hk]
      rw [hupd, hAB t]
      ring
    choose A B hAB using hterm
    refine ⟨∑ s, A s, ∑ s, B s, fun t => ?_⟩
    simp only [Qpoly]
    have : (∑ s : Finset (Fin matchedEdges.card),
        ((-1 : ℂ) ^ (matchedEdges.card - s.card)) *
          Ppoly (Sum.elim (fun i => if i ∈ s then (1 : ℂ) else 0) (Function.update u j t))) =
        ∑ s, (A s + B s * t) := Finset.sum_congr rfl fun s _ => hAB s t
    rw [this, Finset.sum_add_distrib, ← Finset.sum_mul]
  -- 4. ‖Qpoly 0‖ = |ε| ^ matchedEdges.card * minorDetNorm H E I 0
  have hQ0 : ‖Qpoly 0‖ = |ε| ^ matchedEdges.card * minorDetNorm H E I 0 := by
    let m := matchedEdges.card
    let retR : Finset (Orbital (coreCells P w L) b) := Finset.univ \ I.HR
    let retC : Finset (Orbital (coreCells P w L) b) := Finset.univ \ I.HC
    let k := retR.card
    let eR_core : Fin k ≃ {x // x ∈ retR} := (Fintype.equivFinOfCardEq (by simp [k])).symm
    let eC_core : Fin k ≃ {x // x ∈ retC} :=
      (Fintype.equivFinOfCardEq (by
        have h1 : retR.card = retC.card := by
          simp [retR, retC, Finset.card_sdiff, I.hcard]
        simp [k, h1])).symm
    have hcore_sub : coreCells P w L ⊆ latticeCells P L := Finset.filter_subset _ _
    have hUR_iff : ∀ u : Orbital (latticeCells P L) b, u ∈ UR ↔
        u.1.1 ∉ coreCells P w L ∨ ∃ h : u.1.1 ∈ coreCells P w L, (⟨u.1.1, h⟩, u.2) ∈ I.HR := by
      intro u; simp [hUR]
    have hUC_iff : ∀ v : Orbital (latticeCells P L) b, v ∈ UC ↔
        v.1.1 ∉ coreCells P w L ∨ ∃ h : v.1.1 ∈ coreCells P w L, (⟨v.1.1, h⟩, v.2) ∈ I.HC := by
      intro v; simp [hUC]
    let eRetR : {x // x ∈ retR} ≃ {u : Orbital (latticeCells P L) b // u ∉ UR} :=
      { toFun := fun x =>
          ⟨(⟨x.1.1.1, hcore_sub x.1.1.2⟩, x.1.2), by
            rw [hUR_iff]
            rintro (hnot | ⟨_, hHR⟩)
            · exact hnot x.1.1.2
            · exact (Finset.mem_sdiff.mp x.2).2 hHR⟩
        invFun := fun u =>
          have hcore : u.1.1.1 ∈ coreCells P w L := by
            by_contra hnot
            exact u.2 ((hUR_iff u.1).mpr (Or.inl hnot))
          ⟨(⟨u.1.1.1, hcore⟩, u.1.2), by
            rw [Finset.mem_sdiff]
            exact ⟨Finset.mem_univ _, fun hHR => u.2 ((hUR_iff u.1).mpr (Or.inr ⟨hcore, hHR⟩))⟩⟩
        left_inv := fun x => by
          apply Subtype.ext; apply Prod.ext
          · apply Subtype.ext; rfl
          · rfl
        right_inv := fun u => by
          apply Subtype.ext; apply Prod.ext
          · apply Subtype.ext; rfl
          · rfl }
    let eRetC : {x // x ∈ retC} ≃ {v : Orbital (latticeCells P L) b // v ∉ UC} :=
      { toFun := fun x =>
          ⟨(⟨x.1.1.1, hcore_sub x.1.1.2⟩, x.1.2), by
            rw [hUC_iff]
            rintro (hnot | ⟨_, hHC⟩)
            · exact hnot x.1.1.2
            · exact (Finset.mem_sdiff.mp x.2).2 hHC⟩
        invFun := fun v =>
          have hcore : v.1.1.1 ∈ coreCells P w L := by
            by_contra hnot
            exact v.2 ((hUC_iff v.1).mpr (Or.inl hnot))
          ⟨(⟨v.1.1.1, hcore⟩, v.1.2), by
            rw [Finset.mem_sdiff]
            exact ⟨Finset.mem_univ _, fun hHC => v.2 ((hUC_iff v.1).mpr (Or.inr ⟨hcore, hHC⟩))⟩⟩
        left_inv := fun x => by
          apply Subtype.ext; apply Prod.ext
          · apply Subtype.ext; rfl
          · rfl
        right_inv := fun v => by
          apply Subtype.ext; apply Prod.ext
          · apply Subtype.ext; rfl
          · rfl }
    let eUR_m : Fin m ≃ {u // u ∈ UR} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hcard_matched.symm)).symm
    let eUC_m : Fin m ≃ {v // v ∈ UC} := eUR_m.trans eMatch
    let N := Fintype.card (Orbital (latticeCells P L) b)
    let eOrb : Fin N ≃ Orbital (latticeCells P L) b :=
      (Fintype.equivFin (Orbital (latticeCells P L) b)).symm
    let eR : Fin k ⊕ Fin m ≃ Fin N :=
      ((eR_core.trans eRetR).sumCongr eUR_m).trans
        (((Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ UR))).trans eOrb.symm)
    let eC : Fin k ⊕ Fin m ≃ Fin N :=
      ((eC_core.trans eRetC).sumCongr eUC_m).trans
        (((Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ UC))).trans eOrb.symm)
    let A : Matrix (Fin N) (Fin N) ℂ :=
      (cleanMatrix H (latticeCells P L) - E • (1 : Matrix _ _ ℂ)).submatrix eOrb eOrb
    let f : (Fin m → ℂ) → ℂ := fun x => Ppoly (Sum.elim x 0)
    have hf_ma : IsMultiaffine f := by
      intro j x
      obtain ⟨A0, B1, hAB⟩ := hPpoly_ma (Sum.inl j) (Sum.elim x (0 : Fin unmatchedEdges.card → ℂ))
      refine ⟨A0, B1, fun t => ?_⟩
      have hupd : Sum.elim (Function.update x j t) (0 : Fin unmatchedEdges.card → ℂ) =
          Function.update (Sum.elim x (0 : Fin unmatchedEdges.card → ℂ)) (Sum.inl j) t := by
        ext i
        cases i with
        | inl r =>
          by_cases hr : r = j
          · subst hr; simp
          · simp [hr]
        | inr _ => simp
      simp only [f, hupd]
      exact hAB t
    obtain ⟨p, _, hp_eval, hp_coeff⟩ := multiaffine_diag_poly f hf_ma
    let q : Polynomial ℂ := (matchedPerturbPolyMatrix A (ε : ℂ) eR eC).det
    have hq_eval : ∀ t : ℂ, q.eval t = f (fun _ => t) := by
      intro t
      have h1 : q.eval t = ((matchedPerturbPolyMatrix A (ε : ℂ) eR eC).map (Polynomial.evalRingHom t)).det := by
        simp only [q, ← Polynomial.coe_evalRingHom, RingHom.map_det]
        rfl
      rw [h1]
      have hmat_eq :
          (matchedPerturbPolyMatrix A (ε : ℂ) eR eC).map (Polynomial.evalRingHom t) =
            (evalMat (Sum.elim (fun _ => t) 0) - E • (1 : Matrix _ _ ℂ)).submatrix eOrb eOrb := by
        ext i j
        simp only [Matrix.map_apply, matchedPerturbPolyMatrix, Matrix.of_apply,
          Polynomial.coe_evalRingHom, Matrix.submatrix_apply, Matrix.sub_apply,
          evalMat, perturbedMatrix, cleanMatrix, A]
        set edge := (((eOrb i).1.1, (eOrb i).2), ((eOrb j).1.1, (eOrb j).2))
        have hadd_eq :
            (Polynomial.eval t
              (match eR.symm i, eC.symm j with
               | Sum.inr a, Sum.inr b => if a = b then Polynomial.C (ε : ℂ) * Polynomial.X else 0
               | _, _ => 0)) =
            (if edge ∈ activePairs then
               (ε : ℂ) *
                 (if hm : edge ∈ matchedEdges then
                    (Sum.elim (fun _ : Fin m => t) (0 : Fin unmatchedEdges.card → ℂ))
                      (Sum.inl (eM.symm ⟨edge, hm⟩))
                  else if hu : edge ∈ unmatchedEdges then
                    (Sum.elim (fun _ : Fin m => t) (0 : Fin unmatchedEdges.card → ℂ))
                      (Sum.inr (eU.symm ⟨edge, hu⟩))
                  else 0)
             else 0) := by
          have hiff :
              (∃ a : Fin m, eR.symm i = Sum.inr a ∧ eC.symm j = Sum.inr a) ↔ edge ∈ matchedEdges := by
            constructor
            · rintro ⟨a, haR, haC⟩
              have hi : eOrb i = (eUR_m a).1 := by
                have h := congrArg eR haR
                rw [Equiv.apply_symm_apply] at h
                rw [h]; simp [eR]
              have hj : eOrb j = (eMatch (eUR_m a)).1 := by
                have h := congrArg eC haC
                rw [Equiv.apply_symm_apply] at h
                rw [h]; simp [eC, eUC_m]
              change edge ∈ Finset.univ.image edgeOf
              refine Finset.mem_image.mpr ⟨eUR_m a, Finset.mem_univ _, ?_⟩
              simp [edge, edgeOf, hi, hj]
            · intro hmem
              rcases Finset.mem_image.mp hmem with ⟨u, _, hu⟩
              refine ⟨eUR_m.symm u, ?_, ?_⟩
              · rw [Equiv.symm_apply_eq]
                have hi : eOrb i = u.1 := by
                  rcases Prod.mk.inj (Prod.mk.inj hu).1 with ⟨h1, h2⟩
                  exact Prod.ext (Subtype.ext h1.symm) h2.symm
                apply eOrb.injective
                simp [eR, hi]
              · rw [Equiv.symm_apply_eq]
                have hj : eOrb j = (eMatch u).1 := by
                  rcases Prod.mk.inj (Prod.mk.inj hu).2 with ⟨h1, h2⟩
                  exact Prod.ext (Subtype.ext h1.symm) h2.symm
                apply eOrb.injective
                simp [eC, eUC_m, hj]
          by_cases hm : edge ∈ matchedEdges
          · have hact : edge ∈ activePairs := by
              rcases Finset.mem_image.mp hm with ⟨u, _, hu⟩
              rw [← hu]; exact hMatch_active u
            obtain ⟨a, haR, haC⟩ := hiff.mpr hm
            simp [haR, haC, hact, hm]
          · have hnot : ¬ ∃ a : Fin m, eR.symm i = Sum.inr a ∧ eC.symm j = Sum.inr a :=
              mt hiff.mp hm
            have hlhs :
                Polynomial.eval t
                  (match eR.symm i, eC.symm j with
                   | Sum.inr a, Sum.inr b => if a = b then Polynomial.C (ε : ℂ) * Polynomial.X else 0
                   | _, _ => 0) = 0 := by
              cases hR : eR.symm i with
              | inl _ => simp
              | inr a =>
                cases hC : eC.symm j with
                | inl _ => simp
                | inr b =>
                  have hne : a ≠ b := fun h => hnot ⟨a, hR, h ▸ hC⟩
                  simp [hne]
            rw [hlhs]
            simp [hm]
        rw [Polynomial.eval_add, Polynomial.eval_C]
        have hstep : ∀ a b c d : ℂ, c = d → a - b + c = (a + d) - b := by
          intro a b c d h; rw [h]; ring
        refine hstep _ _ _ _ ?_
        convert hadd_eq
        cases eR.symm i <;> cases eC.symm j <;> simp
      rw [hmat_eq]
      exact Matrix.det_submatrix_equiv_self eOrb _
    have hqp : q = p := by
      apply Polynomial.funext
      intro t
      rw [hq_eval t, hp_eval t]
    have hQ_eq : Qpoly 0 = q.coeff m := by
      rw [hqp, hp_coeff]
    rw [hQ_eq]
    have hextr := AmoebaRonkin.multiaffine_matched_coefficient_extraction.{0}.2 A (ε : ℂ) eR eC
    rw [hextr]
    have hnorm_eps : ‖(ε : ℂ)‖ = |ε| := Complex.norm_real ε
    rw [hnorm_eps]
    congr 1
    rw [minorDetNorm_zero_eq H E I eR_core eC_core]
    refine congrArg (fun M : Matrix (Fin k) (Fin k) ℂ => ‖M.det‖) ?_
    ext i j
    simp only [Matrix.submatrix_apply, Function.comp_apply, A, Matrix.sub_apply,
      cleanMatrix, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply]
    have hi_val : (eOrb (eR (Sum.inl i))).1.1 = (eR_core i).1.1.1 ∧
        (eOrb (eR (Sum.inl i))).2 = (eR_core i).1.2 := by
      simp [eR, eRetR]
    have hj_val : (eOrb (eC (Sum.inl j))).1.1 = (eC_core j).1.1.1 ∧
        (eOrb (eC (Sum.inl j))).2 = (eC_core j).1.2 := by
      simp [eC, eRetC]
    have heq_iff : eOrb (eR (Sum.inl i)) = eOrb (eC (Sum.inl j)) ↔ (eR_core i).1 = (eC_core j).1 := by
      constructor
      · intro h
        have h1 : (eOrb (eR (Sum.inl i))).1.1 = (eOrb (eC (Sum.inl j))).1.1 :=
          congrArg (fun x => x.1.1) h
        have h2 : (eOrb (eR (Sum.inl i))).2 = (eOrb (eC (Sum.inl j))).2 :=
          congrArg Prod.snd h
        rw [hi_val.1, hj_val.1] at h1
        rw [hi_val.2, hj_val.2] at h2
        exact Prod.ext (Subtype.ext h1) h2
      · intro h
        have h1 : (eR_core i).1.1.1 = (eC_core j).1.1.1 := congrArg (fun x => x.1.1) h
        have h2 : (eR_core i).1.2 = (eC_core j).1.2 := congrArg Prod.snd h
        exact Prod.ext (Subtype.ext (by rw [hi_val.1, hj_val.1, h1])) (by rw [hi_val.2, hj_val.2, h2])
    simp only [hi_val.1, hi_val.2, hj_val.1, hj_val.2, heq_iff]
  exact ⟨hcard_matched, hPpoly_ma, hQpoly_ma, hQ0⟩

/-- **Uniform eigenvalue radius bound for bounded local perturbations** (Section 8):
For bounded entries `‖z_e‖ ≤ B0`, bounded amplitude `ε ≤ C_ε`, and bounded range `K`, all roots
of `(perturbedMatrix H cells activePairs ε z).charpoly` satisfy `‖λ‖ ≤ R_spec` for a constant
`R_spec` depending only on `(H, K, B0, C_ε)`. -/
theorem perturbedMatrix_eigenvalue_bound {d b : ℕ} (H : Symbol d b) (K : ℕ)
    (B0 C_ε : ℝ) (hB0 : 0 ≤ B0) (hCε : 0 ≤ C_ε) :
    ∃ R_spec : ℝ, 0 < R_spec ∧
      ∀ (cells : Finset (Fin d → ℤ))
        (activePairs : Finset (((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b)))
        (ε : ℝ) (z : ((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b) → ℂ),
        (∀ p ∈ activePairs, maxDistInt p.1.1 p.2.1 ≤ K) →
        0 ≤ ε → ε ≤ C_ε →
        (∀ p ∈ activePairs, ‖z p‖ ≤ B0) →
        ∀ eig ∈ (perturbedMatrix H cells activePairs ε z).charpoly.roots,
          ‖eig‖ ≤ R_spec := by
  let C_clean : ℝ := ∑ k ∈ H.support, ∑ α : Fin b, ∑ β : Fin b, ‖H k α β‖
  let R_spec : ℝ := 1 + C_clean + (((2 * K + 1) ^ d * b : ℕ) : ℝ) * (C_ε * B0)
  have hC_clean : 0 ≤ C_clean :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hR_pos : 0 < R_spec := by positivity
  refine ⟨R_spec, hR_pos, ?_⟩
  intro cells activePairs ε z hrange hε0 hεC hz eig heig
  set M := perturbedMatrix H cells activePairs ε z
  have hroot : M.charpoly.IsRoot eig := (Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero).mp heig
  have hdet0 : (Matrix.scalar (Orbital cells b) eig - M).det = 0 := by
    rw [← Matrix.eval_charpoly]
    exact hroot
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hMv : M *ᵥ v = eig • v := by
    ext i
    have hi := congrFun hv_eq i
    simp only [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply,
      Pi.zero_apply, sub_eq_zero] at hi
    simpa [Matrix.mulVec, Matrix.scalar_apply, Pi.smul_apply] using hi.symm
  have hne : (Finset.univ : Finset (Orbital cells b)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hv_ne
    ext i
    exact absurd (Finset.mem_univ i) (by rw [hemp]; simp)
  obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖) hne
  have hvi0_pos : 0 < ‖v i0‖ := by
    by_contra hle
    push Not at hle
    apply hv_ne
    ext i
    have hnorm0 : ‖v i‖ ≤ 0 := (hi0_max i (Finset.mem_univ i)).trans hle
    exact norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg _))
  have hmul : ‖eig‖ * ‖v i0‖ ≤ (∑ j : Orbital cells b, ‖M i0 j‖) * ‖v i0‖ := by
    have h1 : ‖eig‖ * ‖v i0‖ = ‖(M *ᵥ v) i0‖ := by
      rw [hMv, Pi.smul_apply, smul_eq_mul, norm_mul]
    rw [h1, Matrix.mulVec, dotProduct, Finset.sum_mul]
    calc
      ‖∑ j : Orbital cells b, M i0 j * v j‖
          ≤ ∑ j : Orbital cells b, ‖M i0 j * v j‖ := norm_sum_le _ _
      _ = ∑ j : Orbital cells b, ‖M i0 j‖ * ‖v j‖ := by
          refine Finset.sum_congr rfl fun j _ => norm_mul _ _
      _ ≤ ∑ j : Orbital cells b, ‖M i0 j‖ * ‖v i0‖ := by
          refine Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hi0_max j (Finset.mem_univ j)) (norm_nonneg _)
  have heig_le : ‖eig‖ ≤ ∑ j : Orbital cells b, ‖M i0 j‖ := le_of_mul_le_mul_right hmul hvi0_pos
  have hrow_le : ∑ j : Orbital cells b, ‖M i0 j‖ ≤ R_spec := by
    have hsplit : ∑ j : Orbital cells b, ‖M i0 j‖ ≤
        (∑ j : Orbital cells b, ‖H (i0.1.1 - j.1.1) i0.2 j.2‖) +
        (∑ j : Orbital cells b,
          if ((i0.1.1, i0.2), (j.1.1, j.2)) ∈ activePairs then
            ‖(ε : ℂ) * z ((i0.1.1, i0.2), (j.1.1, j.2))‖
          else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [M, perturbedMatrix, Matrix.of_apply]
      split_ifs with hp
      · exact norm_add_le _ _
      · simp
    have hclean := row_sum_clean_le H cells i0
    have hpert :
        (∑ j : Orbital cells b,
          if ((i0.1.1, i0.2), (j.1.1, j.2)) ∈ activePairs then
            ‖(ε : ℂ) * z ((i0.1.1, i0.2), (j.1.1, j.2))‖
          else 0) ≤
        (((2 * K + 1) ^ d * b : ℕ) : ℝ) * (C_ε * B0) := by
      let S := (Finset.univ : Finset (Orbital cells b)).filter (fun j => maxDistInt i0.1.1 j.1.1 ≤ K)
      calc
        (∑ j : Orbital cells b,
          if ((i0.1.1, i0.2), (j.1.1, j.2)) ∈ activePairs then
            ‖(ε : ℂ) * z ((i0.1.1, i0.2), (j.1.1, j.2))‖
          else 0)
            ≤ ∑ j ∈ S, (C_ε * B0) := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Orbital cells b => maxDistInt i0.1.1 j.1.1 ≤ K)]
              have hzero :
                  ∑ j ∈ Finset.univ.filter (fun j : Orbital cells b => ¬ maxDistInt i0.1.1 j.1.1 ≤ K),
                    (if ((i0.1.1, i0.2), (j.1.1, j.2)) ∈ activePairs then
                      ‖(ε : ℂ) * z ((i0.1.1, i0.2), (j.1.1, j.2))‖
                    else 0) = 0 := by
                refine Finset.sum_eq_zero fun j hj => ?_
                have hnot : ¬ maxDistInt i0.1.1 j.1.1 ≤ K := (Finset.mem_filter.mp hj).2
                have hnotp : ((i0.1.1, i0.2), (j.1.1, j.2)) ∉ activePairs :=
                  fun hp => hnot (hrange _ hp)
                simp [hnotp]
              rw [hzero, add_zero]
              refine Finset.sum_le_sum fun j _ => ?_
              split_ifs with hp
              · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε0]
                exact mul_le_mul hεC (hz _ hp) (norm_nonneg _) hCε
              · positivity
        _ = (S.card : ℝ) * (C_ε * B0) := by simp
        _ ≤ (((2 * K + 1) ^ d * b : ℕ) : ℝ) * (C_ε * B0) := by
            gcongr
            exact_mod_cast card_orbitals_within_dist_le cells K i0.1.1
    linarith
  exact heig_le.trans hrow_le

end AmoebaRonkin.Pipeline.WP8b_UpperBoundAndMatching
end
