/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import AmoebaRonkin.Defs.Model
public import AmoebaRonkin.Paper.Statements
public import AmoebaRonkin.Pipeline.WP3_LocalVolume

/-! # WP4: Lemma 3.1 (Cutting a Twisted Torus — Large Tilted Core Minor & Slope Inequality)

Proves Lemma 3.1: cutting the twisted periodic cube along `∂A_L` via permutation
expansion groups cross-cut edges into `exp(O(L^{d-1}))` balanced hole patterns inside `holeStrip`,
and applying Lemma 2.2 to the exterior minor yields an allowed core minor with
`log |D_u| ≥ |A_L| R_E(u) - F_L`, together with the slope inequality and exact tilt identity
`log |D_u| = log |D_0| + ⟨u, M_q⟩`. -/

@[expose] public section
noncomputable section

namespace AmoebaRonkin.Pipeline.WP4_TorusCutting

open Matrix Finset Filter BigOperators
open AmoebaRonkin.Pipeline.WP3_LocalVolume

/-- An allowed core hole pair `(HR, HC)` with equal cardinality supported inside `holeStrip × Fin b`. -/
structure AllowedCoreMinor {d : ℕ} (P : RadialProfile d) (r0 : ℕ) (w : ℕ → ℝ) (L b : ℕ) where
  HR : Finset (Orbital (coreCells P w L) b)
  HC : Finset (Orbital (coreCells P w L) b)
  hHR_strip : ∀ orb ∈ HR, orb.1.1 ∈ holeStrip P r0 w L
  hHC_strip : ∀ orb ∈ HC, orb.1.1 ∈ holeStrip P r0 w L
  hcard : HR.card = HC.card

/-- Cell charge `q_x = ∑_α (1_{(x,α) ∈ HC} - 1_{(x,α) ∈ HR})` of an allowed core minor (Section 3). -/
def minorCharge {d : ℕ} {P : RadialProfile d} {r0 : ℕ} {w : ℕ → ℝ} {L b : ℕ}
    (I : AllowedCoreMinor P r0 w L b) (x : Fin d → ℤ) : ℝ :=
  ∑ α : Fin b,
    ((if h : x ∈ coreCells P w L then if (⟨x, h⟩, α) ∈ I.HC then (1 : ℝ) else 0 else 0) -
     (if h : x ∈ coreCells P w L then if (⟨x, h⟩, α) ∈ I.HR then (1 : ℝ) else 0 else 0))

/-- Dipole moment `M_q = ∑_{x ∈ A_L} (x - L c) q_x` of an allowed core minor (Section 3). -/
def minorDipole {d : ℕ} {P : RadialProfile d} {r0 : ℕ} {w : ℕ → ℝ} {L b : ℕ}
    (I : AllowedCoreMinor P r0 w L b) : Fin d → ℝ :=
  fun j => ∑ x ∈ coreCells P w L, ((x j : ℝ) - (L : ℝ) * P.c j) * minorCharge I x

/-- Determinant modulus `‖D_u‖` of the retained core submatrix of `cleanMatrix H A_L - E I`
at tilt `u : Fin d → ℝ` (invariant under choice of row/col enumerations). -/
def minorDetNorm {d b : ℕ} (H : Symbol d b) (E : ℂ) {P : RadialProfile d} {r0 : ℕ}
    {w : ℕ → ℝ} {L : ℕ} (I : AllowedCoreMinor P r0 w L b) (u : Fin d → ℝ) : ℝ :=
  let retR : Finset (Orbital (coreCells P w L) b) := Finset.univ \ I.HR
  let retC : Finset (Orbital (coreCells P w L) b) := Finset.univ \ I.HC
  let eR : Fin retR.card ≃ {x // x ∈ retR} := (Fintype.equivFinOfCardEq (by simp)).symm
  let eC : Fin retR.card ≃ {x // x ∈ retC} :=
    (Fintype.equivFinOfCardEq (by
      have h1 : retR.card = retC.card := by
        simp [retR, retC, Finset.card_sdiff, I.hcard]
      simp [h1])).symm
  let tiltFn : Orbital (coreCells P w L) b → ℝ := fun orb => euclidDot u (siteToReal orb.1.1)
  let A_mat := cleanMatrix H (coreCells P w L) - E • (1 : Matrix _ _ ℂ)
  ‖(subTiltMatrix tiltFn A_mat (fun i => (eR i).1) (fun j => (eC j).1)).det‖

/-! ## Private Helpers for Lemma 3.1 -/

section Helpers

open scoped Classical

private lemma det_eq_sum_perm_col {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) :
    M.det = ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : n, M i (σ i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [Matrix.transpose_apply, Units.smul_def]

private lemma norm_sign_eq_one {n : Type*} [Fintype n] [DecidableEq n] (σ : Equiv.Perm n) :
    ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private lemma det_norm_submatrix_equiv_invariant {ι : Type*} {k : ℕ} (M : Matrix ι ι ℂ)
    {S T : Finset ι}
    (eR1 eR2 : Fin k ≃ {x // x ∈ S}) (eC1 eC2 : Fin k ≃ {x // x ∈ T}) :
    ‖(M.submatrix (fun i => (eR1 i).1) (fun j => (eC1 j).1)).det‖ =
      ‖(M.submatrix (fun i => (eR2 i).1) (fun j => (eC2 j).1)).det‖ := by
  let τR : Equiv.Perm (Fin k) := eR1.trans eR2.symm
  let τC : Equiv.Perm (Fin k) := eC1.trans eC2.symm
  have hmat :
      M.submatrix (fun i => (eR1 i).1) (fun j => (eC1 j).1) =
        ((M.submatrix (fun i => (eR2 i).1) (fun j => (eC2 j).1)).submatrix τR id).submatrix id τC := by
    ext i j
    simp [Matrix.submatrix_apply, τR, τC]
  rw [hmat]
  have hcol : ∀ (N : Matrix (Fin k) (Fin k) ℂ) (τ : Equiv.Perm (Fin k)),
      (N.submatrix id τ).det = ((Equiv.Perm.sign τ : ℤ) : ℂ) * N.det := by
    intro N τ
    rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
      Matrix.det_transpose]
  rw [hcol, Matrix.det_permute, norm_mul, norm_mul,
    norm_sign_eq_one, norm_sign_eq_one, one_mul, one_mul]

private lemma minorDetNorm_eq_of_equiv {d b : ℕ} (H : Symbol d b) (E : ℂ)
    {P : RadialProfile d} {r0 : ℕ} {w : ℕ → ℝ} {L : ℕ}
    (I : AllowedCoreMinor P r0 w L b) (u : Fin d → ℝ)
    {k : ℕ} (eR : Fin k ≃ {x // x ∈ Finset.univ \ I.HR})
    (eC : Fin k ≃ {x // x ∈ Finset.univ \ I.HC}) :
    minorDetNorm H E I u =
      ‖(subTiltMatrix (fun orb : Orbital (coreCells P w L) b => euclidDot u (siteToReal orb.1.1))
          (cleanMatrix H (coreCells P w L) - E • (1 : Matrix _ _ ℂ))
          (fun i => (eR i).1) (fun j => (eC j).1)).det‖ := by
  have hk : k = (Finset.univ \ I.HR).card := by
    have := Fintype.card_congr eR
    simpa only [Fintype.card_fin, Fintype.card_coe] using this
  subst hk
  unfold minorDetNorm
  dsimp only
  let tiltFn : Orbital (coreCells P w L) b → ℝ := fun orb => euclidDot u (siteToReal orb.1.1)
  let A_mat := cleanMatrix H (coreCells P w L) - E • (1 : Matrix _ _ ℂ)
  let M : Matrix (Orbital (coreCells P w L) b) (Orbital (coreCells P w L) b) ℂ :=
    Matrix.of fun a c => Complex.exp (((tiltFn a - tiltFn c : ℝ) : ℂ)) * A_mat a c
  have hsub : ∀ (r c : Fin (Finset.univ \ I.HR).card → Orbital (coreCells P w L) b),
      subTiltMatrix tiltFn A_mat r c = M.submatrix r c := fun r c => by
    ext i j; rfl
  rw [hsub, hsub]
  exact det_norm_submatrix_equiv_invariant M _ eR _ eC

/-- Cross-cut pattern of a permutation `σ` with respect to a subset `A ⊆ ι` and `B = univ \ A`:
records outgoing edges `A → B` and incoming edges `B → A` (indexed by their `A`-endpoint). -/
private abbrev CutPattern (ι : Type*) [Fintype ι] [DecidableEq ι] (A : Finset ι) :=
  ({p // p ∈ A} → Option {q // q ∈ (Finset.univ \ A)}) ×
  ({q // q ∈ A} → Option {p // p ∈ (Finset.univ \ A)})

private def cutPatternOf {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Finset ι)
    (σ : Equiv.Perm ι) : CutPattern ι A :=
  (fun p => if h : σ p.1 ∈ (Finset.univ \ A) then some ⟨σ p.1, h⟩ else none,
   fun q => if h : σ.symm q.1 ∈ (Finset.univ \ A) then some ⟨σ.symm q.1, h⟩ else none)

private def cutFiber {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Finset ι)
    (γ : CutPattern ι A) : Finset (Equiv.Perm ι) :=
  @Finset.filter _ (fun σ => cutPatternOf A σ = γ) (fun _ => Classical.propDecidable _) Finset.univ

private lemma mem_cutFiber {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Finset ι)
    (γ : CutPattern ι A) (σ : Equiv.Perm ι) :
    σ ∈ cutFiber A γ ↔ cutPatternOf A σ = γ := by
  simp [cutFiber]

private lemma prod_norm_le_pow {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℂ) (B : ℝ)
    (hB : 0 ≤ B) (hf : ∀ x ∈ s, ‖f x‖ ≤ B) :
    (∏ x ∈ s, ‖f x‖) ≤ B ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact mul_le_mul (hf a (Finset.mem_insert_self a t))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) hB

private lemma cut_fiber_norm_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset ι) (T : Matrix ι ι ℂ) (σ0 : Equiv.Perm ι) :
    let B : Finset ι := Finset.univ \ A
    let retR_in : Finset ι := A.filter (fun p => σ0 p ∈ A)
    let retC_in : Finset ι := A.filter (fun q => σ0.symm q ∈ A)
    let HR_in : Finset ι := A \ retR_in
    let HC_in : Finset ι := A \ retC_in
    let retR_ext : Finset ι := B.filter (fun p => σ0 p ∈ B)
    let retC_ext : Finset ι := B.filter (fun q => σ0.symm q ∈ B)
    let HR_ext : Finset ι := B \ retR_ext
    let HC_ext : Finset ι := B \ retC_ext
    (HR_in.card = HC_in.card ∧ HR_ext.card = HC_ext.card ∧
      HR_in.card = HC_ext.card ∧ HR_ext.card = HC_in.card) ∧
    (∀ (k_in k_ext : ℕ)
      (eR_in : Fin k_in ≃ {x // x ∈ retR_in}) (eC_in : Fin k_in ≃ {x // x ∈ retC_in})
      (eR_ext : Fin k_ext ≃ {x // x ∈ retR_ext}) (eC_ext : Fin k_ext ≃ {x // x ∈ retC_ext}),
      ‖∑ σ ∈ cutFiber A (cutPatternOf A σ0),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ x : ι, T x (σ x)‖ =
        (∏ p ∈ HR_in, ‖T p (σ0 p)‖) * (∏ p ∈ HR_ext, ‖T p (σ0 p)‖) *
          ‖(T.submatrix (fun i => (eR_in i).1) (fun j => (eC_in j).1)).det‖ *
          ‖(T.submatrix (fun i => (eR_ext i).1) (fun j => (eC_ext j).1)).det‖) := by
  intro B retR_in retC_in HR_in HC_in retR_ext retC_ext HR_ext HC_ext
  have hmemB : ∀ x : ι, x ∈ B ↔ x ∉ A := by
    intro x; simp [B]
  -- Bijection properties of σ0 between the four pieces
  have h_ret_in_map : ∀ p, p ∈ retR_in → σ0 p ∈ retC_in := by
    intro p hp
    simp only [retR_in, retC_in, Finset.mem_filter] at hp ⊢
    exact ⟨hp.2, by simpa using hp.1⟩
  have h_ret_in_inv : ∀ q, q ∈ retC_in → σ0.symm q ∈ retR_in := by
    intro q hq
    simp only [retR_in, retC_in, Finset.mem_filter] at hq ⊢
    exact ⟨hq.2, by simpa using hq.1⟩
  have h_ret_ext_map : ∀ p, p ∈ retR_ext → σ0 p ∈ retC_ext := by
    intro p hp
    simp only [retR_ext, retC_ext, Finset.mem_filter] at hp ⊢
    exact ⟨hp.2, by simpa using hp.1⟩
  have h_ret_ext_inv : ∀ q, q ∈ retC_ext → σ0.symm q ∈ retR_ext := by
    intro q hq
    simp only [retR_ext, retC_ext, Finset.mem_filter] at hq ⊢
    exact ⟨hq.2, by simpa using hq.1⟩
  have h_HR_in_mem : ∀ p, p ∈ HR_in ↔ p ∈ A ∧ σ0 p ∈ B := by
    intro p
    simp only [HR_in, retR_in, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have h_HC_in_mem : ∀ q, q ∈ HC_in ↔ q ∈ A ∧ σ0.symm q ∈ B := by
    intro q
    simp only [HC_in, retC_in, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have h_HR_ext_mem : ∀ p, p ∈ HR_ext ↔ p ∈ B ∧ σ0 p ∈ A := by
    intro p
    simp only [HR_ext, retR_ext, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have h_HC_ext_mem : ∀ q, q ∈ HC_ext ↔ q ∈ B ∧ σ0.symm q ∈ A := by
    intro q
    simp only [HC_ext, retC_ext, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  -- Cardinality equalities
  have hcard_ret_in : retR_in.card = retC_in.card := by
    refine Finset.card_bij (fun p _ => σ0 p) h_ret_in_map (fun _ _ _ _ h => σ0.injective h) ?_
    intro q hq
    exact ⟨σ0.symm q, h_ret_in_inv q hq, by simp⟩
  have hcard_HR_HC_in : HR_in.card = HC_in.card := by
    have h1 : retR_in ⊆ A := Finset.filter_subset _ _
    have h2 : retC_in ⊆ A := Finset.filter_subset _ _
    rw [Finset.card_sdiff, Finset.inter_eq_left.2 h1,
      Finset.card_sdiff, Finset.inter_eq_left.2 h2, hcard_ret_in]
  have hcard_HR_in_HC_ext : HR_in.card = HC_ext.card := by
    refine Finset.card_bij (fun p _ => σ0 p)
      (fun p hp => by
        rw [h_HR_in_mem] at hp
        rw [h_HC_ext_mem]; exact ⟨hp.2, by simpa using hp.1⟩)
      (fun _ _ _ _ h => σ0.injective h) ?_
    intro q hq
    rw [h_HC_ext_mem] at hq
    exact ⟨σ0.symm q, (h_HR_in_mem _).2 ⟨hq.2, by simpa using hq.1⟩, by simp⟩
  have hcard_HR_ext_HC_in : HR_ext.card = HC_in.card := by
    refine Finset.card_bij (fun p _ => σ0 p)
      (fun p hp => by
        rw [h_HR_ext_mem] at hp
        rw [h_HC_in_mem]; exact ⟨hp.2, by simpa using hp.1⟩)
      (fun _ _ _ _ h => σ0.injective h) ?_
    intro q hq
    rw [h_HC_in_mem] at hq
    exact ⟨σ0.symm q, (h_HR_ext_mem _).2 ⟨hq.2, by simpa using hq.1⟩, by simp⟩
  have hcards : HR_in.card = HC_in.card ∧ HR_ext.card = HC_ext.card ∧
      HR_in.card = HC_ext.card ∧ HR_ext.card = HC_in.card :=
    ⟨hcard_HR_HC_in, by omega, hcard_HR_in_HC_ext, hcard_HR_ext_HC_in⟩
  refine ⟨hcards, ?_⟩
  intro k_in k_ext eR_in eC_in eR_ext eC_ext
  -- Disjointness of retR_in and retR_ext
  have hdisj_ret : Disjoint retR_in retR_ext := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 : x ∈ A := (Finset.mem_filter.1 hx1).1
    have h2 : x ∈ B := (Finset.mem_filter.1 hx2).1
    exact (hmemB x).1 h2 h1
  -- Embed pair of permutations into Perm ι
  let embed : Equiv.Perm {x // x ∈ retR_in} × Equiv.Perm {x // x ∈ retR_ext} → Equiv.Perm ι :=
    fun τ => Equiv.Perm.ofSubtype τ.1 * Equiv.Perm.ofSubtype τ.2
  have hembed_ret_in : ∀ τ (x : ι) (hx : x ∈ retR_in),
      embed τ x = (τ.1 ⟨x, hx⟩).1 := by
    intro τ x hx
    have hx_not_ext : x ∉ retR_ext := Finset.disjoint_left.1 hdisj_ret hx
    simp only [embed, Equiv.Perm.mul_apply]
    rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hx_not_ext,
      Equiv.Perm.ofSubtype_apply_of_mem _ hx]
  have hembed_ret_ext : ∀ τ (x : ι) (hx : x ∈ retR_ext),
      embed τ x = (τ.2 ⟨x, hx⟩).1 := by
    intro τ x hx
    have hy_not_in : (τ.2 ⟨x, hx⟩).1 ∉ retR_in :=
      Finset.disjoint_right.1 hdisj_ret (τ.2 ⟨x, hx⟩).2
    simp only [embed, Equiv.Perm.mul_apply]
    rw [Equiv.Perm.ofSubtype_apply_of_mem _ hx,
      Equiv.Perm.ofSubtype_apply_of_not_mem _ hy_not_in]
  have hembed_other : ∀ τ (x : ι), x ∉ retR_in → x ∉ retR_ext → embed τ x = x := by
    intro τ x h1 h2
    simp only [embed, Equiv.Perm.mul_apply]
    rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ h2,
      Equiv.Perm.ofSubtype_apply_of_not_mem _ h1]
  -- Check that σ0 * embed τ lands in the fiber
  have hmem_fiber : ∀ τ, cutPatternOf A (σ0 * embed τ) = cutPatternOf A σ0 := by
    intro τ
    ext p : 2
    · dsimp only [cutPatternOf]
      by_cases h1 : σ0 p.1 ∈ B
      · have hp_not_in : p.1 ∉ retR_in := by
          simp [retR_in, (hmemB _).1 h1]
        have hp_not_ext : p.1 ∉ retR_ext := by
          intro h; exact (hmemB _).1 (Finset.mem_filter.1 h).1 p.2
        have hact : (σ0 * embed τ) p.1 = σ0 p.1 := by
          simp [Equiv.Perm.mul_apply, hembed_other τ p.1 hp_not_in hp_not_ext]
        have h2 : (σ0 * embed τ) p.1 ∈ Finset.univ \ A := by rw [hact]; exact h1
        rw [dite_eq_left h2, dite_eq_left h1]
        congr 1; exact Subtype.ext hact
      · have hp_in : p.1 ∈ retR_in := by
          simp only [retR_in, Finset.mem_filter]
          exact ⟨p.2, by simpa [B] using h1⟩
        have hact : (σ0 * embed τ) p.1 = σ0 (τ.1 ⟨p.1, hp_in⟩).1 := by
          simp [Equiv.Perm.mul_apply, hembed_ret_in τ p.1 hp_in]
        have h2 : (σ0 * embed τ) p.1 ∉ Finset.univ \ A := by
          rw [hact]
          change σ0 (τ.1 ⟨p.1, hp_in⟩).1 ∉ B
          rw [hmemB, not_not]
          exact (Finset.mem_filter.1 (τ.1 ⟨p.1, hp_in⟩).2).2
        rw [dite_eq_right h2, dite_eq_right h1]
    · dsimp only [cutPatternOf]
      have hsymm : (σ0 * embed τ).symm p.1 = (embed τ).symm (σ0.symm p.1) := by
        simp [Equiv.Perm.mul_def]
      by_cases h1 : σ0.symm p.1 ∈ B
      · have hx_not_in : σ0.symm p.1 ∉ retR_in := by
          intro h; exact (hmemB _).1 h1 (Finset.mem_filter.1 h).1
        have hx_not_ext : σ0.symm p.1 ∉ retR_ext := by
          intro h
          have h0 : σ0 (σ0.symm p.1) ∈ B := (Finset.mem_filter.1 h).2
          rw [Equiv.apply_symm_apply] at h0
          exact (hmemB _).1 h0 p.2
        have hfix : embed τ (σ0.symm p.1) = σ0.symm p.1 :=
          hembed_other τ _ hx_not_in hx_not_ext
        have hact : (σ0 * embed τ).symm p.1 = σ0.symm p.1 := by
          rw [hsymm]
          exact (embed τ).symm_apply_eq.2 hfix.symm
        have h2 : (σ0 * embed τ).symm p.1 ∈ Finset.univ \ A := by rw [hact]; exact h1
        rw [dite_eq_left h2, dite_eq_left h1]
        congr 1; exact Subtype.ext hact
      · have hx_in : σ0.symm p.1 ∈ retR_in := by
          simp only [retR_in, Finset.mem_filter]
          refine ⟨by simpa [B] using h1, ?_⟩
          rw [Equiv.apply_symm_apply]; exact p.2
        have hact : (σ0 * embed τ).symm p.1 = (τ.1.symm ⟨σ0.symm p.1, hx_in⟩).1 := by
          rw [hsymm]
          apply (embed τ).symm_apply_eq.2
          rw [hembed_ret_in τ _ (τ.1.symm ⟨σ0.symm p.1, hx_in⟩).2]
          simp
        have h2 : (σ0 * embed τ).symm p.1 ∉ Finset.univ \ A := by
          rw [hact]
          change (τ.1.symm ⟨σ0.symm p.1, hx_in⟩).1 ∉ B
          rw [hmemB, not_not]
          exact (Finset.mem_filter.1 (τ.1.symm ⟨σ0.symm p.1, hx_in⟩).2).1
        rw [dite_eq_right h2, dite_eq_right h1]
  -- Bijectivity of τ ↦ σ0 * embed τ onto the fiber
  have hfiber_bij :
      ∀ σ ∈ cutFiber A (cutPatternOf A σ0),
        ∃! τ : Equiv.Perm {x // x ∈ retR_in} × Equiv.Perm {x // x ∈ retR_ext},
          σ0 * embed τ = σ := by
    intro σ hσ
    have hpat : cutPatternOf A σ = cutPatternOf A σ0 := (mem_cutFiber A _ σ).1 hσ
    have hpat1 := congrArg Prod.fst hpat
    have hpat2 := congrArg Prod.snd hpat
    let ρ : Equiv.Perm ι := σ0⁻¹ * σ
    have hρ_HR_in : ∀ p, p ∈ HR_in → ρ p = p := by
      intro p hp
      rw [h_HR_in_mem] at hp
      have hf := congrFun hpat1 ⟨p, hp.1⟩
      dsimp only [cutPatternOf] at hf
      rw [dite_eq_left hp.2] at hf
      by_cases hsp : σ p ∈ Finset.univ \ A
      · rw [dite_eq_left hsp] at hf
        have heq : σ p = σ0 p := congrArg Subtype.val (Option.some.inj hf)
        simp [ρ, Equiv.Perm.mul_apply, heq]
      · rw [dite_eq_right hsp] at hf
        exact absurd hf (by simp)
    have hρ_HR_ext : ∀ p, p ∈ HR_ext → ρ p = p := by
      intro p hp
      rw [h_HR_ext_mem] at hp
      have hf := congrFun hpat2 ⟨σ0 p, hp.2⟩
      dsimp only [cutPatternOf] at hf
      have hp' : σ0.symm (σ0 p) ∈ Finset.univ \ A := by rw [Equiv.symm_apply_apply]; exact hp.1
      rw [dite_eq_left hp'] at hf
      by_cases hsp : σ.symm (σ0 p) ∈ Finset.univ \ A
      · rw [dite_eq_left hsp] at hf
        have heq : σ.symm (σ0 p) = p := by
          have := congrArg Subtype.val (Option.some.inj hf)
          simpa using this
        have hsp2 : σ p = σ0 p := by
          calc σ p = σ (σ.symm (σ0 p)) := by rw [heq]
            _ = σ0 p := Equiv.apply_symm_apply σ (σ0 p)
        simp [ρ, Equiv.Perm.mul_apply, hsp2]
      · rw [dite_eq_right hsp] at hf
        exact absurd hf (by simp)
    have hρ_ret_in : ∀ p, p ∈ retR_in → ρ p ∈ retR_in := by
      intro p hp
      have hpA : p ∈ A := (Finset.mem_filter.1 hp).1
      have hsp0A : σ0 p ∈ A := (Finset.mem_filter.1 hp).2
      have hf := congrFun hpat1 ⟨p, hpA⟩
      dsimp only [cutPatternOf] at hf
      have hnotB : σ0 p ∉ Finset.univ \ A := fun h => (hmemB _).1 h hsp0A
      rw [dite_eq_right hnotB] at hf
      have hspA : σ p ∈ A := by
        by_contra hnotA
        have hspB : σ p ∈ Finset.univ \ A := (hmemB _).2 hnotA
        rw [dite_eq_left hspB] at hf
        exact absurd hf (by simp)
      have hq := congrFun hpat2 ⟨σ p, hspA⟩
      dsimp only [cutPatternOf] at hq
      have hσsymmA : σ.symm (σ p) ∉ Finset.univ \ A := by
        rw [Equiv.symm_apply_apply]; exact fun h => (hmemB _).1 h hpA
      rw [dite_eq_right hσsymmA] at hq
      have hρpA : σ0.symm (σ p) ∈ A := by
        by_contra hnotA
        have hB : σ0.symm (σ p) ∈ Finset.univ \ A := (hmemB _).2 hnotA
        rw [dite_eq_left hB] at hq
        exact absurd hq (by simp)
      simp only [retR_in, Finset.mem_filter, ρ, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
      exact ⟨hρpA, by simpa using hspA⟩
    have hρ_ret_ext : ∀ p, p ∈ retR_ext → ρ p ∈ retR_ext := by
      intro p hp
      have hpB : p ∈ B := (Finset.mem_filter.1 hp).1
      have hsp0B : σ0 p ∈ B := (Finset.mem_filter.1 hp).2
      have hspB : σ p ∈ B := by
        by_contra hnotB
        have hspA : σ p ∈ A := by simpa [B] using hnotB
        have hq := congrFun hpat2 ⟨σ p, hspA⟩
        dsimp only [cutPatternOf] at hq
        have hσsymmB : σ.symm (σ p) ∈ Finset.univ \ A := by rw [Equiv.symm_apply_apply]; exact hpB
        rw [dite_eq_left hσsymmB] at hq
        by_cases h0B : σ0.symm (σ p) ∈ Finset.univ \ A
        · rw [dite_eq_left h0B] at hq
          have heq : p = σ0.symm (σ p) := by
            have := congrArg Subtype.val (Option.some.inj hq)
            simpa using this
          have hsp0 : σ0 p = σ p := by
            calc σ0 p = σ0 (σ0.symm (σ p)) := congrArg σ0 heq
              _ = σ p := Equiv.apply_symm_apply σ0 (σ p)
          exact hnotB (hsp0 ▸ hsp0B)
        · rw [dite_eq_right h0B] at hq
          exact absurd hq (by simp)
      have hρpB : σ0.symm (σ p) ∈ B := by
        by_contra hnotB
        have hρpA : σ0.symm (σ p) ∈ A := by simpa [B] using hnotB
        have hf := congrFun hpat1 ⟨σ0.symm (σ p), hρpA⟩
        dsimp only [cutPatternOf] at hf
        have h0B : σ0 (σ0.symm (σ p)) ∈ Finset.univ \ A := by rw [Equiv.apply_symm_apply]; exact hspB
        rw [dite_eq_left h0B] at hf
        by_cases hσB : σ (σ0.symm (σ p)) ∈ Finset.univ \ A
        · rw [dite_eq_left hσB] at hf
          have heq : σ (σ0.symm (σ p)) = σ p := by
            have := congrArg Subtype.val (Option.some.inj hf)
            simpa using this
          have hp_eq : σ0.symm (σ p) = p := σ.injective heq
          exact (hmemB p).1 hpB (hp_eq ▸ hρpA)
        · rw [dite_eq_right hσB] at hf
          exact absurd hf (by simp)
      simp only [retR_ext, Finset.mem_filter, ρ, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
      exact ⟨hρpB, by simpa using hspB⟩
    have hρ_iff_in : ∀ p, ρ p ∈ retR_in ↔ p ∈ retR_in := by
      have himg : retR_in.image ρ = retR_in :=
        Finset.eq_of_subset_of_card_le
          (Finset.image_subset_iff.2 hρ_ret_in)
          (by rw [Finset.card_image_of_injective _ ρ.injective])
      intro p
      constructor
      · intro h
        rw [← himg] at h
        rcases Finset.mem_image.1 h with ⟨q, hq, hqp⟩
        exact ρ.injective hqp ▸ hq
      · exact hρ_ret_in p
    have hρ_iff_ext : ∀ p, ρ p ∈ retR_ext ↔ p ∈ retR_ext := by
      have himg : retR_ext.image ρ = retR_ext :=
        Finset.eq_of_subset_of_card_le
          (Finset.image_subset_iff.2 hρ_ret_ext)
          (by rw [Finset.card_image_of_injective _ ρ.injective])
      intro p
      constructor
      · intro h
        rw [← himg] at h
        rcases Finset.mem_image.1 h with ⟨q, hq, hqp⟩
        exact ρ.injective hqp ▸ hq
      · exact hρ_ret_ext p
    let τ_in : Equiv.Perm {x // x ∈ retR_in} := ρ.subtypePerm hρ_iff_in
    let τ_ext : Equiv.Perm {x // x ∈ retR_ext} := ρ.subtypePerm hρ_iff_ext
    refine ⟨(τ_in, τ_ext), ?_, ?_⟩
    · dsimp only
      have hembed_eq : embed (τ_in, τ_ext) = ρ := by
        ext x
        by_cases hx1 : x ∈ retR_in
        · rw [hembed_ret_in _ x hx1]; rfl
        · by_cases hx2 : x ∈ retR_ext
          · rw [hembed_ret_ext _ x hx2]; rfl
          · rw [hembed_other _ x hx1 hx2]
            by_cases hxA : x ∈ A
            · have : x ∈ HR_in := Finset.mem_sdiff.2 ⟨hxA, hx1⟩
              exact (hρ_HR_in x this).symm
            · have : x ∈ HR_ext := Finset.mem_sdiff.2 ⟨(hmemB x).2 hxA, hx2⟩
              exact (hρ_HR_ext x this).symm
      rw [hembed_eq]
      simp [ρ]
    · intro τ' hτ'
      have hρ' : embed τ' = ρ := by
        calc embed τ' = σ0⁻¹ * (σ0 * embed τ') := by simp
          _ = σ0⁻¹ * σ := by rw [hτ']
          _ = ρ := rfl
      apply Prod.ext
      · ext x
        change (τ'.1 x).1 = (τ_in x).1
        rw [← hembed_ret_in τ' x.1 x.2, hρ']; rfl
      · ext x
        change (τ'.2 x).1 = (τ_ext x).1
        rw [← hembed_ret_ext τ' x.1 x.2, hρ']; rfl
  -- Reindex the fiber sum over Perm retR_in × Perm retR_ext
  have hsum_eq :
      (∑ σ ∈ cutFiber A (cutPatternOf A σ0),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ x : ι, T x (σ x)) =
      ∑ τ : Equiv.Perm {x // x ∈ retR_in} × Equiv.Perm {x // x ∈ retR_ext},
        ((Equiv.Perm.sign (σ0 * embed τ) : ℤ) : ℂ) * ∏ x : ι, T x ((σ0 * embed τ) x) := by
    symm
    refine Finset.sum_bij (fun τ _ => σ0 * embed τ)
      (fun τ _ => (mem_cutFiber A _ _).2 (hmem_fiber τ))
      (fun τ1 _ τ2 _ h => by
        have hmem : σ0 * embed τ1 ∈ cutFiber A (cutPatternOf A σ0) :=
          (mem_cutFiber A _ _).2 (hmem_fiber τ1)
        rcases hfiber_bij (σ0 * embed τ1) hmem with ⟨τ0, _, huniq⟩
        rw [huniq τ1 rfl, huniq τ2 h.symm])
      (fun σ hσ => by
        rcases hfiber_bij σ hσ with ⟨τ, hτ, _⟩
        exact ⟨τ, Finset.mem_univ _, hτ⟩)
      (fun _ _ => rfl)
  rw [hsum_eq]
  -- Partition ι into HR_in ∪ HR_ext ∪ retR_in ∪ retR_ext
  have hpart_in : HR_in ∪ retR_in = A := Finset.sdiff_union_of_subset (Finset.filter_subset _ _)
  have hpart_ext : HR_ext ∪ retR_ext = B := Finset.sdiff_union_of_subset (Finset.filter_subset _ _)
  have hpart_all : (HR_in ∪ retR_in) ∪ (HR_ext ∪ retR_ext) = Finset.univ := by
    rw [hpart_in, hpart_ext]; exact Finset.union_sdiff_of_subset (Finset.subset_univ A)
  have hdisj_AB : Disjoint (HR_in ∪ retR_in) (HR_ext ∪ retR_ext) := by
    rw [hpart_in, hpart_ext]; exact Finset.disjoint_sdiff
  have hdisj_in : Disjoint HR_in retR_in := Finset.sdiff_disjoint
  have hdisj_ext : Disjoint HR_ext retR_ext := Finset.sdiff_disjoint
  -- Factor each summand
  have hterm : ∀ τ : Equiv.Perm {x // x ∈ retR_in} × Equiv.Perm {x // x ∈ retR_ext},
      ((Equiv.Perm.sign (σ0 * embed τ) : ℤ) : ℂ) * ∏ x : ι, T x ((σ0 * embed τ) x) =
      (((Equiv.Perm.sign σ0 : ℤ) : ℂ) * (∏ p ∈ HR_in, T p (σ0 p)) * (∏ p ∈ HR_ext, T p (σ0 p))) *
      (((Equiv.Perm.sign τ.1 : ℤ) : ℂ) * ∏ p : {x // x ∈ retR_in}, T p.1 (σ0 (τ.1 p).1)) *
      (((Equiv.Perm.sign τ.2 : ℤ) : ℂ) * ∏ p : {x // x ∈ retR_ext}, T p.1 (σ0 (τ.2 p).1)) := by
    intro τ
    have hsign : ((Equiv.Perm.sign (σ0 * embed τ) : ℤ) : ℂ) =
        ((Equiv.Perm.sign σ0 : ℤ) : ℂ) * ((Equiv.Perm.sign τ.1 : ℤ) : ℂ) *
          ((Equiv.Perm.sign τ.2 : ℤ) : ℂ) := by
      simp only [embed, map_mul, Equiv.Perm.sign_ofSubtype, Units.val_mul, Int.cast_mul]
      ring
    have hprod : ∏ x : ι, T x ((σ0 * embed τ) x) =
        (∏ p ∈ HR_in, T p (σ0 p)) * (∏ p ∈ HR_ext, T p (σ0 p)) *
        (∏ p : {x // x ∈ retR_in}, T p.1 (σ0 (τ.1 p).1)) *
        (∏ p : {x // x ∈ retR_ext}, T p.1 (σ0 (τ.2 p).1)) := by
      rw [← hpart_all, Finset.prod_union hdisj_AB,
        Finset.prod_union hdisj_in, Finset.prod_union hdisj_ext]
      have h1 : ∏ p ∈ HR_in, T p ((σ0 * embed τ) p) = ∏ p ∈ HR_in, T p (σ0 p) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have hni : p ∉ retR_in := Finset.disjoint_left.1 hdisj_in hp
        have hne : p ∉ retR_ext := fun h =>
          (hmemB p).1 (Finset.mem_filter.1 h).1 (Finset.mem_sdiff.1 hp).1
        simp [Equiv.Perm.mul_apply, hembed_other τ p hni hne]
      have h2 : ∏ p ∈ HR_ext, T p ((σ0 * embed τ) p) = ∏ p ∈ HR_ext, T p (σ0 p) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have hni : p ∉ retR_in := fun h =>
          (hmemB p).1 (Finset.mem_sdiff.1 hp).1 (Finset.mem_filter.1 h).1
        have hne : p ∉ retR_ext := Finset.disjoint_left.1 hdisj_ext hp
        simp [Equiv.Perm.mul_apply, hembed_other τ p hni hne]
      have h3 : ∏ p ∈ retR_in, T p ((σ0 * embed τ) p) =
          ∏ p : {x // x ∈ retR_in}, T p.1 (σ0 (τ.1 p).1) := by
        rw [← Finset.prod_coe_sort retR_in]
        refine Finset.prod_congr rfl fun p _ => ?_
        simp [Equiv.Perm.mul_apply, hembed_ret_in τ p.1 p.2]
      have h4 : ∏ p ∈ retR_ext, T p ((σ0 * embed τ) p) =
          ∏ p : {x // x ∈ retR_ext}, T p.1 (σ0 (τ.2 p).1) := by
        rw [← Finset.prod_coe_sort retR_ext]
        refine Finset.prod_congr rfl fun p _ => ?_
        simp [Equiv.Perm.mul_apply, hembed_ret_ext τ p.1 p.2]
      rw [h1, h2, h3, h4]
      ring
    rw [hsign, hprod]
    ring
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  let C0 : ℂ := ((Equiv.Perm.sign σ0 : ℤ) : ℂ) * (∏ p ∈ HR_in, T p (σ0 p)) * (∏ p ∈ HR_ext, T p (σ0 p))
  let f1 : Equiv.Perm {x // x ∈ retR_in} → ℂ := fun τ1 =>
    ((Equiv.Perm.sign τ1 : ℤ) : ℂ) * ∏ p : {x // x ∈ retR_in}, T p.1 (σ0 (τ1 p).1)
  let f2 : Equiv.Perm {x // x ∈ retR_ext} → ℂ := fun τ2 =>
    ((Equiv.Perm.sign τ2 : ℤ) : ℂ) * ∏ p : {x // x ∈ retR_ext}, T p.1 (σ0 (τ2 p).1)
  have hfactor :
      (∑ τ1 : Equiv.Perm {x // x ∈ retR_in}, ∑ τ2 : Equiv.Perm {x // x ∈ retR_ext},
        C0 * f1 τ1 * f2 τ2) = C0 * (∑ τ1, f1 τ1) * (∑ τ2, f2 τ2) := by
    calc (∑ τ1, ∑ τ2, C0 * f1 τ1 * f2 τ2)
        = ∑ τ1, (C0 * f1 τ1) * (∑ τ2, f2 τ2) := by simp_rw [← Finset.mul_sum]
      _ = (∑ τ1, C0 * f1 τ1) * (∑ τ2, f2 τ2) := by rw [← Finset.sum_mul]
      _ = C0 * (∑ τ1, f1 τ1) * (∑ τ2, f2 τ2) := by rw [← Finset.mul_sum]
  change ‖∑ τ1, ∑ τ2, C0 * f1 τ1 * f2 τ2‖ = _
  rw [hfactor]
  let eC_in0 : Fin k_in ≃ {q // q ∈ retC_in} :=
    eR_in.trans
      { toFun := fun p => ⟨σ0 p.1, h_ret_in_map p.1 p.2⟩
        invFun := fun q => ⟨σ0.symm q.1, h_ret_in_inv q.1 q.2⟩
        left_inv := fun p => Subtype.ext (by simp)
        right_inv := fun q => Subtype.ext (by simp) }
  let eC_ext0 : Fin k_ext ≃ {q // q ∈ retC_ext} :=
    eR_ext.trans
      { toFun := fun p => ⟨σ0 p.1, h_ret_ext_map p.1 p.2⟩
        invFun := fun q => ⟨σ0.symm q.1, h_ret_ext_inv q.1 q.2⟩
        left_inv := fun p => Subtype.ext (by simp)
        right_inv := fun q => Subtype.ext (by simp) }
  have hdet_in :
      (∑ τ1, f1 τ1) = (T.submatrix (fun i => (eR_in i).1) (fun j => (eC_in0 j).1)).det := by
    rw [det_eq_sum_perm_col]
    symm
    refine Fintype.sum_equiv (Equiv.permCongr eR_in) _ _ fun τ => ?_
    dsimp only [f1]
    rw [Equiv.Perm.sign_permCongr]
    congr 1
    refine Fintype.prod_equiv eR_in _ _ fun i => ?_
    simp [Matrix.submatrix_apply, eC_in0, Equiv.permCongr_apply]
  have hdet_ext :
      (∑ τ2, f2 τ2) = (T.submatrix (fun i => (eR_ext i).1) (fun j => (eC_ext0 j).1)).det := by
    rw [det_eq_sum_perm_col]
    symm
    refine Fintype.sum_equiv (Equiv.permCongr eR_ext) _ _ fun τ => ?_
    dsimp only [f2]
    rw [Equiv.Perm.sign_permCongr]
    congr 1
    refine Fintype.prod_equiv eR_ext _ _ fun i => ?_
    simp [Matrix.submatrix_apply, eC_ext0, Equiv.permCongr_apply]
  rw [hdet_in, hdet_ext]
  simp only [C0, norm_mul, norm_sign_eq_one, one_mul, norm_prod]
  rw [det_norm_submatrix_equiv_invariant T eR_in eR_in eC_in0 eC_in,
    det_norm_submatrix_equiv_invariant T eR_ext eR_ext eC_ext0 eC_ext]

/-! ### Part B: Geometry & Entry Properties of `twistedPeriodicMatrix` -/

private lemma symbolRange_pos {d b : ℕ} (H : Symbol d b) : 1 ≤ symbolRange H :=
  Nat.le_add_right 1 _

private lemma mem_support_natAbs_lt {d b : ℕ} (H : Symbol d b) {k : Fin d → ℤ}
    (hk : k ∈ H.support) (j : Fin d) : (k j).natAbs < symbolRange H := by
  have h1 : (k j).natAbs ≤ Finset.univ.sup (fun i : Fin d => (k i).natAbs) :=
    Finset.le_sup (f := fun i : Fin d => (k i).natAbs) (Finset.mem_univ j)
  have h2 : Finset.univ.sup (fun i : Fin d => (k i).natAbs) ≤
      H.support.sup (fun k' => Finset.univ.sup (fun i : Fin d => (k' i).natAbs)) :=
    Finset.le_sup (f := fun k' => Finset.univ.sup (fun i : Fin d => (k' i).natAbs)) hk
  unfold symbolRange
  omega

private lemma int_mod_eq_zero_of_lt {z m : ℤ} (hm : 0 < m)
    (hlo : -m < z) (hhi : z < m) (hmod : z % m = 0) : z = 0 := by
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hmod
  rcases lt_trichotomy q 0 with hlt | rfl | hgt
  · have : q ≤ -1 := by omega
    nlinarith
  · simp [hq]
  · have : 1 ≤ q := by omega
    nlinarith

private lemma abs_coord_le_euclidNorm {d : ℕ} (u : Fin d → ℝ) (j : Fin d) :
    |u j| ≤ euclidNorm u := by
  unfold euclidNorm
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  exact Finset.single_le_sum (fun i _ => sq_nonneg (u i)) (Finset.mem_univ j)

private def symbolEntryBound {d b : ℕ} (H : Symbol d b) : ℝ :=
  1 + ∑ k ∈ H.support, ∑ α1 : Fin b, ∑ α2 : Fin b, ‖H k α1 α2‖

private lemma one_le_symbolEntryBound {d b : ℕ} (H : Symbol d b) : 1 ≤ symbolEntryBound H := by
  unfold symbolEntryBound
  have hnn : 0 ≤ ∑ k ∈ H.support, ∑ α1 : Fin b, ∑ α2 : Fin b, ‖H k α1 α2‖ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  linarith

private lemma twistedPeriodicMatrix_entry_norm_le {d b : ℕ} (H : Symbol d b) (E : ℂ)
    (m' : ℕ) (u α : Fin d → ℝ) (U : ℝ) (hu : euclidNorm u ≤ U)
    {p q : (Fin d → Fin m') × Fin b} (hpq : p ≠ q) :
    ‖twistedPeriodicMatrix H E m' u α p q‖ ≤
      symbolEntryBound H * Real.exp ((d : ℝ) * (symbolRange H : ℝ) * U) := by
  simp only [twistedPeriodicMatrix, Matrix.of_apply, hpq, ite_false, sub_zero]
  calc ‖∑ k ∈ H.support,
        if ∀ j : Fin d, (((p.1 j : ℤ) - (q.1 j : ℤ) - k j) : ℤ) % (m' : ℤ) = 0 then
          let wrap : Fin d → ℤ := fun i => ((p.1 i : ℤ) - (q.1 i : ℤ) - k i) / (m' : ℤ)
          Complex.exp (∑ j : Fin d,
            (((k j : ℤ) : ℂ) * (u j : ℂ) + Complex.I * ((wrap j : ℤ) : ℂ) * (α j : ℂ))) * H k p.2 q.2
        else 0‖
      ≤ ∑ k ∈ H.support,
        ‖if ∀ j : Fin d, (((p.1 j : ℤ) - (q.1 j : ℤ) - k j) : ℤ) % (m' : ℤ) = 0 then
          let wrap : Fin d → ℤ := fun i => ((p.1 i : ℤ) - (q.1 i : ℤ) - k i) / (m' : ℤ)
          Complex.exp (∑ j : Fin d,
            (((k j : ℤ) : ℂ) * (u j : ℂ) + Complex.I * ((wrap j : ℤ) : ℂ) * (α j : ℂ))) * H k p.2 q.2
        else 0‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ H.support, Real.exp ((d : ℝ) * (symbolRange H : ℝ) * U) * ‖H k p.2 q.2‖ := by
        refine Finset.sum_le_sum fun k hk => ?_
        split_ifs
        · rw [norm_mul, Complex.norm_exp]
          have hre : (∑ j : Fin d, (((k j : ℤ) : ℂ) * (u j : ℂ) +
              Complex.I * (((((p.1 j : ℤ) - (q.1 j : ℤ) - k j) / (m' : ℤ) : ℤ)) : ℂ) * (α j : ℂ))).re =
              ∑ j : Fin d, (k j : ℝ) * u j := by
            simp [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im]
          rw [hre]
          have hsum_le : ∑ j : Fin d, (k j : ℝ) * u j ≤ (d : ℝ) * (symbolRange H : ℝ) * U := by
            calc ∑ j : Fin d, (k j : ℝ) * u j
                ≤ ∑ j : Fin d, (symbolRange H : ℝ) * U := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  have hk_abs : |(k j : ℝ)| ≤ (symbolRange H : ℝ) := by
                    have hlt := mem_support_natAbs_lt H hk j
                    have h1 : |(k j : ℝ)| = ((k j).natAbs : ℝ) := by
                      rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
                    rw [h1]
                    exact_mod_cast le_of_lt hlt
                  have hu_abs : |u j| ≤ U := le_trans (abs_coord_le_euclidNorm u j) hu
                  calc (k j : ℝ) * u j ≤ |(k j : ℝ) * u j| := le_abs_self _
                    _ = |(k j : ℝ)| * |u j| := abs_mul _ _
                    _ ≤ (symbolRange H : ℝ) * U :=
                      mul_le_mul hk_abs hu_abs (abs_nonneg _) (Nat.cast_nonneg _)
              _ = (d : ℝ) * (symbolRange H : ℝ) * U := by
                  simp [Finset.sum_const, mul_assoc]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hsum_le) (norm_nonneg _)
        · rw [norm_zero]
          exact mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
    _ = Real.exp ((d : ℝ) * (symbolRange H : ℝ) * U) * ∑ k ∈ H.support, ‖H k p.2 q.2‖ := by
        rw [Finset.mul_sum]
    _ ≤ symbolEntryBound H * Real.exp ((d : ℝ) * (symbolRange H : ℝ) * U) := by
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
        unfold symbolEntryBound
        have hle : ∑ k ∈ H.support, ‖H k p.2 q.2‖ ≤
            ∑ k ∈ H.support, ∑ α1 : Fin b, ∑ α2 : Fin b, ‖H k α1 α2‖ := by
          refine Finset.sum_le_sum fun k _ => ?_
          calc ‖H k p.2 q.2‖
              ≤ ∑ α2 : Fin b, ‖H k p.2 α2‖ :=
                Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ q.2)
            _ ≤ ∑ α1 : Fin b, ∑ α2 : Fin b, ‖H k α1 α2‖ :=
                Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
                  (Finset.mem_univ p.2)
        linarith

private lemma twistedPeriodicMatrix_inBox_eq_subTilt {d b : ℕ}
    (H : Symbol d b) (E : ℂ) {P : RadialProfile d} {w : ℕ → ℝ} {L m' : ℕ}
    (shift : Fin d → ℤ) (hm'_pos : 0 < m')
    (hmargin : ∀ x ∈ coreCells P w L, ∀ j : Fin d,
      (2 * symbolRange H : ℤ) ≤ x j + shift j ∧
      x j + shift j + (2 * symbolRange H : ℤ) < (m' : ℤ))
    (u α : Fin d → ℝ)
    (orb1 orb2 : Orbital (coreCells P w L) b) :
    let emb : (Fin d → ℤ) → (Fin d → Fin m') := fun x j =>
      ⟨((x j + shift j).toNat) % m', Nat.mod_lt _ hm'_pos⟩
    let tiltFn : Orbital (coreCells P w L) b → ℝ := fun orb => euclidDot u (siteToReal orb.1.1)
    let A_mat := cleanMatrix H (coreCells P w L) - E • (1 : Matrix _ _ ℂ)
    twistedPeriodicMatrix H E m' u α (emb orb1.1.1, orb1.2) (emb orb2.1.1, orb2.2) =
      Complex.exp (((tiltFn orb1 - tiltFn orb2 : ℝ) : ℂ)) * A_mat orb1 orb2 := by
  intro emb tiltFn A_mat
  have hemb_val : ∀ x ∈ coreCells P w L, ∀ j : Fin d,
      ((emb x j : ℕ) : ℤ) = x j + shift j := by
    intro x hx j
    have h := hmargin x hx j
    have hnn : 0 ≤ x j + shift j := by omega
    have hlt : (x j + shift j).toNat < m' := by omega
    simp only [emb, Nat.mod_eq_of_lt hlt]
    omega
  have hp1 : ∀ j : Fin d, ((emb orb1.1.1 j : ℕ) : ℤ) = orb1.1.1 j + shift j :=
    hemb_val orb1.1.1 orb1.1.2
  have hq1 : ∀ j : Fin d, ((emb orb2.1.1 j : ℕ) : ℤ) = orb2.1.1 j + shift j :=
    hemb_val orb2.1.1 orb2.1.2
  have hr0 : 1 ≤ symbolRange H := symbolRange_pos H
  have hcond : ∀ k ∈ H.support,
      (∀ j : Fin d, (((emb orb1.1.1 j : ℤ) - (emb orb2.1.1 j : ℤ) - k j) : ℤ) % (m' : ℤ) = 0) ↔
      k = orb1.1.1 - orb2.1.1 := by
    intro k hk
    constructor
    · intro hmod
      funext j
      have h1 := hmargin orb1.1.1 orb1.1.2 j
      have h2 := hmargin orb2.1.1 orb2.1.2 j
      have hklt := mem_support_natAbs_lt H hk j
      have hlo : -(m' : ℤ) < (emb orb1.1.1 j : ℤ) - (emb orb2.1.1 j : ℤ) - k j := by
        rw [hp1 j, hq1 j]; omega
      have hhi : (emb orb1.1.1 j : ℤ) - (emb orb2.1.1 j : ℤ) - k j < (m' : ℤ) := by
        rw [hp1 j, hq1 j]; omega
      have hz := int_mod_eq_zero_of_lt (by omega) hlo hhi (hmod j)
      rw [hp1 j, hq1 j] at hz
      simp only [Pi.sub_apply]
      omega
    · intro hkeq j
      rw [hp1 j, hq1 j, hkeq]
      simp [Pi.sub_apply]
  have hexp_eq :
      Complex.exp (∑ j : Fin d, ((((orb1.1.1 - orb2.1.1) j : ℤ) : ℂ) * (u j : ℂ))) =
        Complex.exp (((tiltFn orb1 - tiltFn orb2 : ℝ) : ℂ)) := by
    congr 1
    simp only [tiltFn, euclidDot, siteToReal, ← Finset.sum_sub_distrib, Complex.ofReal_sum,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_intCast, Pi.sub_apply, Int.cast_sub]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hsum_eq :
      (∑ k ∈ H.support,
        if ∀ j : Fin d, (((emb orb1.1.1 j : ℤ) - (emb orb2.1.1 j : ℤ) - k j) : ℤ) % (m' : ℤ) = 0 then
          let wrap : Fin d → ℤ := fun i => ((emb orb1.1.1 i : ℤ) - (emb orb2.1.1 i : ℤ) - k i) / (m' : ℤ)
          Complex.exp (∑ j : Fin d,
            (((k j : ℤ) : ℂ) * (u j : ℂ) + Complex.I * ((wrap j : ℤ) : ℂ) * (α j : ℂ))) * H k orb1.2 orb2.2
        else 0) =
      Complex.exp (((tiltFn orb1 - tiltFn orb2 : ℝ) : ℂ)) * H (orb1.1.1 - orb2.1.1) orb1.2 orb2.2 := by
    have hrew : ∀ k ∈ H.support,
        (if ∀ j : Fin d, (((emb orb1.1.1 j : ℤ) - (emb orb2.1.1 j : ℤ) - k j) : ℤ) % (m' : ℤ) = 0 then
          let wrap : Fin d → ℤ := fun i => ((emb orb1.1.1 i : ℤ) - (emb orb2.1.1 i : ℤ) - k i) / (m' : ℤ)
          Complex.exp (∑ j : Fin d,
            (((k j : ℤ) : ℂ) * (u j : ℂ) + Complex.I * ((wrap j : ℤ) : ℂ) * (α j : ℂ))) * H k orb1.2 orb2.2
        else 0) =
        if k = orb1.1.1 - orb2.1.1 then
          Complex.exp (((tiltFn orb1 - tiltFn orb2 : ℝ) : ℂ)) * H k orb1.2 orb2.2
        else 0 := by
      intro k hk
      by_cases hkeq : k = orb1.1.1 - orb2.1.1
      · have hmod : ∀ j : Fin d, (((emb orb1.1.1 j : ℤ) - (emb orb2.1.1 j : ℤ) - k j) : ℤ) % (m' : ℤ) = 0 :=
          (hcond k hk).2 hkeq
        rw [ite_eq_left hmod, ite_eq_left hkeq]
        subst hkeq
        have hwrap0 : ∀ i : Fin d,
            ((emb orb1.1.1 i : ℤ) - (emb orb2.1.1 i : ℤ) - (orb1.1.1 - orb2.1.1) i) / (m' : ℤ) = 0 := by
          intro i
          rw [hp1 i, hq1 i]
          simp [Pi.sub_apply]
        simp only [hwrap0, Int.cast_zero, mul_zero, zero_mul, add_zero, hexp_eq]
      · have hnotmod : ¬ ∀ j : Fin d, (((emb orb1.1.1 j : ℤ) - (emb orb2.1.1 j : ℤ) - k j) : ℤ) % (m' : ℤ) = 0 :=
          fun hm => hkeq ((hcond k hk).1 hm)
        rw [ite_eq_right hnotmod, ite_eq_right hkeq]
    rw [Finset.sum_congr rfl hrew, Finset.sum_ite_eq']
    by_cases hmem : orb1.1.1 - orb2.1.1 ∈ H.support
    · simp [hmem]
    · simp only [hmem, ite_false]
      have h0 : H (orb1.1.1 - orb2.1.1) = 0 := Finsupp.notMem_support_iff.1 hmem
      simp [h0]
  have heq_iff : ((emb orb1.1.1, orb1.2) = (emb orb2.1.1, orb2.2)) ↔ orb1 = orb2 := by
    constructor
    · intro h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      have hx : orb1.1.1 = orb2.1.1 := by
        funext j
        have hj : ((emb orb1.1.1 j : ℕ) : ℤ) = ((emb orb2.1.1 j : ℕ) : ℤ) := by rw [h1]
        rw [hp1 j, hq1 j] at hj
        omega
      exact Prod.ext (Subtype.ext hx) h2
    · intro h; subst h; rfl
  simp only [twistedPeriodicMatrix, Matrix.of_apply, hsum_eq, heq_iff, A_mat,
    Matrix.sub_apply, cleanMatrix, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  by_cases h : orb1 = orb2
  · subst h
    simp [mul_sub]
  · simp [h]

private lemma twistedPeriodicMatrix_crosscut_out {d b : ℕ}
    (H : Symbol d b) (E : ℂ) {P : RadialProfile d} {w : ℕ → ℝ} {L m' : ℕ}
    (shift : Fin d → ℤ) (hm'_pos : 0 < m')
    (hmargin : ∀ x ∈ coreCells P w L, ∀ j : Fin d,
      (2 * symbolRange H : ℤ) ≤ x j + shift j ∧
      x j + shift j + (2 * symbolRange H : ℤ) < (m' : ℤ))
    (u α : Fin d → ℝ)
    {p q : (Fin d → Fin m') × Fin b}
    (hp : p ∈ ((coreCells P w L).image (fun x j => ⟨((x j + shift j).toNat) % m', Nat.mod_lt _ hm'_pos⟩)) ×ˢ Finset.univ)
    (hq : q ∈ Finset.univ \ (((coreCells P w L).image (fun x j => ⟨((x j + shift j).toNat) % m', Nat.mod_lt _ hm'_pos⟩)) ×ˢ Finset.univ))
    (hne : twistedPeriodicMatrix H E m' u α p q ≠ 0) :
    let emb : (Fin d → ℤ) → (Fin d → Fin m') := fun x j =>
      ⟨((x j + shift j).toNat) % m', Nat.mod_lt _ hm'_pos⟩
    p ∈ ((holeStrip P (symbolRange H) w L).image emb) ×ˢ Finset.univ ∧
    ∃ k ∈ H.support, ∀ j : Fin d, (q.1 j : ℤ) = (p.1 j : ℤ) - k j := by
  intro emb
  have hpq : p ≠ q := by
    intro h; subst h; exact (Finset.mem_sdiff.1 hq).2 hp
  simp only [twistedPeriodicMatrix, Matrix.of_apply, hpq, ite_false, sub_zero] at hne
  obtain ⟨k, hk, hk_term⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hmod : ∀ j : Fin d, (((p.1 j : ℤ) - (q.1 j : ℤ) - k j) : ℤ) % (m' : ℤ) = 0 := by
    by_contra hnot
    exact hk_term (ite_eq_right hnot)
  rcases Finset.mem_image.1 (Finset.mem_product.1 hp).1 with ⟨x, hxA, hxemb⟩
  have hpx : ∀ j : Fin d, (p.1 j : ℤ) = x j + shift j := by
    intro j
    have hm := hmargin x hxA j
    have hlt : (x j + shift j).toNat < m' := by omega
    rw [← hxemb]
    simp only [Nat.mod_eq_of_lt hlt]
    omega
  have hqeq : ∀ j : Fin d, (q.1 j : ℤ) = (p.1 j : ℤ) - k j := by
    intro j
    have hm := hmargin x hxA j
    have hklt := mem_support_natAbs_lt H hk j
    have hq_lo : 0 ≤ (q.1 j : ℤ) := Nat.cast_nonneg _
    have hq_hi : (q.1 j : ℤ) < (m' : ℤ) := Nat.cast_lt.2 (q.1 j).2
    have hlo : -(m' : ℤ) < (p.1 j : ℤ) - (q.1 j : ℤ) - k j := by rw [hpx j]; omega
    have hhi : (p.1 j : ℤ) - (q.1 j : ℤ) - k j < (m' : ℤ) := by rw [hpx j]; omega
    have hz := int_mod_eq_zero_of_lt (by omega) hlo hhi (hmod j)
    omega
  refine ⟨?_, k, hk, hqeq⟩
  have hxstrip : x ∈ holeStrip P (symbolRange H) w L := by
    simp only [holeStrip, Finset.mem_filter]
    refine ⟨hxA, -k, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro j
      have hklt := mem_support_natAbs_lt H hk j
      simp only [Finset.mem_Icc, Pi.neg_apply]
      omega
    · intro hxkA
      have hemb_xk : emb (x + -k) = q.1 := by
        funext j
        apply Fin.ext
        have h1 : (q.1 j : ℤ) = (x + -k) j + shift j := by
          rw [hqeq j, hpx j]; simp [Pi.add_apply, Pi.neg_apply]; ring
        have hqlt : (q.1 j : ℕ) < m' := (q.1 j).2
        simp only [emb]
        have htoNat : ((x + -k) j + shift j).toNat = (q.1 j : ℕ) := by omega
        rw [htoNat, Nat.mod_eq_of_lt hqlt]
      have hq_in : q ∈ ((coreCells P w L).image emb) ×ˢ Finset.univ := by
        rw [Finset.mem_product]
        exact ⟨Finset.mem_image.2 ⟨x + -k, hxkA, hemb_xk⟩, Finset.mem_univ _⟩
      exact (Finset.mem_sdiff.1 hq).2 hq_in
  rw [Finset.mem_product]
  exact ⟨Finset.mem_image.2 ⟨x, hxstrip, hxemb⟩, Finset.mem_univ _⟩

private lemma twistedPeriodicMatrix_crosscut_in {d b : ℕ}
    (H : Symbol d b) (E : ℂ) {P : RadialProfile d} {w : ℕ → ℝ} {L m' : ℕ}
    (shift : Fin d → ℤ) (hm'_pos : 0 < m')
    (hmargin : ∀ x ∈ coreCells P w L, ∀ j : Fin d,
      (2 * symbolRange H : ℤ) ≤ x j + shift j ∧
      x j + shift j + (2 * symbolRange H : ℤ) < (m' : ℤ))
    (u α : Fin d → ℝ)
    {p q : (Fin d → Fin m') × Fin b}
    (hp : p ∈ Finset.univ \ (((coreCells P w L).image (fun x j => ⟨((x j + shift j).toNat) % m', Nat.mod_lt _ hm'_pos⟩)) ×ˢ Finset.univ))
    (hq : q ∈ ((coreCells P w L).image (fun x j => ⟨((x j + shift j).toNat) % m', Nat.mod_lt _ hm'_pos⟩)) ×ˢ Finset.univ)
    (hne : twistedPeriodicMatrix H E m' u α p q ≠ 0) :
    let emb : (Fin d → ℤ) → (Fin d → Fin m') := fun x j =>
      ⟨((x j + shift j).toNat) % m', Nat.mod_lt _ hm'_pos⟩
    q ∈ ((holeStrip P (symbolRange H) w L).image emb) ×ˢ Finset.univ ∧
    ∃ k ∈ H.support, ∀ j : Fin d, (p.1 j : ℤ) = (q.1 j : ℤ) + k j := by
  intro emb
  have hpq : p ≠ q := by
    intro h; subst h; exact (Finset.mem_sdiff.1 hp).2 hq
  simp only [twistedPeriodicMatrix, Matrix.of_apply, hpq, ite_false, sub_zero] at hne
  obtain ⟨k, hk, hk_term⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hmod : ∀ j : Fin d, (((p.1 j : ℤ) - (q.1 j : ℤ) - k j) : ℤ) % (m' : ℤ) = 0 := by
    by_contra hnot
    exact hk_term (ite_eq_right hnot)
  rcases Finset.mem_image.1 (Finset.mem_product.1 hq).1 with ⟨y, hyA, hyemb⟩
  have hqy : ∀ j : Fin d, (q.1 j : ℤ) = y j + shift j := by
    intro j
    have hm := hmargin y hyA j
    have hlt : (y j + shift j).toNat < m' := by omega
    rw [← hyemb]
    simp only [Nat.mod_eq_of_lt hlt]
    omega
  have hpeq : ∀ j : Fin d, (p.1 j : ℤ) = (q.1 j : ℤ) + k j := by
    intro j
    have hm := hmargin y hyA j
    have hklt := mem_support_natAbs_lt H hk j
    have hp_lo : 0 ≤ (p.1 j : ℤ) := Nat.cast_nonneg _
    have hp_hi : (p.1 j : ℤ) < (m' : ℤ) := Nat.cast_lt.2 (p.1 j).2
    have hlo : -(m' : ℤ) < (p.1 j : ℤ) - (q.1 j : ℤ) - k j := by rw [hqy j]; omega
    have hhi : (p.1 j : ℤ) - (q.1 j : ℤ) - k j < (m' : ℤ) := by rw [hqy j]; omega
    have hz := int_mod_eq_zero_of_lt (by omega) hlo hhi (hmod j)
    omega
  refine ⟨?_, k, hk, hpeq⟩
  have hystrip : y ∈ holeStrip P (symbolRange H) w L := by
    simp only [holeStrip, Finset.mem_filter]
    refine ⟨hyA, k, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro j
      have hklt := mem_support_natAbs_lt H hk j
      simp only [Finset.mem_Icc]
      omega
    · intro hykA
      have hemb_yk : emb (y + k) = p.1 := by
        funext j
        apply Fin.ext
        have h1 : (p.1 j : ℤ) = (y + k) j + shift j := by
          rw [hpeq j, hqy j]; simp [Pi.add_apply]; ring
        have hplt : (p.1 j : ℕ) < m' := (p.1 j).2
        simp only [emb]
        have htoNat : ((y + k) j + shift j).toNat = (p.1 j : ℕ) := by omega
        rw [htoNat, Nat.mod_eq_of_lt hplt]
      have hp_in : p ∈ ((coreCells P w L).image emb) ×ˢ Finset.univ := by
        rw [Finset.mem_product]
        exact ⟨Finset.mem_image.2 ⟨y + k, hykA, hemb_yk⟩, Finset.mem_univ _⟩
      exact (Finset.mem_sdiff.1 hp).2 hp_in
  rw [Finset.mem_product]
  exact ⟨Finset.mem_image.2 ⟨y, hystrip, hyemb⟩, Finset.mem_univ _⟩

/-! ### Part C: Charge, Dipole, and Tilt Identities -/

private lemma sum_retR_sub_sum_retC_eq_sum_charge {d b : ℕ}
    {P : RadialProfile d} {r0 : ℕ} {w : ℕ → ℝ} {L : ℕ}
    (I : AllowedCoreMinor P r0 w L b) (f : (Fin d → ℤ) → ℝ) :
    (∑ orb ∈ (Finset.univ \ I.HR), f orb.1.1) - (∑ orb ∈ (Finset.univ \ I.HC), f orb.1.1) =
      ∑ x ∈ coreCells P w L, f x * minorCharge I x := by
  have hslope := (tilted_minor_similarity_and_slope_identity.{0, 0, 0}.2.1
    (Finset.univ : Finset (Orbital (coreCells P w L) b)) I.HR I.HC
    (fun orb => f orb.1.1) (Finset.subset_univ _) (Finset.subset_univ _) I.hcard).2
  rw [hslope]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ x : {x : Fin d → ℤ // x ∈ coreCells P w L},
      (∑ α : Fin b, f x.1 *
        ((if (x, α) ∈ I.HC then (1 : ℝ) else 0) - (if (x, α) ∈ I.HR then 1 else 0))) =
      f x.1 * minorCharge I x.1 := by
    intro x
    rw [← Finset.mul_sum]
    congr 1
    simp only [minorCharge, x.2, dite_true]
  simp_rw [hinner]
  rw [Finset.sum_coe_sort (coreCells P w L) (fun x => f x * minorCharge I x)]

private lemma sum_minorCharge_eq_zero {d b : ℕ}
    {P : RadialProfile d} {r0 : ℕ} {w : ℕ → ℝ} {L : ℕ}
    (I : AllowedCoreMinor P r0 w L b) :
    ∑ x ∈ coreCells P w L, minorCharge I x = 0 := by
  have h := sum_retR_sub_sum_retC_eq_sum_charge I (fun _ => (1 : ℝ))
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have hcard : (Finset.univ \ I.HR).card = (Finset.univ \ I.HC).card := by
    simp [Finset.card_sdiff, I.hcard]
  rw [hcard, sub_self] at h
  exact h.symm

private lemma sum_euclidDot_mul_charge_eq_dipole {d b : ℕ}
    {P : RadialProfile d} {r0 : ℕ} {w : ℕ → ℝ} {L : ℕ}
    (I : AllowedCoreMinor P r0 w L b) (u : Fin d → ℝ) :
    ∑ x ∈ coreCells P w L, euclidDot u (siteToReal x) * minorCharge I x =
      euclidDot u (minorDipole I) := by
  simp only [euclidDot, siteToReal, minorDipole, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  have hsub : ∀ x ∈ coreCells P w L,
      u j * (((x j : ℝ) - (L : ℝ) * P.c j) * minorCharge I x) =
        u j * (x j : ℝ) * minorCharge I x - (u j * (L : ℝ) * P.c j) * minorCharge I x := by
    intro x _; ring
  rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_minorCharge_eq_zero I, mul_zero, sub_zero]

private lemma minor_card_le_holeStrip {d b : ℕ}
    {P : RadialProfile d} {r0 : ℕ} {w : ℕ → ℝ} {L : ℕ}
    (I : AllowedCoreMinor P r0 w L b) :
    I.HR.card ≤ (holeStrip P r0 w L).card * b := by
  let emb : Orbital (coreCells P w L) b → (Fin d → ℤ) × Fin b := fun orb => (orb.1.1, orb.2)
  have hinj : Function.Injective emb := by
    intro a c h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext (Subtype.ext h1) h2
  have hsub : I.HR.image emb ⊆ (holeStrip P r0 w L) ×ˢ (Finset.univ : Finset (Fin b)) := by
    intro p hp
    rcases Finset.mem_image.1 hp with ⟨orb, horb, rfl⟩
    exact Finset.mem_product.2 ⟨I.hHR_strip orb horb, Finset.mem_univ _⟩
  calc I.HR.card = (I.HR.image emb).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ ((holeStrip P r0 w L) ×ˢ (Finset.univ : Finset (Fin b))).card := Finset.card_le_card hsub
    _ = (holeStrip P r0 w L).card * b := by simp

/-! ### Part D: Modularized Part 1 (Torus Cutting) and Part 2 (Tilt & Slope) -/

private lemma exists_large_cut_perm {d b : ℕ} (H : Symbol d b) (E : ℂ)
    (P : RadialProfile d) (w : ℕ → ℝ) (L m' : ℕ) (shift : Fin d → ℤ)
    (hm'_pos : 0 < m')
    (hmargin : ∀ x ∈ coreCells P w L, ∀ j : Fin d,
      (2 * symbolRange H : ℤ) ≤ x j + shift j ∧
      x j + shift j + (2 * symbolRange H : ℤ) < (m' : ℤ))
    (u α : Fin d → ℝ)
    (hdet_ne : (twistedPeriodicMatrix H E m' u α).det ≠ 0) :
    let emb : (Fin d → ℤ) → (Fin d → Fin m') := fun x j =>
      ⟨((x j + shift j).toNat) % m', Nat.mod_lt _ hm'_pos⟩
    let inBox : Finset ((Fin d → Fin m') × Fin b) := ((coreCells P w L).image emb) ×ˢ Finset.univ
    let extBox : Finset ((Fin d → Fin m') × Fin b) := Finset.univ \ inBox
    let stripBox : Finset ((Fin d → Fin m') × Fin b) :=
      ((holeStrip P (symbolRange H) w L).image emb) ×ˢ Finset.univ
    let T := twistedPeriodicMatrix H E m' u α
    ∃ σ0 : Equiv.Perm ((Fin d → Fin m') × Fin b),
      let retR_in := inBox.filter (fun p => σ0 p ∈ inBox)
      let retC_in := inBox.filter (fun q => σ0.symm q ∈ inBox)
      let HR_in := inBox \ retR_in
      let HC_in := inBox \ retC_in
      let retR_ext := extBox.filter (fun p => σ0 p ∈ extBox)
      let retC_ext := extBox.filter (fun q => σ0.symm q ∈ extBox)
      let HR_ext := extBox \ retR_ext
      let HC_ext := extBox \ retC_ext
      (HR_in.card = HC_in.card ∧ HR_ext.card = HC_ext.card ∧
        HR_in.card = HC_ext.card ∧ HR_ext.card = HC_in.card) ∧
      ∀ (k_in k_ext : ℕ)
        (eR_in : Fin k_in ≃ {x // x ∈ retR_in}) (eC_in : Fin k_in ≃ {x // x ∈ retC_in})
        (eR_ext : Fin k_ext ≃ {x // x ∈ retR_ext}) (eC_ext : Fin k_ext ≃ {x // x ∈ retC_ext}),
        let Pval := (∏ p ∈ HR_in, ‖T p (σ0 p)‖) * (∏ p ∈ HR_ext, ‖T p (σ0 p)‖) *
          ‖(T.submatrix (fun i => (eR_in i).1) (fun j => (eC_in j).1)).det‖ *
          ‖(T.submatrix (fun i => (eR_ext i).1) (fun j => (eC_ext j).1)).det‖
        0 < Pval ∧ ‖T.det‖ ≤ ((H.support.card * b + 1 : ℕ) : ℝ) ^ (2 * stripBox.card) * Pval := by
  intro emb inBox extBox stripBox T
  let K_deg : ℕ := H.support.card * b + 1
  -- Good cross-cut patterns
  let outChoices : {p // p ∈ inBox} → Finset (Option {q // q ∈ extBox}) := fun p =>
    insert none ((Finset.univ.filter (fun q : {q // q ∈ extBox} => T p.1 q.1 ≠ 0)).image some)
  let inChoices : {q // q ∈ inBox} → Finset (Option {p // p ∈ extBox}) := fun q =>
    insert none ((Finset.univ.filter (fun p : {p // p ∈ extBox} => T p.1 q.1 ≠ 0)).image some)
  let goodPatterns : Finset (CutPattern ((Fin d → Fin m') × Fin b) inBox) :=
    (Fintype.piFinset outChoices) ×ˢ (Fintype.piFinset inChoices)
  have hout_card : ∀ p : {p // p ∈ inBox},
      (outChoices p).card ≤ if p.1 ∈ stripBox then K_deg else 1 := by
    intro p
    by_cases hps : p.1 ∈ stripBox
    · rw [ite_eq_left hps]
      have hnbr_le : (Finset.univ.filter (fun q : {q // q ∈ extBox} => T p.1 q.1 ≠ 0)).card ≤
          H.support.card * b := by
        let f : (Fin d → ℤ) × Fin b → (Fin d → Fin m') × Fin b := fun kβ =>
          (fun j => ⟨((p.1.1 j : ℤ) - kβ.1 j).toNat % m', Nat.mod_lt _ hm'_pos⟩, kβ.2)
        have hsub :
            (Finset.univ.filter (fun q : {q // q ∈ extBox} => T p.1 q.1 ≠ 0)).image Subtype.val ⊆
            (H.support ×ˢ (Finset.univ : Finset (Fin b))).image f := by
          intro q hq
          rcases Finset.mem_image.1 hq with ⟨⟨q', hq'ext⟩, hq'filt, rfl⟩
          have hne : T p.1 q' ≠ 0 := (Finset.mem_filter.1 hq'filt).2
          obtain ⟨_, k, hk, hqeq⟩ :=
            twistedPeriodicMatrix_crosscut_out H E shift hm'_pos hmargin u α p.2 hq'ext hne
          refine Finset.mem_image.2 ⟨(k, q'.2), Finset.mem_product.2 ⟨hk, Finset.mem_univ _⟩, ?_⟩
          dsimp only [f]
          apply Prod.ext
          · funext j
            apply Fin.ext
            have h1 : (q'.1 j : ℤ) = (p.1.1 j : ℤ) - k j := hqeq j
            have hlt : (q'.1 j : ℕ) < m' := (q'.1 j).2
            have htoNat : ((p.1.1 j : ℤ) - k j).toNat = (q'.1 j : ℕ) := by omega
            simp only [htoNat, Nat.mod_eq_of_lt hlt]
          · rfl
        calc (Finset.univ.filter (fun q : {q // q ∈ extBox} => T p.1 q.1 ≠ 0)).card
            = ((Finset.univ.filter (fun q : {q // q ∈ extBox} => T p.1 q.1 ≠ 0)).image Subtype.val).card :=
              (Finset.card_image_of_injective _ Subtype.val_injective).symm
          _ ≤ ((H.support ×ˢ (Finset.univ : Finset (Fin b))).image f).card :=
              Finset.card_le_card hsub
          _ ≤ (H.support ×ˢ (Finset.univ : Finset (Fin b))).card := Finset.card_image_le
          _ = H.support.card * b := by simp
      calc (outChoices p).card
          ≤ ((Finset.univ.filter (fun q : {q // q ∈ extBox} => T p.1 q.1 ≠ 0)).image some).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ (Finset.univ.filter (fun q : {q // q ∈ extBox} => T p.1 q.1 ≠ 0)).card + 1 :=
            Nat.add_le_add_right Finset.card_image_le 1
        _ ≤ H.support.card * b + 1 := Nat.add_le_add_right hnbr_le 1
    · rw [ite_eq_right hps]
      have hempty : Finset.univ.filter (fun q : {q // q ∈ extBox} => T p.1 q.1 ≠ 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro q _ hne
        exact hps (twistedPeriodicMatrix_crosscut_out H E shift hm'_pos hmargin u α p.2 q.2 hne).1
      simp only [outChoices, hempty, Finset.image_empty]
      simp
  have hin_card : ∀ q : {q // q ∈ inBox},
      (inChoices q).card ≤ if q.1 ∈ stripBox then K_deg else 1 := by
    intro q
    by_cases hqs : q.1 ∈ stripBox
    · rw [ite_eq_left hqs]
      have hnbr_le : (Finset.univ.filter (fun p : {p // p ∈ extBox} => T p.1 q.1 ≠ 0)).card ≤
          H.support.card * b := by
        let f : (Fin d → ℤ) × Fin b → (Fin d → Fin m') × Fin b := fun kβ =>
          (fun j => ⟨((q.1.1 j : ℤ) + kβ.1 j).toNat % m', Nat.mod_lt _ hm'_pos⟩, kβ.2)
        have hsub :
            (Finset.univ.filter (fun p : {p // p ∈ extBox} => T p.1 q.1 ≠ 0)).image Subtype.val ⊆
            (H.support ×ˢ (Finset.univ : Finset (Fin b))).image f := by
          intro p hp
          rcases Finset.mem_image.1 hp with ⟨⟨p', hp'ext⟩, hp'filt, rfl⟩
          have hne : T p' q.1 ≠ 0 := (Finset.mem_filter.1 hp'filt).2
          obtain ⟨_, k, hk, hpeq⟩ :=
            twistedPeriodicMatrix_crosscut_in H E shift hm'_pos hmargin u α hp'ext q.2 hne
          refine Finset.mem_image.2 ⟨(k, p'.2), Finset.mem_product.2 ⟨hk, Finset.mem_univ _⟩, ?_⟩
          dsimp only [f]
          apply Prod.ext
          · funext j
            apply Fin.ext
            have h1 : (p'.1 j : ℤ) = (q.1.1 j : ℤ) + k j := hpeq j
            have hlt : (p'.1 j : ℕ) < m' := (p'.1 j).2
            have htoNat : ((q.1.1 j : ℤ) + k j).toNat = (p'.1 j : ℕ) := by omega
            simp only [htoNat, Nat.mod_eq_of_lt hlt]
          · rfl
        calc (Finset.univ.filter (fun p : {p // p ∈ extBox} => T p.1 q.1 ≠ 0)).card
            = ((Finset.univ.filter (fun p : {p // p ∈ extBox} => T p.1 q.1 ≠ 0)).image Subtype.val).card :=
              (Finset.card_image_of_injective _ Subtype.val_injective).symm
          _ ≤ ((H.support ×ˢ (Finset.univ : Finset (Fin b))).image f).card :=
              Finset.card_le_card hsub
          _ ≤ (H.support ×ˢ (Finset.univ : Finset (Fin b))).card := Finset.card_image_le
          _ = H.support.card * b := by simp
      calc (inChoices q).card
          ≤ ((Finset.univ.filter (fun p : {p // p ∈ extBox} => T p.1 q.1 ≠ 0)).image some).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ (Finset.univ.filter (fun p : {p // p ∈ extBox} => T p.1 q.1 ≠ 0)).card + 1 :=
            Nat.add_le_add_right Finset.card_image_le 1
        _ ≤ H.support.card * b + 1 := Nat.add_le_add_right hnbr_le 1
    · rw [ite_eq_right hqs]
      have hempty : Finset.univ.filter (fun p : {p // p ∈ extBox} => T p.1 q.1 ≠ 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p _ hne
        exact hqs (twistedPeriodicMatrix_crosscut_in H E shift hm'_pos hmargin u α p.2 q.2 hne).1
      simp only [inChoices, hempty, Finset.image_empty]
      simp
  have hstrip_sub_in : stripBox ⊆ inBox := by
    intro p hp
    rw [Finset.mem_product] at hp ⊢
    rcases Finset.mem_image.1 hp.1 with ⟨x, hx, hxemb⟩
    exact ⟨Finset.mem_image.2 ⟨x, (Finset.mem_filter.1 hx).1, hxemb⟩, hp.2⟩
  have hgood_card : goodPatterns.card ≤ K_deg ^ (2 * stripBox.card) := by
    have hcard_filter : (Finset.univ.filter (fun p : {p // p ∈ inBox} => p.1 ∈ stripBox)).card =
        stripBox.card := by
      refine Finset.card_bij (fun p _ => p.1)
        (fun p hp => (Finset.mem_filter.1 hp).2)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun p hp => ⟨⟨p, hstrip_sub_in hp⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩, rfl⟩)
    have hprod_bound : ∀ (ch : {p // p ∈ inBox} → Finset (Option {q // q ∈ extBox})),
        (∀ p, (ch p).card ≤ if p.1 ∈ stripBox then K_deg else 1) →
        (Fintype.piFinset ch).card ≤ K_deg ^ stripBox.card := by
      intro ch hch
      rw [Fintype.card_piFinset]
      calc ∏ p : {p // p ∈ inBox}, (ch p).card
          ≤ ∏ p : {p // p ∈ inBox}, (if p.1 ∈ stripBox then K_deg else 1) :=
            Finset.prod_le_prod (fun p _ => hch p)
        _ = ∏ p ∈ Finset.univ.filter (fun p : {p // p ∈ inBox} => p.1 ∈ stripBox), K_deg := by
            rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        _ = K_deg ^ stripBox.card := by rw [Finset.prod_const, hcard_filter]
    calc goodPatterns.card
        = (Fintype.piFinset outChoices).card * (Fintype.piFinset inChoices).card :=
          Finset.card_product _ _
      _ ≤ K_deg ^ stripBox.card * K_deg ^ stripBox.card :=
          Nat.mul_le_mul (hprod_bound outChoices hout_card) (hprod_bound inChoices hin_card)
      _ = K_deg ^ (2 * stripBox.card) := by rw [← pow_add, two_mul]
  have hdet_sum :
      T.det = ∑ γ ∈ goodPatterns,
        ∑ σ ∈ cutFiber inBox γ,
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ x, T x (σ x) := by
    rw [det_eq_sum_perm_col]
    have hfilt :
        (∑ σ : Equiv.Perm ((Fin d → Fin m') × Fin b),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ x, T x (σ x)) =
        ∑ σ ∈ Finset.univ.filter (fun σ => cutPatternOf inBox σ ∈ goodPatterns),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ x, T x (σ x) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun σ _ hnot => ?_
      have hnotgood : cutPatternOf inBox σ ∉ goodPatterns := fun h =>
        hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      have hzero_prod : ∏ x, T x (σ x) = 0 := by
        by_contra hprod_ne
        apply hnotgood
        rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
        constructor
        · intro p
          simp only [cutPatternOf, outChoices]
          split_ifs with hsp
          · apply Finset.mem_insert_of_mem
            refine Finset.mem_image.2 ⟨⟨σ p.1, hsp⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
            exact fun h0 => hprod_ne (Finset.prod_eq_zero (Finset.mem_univ p.1) h0)
          · exact Finset.mem_insert_self _ _
        · intro q
          simp only [cutPatternOf, inChoices]
          split_ifs with hsq
          · apply Finset.mem_insert_of_mem
            refine Finset.mem_image.2 ⟨⟨σ.symm q.1, hsq⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
            have h0ne : T (σ.symm q.1) (σ (σ.symm q.1)) ≠ 0 :=
              fun h0 => hprod_ne (Finset.prod_eq_zero (Finset.mem_univ (σ.symm q.1)) h0)
            simpa using h0ne
          · exact Finset.mem_insert_self _ _
      simp [hzero_prod]
    rw [hfilt]
    rw [← Finset.sum_fiberwise_of_maps_to (g := cutPatternOf inBox)
      (fun σ hσ => (Finset.mem_filter.1 hσ).2)]
    refine Finset.sum_congr rfl fun γ hγ => ?_
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_cutFiber]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hγ, h⟩⟩
  let fiberSum : CutPattern ((Fin d → Fin m') × Fin b) inBox → ℂ := fun γ =>
    ∑ σ ∈ cutFiber inBox γ,
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ x, T x (σ x)
  have hgood_nonempty : goodPatterns.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hdet_sum, hempty, Finset.sum_empty] at hdet_ne
    exact hdet_ne rfl
  obtain ⟨γ, _, hγ_max⟩ := Finset.exists_max_image goodPatterns (fun γ => ‖fiberSum γ‖) hgood_nonempty
  have hdet_le_max : ‖T.det‖ ≤ (goodPatterns.card : ℝ) * ‖fiberSum γ‖ := by
    calc ‖T.det‖
        = ‖∑ γ' ∈ goodPatterns, fiberSum γ'‖ := by rw [hdet_sum]
      _ ≤ ∑ γ' ∈ goodPatterns, ‖fiberSum γ'‖ := norm_sum_le _ _
      _ ≤ ∑ _γ' ∈ goodPatterns, ‖fiberSum γ‖ := Finset.sum_le_sum fun γ' hγ' => hγ_max γ' hγ'
      _ = (goodPatterns.card : ℝ) * ‖fiberSum γ‖ := by simp [Finset.sum_const]
  have hfiber_pos : 0 < ‖fiberSum γ‖ := by
    by_contra hle
    push Not at hle
    have h0 : ‖fiberSum γ‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0, mul_zero] at hdet_le_max
    exact hdet_ne (norm_eq_zero.1 (le_antisymm hdet_le_max (norm_nonneg _)))
  have hfiber_nonempty : (cutFiber inBox γ).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : fiberSum γ = 0 := by simp [fiberSum, hempty]
    rw [h0, norm_zero] at hfiber_pos
    exact lt_irrefl _ hfiber_pos
  obtain ⟨σ0, hσ0_mem⟩ := hfiber_nonempty
  have hσ0_pat : cutPatternOf inBox σ0 = γ := (mem_cutFiber inBox γ σ0).1 hσ0_mem
  rcases hσ0_pat with rfl
  have hgood_real : (goodPatterns.card : ℝ) ≤ (K_deg : ℝ) ^ (2 * stripBox.card) := by
    exact_mod_cast hgood_card
  have hdet_le_K : ‖T.det‖ ≤ (K_deg : ℝ) ^ (2 * stripBox.card) * ‖fiberSum (cutPatternOf inBox σ0)‖ :=
    le_trans hdet_le_max (mul_le_mul_of_nonneg_right hgood_real (norm_nonneg _))
  obtain ⟨hcards, hfiber_norm⟩ := cut_fiber_norm_eq inBox T σ0
  refine ⟨σ0, hcards, ?_⟩
  intro k_in k_ext eR_in eC_in eR_ext eC_ext
  have hfn := hfiber_norm k_in k_ext eR_in eC_in eR_ext eC_ext
  dsimp only [fiberSum] at hfiber_pos hdet_le_K
  rw [← hfn]
  exact ⟨hfiber_pos, hdet_le_K⟩

private lemma lemma_3_1_part1 {d b : ℕ} (H : Symbol d b) (E : ℂ)
    (P : RadialProfile d) (w : ℕ → ℝ) (L m' : ℕ) (shift : Fin d → ℤ)
    (hm'_pos : 0 < m')
    (hmargin : ∀ x ∈ coreCells P w L, ∀ j : Fin d,
      (2 * symbolRange H : ℤ) ≤ x j + shift j ∧
      x j + shift j + (2 * symbolRange H : ℤ) < (m' : ℤ))
    (C_strip C_vol_ext C_cut U : ℝ) (hC_strip_pos : 0 < C_strip)
    (hstrip_bound : ((holeStrip P (symbolRange H) w L).card : ℝ) ≤ C_strip * (L : ℝ) ^ (d - 1))
    (hlog_ge1 : 1 ≤ Real.log (2 * (L : ℝ)))
    (hU : 1 ≤ U) (u : Fin d → ℝ) (hu : euclidNorm u ≤ U)
    (hC_cut_ge :
      2 * ((b : ℝ) * C_strip) *
        (Real.log ((H.support.card * b + 1 : ℕ) : ℝ) +
          Real.log (symbolEntryBound H) + (d : ℝ) * (symbolRange H : ℝ)) + C_vol_ext ≤ C_cut)
    (α : Fin d → ℝ)
    (hdet_ne : (twistedPeriodicMatrix H E m' u α).det ≠ 0)
    (hdet_lower : ((m' : ℝ) ^ d) * ronkinReal H E u ≤
      Real.log ‖(twistedPeriodicMatrix H E m' u α).det‖)
    (hext_bound :
      let emb : (Fin d → ℤ) → (Fin d → Fin m') := fun x j =>
        ⟨((x j + shift j).toNat) % m', Nat.mod_lt _ hm'_pos⟩
      let inBox : Finset ((Fin d → Fin m') × Fin b) := ((coreCells P w L).image emb) ×ˢ Finset.univ
      let extBox : Finset ((Fin d → Fin m') × Fin b) := Finset.univ \ inBox
      ∀ (HR HC : Finset ((Fin d → Fin m') × Fin b)),
        HR ⊆ extBox → HC ⊆ extBox → HR.card = HC.card →
        (HR.card : ℝ) ≤ ((b : ℝ) * C_strip) * (L : ℝ) ^ (d - 1) →
        let retR := extBox \ HR
        let retC := extBox \ HC
        let k := retR.card
        ∀ (eR : Fin k ≃ {x // x ∈ retR}) (eC : Fin k ≃ {x // x ∈ retC}),
          let D_ext := ((twistedPeriodicMatrix H E m' u α).submatrix
            (fun i => (eR i).1) (fun j => (eC j).1)).det
          D_ext ≠ 0 →
          Real.log ‖D_ext‖ ≤
            (((m' ^ d - (coreCells P w L).card : ℕ) : ℝ)) * ronkinReal H E u +
              C_vol_ext * (L : ℝ) ^ (d - 1) * (U + Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ))) :
    let F_L : ℝ := C_cut * (L : ℝ) ^ (d - 1) * (U + Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ))
    ∃ I : AllowedCoreMinor P (symbolRange H) w L b,
      0 < minorDetNorm H E I u ∧
      ((coreCells P w L).card : ℝ) * ronkinReal H E u - F_L ≤
        Real.log (minorDetNorm H E I u) := by
  intro F_L
  let r0 : ℕ := symbolRange H
  let C1 : ℝ := (b : ℝ) * C_strip
  let K_deg : ℕ := H.support.card * b + 1
  have hK_deg_ge1 : 1 ≤ K_deg := Nat.le_add_left 1 _
  have hM_H_ge1 : 1 ≤ symbolEntryBound H := one_le_symbolEntryBound H
  have hC1_nn : 0 ≤ C1 := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hC_strip_pos)
  let C_edge : ℝ :=
    2 * C1 * (Real.log (K_deg : ℝ) + Real.log (symbolEntryBound H) + (d : ℝ) * (r0 : ℝ))
  have hU_le_prod : U ≤ (U + Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ)) := by
    have h1 : U ≤ U + Real.log (2 * (L : ℝ)) := by linarith
    calc U = U * 1 := (mul_one U).symm
      _ ≤ (U + Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ)) :=
        mul_le_mul h1 hlog_ge1 zero_le_one (by linarith)
  have hprod_nonneg : 0 ≤ (L : ℝ) ^ (d - 1) * (U + Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ)) :=
    mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (by linarith)) (by linarith)
  let emb : (Fin d → ℤ) → (Fin d → Fin m') := fun x j =>
    ⟨((x j + shift j).toNat) % m', Nat.mod_lt _ hm'_pos⟩
  let inBox : Finset ((Fin d → Fin m') × Fin b) := ((coreCells P w L).image emb) ×ˢ Finset.univ
  let extBox : Finset ((Fin d → Fin m') × Fin b) := Finset.univ \ inBox
  let stripBox : Finset ((Fin d → Fin m') × Fin b) :=
    ((holeStrip P r0 w L).image emb) ×ˢ Finset.univ
  let T := twistedPeriodicMatrix H E m' u α
  have hemb_val : ∀ x ∈ coreCells P w L, ∀ j : Fin d,
      ((emb x j : ℕ) : ℤ) = x j + shift j := by
    intro x hx j
    have hm := hmargin x hx j
    have hlt : (x j + shift j).toNat < m' := by omega
    simp only [emb, Nat.mod_eq_of_lt hlt]
    omega
  have hemb_inj : Set.InjOn emb (coreCells P w L) := by
    intro x hx y hy hxy
    funext j
    have hj : ((emb x j : ℕ) : ℤ) = ((emb y j : ℕ) : ℤ) := by rw [hxy]
    rw [hemb_val x hx j, hemb_val y hy j] at hj
    omega
  have hcore_le_m : (coreCells P w L).card ≤ m' ^ d := by
    calc (coreCells P w L).card
        = ((coreCells P w L).image emb).card := (Finset.card_image_of_injOn hemb_inj).symm
      _ ≤ (Finset.univ : Finset (Fin d → Fin m')).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = m' ^ d := by simp
  have hstrip_card : stripBox.card ≤ (holeStrip P r0 w L).card * b := by
    calc stripBox.card = ((holeStrip P r0 w L).image emb).card * b := by simp [stripBox]
      _ ≤ (holeStrip P r0 w L).card * b :=
          Nat.mul_le_mul_right b Finset.card_image_le
  have hstrip_card_real : (stripBox.card : ℝ) ≤ C1 * (L : ℝ) ^ (d - 1) := by
    calc (stripBox.card : ℝ)
        ≤ ((holeStrip P r0 w L).card : ℝ) * (b : ℝ) := by exact_mod_cast hstrip_card
      _ = (b : ℝ) * ((holeStrip P r0 w L).card : ℝ) := mul_comm _ _
      _ ≤ (b : ℝ) * (C_strip * (L : ℝ) ^ (d - 1)) :=
          mul_le_mul_of_nonneg_left hstrip_bound (Nat.cast_nonneg _)
      _ = C1 * (L : ℝ) ^ (d - 1) := by ring
  obtain ⟨σ0, ⟨hcard_in, hcard_ext, hcard_in_ext, hcard_ext_in⟩, hcut_bound⟩ :=
    exists_large_cut_perm H E P w L m' shift hm'_pos hmargin u α hdet_ne
  let retR_in : Finset ((Fin d → Fin m') × Fin b) := inBox.filter (fun p => σ0 p ∈ inBox)
  let retC_in : Finset ((Fin d → Fin m') × Fin b) := inBox.filter (fun q => σ0.symm q ∈ inBox)
  let HR_in : Finset ((Fin d → Fin m') × Fin b) := inBox \ retR_in
  let HC_in : Finset ((Fin d → Fin m') × Fin b) := inBox \ retC_in
  let retR_ext : Finset ((Fin d → Fin m') × Fin b) := extBox.filter (fun p => σ0 p ∈ extBox)
  let retC_ext : Finset ((Fin d → Fin m') × Fin b) := extBox.filter (fun q => σ0.symm q ∈ extBox)
  let HR_ext : Finset ((Fin d → Fin m') × Fin b) := extBox \ retR_ext
  let HC_ext : Finset ((Fin d → Fin m') × Fin b) := extBox \ retC_ext
  change HR_in.card = HC_in.card at hcard_in
  change HR_ext.card = HC_ext.card at hcard_ext
  change HR_in.card = HC_ext.card at hcard_in_ext
  change HR_ext.card = HC_in.card at hcard_ext_in
  have hret_in_card : retR_in.card = retC_in.card := by
    have h1 : retR_in ⊆ inBox := Finset.filter_subset _ _
    have h2 : retC_in ⊆ inBox := Finset.filter_subset _ _
    have hs1 : HR_in.card = inBox.card - retR_in.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.2 h1]
    have hs2 : HC_in.card = inBox.card - retC_in.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.2 h2]
    have hl1 : retR_in.card ≤ inBox.card := Finset.card_le_card h1
    have hl2 : retC_in.card ≤ inBox.card := Finset.card_le_card h2
    omega
  have hret_ext_card : retR_ext.card = retC_ext.card := by
    have h1 : retR_ext ⊆ extBox := Finset.filter_subset _ _
    have h2 : retC_ext ⊆ extBox := Finset.filter_subset _ _
    have hs1 : HR_ext.card = extBox.card - retR_ext.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.2 h1]
    have hs2 : HC_ext.card = extBox.card - retC_ext.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.2 h2]
    have hl1 : retR_ext.card ≤ extBox.card := Finset.card_le_card h1
    have hl2 : retC_ext.card ≤ extBox.card := Finset.card_le_card h2
    omega
  let eR_in : Fin retR_in.card ≃ {x // x ∈ retR_in} :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let eC_in : Fin retR_in.card ≃ {x // x ∈ retC_in} :=
    (Fintype.equivFinOfCardEq (by simp [hret_in_card])).symm
  let eR_ext : Fin retR_ext.card ≃ {x // x ∈ retR_ext} :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let eC_ext : Fin retR_ext.card ≃ {x // x ∈ retC_ext} :=
    (Fintype.equivFinOfCardEq (by simp [hret_ext_card])).symm
  obtain ⟨hfiber_pos, hdet_le_max⟩ :=
    hcut_bound retR_in.card retR_ext.card eR_in eC_in eR_ext eC_ext
  let D_in := (T.submatrix (fun i => (eR_in i).1) (fun j => (eC_in j).1)).det
  let D_ext := (T.submatrix (fun i => (eR_ext i).1) (fun j => (eC_ext j).1)).det
  change 0 < (∏ p ∈ HR_in, ‖T p (σ0 p)‖) * (∏ p ∈ HR_ext, ‖T p (σ0 p)‖) * ‖D_in‖ * ‖D_ext‖ at hfiber_pos
  change ‖T.det‖ ≤ (K_deg : ℝ) ^ (2 * stripBox.card) *
    ((∏ p ∈ HR_in, ‖T p (σ0 p)‖) * (∏ p ∈ HR_ext, ‖T p (σ0 p)‖) * ‖D_in‖ * ‖D_ext‖) at hdet_le_max
  have hD_in_pos : 0 < ‖D_in‖ := by
    by_contra hle; push Not at hle
    have h0 : ‖D_in‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0, mul_zero, zero_mul] at hfiber_pos
    exact lt_irrefl _ hfiber_pos
  have hD_ext_pos : 0 < ‖D_ext‖ := by
    by_contra hle; push Not at hle
    have h0 : ‖D_ext‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0, mul_zero] at hfiber_pos
    exact lt_irrefl _ hfiber_pos
  have hD_ext_ne : D_ext ≠ 0 := norm_pos_iff.1 hD_ext_pos
  -- Every cross-cut edge of σ0 is nonzero
  have hHR_in_ne : ∀ p ∈ HR_in, T p (σ0 p) ≠ 0 := by
    intro p hp h0
    have hp0 : (∏ p' ∈ HR_in, ‖T p' (σ0 p')‖) = 0 :=
      Finset.prod_eq_zero hp (by rw [h0, norm_zero])
    rw [hp0, zero_mul, zero_mul, zero_mul] at hfiber_pos
    exact lt_irrefl _ hfiber_pos
  have hHR_ext_ne : ∀ p ∈ HR_ext, T p (σ0 p) ≠ 0 := by
    intro p hp h0
    have hp0 : (∏ p' ∈ HR_ext, ‖T p' (σ0 p')‖) = 0 :=
      Finset.prod_eq_zero hp (by rw [h0, norm_zero])
    rw [hp0, mul_zero, zero_mul, zero_mul] at hfiber_pos
    exact lt_irrefl _ hfiber_pos
  have hHR_in_strip : HR_in ⊆ stripBox := by
    intro p hp
    have hp_in : p ∈ inBox := (Finset.mem_sdiff.1 hp).1
    have hsp_ext : σ0 p ∈ extBox := by
      have hnot : σ0 p ∉ inBox := by
        intro h; exact (Finset.mem_sdiff.1 hp).2 (Finset.mem_filter.2 ⟨hp_in, h⟩)
      exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hnot⟩
    exact (twistedPeriodicMatrix_crosscut_out H E shift hm'_pos hmargin u α hp_in hsp_ext
      (hHR_in_ne p hp)).1
  have hHC_in_strip : HC_in ⊆ stripBox := by
    intro q hq
    have hq_in : q ∈ inBox := (Finset.mem_sdiff.1 hq).1
    have hsq_ext : σ0.symm q ∈ extBox := by
      have hnot : σ0.symm q ∉ inBox := by
        intro h; exact (Finset.mem_sdiff.1 hq).2 (Finset.mem_filter.2 ⟨hq_in, h⟩)
      exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hnot⟩
    have hsq_HR_ext : σ0.symm q ∈ HR_ext := by
      refine Finset.mem_sdiff.2 ⟨hsq_ext, fun h => ?_⟩
      have : σ0 (σ0.symm q) ∈ extBox := (Finset.mem_filter.1 h).2
      simp only [Equiv.apply_symm_apply] at this
      exact (Finset.mem_sdiff.1 this).2 hq_in
    have hne : T (σ0.symm q) q ≠ 0 := by
      simpa using hHR_ext_ne (σ0.symm q) hsq_HR_ext
    exact (twistedPeriodicMatrix_crosscut_in H E shift hm'_pos hmargin u α hsq_ext hq_in hne).1
  -- Pull HR_in, HC_in back along embOrb to construct I
  let embOrb : Orbital (coreCells P w L) b → (Fin d → Fin m') × Fin b :=
    fun orb => (emb orb.1.1, orb.2)
  have hembOrb_inj : Function.Injective embOrb := by
    intro a c h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext (Subtype.ext (hemb_inj a.1.2 c.1.2 h1)) h2
  have hembOrb_mem : ∀ orb, embOrb orb ∈ inBox := by
    intro orb
    exact Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨orb.1.1, orb.1.2, rfl⟩, Finset.mem_univ _⟩
  have hembOrb_surj : ∀ p ∈ inBox, ∃ orb : Orbital (coreCells P w L) b, embOrb orb = p := by
    intro p hp
    rcases Finset.mem_image.1 (Finset.mem_product.1 hp).1 with ⟨x, hx, hxemb⟩
    exact ⟨(⟨x, hx⟩, p.2), Prod.ext hxemb rfl⟩
  let I_HR : Finset (Orbital (coreCells P w L) b) :=
    Finset.univ.filter (fun orb => embOrb orb ∈ HR_in)
  let I_HC : Finset (Orbital (coreCells P w L) b) :=
    Finset.univ.filter (fun orb => embOrb orb ∈ HC_in)
  have hI_HR_img : I_HR.image embOrb = HR_in := by
    ext p
    simp only [Finset.mem_image, I_HR, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨orb, horb, rfl⟩; exact horb
    · intro hp
      rcases hembOrb_surj p (Finset.mem_sdiff.1 hp).1 with ⟨orb, rfl⟩
      exact ⟨orb, hp, rfl⟩
  have hI_HC_img : I_HC.image embOrb = HC_in := by
    ext p
    simp only [Finset.mem_image, I_HC, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨orb, horb, rfl⟩; exact horb
    · intro hp
      rcases hembOrb_surj p (Finset.mem_sdiff.1 hp).1 with ⟨orb, rfl⟩
      exact ⟨orb, hp, rfl⟩
  have hI_card : I_HR.card = I_HC.card := by
    rw [← Finset.card_image_of_injective I_HR hembOrb_inj, hI_HR_img,
      ← Finset.card_image_of_injective I_HC hembOrb_inj, hI_HC_img, hcard_in]
  have hI_HR_strip : ∀ orb ∈ I_HR, orb.1.1 ∈ holeStrip P r0 w L := by
    intro orb horb
    have hmem : embOrb orb ∈ stripBox := hHR_in_strip (Finset.mem_filter.1 horb).2
    rcases Finset.mem_image.1 (Finset.mem_product.1 hmem).1 with ⟨y, hy, hyemb⟩
    have hyeq : y = orb.1.1 := hemb_inj (Finset.mem_filter.1 hy).1 orb.1.2 hyemb
    exact hyeq ▸ hy
  have hI_HC_strip : ∀ orb ∈ I_HC, orb.1.1 ∈ holeStrip P r0 w L := by
    intro orb horb
    have hmem : embOrb orb ∈ stripBox := hHC_in_strip (Finset.mem_filter.1 horb).2
    rcases Finset.mem_image.1 (Finset.mem_product.1 hmem).1 with ⟨y, hy, hyemb⟩
    have hyeq : y = orb.1.1 := hemb_inj (Finset.mem_filter.1 hy).1 orb.1.2 hyemb
    exact hyeq ▸ hy
  let I : AllowedCoreMinor P r0 w L b := ⟨I_HR, I_HC, hI_HR_strip, hI_HC_strip, hI_card⟩
  -- Identify ‖D_in‖ with minorDetNorm H E I u
  have hD_in_eq_minor : ‖D_in‖ = minorDetNorm H E I u := by
    have hretR_img : (Finset.univ \ I.HR).image embOrb = retR_in := by
      ext p
      simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and, I, I_HR,
        Finset.mem_filter]
      constructor
      · rintro ⟨orb, hnot, rfl⟩
        have hp_in : embOrb orb ∈ inBox := hembOrb_mem orb
        by_contra hnotret
        exact hnot (Finset.mem_sdiff.2 ⟨hp_in, hnotret⟩)
      · intro hp
        rcases hembOrb_surj p (Finset.mem_filter.1 hp).1 with ⟨orb, rfl⟩
        exact ⟨orb, fun h => (Finset.mem_sdiff.1 h).2 hp, rfl⟩
    have hretC_img : (Finset.univ \ I.HC).image embOrb = retC_in := by
      ext p
      simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and, I, I_HC,
        Finset.mem_filter]
      constructor
      · rintro ⟨orb, hnot, rfl⟩
        have hp_in : embOrb orb ∈ inBox := hembOrb_mem orb
        by_contra hnotret
        exact hnot (Finset.mem_sdiff.2 ⟨hp_in, hnotret⟩)
      · intro hp
        rcases hembOrb_surj p (Finset.mem_filter.1 hp).1 with ⟨orb, rfl⟩
        exact ⟨orb, fun h => (Finset.mem_sdiff.1 h).2 hp, rfl⟩
    let eqR : {x // x ∈ Finset.univ \ I.HR} ≃ {x // x ∈ retR_in} :=
      Equiv.ofBijective
        (fun orb : {x // x ∈ Finset.univ \ I.HR} =>
          ⟨embOrb orb.1, hretR_img ▸ Finset.mem_image_of_mem embOrb orb.2⟩)
        ⟨fun a c h => Subtype.ext (hembOrb_inj (congrArg Subtype.val h)),
         fun p => by
          have hp : p.1 ∈ (Finset.univ \ I.HR).image embOrb := by rw [hretR_img]; exact p.2
          rcases Finset.mem_image.1 hp with ⟨orb, horb, horbeq⟩
          exact ⟨⟨orb, horb⟩, Subtype.ext horbeq⟩⟩
    let eqC : {x // x ∈ Finset.univ \ I.HC} ≃ {x // x ∈ retC_in} :=
      Equiv.ofBijective
        (fun orb : {x // x ∈ Finset.univ \ I.HC} =>
          ⟨embOrb orb.1, hretC_img ▸ Finset.mem_image_of_mem embOrb orb.2⟩)
        ⟨fun a c h => Subtype.ext (hembOrb_inj (congrArg Subtype.val h)),
         fun p => by
          have hp : p.1 ∈ (Finset.univ \ I.HC).image embOrb := by rw [hretC_img]; exact p.2
          rcases Finset.mem_image.1 hp with ⟨orb, horb, horbeq⟩
          exact ⟨⟨orb, horb⟩, Subtype.ext horbeq⟩⟩
    rw [minorDetNorm_eq_of_equiv H E I u (eR_in.trans eqR.symm) (eC_in.trans eqC.symm)]
    apply congrArg norm
    apply congrArg Matrix.det
    ext i j
    simp only [Matrix.submatrix_apply, subTiltMatrix, Matrix.of_apply, Equiv.trans_apply]
    have h1 : (eR_in i).1 = embOrb ((eqR.symm (eR_in i)).1) := by
      have h := eqR.apply_symm_apply (eR_in i)
      exact (congrArg Subtype.val h).symm
    have h2 : (eC_in j).1 = embOrb ((eqC.symm (eC_in j)).1) := by
      have h := eqC.apply_symm_apply (eC_in j)
      exact (congrArg Subtype.val h).symm
    rw [h1, h2]
    exact twistedPeriodicMatrix_inBox_eq_subTilt H E shift hm'_pos hmargin u α
      (eqR.symm (eR_in i)).1 (eqC.symm (eC_in j)).1
  -- Apply exterior bound
  have hHR_ext_le : (HR_ext.card : ℝ) ≤ C1 * (L : ℝ) ^ (d - 1) := by
    have hle : HR_ext.card ≤ stripBox.card := by
      rw [hcard_ext_in]; exact Finset.card_le_card hHC_in_strip
    exact le_trans (by exact_mod_cast hle) hstrip_card_real
  have hretR_ext_eq : extBox \ HR_ext = retR_ext :=
    Finset.sdiff_sdiff_eq_self (Finset.filter_subset _ _)
  have hretC_ext_eq : extBox \ HC_ext = retC_ext :=
    Finset.sdiff_sdiff_eq_self (Finset.filter_subset _ _)
  have hD_ext_bound :
      Real.log ‖D_ext‖ ≤
        (((m' ^ d - (coreCells P w L).card : ℕ) : ℝ)) * ronkinReal H E u +
          C_vol_ext * (L : ℝ) ^ (d - 1) * (U + Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ)) := by
    have hcard_ext_eq : (extBox \ HR_ext).card = retR_ext.card :=
      congrArg Finset.card hretR_ext_eq
    let ec : Fin (extBox \ HR_ext).card ≃ Fin retR_ext.card :=
      Equiv.cast (congrArg Fin hcard_ext_eq)
    let eR_ext' : Fin (extBox \ HR_ext).card ≃ {x // x ∈ extBox \ HR_ext} :=
      ec.trans (eR_ext.trans (Equiv.subtypeEquivRight (fun x => by rw [hretR_ext_eq])))
    let eC_ext' : Fin (extBox \ HR_ext).card ≃ {x // x ∈ extBox \ HC_ext} :=
      ec.trans (eC_ext.trans (Equiv.subtypeEquivRight (fun x => by rw [hretC_ext_eq])))
    have hD_ext_eq :
        ((T.submatrix (fun i => (eR_ext' i).1) (fun j => (eC_ext' j).1)).det) = D_ext := by
      rw [← Matrix.det_reindex_self ec]
      apply congrArg Matrix.det
      ext i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, eR_ext', eC_ext',
        Equiv.trans_apply, Equiv.subtypeEquivRight_apply, Equiv.apply_symm_apply]
    have hres := hext_bound HR_ext HC_ext Finset.sdiff_subset Finset.sdiff_subset
      hcard_ext hHR_ext_le eR_ext' eC_ext' (by rw [hD_ext_eq]; exact hD_ext_ne)
    rw [hD_ext_eq] at hres
    exact hres
  -- Bound the product of cross-cut edge norms
  let E_bnd : ℝ := symbolEntryBound H * Real.exp ((d : ℝ) * (r0 : ℝ) * U)
  have hE_bnd_ge1 : 1 ≤ E_bnd := by
    have hexp1 : 1 ≤ Real.exp ((d : ℝ) * (r0 : ℝ) * U) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith))
    calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
      _ ≤ symbolEntryBound H * Real.exp ((d : ℝ) * (r0 : ℝ) * U) :=
        mul_le_mul hM_H_ge1 hexp1 zero_le_one (by linarith)
  have hE_bnd_nn : 0 ≤ E_bnd := le_trans zero_le_one hE_bnd_ge1
  have hprod_HR_in : (∏ p ∈ HR_in, ‖T p (σ0 p)‖) ≤ E_bnd ^ stripBox.card := by
    calc (∏ p ∈ HR_in, ‖T p (σ0 p)‖)
        ≤ E_bnd ^ HR_in.card := by
          refine prod_norm_le_pow HR_in (fun p => T p (σ0 p)) E_bnd hE_bnd_nn fun p hp => ?_
          have hpq : p ≠ σ0 p := by
            intro h
            have hp_in : p ∈ inBox := (Finset.mem_sdiff.1 hp).1
            exact (Finset.mem_sdiff.1 hp).2 (Finset.mem_filter.2 ⟨hp_in, h ▸ hp_in⟩)
          exact twistedPeriodicMatrix_entry_norm_le H E m' u α U hu hpq
      _ ≤ E_bnd ^ stripBox.card := pow_le_pow_right₀ hE_bnd_ge1 (Finset.card_le_card hHR_in_strip)
  have hprod_HR_ext : (∏ p ∈ HR_ext, ‖T p (σ0 p)‖) ≤ E_bnd ^ stripBox.card := by
    calc (∏ p ∈ HR_ext, ‖T p (σ0 p)‖)
        ≤ E_bnd ^ HR_ext.card := by
          refine prod_norm_le_pow HR_ext (fun p => T p (σ0 p)) E_bnd hE_bnd_nn fun p hp => ?_
          have hpq : p ≠ σ0 p := by
            intro h
            have hp_ext : p ∈ extBox := (Finset.mem_sdiff.1 hp).1
            exact (Finset.mem_sdiff.1 hp).2 (Finset.mem_filter.2 ⟨hp_ext, h ▸ hp_ext⟩)
          exact twistedPeriodicMatrix_entry_norm_le H E m' u α U hu hpq
      _ ≤ E_bnd ^ stripBox.card := by
          refine pow_le_pow_right₀ hE_bnd_ge1 ?_
          rw [hcard_ext_in]
          exact Finset.card_le_card hHC_in_strip
  have hdet_upper :
      ‖T.det‖ ≤ ((K_deg : ℝ) ^ (2 * stripBox.card)) * (E_bnd ^ (2 * stripBox.card)) *
        ‖D_in‖ * ‖D_ext‖ := by
    calc ‖T.det‖
        ≤ (K_deg : ℝ) ^ (2 * stripBox.card) *
          ((∏ p ∈ HR_in, ‖T p (σ0 p)‖) * (∏ p ∈ HR_ext, ‖T p (σ0 p)‖) *
            ‖D_in‖ * ‖D_ext‖) := hdet_le_max
      _ ≤ (K_deg : ℝ) ^ (2 * stripBox.card) *
          (E_bnd ^ stripBox.card * E_bnd ^ stripBox.card * ‖D_in‖ * ‖D_ext‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Nat.cast_nonneg _) _)
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact mul_le_mul hprod_HR_in hprod_HR_ext (Finset.prod_nonneg fun _ _ => norm_nonneg _)
            (pow_nonneg hE_bnd_nn _)
      _ = ((K_deg : ℝ) ^ (2 * stripBox.card)) * (E_bnd ^ (2 * stripBox.card)) *
          ‖D_in‖ * ‖D_ext‖ := by
          rw [← pow_add, ← two_mul]; ring
  have hK_pos : (0 : ℝ) < (K_deg : ℝ) := Nat.cast_pos.2 (by omega)
  have hE_pos : 0 < E_bnd := lt_of_lt_of_le zero_lt_one hE_bnd_ge1
  have hKpow_ne : (K_deg : ℝ) ^ (2 * stripBox.card) ≠ 0 := ne_of_gt (pow_pos hK_pos _)
  have hEpow_ne : E_bnd ^ (2 * stripBox.card) ≠ 0 := ne_of_gt (pow_pos hE_pos _)
  have hlog_det_upper :
      Real.log ‖T.det‖ ≤
        2 * (stripBox.card : ℝ) * (Real.log (K_deg : ℝ) + Real.log (symbolEntryBound H) +
          (d : ℝ) * (r0 : ℝ) * U) + Real.log ‖D_in‖ + Real.log ‖D_ext‖ := by
    have hlog_le := Real.log_le_log (norm_pos_iff.2 hdet_ne) hdet_upper
    have hrhs :
        Real.log (((K_deg : ℝ) ^ (2 * stripBox.card)) * (E_bnd ^ (2 * stripBox.card)) *
          ‖D_in‖ * ‖D_ext‖) =
        2 * (stripBox.card : ℝ) * (Real.log (K_deg : ℝ) + Real.log (symbolEntryBound H) +
          (d : ℝ) * (r0 : ℝ) * U) + Real.log ‖D_in‖ + Real.log ‖D_ext‖ := by
      rw [Real.log_mul (mul_ne_zero (mul_ne_zero hKpow_ne hEpow_ne) (ne_of_gt hD_in_pos)) (ne_of_gt hD_ext_pos),
        Real.log_mul (mul_ne_zero hKpow_ne hEpow_ne) (ne_of_gt hD_in_pos),
        Real.log_mul hKpow_ne hEpow_ne,
        Real.log_pow, Real.log_pow,
        show Real.log E_bnd = Real.log (symbolEntryBound H) + (d : ℝ) * (r0 : ℝ) * U by
          rw [Real.log_mul (by linarith) (ne_of_gt (Real.exp_pos _)), Real.log_exp]]
      push_cast
      ring
    linarith
  have hlogK_nn : 0 ≤ Real.log (K_deg : ℝ) := Real.log_nonneg (by exact_mod_cast hK_deg_ge1)
  have hlogM_nn : 0 ≤ Real.log (symbolEntryBound H) := Real.log_nonneg hM_H_ge1
  have hcross_err :
      2 * (stripBox.card : ℝ) * (Real.log (K_deg : ℝ) + Real.log (symbolEntryBound H) +
        (d : ℝ) * (r0 : ℝ) * U) ≤
      C_edge * (L : ℝ) ^ (d - 1) * (U + Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ)) := by
    have hlog_sum_nn : 0 ≤ Real.log (K_deg : ℝ) + Real.log (symbolEntryBound H) := add_nonneg hlogK_nn hlogM_nn
    have h1 : Real.log (K_deg : ℝ) + Real.log (symbolEntryBound H) + (d : ℝ) * (r0 : ℝ) * U ≤
        (Real.log (K_deg : ℝ) + Real.log (symbolEntryBound H) + (d : ℝ) * (r0 : ℝ)) * U := by
      have hmul : Real.log (K_deg : ℝ) + Real.log (symbolEntryBound H) ≤
          (Real.log (K_deg : ℝ) + Real.log (symbolEntryBound H)) * U := by
        simpa using mul_le_mul_of_nonneg_left hU hlog_sum_nn
      linarith
    have h2 : 0 ≤ Real.log (K_deg : ℝ) + Real.log (symbolEntryBound H) + (d : ℝ) * (r0 : ℝ) :=
      add_nonneg hlog_sum_nn (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have h3 : 0 ≤ Real.log (K_deg : ℝ) + Real.log (symbolEntryBound H) + (d : ℝ) * (r0 : ℝ) * U :=
      add_nonneg hlog_sum_nn (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith))
    have hC_edge_nn : 0 ≤ C_edge := mul_nonneg (mul_nonneg (by norm_num) hC1_nn) h2
    calc 2 * (stripBox.card : ℝ) * (Real.log (K_deg : ℝ) + Real.log (symbolEntryBound H) +
          (d : ℝ) * (r0 : ℝ) * U)
        ≤ 2 * (C1 * (L : ℝ) ^ (d - 1)) *
          ((Real.log (K_deg : ℝ) + Real.log (symbolEntryBound H) + (d : ℝ) * (r0 : ℝ)) * U) :=
          mul_le_mul (by linarith) h1 h3 (mul_nonneg (by norm_num) (mul_nonneg hC1_nn (pow_nonneg (Nat.cast_nonneg _) _)))
      _ = C_edge * (L : ℝ) ^ (d - 1) * U := by simp only [C_edge]; ring
      _ ≤ C_edge * (L : ℝ) ^ (d - 1) * ((U + Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ))) :=
          mul_le_mul_of_nonneg_left hU_le_prod (mul_nonneg hC_edge_nn (pow_nonneg (Nat.cast_nonneg _) _))
      _ = C_edge * (L : ℝ) ^ (d - 1) * (U + Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ)) := by
          ring
  have hcast_sub : (((m' ^ d - (coreCells P w L).card : ℕ) : ℝ)) =
      (m' : ℝ) ^ d - ((coreCells P w L).card : ℝ) := by
    rw [Nat.cast_sub hcore_le_m, Nat.cast_pow]
  rw [hcast_sub] at hD_ext_bound
  have hC_sum_le : (C_edge + C_vol_ext) * (L : ℝ) ^ (d - 1) * (U + Real.log (2 * (L : ℝ))) *
      Real.log (2 * (L : ℝ)) ≤ F_L := by
    simp only [F_L]
    have hle : C_edge + C_vol_ext ≤ C_cut := hC_cut_ge
    calc (C_edge + C_vol_ext) * (L : ℝ) ^ (d - 1) * (U + Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ))
        = (C_edge + C_vol_ext) * ((L : ℝ) ^ (d - 1) * (U + Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ))) := by ring
      _ ≤ C_cut * ((L : ℝ) ^ (d - 1) * (U + Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ))) :=
        mul_le_mul_of_nonneg_right hle hprod_nonneg
      _ = C_cut * (L : ℝ) ^ (d - 1) * (U + Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ)) := by ring
  refine ⟨I, ?_, ?_⟩
  · rw [← hD_in_eq_minor]
    exact hD_in_pos
  · rw [← hD_in_eq_minor]
    linarith

private lemma lemma_3_1_part2 {d b : ℕ} (H : Symbol d b) (E : ℂ)
    (P : RadialProfile d) (w : ℕ → ℝ) (C2 L : ℕ)
    (C_strip C_vol_loc C_cut U : ℝ)
    (hstrip_bound : ((holeStrip P (symbolRange H) w L).card : ℝ) ≤ C_strip * (L : ℝ) ^ (d - 1))
    (hlog_ge1 : 1 ≤ Real.log (2 * (L : ℝ)))
    (hU : 1 ≤ U) (u : Fin d → ℝ)
    (hC_cut_ge : C_vol_loc ≤ C_cut)
    (hlocal_vol :
      ∀ (G : PiecewiseAffineCut d), G.numPlanes ≤ C2 →
      ∀ (HR HC : Finset (Orbital (coreCells P w L) b)),
        HR.card = HC.card →
        (HR.card : ℝ) ≤ ((b : ℝ) * C_strip) * (L : ℝ) ^ (d - 1) →
        let retR : Finset (Orbital (coreCells P w L) b) := Finset.univ \ HR
        let retC : Finset (Orbital (coreCells P w L) b) := Finset.univ \ HC
        let k := retR.card
        ∀ (eR : Fin k ≃ {x // x ∈ retR}) (eC : Fin k ≃ {x // x ∈ retC}),
          let tiltFn : Orbital (coreCells P w L) b → ℝ :=
            fun orb => euclidDot u (siteToReal orb.1.1) + G.g (siteToReal orb.1.1)
          let A_mat := cleanMatrix H (coreCells P w L) - E • (1 : Matrix _ _ ℂ)
          let D := (subTiltMatrix tiltFn A_mat (fun i => (eR i).1) (fun j => (eC j).1)).det
          D ≠ 0 →
          Real.log ‖D‖ ≤
            (∑ x ∈ coreCells P w L, ronkinReal H E (u + G.grad (siteToReal x))) +
              C_vol_loc * (L : ℝ) ^ (d - 1) * (U + Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ)))
    (I : AllowedCoreMinor P (symbolRange H) w L b)
    (hI_pos : 0 < minorDetNorm H E I u)
    (hI_lower :
      ((coreCells P w L).card : ℝ) * ronkinReal H E u -
        C_cut * (L : ℝ) ^ (d - 1) * (U + Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ)) ≤
      Real.log (minorDetNorm H E I u)) :
    let F_L : ℝ := C_cut * (L : ℝ) ^ (d - 1) * (U + Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ))
    Real.log (minorDetNorm H E I u) =
      Real.log (minorDetNorm H E I 0) + euclidDot u (minorDipole I) ∧
    ∀ G : PiecewiseAffineCut d, G.numPlanes ≤ C2 →
      ∑ x ∈ coreCells P w L, G.g (siteToReal x) * minorCharge I x ≤
        (∑ x ∈ coreCells P w L,
          (ronkinReal H E (u + G.grad (siteToReal x)) - ronkinReal H E u)) + 2 * F_L := by
  intro F_L
  have hprod_nonneg : 0 ≤ (L : ℝ) ^ (d - 1) * (U + Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ)) := by
    positivity
  let retR : Finset (Orbital (coreCells P w L) b) := Finset.univ \ I.HR
  let retC : Finset (Orbital (coreCells P w L) b) := Finset.univ \ I.HC
  let eR : Fin retR.card ≃ {x // x ∈ retR} := (Fintype.equivFinOfCardEq (by simp)).symm
  let eC : Fin retR.card ≃ {x // x ∈ retC} :=
    (Fintype.equivFinOfCardEq (by
      have h1 : retR.card = retC.card := by
        simp [retR, retC, Finset.card_sdiff, I.hcard]
      simp [h1])).symm
  let A_mat := cleanMatrix H (coreCells P w L) - E • (1 : Matrix _ _ ℂ)
  let r : Fin retR.card → Orbital (coreCells P w L) b := fun i => (eR i).1
  let col : Fin retR.card → Orbital (coreCells P w L) b := fun j => (eC j).1
  have hsum_rc : ∀ (f : (Fin d → ℤ) → ℝ),
      (∑ i : Fin retR.card, f (r i).1.1) - (∑ j : Fin retR.card, f (col j).1.1) =
        ∑ x ∈ coreCells P w L, f x * minorCharge I x := by
    intro f
    have h1 : ∑ i : Fin retR.card, f (r i).1.1 = ∑ orb ∈ retR, f orb.1.1 := by
      rw [← Finset.sum_coe_sort retR (fun orb => f orb.1.1)]
      exact Fintype.sum_equiv eR _ _ (fun _ => rfl)
    have h2 : ∑ j : Fin retR.card, f (col j).1.1 = ∑ orb ∈ retC, f orb.1.1 := by
      rw [← Finset.sum_coe_sort retC (fun orb => f orb.1.1)]
      exact Fintype.sum_equiv eC _ _ (fun _ => rfl)
    rw [h1, h2]
    exact sum_retR_sub_sum_retC_eq_sum_charge I f
  have hsub0 :
      subTiltMatrix (fun orb : Orbital (coreCells P w L) b => euclidDot (0 : Fin d → ℝ) (siteToReal orb.1.1))
        A_mat r col = A_mat.submatrix r col := by
    ext i j
    simp [subTiltMatrix, euclidDot, Matrix.submatrix_apply]
  have hminor0 : minorDetNorm H E I 0 = ‖(A_mat.submatrix r col).det‖ := by
    unfold minorDetNorm
    dsimp only
    rw [hsub0]
  have hminoru : minorDetNorm H E I u =
      ‖(subTiltMatrix (fun orb : Orbital (coreCells P w L) b => euclidDot u (siteToReal orb.1.1))
        A_mat r col).det‖ := rfl
  have hA_det_ne : (A_mat.submatrix r col).det ≠ 0 := by
    intro h0
    have hdetu := tilted_minor_similarity_and_slope_identity.{0, 0, 0}.1
      (fun orb : Orbital (coreCells P w L) b => euclidDot u (siteToReal orb.1.1)) A_mat r col
    rw [h0, mul_zero] at hdetu
    rw [hminoru, hdetu, norm_zero] at hI_pos
    exact lt_irrefl _ hI_pos
  have htilt_id :
      Real.log (minorDetNorm H E I u) =
        Real.log (minorDetNorm H E I 0) + euclidDot u (minorDipole I) := by
    rw [hminoru, hminor0]
    rw [tilted_minor_similarity_and_slope_identity.{0, 0, 0}.2.2
      (fun orb : Orbital (coreCells P w L) b => euclidDot u (siteToReal orb.1.1))
      A_mat r col hA_det_ne]
    rw [hsum_rc (fun x => euclidDot u (siteToReal x)), sum_euclidDot_mul_charge_eq_dipole I u]
  refine ⟨htilt_id, ?_⟩
  intro G hG
  let tilt_uG : Orbital (coreCells P w L) b → ℝ :=
    fun orb => euclidDot u (siteToReal orb.1.1) + G.g (siteToReal orb.1.1)
  let D_uG := (subTiltMatrix tilt_uG A_mat r col).det
  have hD_uG_ne : D_uG ≠ 0 := by
    dsimp only [D_uG]
    rw [tilted_minor_similarity_and_slope_identity.{0, 0, 0}.1 tilt_uG A_mat r col]
    exact mul_ne_zero (Complex.exp_ne_zero _) hA_det_ne
  have hlog_uG_eq :
      Real.log ‖D_uG‖ =
        Real.log (minorDetNorm H E I u) +
          ∑ x ∈ coreCells P w L, G.g (siteToReal x) * minorCharge I x := by
    dsimp only [D_uG]
    rw [tilted_minor_similarity_and_slope_identity.{0, 0, 0}.2.2 tilt_uG A_mat r col hA_det_ne,
      htilt_id, hminor0]
    have hsplit :
        (∑ i : Fin retR.card, tilt_uG (r i)) - (∑ j : Fin retR.card, tilt_uG (col j)) =
        ((∑ i : Fin retR.card, euclidDot u (siteToReal (r i).1.1)) -
          (∑ j : Fin retR.card, euclidDot u (siteToReal (col j).1.1))) +
        ((∑ i : Fin retR.card, G.g (siteToReal (r i).1.1)) -
          (∑ j : Fin retR.card, G.g (siteToReal (col j).1.1))) := by
      simp only [tilt_uG, Finset.sum_add_distrib]
      ring
    rw [hsplit, hsum_rc (fun x => euclidDot u (siteToReal x)),
      sum_euclidDot_mul_charge_eq_dipole I u, hsum_rc (fun x => G.g (siteToReal x))]
    ring
  have hI_HR_le : (I.HR.card : ℝ) ≤ ((b : ℝ) * C_strip) * (L : ℝ) ^ (d - 1) := by
    calc (I.HR.card : ℝ)
        ≤ ((holeStrip P (symbolRange H) w L).card : ℝ) * (b : ℝ) := by
          exact_mod_cast minor_card_le_holeStrip I
      _ = (b : ℝ) * ((holeStrip P (symbolRange H) w L).card : ℝ) := mul_comm _ _
      _ ≤ (b : ℝ) * (C_strip * (L : ℝ) ^ (d - 1)) :=
          mul_le_mul_of_nonneg_left hstrip_bound (Nat.cast_nonneg _)
      _ = ((b : ℝ) * C_strip) * (L : ℝ) ^ (d - 1) := by ring
  have hvol := hlocal_vol G hG I.HR I.HC I.hcard hI_HR_le eR eC hD_uG_ne
  have hvol_le :
      C_vol_loc * (L : ℝ) ^ (d - 1) * (U + Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ)) ≤
        F_L := by
    simp only [F_L]
    nlinarith [hC_cut_ge, hprod_nonneg]
  have hsum_ronkin :
      (∑ x ∈ coreCells P w L,
        (ronkinReal H E (u + G.grad (siteToReal x)) - ronkinReal H E u)) =
      (∑ x ∈ coreCells P w L, ronkinReal H E (u + G.grad (siteToReal x))) -
        ((coreCells P w L).card : ℝ) * ronkinReal H E u := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_ronkin]
  linarith

end Helpers

/-- **Lemma 3.1** (Existence of a large tilted core minor & slope inequality):
For any `H, E` with `0 ∈ conv(supp P_E)`, `P : RadialProfile d`, `w` (default or planar `d = 2`),
and fixed hyperplane count `C2 : ℕ`, there exists `C_cut > 0` such that for all sufficiently large
`L`, all `U ≥ 1`, and every tilt `u` with `‖u‖_2 ≤ U`:
1. There exists an allowed core minor `I` with `minorDetNorm H E I u > 0` and
   `Real.log (minorDetNorm H E I u) ≥ |A_L| * R_E(u) - F_L`, where
   `F_L = C_cut * L^{d-1} * (U + log(2L)) * log(2L)`.
2. For ANY allowed core minor `I` satisfying (1),
   `Real.log (minorDetNorm H E I u) = Real.log (minorDetNorm H E I 0) + euclidDot u (minorDipole I)`,
   and for every `G : PiecewiseAffineCut d` with `G.numPlanes ≤ C2`,
   `∑ x ∈ coreCells P w L, G.g (siteToReal x) * minorCharge I x ≤
      ∑ x ∈ coreCells P w L, (ronkinReal H E (u + G.grad (siteToReal x)) - ronkinReal H E u) + 2 * F_L`. -/
theorem lemma_3_1_large_tilted_minor {d b : ℕ} (hd : 2 ≤ d) (hb : 1 ≤ b)
    (H : Symbol d b) (E : ℂ)
    (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (hS : S.Nonempty) (hc_ne : ∀ k ∈ S, c k ≠ 0)
    (hexp : ∀ u θ : Fin d → ℝ,
      charPolySymbol H E u θ =
        ∑ k ∈ S, c k * Complex.exp (∑ j : Fin d, ((k j : ℤ) : ℂ) * ((u j : ℂ) + Complex.I * (θ j : ℂ))))
    (hzero : (0 : Fin d → ℝ) ∈ convexHull ℝ ((S.image siteToReal : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)))
    (P : RadialProfile d) (w : ℕ → ℝ)
    (hw : w = defaultCollarWidth d ∨ (d = 2 ∧ w = planarCollarWidth))
    (C2 : ℕ) :
    ∃ C_cut : ℝ, 0 < C_cut ∧
      ∀ᶠ L : ℕ in atTop,
        ∀ (U : ℝ), 1 ≤ U →
        let F_L : ℝ := C_cut * (L : ℝ) ^ (d - 1) * (U + Real.log (2 * (L : ℝ))) * Real.log (2 * (L : ℝ))
        ∀ (u : Fin d → ℝ), euclidNorm u ≤ U →
          (∃ I : AllowedCoreMinor P (symbolRange H) w L b,
            0 < minorDetNorm H E I u ∧
            ((coreCells P w L).card : ℝ) * ronkinReal H E u - F_L ≤
              Real.log (minorDetNorm H E I u)) ∧
          (∀ I : AllowedCoreMinor P (symbolRange H) w L b,
            0 < minorDetNorm H E I u →
            ((coreCells P w L).card : ℝ) * ronkinReal H E u - F_L ≤
              Real.log (minorDetNorm H E I u) →
            Real.log (minorDetNorm H E I u) =
              Real.log (minorDetNorm H E I 0) + euclidDot u (minorDipole I) ∧
            ∀ G : PiecewiseAffineCut d, G.numPlanes ≤ C2 →
              ∑ x ∈ coreCells P w L, G.g (siteToReal x) * minorCharge I x ≤
                (∑ x ∈ coreCells P w L,
                  (ronkinReal H E (u + G.grad (siteToReal x)) - ronkinReal H E u)) + 2 * F_L) := by
  let r0 : ℕ := symbolRange H
  have hr0 : 1 ≤ r0 := symbolRange_pos H
  obtain ⟨_, _, _, ⟨C_strip, hC_strip_pos, hstrip_ev⟩⟩ :=
    latticeCells_volume_and_collar_bounds hd r0 hr0 P w hw
  let C1 : ℝ := (b : ℝ) * C_strip
  obtain ⟨C_vol_loc, hC_vol_loc_pos, hlocal_vol⟩ :=
    lemma_2_2_local_volume hd hb H E S c hS hc_ne hexp hzero P w hw C1 C2
  obtain ⟨C_side, C_vol_ext, _, _, htorus_ev⟩ :=
    lemma_2_2_twisted_torus_and_exterior hd hb H E S c hS hc_ne hexp hzero P w hw C1
  let C_edge : ℝ :=
    2 * C1 * (Real.log ((H.support.card * b + 1 : ℕ) : ℝ) +
      Real.log (symbolEntryBound H) + (d : ℝ) * (r0 : ℝ))
  let C_cut : ℝ := max C_vol_loc (C_edge + C_vol_ext)
  have hC_cut_pos : 0 < C_cut := lt_of_lt_of_le hC_vol_loc_pos (le_max_left _ _)
  refine ⟨C_cut, hC_cut_pos, ?_⟩
  have hL_large_ev : ∀ᶠ L : ℕ in atTop, max 2 (Nat.ceil (Real.exp 1)) ≤ L :=
    eventually_ge_atTop _
  filter_upwards [hL_large_ev, hstrip_ev, htorus_ev] with L hL_large hstrip_bound htorus
  have hL2 : 2 ≤ L := le_trans (le_max_left _ _) hL_large
  have hlog_ge1 : 1 ≤ Real.log (2 * (L : ℝ)) := by
    have h1 : Real.exp 1 ≤ (L : ℝ) :=
      le_trans (Nat.le_ceil (Real.exp 1)) (by exact_mod_cast le_trans (le_max_right _ _) hL_large)
    have h2 : Real.exp 1 ≤ 2 * (L : ℝ) := by linarith [Real.exp_pos (1 : ℝ)]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h2
  obtain ⟨m', shift, hm'_pos, _, _, hmargin, htorus_u⟩ := htorus
  intro U hU F_L u hu
  constructor
  · obtain ⟨⟨α, hdet_ne, hdet_lower⟩, hext_bound⟩ := htorus_u U hU u hu
    exact lemma_3_1_part1 H E P w L m' shift hm'_pos hmargin C_strip C_vol_ext C_cut U
      hC_strip_pos hstrip_bound hlog_ge1 hU u hu (le_max_right _ _) α hdet_ne hdet_lower
      (hext_bound α)
  · intro I hI_pos hI_lower
    exact lemma_3_1_part2 H E P w C2 L C_strip C_vol_loc C_cut U hstrip_bound hlog_ge1 hU u
      (le_max_left _ _) (hlocal_vol L hL2 U hU u hu) I hI_pos hI_lower

end AmoebaRonkin.Pipeline.WP4_TorusCutting
end
