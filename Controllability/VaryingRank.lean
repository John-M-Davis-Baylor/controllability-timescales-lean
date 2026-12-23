/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import Controllability.Gramian
import Controllability.RankCondition
import TimeScales.Systems.SelfAdjoint.Basic

/-!
# Rank conditions for time varying systems (Definitions 2.3, 3.3, Theorems 2.4, 3.4)

## Main definitions

* `Controllability.ctrlSeq`: the matrices `K_j(t)` of Definition 2.3, with the printed recursion.
* `Controllability.obsSeq`: the matrices `L_j(t)` of Definition 3.3.
* `Controllability.DiffN T k F`: `F` is `k` times `Δ`-differentiable on `T`.

## Main statements

* `Controllability.hasMDerivAt_ctrlSeq`, `Controllability.hasMDerivAt_obsSeq`: the derivative
  formulas that follow the definitions in the paper.
* `Controllability.theorem_2_4`, `Controllability.theorem_3_4`: the rank theorems.

## Differences from the printed statements

The paper allows any `t_c ∈ [t₀, t_f)`. The proof differentiates an identity on `[t₀, t_f)` up to `q`
times at `t_c`, which needs the points `t_c, σ(t_c), …, σ^q(t_c)` to lie in `[t₀, t_f)`. We assume
`σ^q(t_c) < t_f`. Without it both theorems fail, see
`Controllability.Counterexamples.theorem_2_4_false`. The condition is automatic when `t_c` is
right-dense, so in particular on `ℝ`.

The function `K_q` contains `q` derivatives of `μ` and `A`, one more than the paper assumes. No
continuity of the derivatives is needed.
-/

open Set Filter Topology Matrix TimeScale TimeScale.Systems

namespace Controllability

variable {𝕂 : Type*} [RCLike 𝕂]
variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
variable {T : TimeScale} {A : ℝ → Matrix n n 𝕂} {B : ℝ → Matrix n m 𝕂} {C : ℝ → Matrix p n 𝕂}
variable {t₀ tf : ℝ}

/-- **Definition 2.3.** The matrices `K_j(t)`:
`K_0 = B` and `K_{j+1} = (I + μ^σ A^σ)⁻¹ K_j^Δ -
[(I + μ^σ A^σ)⁻¹ (μ^Δ A^σ + μ A^Δ)(I + μ A)⁻¹ + A (I + μ A)⁻¹] K_j`. -/
noncomputable def ctrlSeq (T : TimeScale) (A : ℝ → Matrix n n 𝕂) (B : ℝ → Matrix n m 𝕂) :
    ℕ → ℝ → Matrix n m 𝕂
  | 0 => B
  | j + 1 => fun t ↦
      (1 + T.μ (T.σ t) • A (T.σ t))⁻¹ * mDeriv T (ctrlSeq T A B j) t -
        ((1 + T.μ (T.σ t) • A (T.σ t))⁻¹ *
            (T.deltaDeriv T.μ t • A (T.σ t) + T.μ t • mDeriv T A t) * (1 + T.μ t • A t)⁻¹ +
          A t * (1 + T.μ t • A t)⁻¹) * ctrlSeq T A B j t

/-- **Definition 3.3.** The matrices `L_j(t)`: `L_0 = C` and
`L_{j+1} = L_j A + L_j^Δ (I + μ A)`. -/
noncomputable def obsSeq (T : TimeScale) (A : ℝ → Matrix n n 𝕂) (C : ℝ → Matrix p n 𝕂) :
    ℕ → ℝ → Matrix p n 𝕂
  | 0 => C
  | j + 1 => fun t ↦
      obsSeq T A C j t * A t + mDeriv T (obsSeq T A C j) t * (1 + T.μ t • A t)

/-! ### Derivatives -/

theorem hasMDerivAt_smul_one {f : ℝ → ℝ} {f' t : ℝ} (h : T.HasDeltaDerivAt f f' t) :
    HasMDerivAt T (fun s ↦ f s • (1 : Matrix n n 𝕂)) (f' • 1) t := fun i j ↦ by
  simpa using h.clm_comp (ContinuousLinearMap.toSpanSingleton ℝ ((1 : Matrix n n 𝕂) i j))

/-- The derivative of `I + μ A`. -/
theorem hasMDerivAt_one_add_mu_smul {t : ℝ} (ht : t ∈ T) (hμ : T.DeltaDifferentiableAt T.μ t)
    (hA : MDiffAt T A t) : HasMDerivAt T (fun s ↦ 1 + T.μ s • A s)
      (T.deltaDeriv T.μ t • A (T.σ t) + T.μ t • mDeriv T A t) t := by
  have h := (hasMDerivAt_const (T := T) (t := t) (1 : Matrix n n 𝕂)).add
    ((hasMDerivAt_smul_one (n := n) (𝕂 := 𝕂) hμ.hasDeltaDerivAt).mul' hA.hasMDerivAt ht)
  convert h using 1
  · ext1 s; simp
  · simp [add_comm]

theorem mExp_sigma_right (hA : IsMRegressive T A) {c t : ℝ} (hc : c ∈ T) (ht : t ∈ T) :
    mExp T A c (T.σ t) = mExp T A c t * (1 + T.μ t • A t)⁻¹ := by
  rw [mExp_eq_inv hA (T.sigma_mem ht) hc, mExp_sigma hA hc ht, Matrix.mul_inv_rev,
    ← mExp_eq_inv hA ht hc]

/-- The formula `∂/∂s [Φ_A(c, σ(s)) K_j(s)] = Φ_A(c, σ(s)) K_{j+1}(s)`. -/
theorem hasMDerivAt_ctrlSeq (hA : IsMRegressive T A) {c t : ℝ} (hc : c ∈ T) (ht : t ∈ T.kappa)
    (hμ : T.DeltaDifferentiableAt T.μ t) (hAd : MDiffAt T A t) {j : ℕ}
    (hK : MDiffAt T (ctrlSeq T A B j) t) :
    HasMDerivAt T (fun s ↦ mExp T A c (T.σ s) * ctrlSeq T A B j s)
      (mExp T A c (T.σ t) * ctrlSeq T A B (j + 1) t) t := by
  have ht' := T.kappa_subset ht
  have hσ := T.sigma_mem ht'
  have h1 := (hasMDerivAt_mExp_left hA hc ht).mul ((hasMDerivAt_one_add_mu_smul ht' hμ hAd).inv ht
    (hA.isUnit_of_mem ht') (hA.isUnit_of_mem hσ)) ht'
  have h2 := (h1.mul hK.hasMDerivAt ht')
  have h3 : HasMDerivAt T (fun s ↦ mExp T A c (T.σ s) * ctrlSeq T A B j s) _ t :=
    h2.congr_of_eventuallyEq
      (by filter_upwards [self_mem_nhdsWithin] with s hs; rw [mExp_sigma_right hA hc hs])
      (by rw [mExp_sigma_right hA hc hσ])
  convert h3 using 1
  simp only [ctrlSeq, Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg,
    ← Matrix.mul_assoc]
  abel

omit [Fintype p] in
/-- The formula `∂/∂t [L_j(t) Φ_A(t, s)] = L_{j+1}(t) Φ_A(t, s)`. -/
theorem hasMDerivAt_obsSeq [Fintype p] (hA : IsMRegressive T A) {c t : ℝ} (hc : c ∈ T)
    (ht : t ∈ T.kappa) {j : ℕ} (hL : MDiffAt T (obsSeq T A C j) t) :
    HasMDerivAt T (fun s ↦ obsSeq T A C j s * mExp T A s c)
      (obsSeq T A C (j + 1) t * mExp T A t c) t := by
  have ht' := T.kappa_subset ht
  have h := hL.hasMDerivAt.mul' (hasMDerivAt_mExp hA hc ht) ht'
  rw [mExp_sigma hA hc ht'] at h
  convert h using 1
  simp only [obsSeq, Matrix.add_mul, Matrix.mul_assoc]

/-- Coordinates of `x M(t)`. -/
theorem _root_.TimeScale.Systems.HasMDerivAt.const_vecMul {F : ℝ → Matrix n m 𝕂}
    {F' : Matrix n m 𝕂} {t : ℝ} (h : HasMDerivAt T F F' t) (ht : t ∈ T) (x : n → 𝕂) :
    T.HasDeltaDerivAt (fun s ↦ x ᵥ* F s) (x ᵥ* F') t :=
  hasDeltaDerivAt_pi.2 fun j ↦ (h.const_mul (Matrix.of fun (_ : Unit) i ↦ x i) ht) () j

/-- Coordinates of `M(t) x`. -/
theorem _root_.TimeScale.Systems.HasMDerivAt.mulVec_const {F : ℝ → Matrix p n 𝕂}
    {F' : Matrix p n 𝕂} {t : ℝ} (h : HasMDerivAt T F F' t) (ht : t ∈ T) (x : n → 𝕂) :
    T.HasDeltaDerivAt (fun s ↦ F s *ᵥ x) (F' *ᵥ x) t :=
  hasDeltaDerivAt_pi.2 fun i ↦ (h.mul_const (Matrix.of fun i (_ : Unit) ↦ x i) ht) i ()

/-! ### The rank theorems, assuming that the sequences are differentiable -/

/-- **Theorem 2.4** in the form that the proof uses: `K_0, …, K_{q-1}` are `Δ`-differentiable on
`[t₀, t_f)`. -/
theorem controllable_of_rank (hA : IsMRegressive T A) (hB : T.IsRdContinuous B) (h₀ : t₀ ∈ T)
    (hf : tf ∈ T) {q : ℕ} (hμ : ∀ t ∈ T, t₀ ≤ t → t < tf → T.DeltaDifferentiableAt T.μ t)
    (hAd : ∀ t ∈ T, t₀ ≤ t → t < tf → MDiffAt T A t)
    (hK : ∀ j < q, ∀ t ∈ T, t₀ ≤ t → t < tf → MDiffAt T (ctrlSeq T A B j) t)
    {tc : ℝ} (hc : tc ∈ T) (h₀c : t₀ ≤ tc) (hcf : T.σ^[q] tc < tf)
    (hrank : (Matrix.of fun i (kj : Fin (q + 1) × m) ↦ ctrlSeq T A B kj.1 tc i kj.2).rank =
      Fintype.card n) : Controllable T A B t₀ tf := by
  have hctf : tc < tf := (le_sigma_iterate q tc).trans_lt hcf
  rw [controllable_iff_kernel hA hB h₀ hf (h₀c.trans hctf.le)]
  intro x hx
  have hz := iterated_deriv_eq_zero (T := T)
    (F := fun j t ↦ x ᵥ* (mExp T A t₀ (T.σ t) * ctrlSeq T A B j t)) (a := t₀) hf (q := q) hx
    (fun j hj t ht h1 h2 ↦ (hasMDerivAt_ctrlSeq hA h₀ (T.mem_kappa_of_lt ht hf h2) (hμ t ht h1 h2)
      (hAd t ht h1 h2) (hK j hj t ht h1 h2)).const_vecMul ht x)
  have hy := (rank_eq_card_iff _).1 hrank (x ᵥ* mExp T A t₀ (T.σ tc)) (by
    ext ⟨k, j⟩
    have := hz k (Nat.lt_succ_iff.1 k.2) tc hc h₀c
      ((sigma_iterate_le_of_le (Nat.lt_succ_iff.1 k.2) tc).trans_lt hcf)
    simp only [← Matrix.vecMul_vecMul] at this
    exact congrFun this j)
  obtain ⟨U, hU⟩ := isUnit_mExp hA (T.sigma_mem hc) h₀
  have := congrArg (· ᵥ* (↑U⁻¹ : Matrix n n 𝕂)) hy
  simpa [Matrix.vecMul_vecMul, ← hU] using this

/-- **Theorem 3.4** in the form that the proof uses: `L_0, …, L_{q-1}` are `Δ`-differentiable on
`[t₀, t_f)`. -/
theorem observable_of_rank (hA : IsMRegressive T A) (h₀ : t₀ ∈ T) (hf : tf ∈ T) {q : ℕ}
    (hL : ∀ j < q, ∀ t ∈ T, t₀ ≤ t → t < tf → MDiffAt T (obsSeq T A C j) t)
    {tc : ℝ} (hc : tc ∈ T) (h₀c : t₀ ≤ tc) (hcf : T.σ^[q] tc < tf)
    (hrank : (Matrix.of fun (ki : Fin (q + 1) × p) j ↦ obsSeq T A C ki.1 tc ki.2 j).rank =
      Fintype.card n) : Observable T A C t₀ tf := by
  rw [observable_iff_kernel hA h₀]
  intro x hx
  have hz := iterated_deriv_eq_zero (T := T)
    (F := fun j t ↦ (obsSeq T A C j t * mExp T A t t₀) *ᵥ x) (a := t₀) hf (q := q) hx
    (fun j hj t ht h1 h2 ↦ (hasMDerivAt_obsSeq hA h₀ (T.mem_kappa_of_lt ht hf h2)
      (hL j hj t ht h1 h2)).mulVec_const ht x)
  rw [← Matrix.rank_transpose] at hrank
  have hy := (rank_eq_card_iff _).1 hrank (mExp T A tc t₀ *ᵥ x) (by
    rw [Matrix.vecMul_transpose]
    ext ⟨k, i⟩
    have := hz k (Nat.lt_succ_iff.1 k.2) tc hc h₀c
      ((sigma_iterate_le_of_le (Nat.lt_succ_iff.1 k.2) tc).trans_lt hcf)
    simp only [← Matrix.mulVec_mulVec] at this
    exact congrFun this i)
  exact isUnit_iff_mulVec_eq_zero.1 (isUnit_mExp hA h₀ hc) _ hy

/-! ### Functions that are `k` times differentiable -/

/-- `F` is `k` times `Δ`-differentiable on `T`. (Meant for `T` unbounded above, where
`T^κ = T`.) -/
def DiffN (T : TimeScale) : ℕ → (ℝ → Matrix m p 𝕂) → Prop
  | 0, _ => True
  | k + 1, F => (∀ t ∈ T, MDiffAt T F t) ∧ DiffN T k (mDeriv T F)

namespace DiffN

variable {k : ℕ}

theorem congr {F G : ℝ → Matrix m p 𝕂} (hT : UnboundedAbove T) (h : DiffN T k F)
    (hFG : ∀ t ∈ T, F t = G t) : DiffN T k G := by
  induction k generalizing F G with
  | zero => trivial
  | succ k ih =>
    have key : ∀ t ∈ T, HasMDerivAt T G (mDeriv T F t) t := fun t ht ↦
      (h.1 t ht).hasMDerivAt.congr_of_eventuallyEq
        (by filter_upwards [self_mem_nhdsWithin] with s hs using hFG s hs)
        (hFG _ (T.sigma_mem ht))
    exact ⟨fun t ht ↦ ⟨_, key t ht⟩,
      ih h.2 fun t ht ↦ ((key t ht).mDeriv_eq (hT.mem_kappa ht)).symm⟩

/-- To show `k + 1` times differentiability, exhibit a derivative that is `k` times
differentiable. -/
theorem of_deriv {F F' : ℝ → Matrix m p 𝕂} (hT : UnboundedAbove T)
    (h : ∀ t ∈ T, HasMDerivAt T F (F' t) t) (h' : DiffN T k F') : DiffN T (k + 1) F :=
  ⟨fun t ht ↦ ⟨_, h t ht⟩, h'.congr hT fun t ht ↦ ((h t ht).mDeriv_eq (hT.mem_kappa ht)).symm⟩

theorem pred {F : ℝ → Matrix m p 𝕂} (h : DiffN T (k + 1) F) : DiffN T k F := by
  induction k generalizing F with
  | zero => trivial
  | succ k ih => exact ⟨h.1, ih h.2⟩

theorem mono {F : ℝ → Matrix m p 𝕂} {j : ℕ} (h : DiffN T k F) (hj : j ≤ k) : DiffN T j F := by
  induction hj with
  | refl => exact h
  | step _ ih => exact ih h.pred

theorem const (hT : UnboundedAbove T) (M : Matrix m p 𝕂) : DiffN T k (fun _ ↦ M) := by
  induction k generalizing M with
  | zero => trivial
  | succ k ih => exact of_deriv hT (fun t _ ↦ hasMDerivAt_const M) (ih 0)

theorem add (hT : UnboundedAbove T) {F G : ℝ → Matrix m p 𝕂} (hF : DiffN T k F)
    (hG : DiffN T k G) : DiffN T k (fun t ↦ F t + G t) := by
  induction k generalizing F G with
  | zero => trivial
  | succ k ih =>
    exact of_deriv hT (fun t ht ↦ (hF.1 t ht).hasMDerivAt.add (hG.1 t ht).hasMDerivAt)
      (ih hF.2 hG.2)

theorem neg (hT : UnboundedAbove T) {F : ℝ → Matrix m p 𝕂} (hF : DiffN T k F) :
    DiffN T k (fun t ↦ -F t) := by
  induction k generalizing F with
  | zero => trivial
  | succ k ih => exact of_deriv hT (fun t ht ↦ (hF.1 t ht).hasMDerivAt.neg) (ih hF.2)

theorem sub (hT : UnboundedAbove T) {F G : ℝ → Matrix m p 𝕂} (hF : DiffN T k F)
    (hG : DiffN T k G) : DiffN T k (fun t ↦ F t - G t) := by
  simpa only [sub_eq_add_neg] using hF.add hT (hG.neg hT)

/-- Auxiliary form of `DiffN.mul` for square factors. -/
theorem mul_square [DecidableEq m] {F G : ℝ → Matrix m m 𝕂} (hF : DiffN T k F)
    (hT : UnboundedAbove T) (hμ : DiffN T k (fun t ↦ T.μ t • (1 : Matrix m m 𝕂)))
    (hG : DiffN T k G) : DiffN T k (fun t ↦ F t * G t) := by
  induction k generalizing F G with
  | zero => trivial
  | succ k ih =>
    refine of_deriv hT (fun t ht ↦ (hF.1 t ht).hasMDerivAt.mul (hG.1 t ht).hasMDerivAt ht) ?_
    have hσ : DiffN T k (fun t ↦ F (T.σ t)) := by
      refine (hF.pred.add hT (ih hμ.pred hμ.pred hF.2)).congr hT fun t ht ↦ ?_
      rw [(hF.1 t ht).hasMDerivAt.sigma ht]; simp
    exact (ih hF.2 hμ.pred hG.pred).add hT (ih hσ hμ.pred hG.2)

/-- Products of `k` times differentiable functions, when `μ` is `k` times differentiable. -/
theorem mul [DecidableEq m] {F : ℝ → Matrix m m 𝕂} {G : ℝ → Matrix m p 𝕂} (hF : DiffN T k F)
    (hT : UnboundedAbove T) (hμ : DiffN T k (fun t ↦ T.μ t • (1 : Matrix m m 𝕂)))
    (hG : DiffN T k G) : DiffN T k (fun t ↦ F t * G t) := by
  induction k generalizing F G with
  | zero => trivial
  | succ k ih =>
    refine of_deriv hT (fun t ht ↦ (hF.1 t ht).hasMDerivAt.mul (hG.1 t ht).hasMDerivAt ht) ?_
    have hσ : DiffN T k (fun t ↦ F (T.σ t)) := by
      refine (hF.pred.add hT (hμ.pred.mul_square hT hμ.pred hF.2)).congr hT fun t ht ↦ ?_
      rw [(hF.1 t ht).hasMDerivAt.sigma ht]; simp
    exact (ih hF.2 hμ.pred hG.pred).add hT (ih hσ hμ.pred hG.2)

/-- If `F` is `k + 1` times differentiable, then `F ∘ σ` is `k` times differentiable. -/
theorem sigma [DecidableEq m] {F : ℝ → Matrix m p 𝕂}
    (hF : DiffN T (k + 1) F) (hT : UnboundedAbove T)
    (hμ : DiffN T k (fun t ↦ T.μ t • (1 : Matrix m m 𝕂))) : DiffN T k (fun t ↦ F (T.σ t)) := by
  refine (hF.pred.add hT (hμ.mul hT hμ hF.2)).congr hT fun t ht ↦ ?_
  rw [(hF.1 t ht).hasMDerivAt.sigma ht]; simp

/-- Inverses of `k` times differentiable functions. -/
theorem inv {F : ℝ → Matrix n n 𝕂} (hF : DiffN T k F) (hT : UnboundedAbove T)
    (hμ : DiffN T k (fun t ↦ T.μ t • (1 : Matrix n n 𝕂))) (hu : ∀ t ∈ T, IsUnit (F t)) :
    DiffN T k (fun t ↦ (F t)⁻¹) := by
  induction k generalizing F with
  | zero => trivial
  | succ k ih =>
    refine of_deriv hT (fun t ht ↦ (hF.1 t ht).hasMDerivAt.inv (hT.mem_kappa ht) (hu t ht)
      (hu _ (T.sigma_mem ht))) ?_
    exact (((ih (hF.sigma hT hμ.pred) hμ.pred fun t ht ↦ hu _ (T.sigma_mem ht)).neg hT).mul hT
      hμ.pred hF.2).mul hT hμ.pred (ih hF.pred hμ.pred hu)

theorem conjTranspose {F : ℝ → Matrix m p 𝕂} (hF : DiffN T k F) (hT : UnboundedAbove T) :
    DiffN T k (fun t ↦ (F t)ᴴ) := by
  induction k generalizing F with
  | zero => trivial
  | succ k ih => exact of_deriv hT (fun t ht ↦ (hF.1 t ht).hasMDerivAt.conjTranspose) (ih hF.2)

/-- Products with a square right factor. -/
theorem mul_right [DecidableEq m] {F : ℝ → Matrix p m 𝕂} {G : ℝ → Matrix m m 𝕂}
    (hF : DiffN T k F) (hT : UnboundedAbove T)
    (hμ : DiffN T k (fun t ↦ T.μ t • (1 : Matrix m m 𝕂))) (hG : DiffN T k G) :
    DiffN T k (fun t ↦ F t * G t) :=
  (((hG.conjTranspose hT).mul hT hμ (hF.conjTranspose hT)).conjTranspose hT).congr hT
    fun t _ ↦ by simp [Matrix.conjTranspose_mul]

end DiffN

/-- If `B`, `A` and `μ` are `q` times differentiable, then `K_j` is `q - j` times
differentiable. -/
theorem diffN_ctrlSeq (hT : UnboundedAbove T) (hA : IsMRegressive T A) {q : ℕ}
    (hμ : DiffN T q (fun t ↦ T.μ t • (1 : Matrix n n 𝕂))) (hAd : DiffN T q A) (hB : DiffN T q B)
    {j k : ℕ} (hjk : j + k = q) : DiffN T k (ctrlSeq T A B j) := by
  induction j generalizing k with
  | zero => obtain rfl : k = q := by omega
            exact hB
  | succ j ih =>
    have hK := ih (k := k + 1) (by omega)
    have hμ' := hμ.mono (show k + 1 ≤ q by omega)
    have hA' := hAd.mono (show k + 1 ≤ q by omega)
    have hM : DiffN T (k + 1) (fun t ↦ 1 + T.μ t • A t) :=
      ((DiffN.const hT 1).add hT (hμ'.mul hT hμ' hA')).congr hT fun t _ ↦ by simp
    have hMi := (hM.inv hT hμ' fun t ht ↦ hA.isUnit_of_mem ht).pred
    have hMσ := (hM.sigma hT hμ'.pred).inv hT hμ'.pred fun t ht ↦ hA.isUnit_of_mem (T.sigma_mem ht)
    have hdM : DiffN T k
        (fun t ↦ T.deltaDeriv T.μ t • A (T.σ t) + T.μ t • mDeriv T A t) := by
      refine hM.2.congr hT fun t ht ↦ ?_
      rcases isEmpty_or_nonempty n with hn | ⟨⟨i⟩⟩
      · exact Subsingleton.elim _ _
      refine (hasMDerivAt_one_add_mu_smul ht ?_ (hA'.1 t ht)).mDeriv_eq (hT.mem_kappa ht)
      obtain ⟨D, hD⟩ := hμ'.1 t ht
      have := (hD i i).clm_comp (RCLike.reCLM (K := 𝕂))
      exact ⟨_, by simpa [Algebra.smul_def] using this⟩
    exact ((hMσ.mul hT hμ'.pred hK.2).sub hT
      ((((hMσ.mul hT hμ'.pred hdM).mul hT hμ'.pred hMi).add hT (hA'.pred.mul hT hμ'.pred hMi)).mul
        hT hμ'.pred hK.pred))

/-- If `C`, `A` and `μ` are `q` times differentiable, then `L_j` is `q - j` times
differentiable. -/
theorem diffN_obsSeq (hT : UnboundedAbove T) {q : ℕ}
    (hμ : DiffN T q (fun t ↦ T.μ t • (1 : Matrix n n 𝕂))) (hAd : DiffN T q A) (hC : DiffN T q C)
    {j k : ℕ} (hjk : j + k = q) : DiffN T k (obsSeq T A C j) := by
  induction j generalizing k with
  | zero => obtain rfl : k = q := by omega
            exact hC
  | succ j ih =>
    have hL := ih (k := k + 1) (by omega)
    have hμ' := hμ.mono (show k ≤ q by omega)
    have hA' := hAd.mono (show k ≤ q by omega)
    have hM : DiffN T k (fun t ↦ 1 + T.μ t • A t) :=
      ((DiffN.const hT 1).add hT (hμ'.mul hT hμ' hA')).congr hT fun t _ ↦ by simp
    exact (hL.pred.mul_right hT hμ' hA').add hT (hL.2.mul_right hT hμ' hM)

/-! ### The theorems of the paper -/

/-- **Theorem 2.4 (Controllability Rank Theorem)**, corrected. If `B`, `A` and `μ` are `q` times
`Δ`-differentiable and `rank [K_0(t_c), …, K_q(t_c)] = n` for some `t_c ≥ t₀` with
`σ^q(t_c) < t_f`, then the system is controllable on `[t₀, t_f]`. -/
theorem theorem_2_4 (hT : UnboundedAbove T) (hA : IsMRegressive T A) (hB : T.IsRdContinuous B)
    (h₀ : t₀ ∈ T) (hf : tf ∈ T) {q : ℕ} (hμ : DiffN T q (fun t ↦ T.μ t • (1 : Matrix n n 𝕂)))
    (hAd : DiffN T q A) (hBd : DiffN T q B) {tc : ℝ} (hc : tc ∈ T) (h₀c : t₀ ≤ tc)
    (hcf : T.σ^[q] tc < tf)
    (hrank : (Matrix.of fun i (kj : Fin (q + 1) × m) ↦ ctrlSeq T A B kj.1 tc i kj.2).rank =
      Fintype.card n) : Controllable T A B t₀ tf := by
  rcases isEmpty_or_nonempty n with hn | ⟨⟨i⟩⟩
  · intro x₀ xf
    exact ⟨0, isRdContinuous_const T 0, 0, fun t _ ↦ by
      simpa [IsEmpty.forall_iff] using hasDeltaDerivAt_pi.2 (fun i ↦ hn.elim i),
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have hctf : tc < tf := hcf
    rw [controllable_iff_kernel hA hB h₀ hf (h₀c.trans hctf.le)]
    intro x hx
    have hy := (rank_eq_card_iff _).1 hrank (x ᵥ* mExp T A t₀ (T.σ tc)) (by
      ext ⟨k, j⟩
      have := hx tc hc h₀c hctf
      rw [ctrlKernel, ← Matrix.vecMul_vecMul] at this
      obtain rfl : k = 0 := Fin.ext (by have := k.2; omega)
      exact congrFun this j)
    obtain ⟨U, hU⟩ := isUnit_mExp hA (T.sigma_mem hc) h₀
    have := congrArg (· ᵥ* (↑U⁻¹ : Matrix n n 𝕂)) hy
    simpa [Matrix.vecMul_vecMul, ← hU] using this
  · obtain ⟨q, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    refine controllable_of_rank hA hB h₀ hf (fun t ht _ _ ↦ ?_) (fun t ht _ _ ↦ hAd.1 t ht)
      (fun j hj t ht _ _ ↦ ?_) hc h₀c hcf hrank
    · obtain ⟨D, hD⟩ := hμ.1 t ht
      have := (hD i i).clm_comp (RCLike.reCLM (K := 𝕂))
      exact ⟨_, by simpa [Algebra.smul_def] using this⟩
    · exact (diffN_ctrlSeq hT hA hμ hAd hBd (j := j) (k := q - j + 1) (by omega)).1 t ht

/-- **Theorem 3.4 (Observability Rank Condition)**, corrected in the same way. -/
theorem theorem_3_4 (hT : UnboundedAbove T) (hA : IsMRegressive T A)
    (h₀ : t₀ ∈ T) (hf : tf ∈ T) {q : ℕ} (hμ : DiffN T q (fun t ↦ T.μ t • (1 : Matrix n n 𝕂)))
    (hAd : DiffN T q A) (hCd : DiffN T q C) {tc : ℝ} (hc : tc ∈ T) (h₀c : t₀ ≤ tc)
    (hcf : T.σ^[q] tc < tf)
    (hrank : (Matrix.of fun (ki : Fin (q + 1) × p) j ↦ obsSeq T A C ki.1 tc ki.2 j).rank =
      Fintype.card n) : Observable T A C t₀ tf :=
  observable_of_rank hA h₀ hf (fun j hj t ht _ _ ↦
    (diffN_obsSeq hT hμ hAd hCd (j := j) (k := q - j - 1 + 1) (by omega)).1 t ht) hc h₀c hcf hrank

end Controllability
