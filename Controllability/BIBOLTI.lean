/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import Controllability.BIBO
import Controllability.Kalman

/-!
# BIBO stability and exponential stability of time invariant systems (Section 5.3)

## Main statements

* `Controllability.isUES_iff_isBIBO`: for bounded `A(t)`, uniform exponential stability is
  equivalent to uniform BIBO stability of `x^Δ = A x + u`, `y = x`.
* `Controllability.theorem_5_13`: a controllable and observable time invariant system is uniformly
  BIBO stable iff it is uniformly exponentially stable.

## Differences from the printed statements

Theorem 5.13 is stated here with the uniform BIBO stability of Definition 5.5. The definition for
time invariant systems in the paper (Definition 5.11) only looks at the initial time `0`, and
convergence of `∫_0^∞ ‖C e_A(t, 0) B‖ Δt` does not give *uniform* exponential stability, see
`Controllability.Counterexamples`.

## Method of proof

The paper differentiates `C e_A(t, 0) B → 0` and concludes that the derivatives tend to `0`. We work
with bounds instead. If `y = C x` is bounded by the input, then so is `C h_j(Y) x`, where
`Y = A + ε` and `h_j` are the Horner polynomials of the characteristic polynomial of `Y`: these
functions solve `u_j^Δ = -ε u_j + u_{j+1} - c_{j+1} u_0 + (bounded)` with `u_n = 0`.
-/

open Set Filter Topology Matrix TimeScale TimeScale.Systems

namespace Controllability

variable {𝕂 : Type*} [RCLike 𝕂]
variable {n m p q : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p] [Fintype q]
variable {T : TimeScale}

/-! ### A scalar estimate -/

/-- If `u^Δ = -ε u + g`, `u(t₀) = 0` and `‖g‖ ≤ M`, then `‖u‖ ≤ M / ε`. -/
theorem norm_le_of_hasDeltaDerivAt {ε : ℝ} (hε : 0 < ε) (hR : T.IsPosRegressive (fun _ ↦ -ε))
    {u g : ℝ → 𝕂} (hg : T.IsRdContinuous g)
    (hu : ∀ t ∈ T.kappa, T.HasDeltaDerivAt u (-(ε : 𝕂) * u t + g t) t) {t₀ : ℝ} (h₀ : t₀ ∈ T)
    (hu0 : u t₀ = 0) {M : ℝ} (hM : ∀ t ∈ T, t₀ ≤ t → ‖g t‖ ≤ M) :
    ∀ t ∈ T, t₀ ≤ t → ‖u t‖ ≤ 1 / ε * M := by
  intro t ht h₀t
  set E : ℝ → ℝ := fun s ↦ T.deltaExpReal (fun _ ↦ -ε) t s
  have hE : ∀ s ∈ T, T.HasDeltaDerivAt (fun r ↦ (E r : 𝕂)) ((ε : 𝕂) * (E (T.σ s) : 𝕂)) s := by
    intro s hs
    have := (T.hasDeltaDerivAt_deltaExpReal_second hR.isRegressive ht hs).clm_comp
      (RCLike.ofRealCLM (K := 𝕂))
    simpa using this
  have hrd := rd_deltaExpReal_second hR ht
  have hrdK : T.IsRdContinuous (fun s ↦ (E (T.σ s) : 𝕂) * g s) :=
    (hrd.comp_continuous RCLike.continuous_ofReal).mul hg
  have h1 := T.deltaIntegral_eq_sub_of_hasDeltaDerivAt (F := fun s ↦ (E s : 𝕂) * u s) hrdK
    (fun s hs ↦ by
      have hs' := T.kappa_subset hs
      have := (hE s hs').mul (hu s hs) hs'
      convert this using 1
      ring) h₀ ht
  have h2 : u t = T.deltaIntegral (fun s ↦ (E (T.σ s) : 𝕂) * g s) t₀ t := by
    rw [h1, hu0]; simp [E]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM t₀ h₀ le_rfl)
  rw [h2]
  refine (T.norm_deltaIntegral_le_deltaIntegral_norm h₀t).trans ?_
  refine (T.deltaIntegral_mono hrdK.norm ((isRdContinuous_const T M).mul hrd) h₀ ht h₀t
    fun s hs ↦ ?_).trans ?_
  · rw [norm_mul, RCLike.norm_ofReal,
      abs_of_pos (T.deltaExpReal_pos hR ht (T.sigma_mem hs.1)), mul_comm]
    exact mul_le_mul_of_nonneg_right (hM s hs.1 hs.2.1)
      (T.deltaExpReal_pos hR ht (T.sigma_mem hs.1)).le
  · rw [T.deltaIntegral_const_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (integral_deltaExpReal_second_le hε hR h₀ ht) hM0

/-! ### Outputs with bounded response -/

variable {A : Matrix n n 𝕂} {B : Matrix n m 𝕂}

theorem IsVSolution.hasDeltaDerivAt_mulVec {f : ℝ → n → 𝕂} {x : ℝ → n → 𝕂}
    (hx : IsVSolution T (fun _ ↦ A) f x) (P : Matrix q n 𝕂) {t : ℝ} (ht : t ∈ T.kappa) :
    T.HasDeltaDerivAt (fun s ↦ P *ᵥ x s) ((P * A) *ᵥ x t + P *ᵥ f t) t := by
  have := (hx t ht).clm_comp (E := n → 𝕂) (F := q → 𝕂)
    ((LinearMap.toContinuousLinearMap (P.mulVecLin.restrictScalars ℝ)))
  simpa [Matrix.mulVec_add, Matrix.mulVec_mulVec] using this

theorem isBIBO_add {P Q : Matrix q n 𝕂} (hP : IsBIBO T (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ P))
    (hQ : IsBIBO T (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ Q)) :
    IsBIBO T (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ P + Q) := by
  obtain ⟨a, ha, hP⟩ := hP
  obtain ⟨b, hb, hQ⟩ := hQ
  refine ⟨a + b, add_nonneg ha hb, fun t₀ h₀ u hu x hx hx0 M hM t ht h₀t ↦ ?_⟩
  rw [Matrix.add_mulVec, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hP t₀ h₀ u hu x hx hx0 M hM t ht h₀t)
    (hQ t₀ h₀ u hu x hx hx0 M hM t ht h₀t))

theorem isBIBO_mul {P : Matrix q n 𝕂} (L : Matrix p q 𝕂)
    (hP : IsBIBO T (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ P)) :
    IsBIBO T (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ L * P) := by
  obtain ⟨a, ha, hP⟩ := hP
  refine ⟨nrm L * a, mul_nonneg (nrm_nonneg _) ha, fun t₀ h₀ u hu x hx hx0 M hM t ht h₀t ↦ ?_⟩
  rw [← Matrix.mulVec_mulVec, mul_assoc]
  exact (norm_mulVec_le _ _).trans (mul_le_mul_of_nonneg_left
    (hP t₀ h₀ u hu x hx hx0 M hM t ht h₀t) (nrm_nonneg _))

theorem isBIBO_smul {P : Matrix q n 𝕂} (c : 𝕂)
    (hP : IsBIBO T (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ P)) :
    IsBIBO T (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ c • P) := by
  classical
  simpa using isBIBO_mul (c • (1 : Matrix q q 𝕂)) hP

theorem isBIBO_zero : IsBIBO T (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ (0 : Matrix q n 𝕂)) :=
  ⟨0, le_rfl, fun t₀ h₀ u hu x hx hx0 M hM t ht h₀t ↦ by simp⟩

theorem IsVSolution.rd {A : ℝ → Matrix n n 𝕂} {f x : ℝ → n → 𝕂} (hx : IsVSolution T A f x) :
    T.IsRdContinuous x := .of_continuousOn (T.continuousOn_of_hasDeltaDerivAt hx)

/-- If `P A = -ε P + Q` and the output `Q x` has bounded response, then so has `P x`. -/
theorem isBIBO_step {ε : ℝ} (hε : 0 < ε) (hR : T.IsPosRegressive (fun _ ↦ -ε))
    {P Q : Matrix q n 𝕂} (hPA : P * A = -(ε : 𝕂) • P + Q)
    (hQ : IsBIBO T (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ Q)) :
    IsBIBO T (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ P) := by
  obtain ⟨a, ha, hQ⟩ := hQ
  refine ⟨1 / ε * (a + nrm (P * B)), mul_nonneg (by positivity) (add_nonneg ha (nrm_nonneg _)),
    fun t₀ h₀ u hu x hx hx0 M hM t ht h₀t ↦ ?_⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM t₀ h₀ le_rfl)
  rw [mul_assoc, pi_norm_le_iff_of_nonneg (by have := nrm_nonneg (P * B); positivity)]
  intro i
  have hg : T.IsRdContinuous (fun s ↦ Q *ᵥ x s + (P * B) *ᵥ u s) :=
    (rdMulVec (isRdContinuous_const T Q) (IsVSolution.rd hx)).add
      (rdMulVec (isRdContinuous_const T _) hu)
  refine norm_le_of_hasDeltaDerivAt hε hR (u := fun s ↦ (P *ᵥ x s) i) (isRdContinuous_pi.1 hg i)
    (fun s hs ↦ ?_) h₀ (by simp [hx0]) (fun s hs h₀s ↦ ?_) t ht h₀t
  · have := hasDeltaDerivAt_pi.1 (IsVSolution.hasDeltaDerivAt_mulVec hx P hs) i
    rw [hPA, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec, add_assoc] at this
    exact this
  · refine (norm_le_pi_norm (Q *ᵥ x s + (P * B) *ᵥ u s) i).trans ((norm_add_le _ _).trans ?_)
    rw [add_mul]
    exact add_le_add (hQ t₀ h₀ u hu x hx hx0 M hM s hs h₀s) ((norm_mulVec_le _ _).trans
      (mul_le_mul_of_nonneg_left (hM s hs h₀s) (nrm_nonneg _)))

/-! ### From the output to the state -/

/-- The Horner matrices `h_0 = 1`, `h_{j+1} = h_j Y + c_{j+1}`. -/
def horner (Y : Matrix n n 𝕂) (c : ℕ → 𝕂) : ℕ → Matrix n n 𝕂
  | 0 => 1
  | j + 1 => horner Y c j * Y + c (j + 1) • 1

theorem horner_eq (Y : Matrix n n 𝕂) (c : ℕ → 𝕂) (hc : c 0 = 1) (j : ℕ) :
    horner Y c j = ∑ i ∈ Finset.range (j + 1), c i • Y ^ (j - i) := by
  induction j with
  | zero => simp [horner, hc]
  | succ j ih =>
    rw [horner, ih, Finset.sum_range_succ _ (j + 1), Matrix.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have : j + 1 - i = j - i + 1 := by have := Finset.mem_range.1 hi; omega
      rw [this, pow_succ, Matrix.smul_mul]
    · simp

theorem horner_charpoly (Y : Matrix n n 𝕂) :
    horner Y (fun i ↦ Y.charpoly.coeff (Fintype.card n - i)) (Fintype.card n) = 0 := by
  rw [horner_eq]
  · have h := Matrix.aeval_self_charpoly Y
    rw [Polynomial.aeval_eq_sum_range, Matrix.charpoly_natDegree_eq_dim,
      ← Finset.sum_range_reflect] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have := Finset.mem_range.1 hi
    simp only [Nat.add_sub_cancel]
  · have := (Matrix.charpoly_monic Y).coeff_natDegree
    rwa [Matrix.charpoly_natDegree_eq_dim] at this

/-- If `y = C x` has bounded response, then so has `C A^k x`, for all `k < n`. -/
theorem isBIBO_mul_pow {H : ℝ} (hH : 0 < H) (hμ : ∀ t ∈ T, T.μ t ≤ H) {C : Matrix q n 𝕂}
    (hC : IsBIBO T (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ C)) {k : ℕ} (hk : k < Fintype.card n) :
    IsBIBO T (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ C * A ^ k) := by
  set ε : ℝ := 1 / (2 * H)
  have hε : 0 < ε := by positivity
  have hR : T.IsPosRegressive (fun _ ↦ -ε) := ⟨isRdContinuous_const T _, fun t ht ↦ by
    have h1 := hμ t (T.kappa_subset ht)
    have h2 : T.μ t * ε ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
    linarith⟩
  set Y : Matrix n n 𝕂 := A + (ε : 𝕂) • 1 with hY
  have hAY : A = Y - (ε : 𝕂) • 1 := by rw [hY]; abel
  set N := Fintype.card n
  set c : ℕ → 𝕂 := fun i ↦ Y.charpoly.coeff (N - i)
  let Bd : Matrix n n 𝕂 → Prop := fun P ↦ IsBIBO T (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ C * P)
  have hBd1 : Bd 1 := by simpa [Bd] using hC
  have hadd : ∀ {P Q}, Bd P → Bd Q → Bd (P + Q) := fun hP hQ ↦ by
    simpa only [Bd, Matrix.mul_add] using isBIBO_add hP hQ
  have hsmul : ∀ {P} (a : 𝕂), Bd P → Bd (a • P) := fun a hP ↦ by
    simpa only [Bd, Matrix.mul_smul] using isBIBO_smul a hP
  have hsub : ∀ {P Q}, Bd P → Bd Q → Bd (P - Q) := fun {P Q} hP hQ ↦ by
    have := hadd hP (hsmul (-1) hQ)
    rwa [neg_one_smul, ← sub_eq_add_neg] at this
  have hh : ∀ i ≤ N, Bd (horner Y c (N - i)) := by
    intro i
    induction i with
    | zero =>
      intro _
      have : horner Y c N = 0 := horner_charpoly Y
      simp only [Bd, Nat.sub_zero, this, Matrix.mul_zero]
      exact isBIBO_zero
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      obtain ⟨j, hj⟩ : ∃ j, N - (i + 1) = j := ⟨_, rfl⟩
      have hj' : N - i = j + 1 := by omega
      rw [hj'] at h1
      rw [hj]
      refine isBIBO_step hε hR (Q := C * (horner Y c (j + 1) - c (j + 1) • 1)) ?_
        (hsub h1 (hsmul _ hBd1))
      rw [horner, add_sub_cancel_right]
      conv_lhs => rw [hAY]
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc, neg_smul]
      abel
  have hh' : ∀ j ≤ N, Bd (horner Y c j) := fun j hj ↦ by
    have := hh (N - j) (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hj] at this
  have hY1 : ∀ k j, j + k ≤ N → Bd (horner Y c j * Y ^ k) := by
    intro k
    induction k with
    | zero => intro j hj; simpa using hh' j hj
    | succ k ih =>
      intro j hj
      have h1 := ih (j + 1) (by omega)
      have h2 := ih 0 (by omega)
      have : horner Y c j * Y ^ (k + 1) =
          horner Y c (j + 1) * Y ^ k - c (j + 1) • (horner Y c 0 * Y ^ k) := by
        rw [horner, horner, Matrix.add_mul, Matrix.smul_mul, add_sub_cancel_right, pow_succ',
          Matrix.mul_assoc]
      rw [this]
      exact hsub h1 (hsmul _ h2)
  have hA1 : ∀ k j, j + k ≤ N → Bd (Y ^ j * A ^ k) := by
    intro k
    induction k with
    | zero => intro j hj; simpa [horner] using hY1 j 0 (by omega)
    | succ k ih =>
      intro j hj
      have : Y ^ j * A ^ (k + 1) = Y ^ (j + 1) * A ^ k - (ε : 𝕂) • (Y ^ j * A ^ k) := by
        rw [pow_succ', ← Matrix.mul_assoc]
        conv_lhs => rw [show Y ^ j * A = Y ^ (j + 1) - (ε : 𝕂) • Y ^ j by
          conv_lhs => rw [hAY]
          rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← pow_succ]]
        rw [Matrix.sub_mul, Matrix.smul_mul]
      rw [this]
      exact hsub (ih (j + 1) (by omega)) (hsmul _ (ih j (by omega)))
  simpa [Bd] using hA1 k 0 (by omega)

theorem isBIBO_of_obs {C : Matrix p n 𝕂} (hr : (obsMatrix C A).rank = Fintype.card n)
    (h : ∀ k < Fintype.card n, IsBIBO T (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ C * A ^ k)) :
    IsBIBO T (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ (1 : Matrix n n 𝕂)) := by
  classical
  have hO : IsBIBO T (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ obsMatrix C A) := by
    choose! η hη h using h
    refine ⟨∑ k ∈ Finset.range (Fintype.card n), η k,
      Finset.sum_nonneg fun k hk ↦ hη k (Finset.mem_range.1 hk),
      fun t₀ h₀ u hu x hx hx0 M hM t ht h₀t ↦ ?_⟩
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM t₀ h₀ le_rfl)
    have h0 : 0 ≤ ∑ k ∈ Finset.range (Fintype.card n), η k :=
      Finset.sum_nonneg fun k hk ↦ hη k (Finset.mem_range.1 hk)
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg h0 hM0)]
    rintro ⟨k, i⟩
    have h1 := (norm_le_pi_norm ((C * A ^ (k : ℕ)) *ᵥ x t) i).trans
      (h k k.2 t₀ h₀ u hu x hx hx0 M hM t ht h₀t)
    exact h1.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum
      (fun k hk ↦ hη k (Finset.mem_range.1 hk)) (Finset.mem_range.2 k.2)) hM0)
  obtain ⟨L, hL⟩ : ∃ L : Matrix n (Fin (Fintype.card n) × p) 𝕂, L * obsMatrix C A = 1 := by
    have hs : Function.Surjective (obsMatrix C A)ᵀ.mulVec := by
      have : LinearMap.range (obsMatrix C A)ᵀ.mulVecLin = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by
          rw [Module.finrank_pi]; exact (Matrix.rank_transpose _).trans hr)
      exact LinearMap.range_eq_top.1 this
    obtain ⟨R, hR⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.1 hs
    exact ⟨Rᵀ, by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hR⟩
  have := isBIBO_mul L hO
  rwa [hL] at this

/-- If the state has bounded response to inputs through `B`, and `(A, B)` satisfies the rank
condition, then the state has bounded response to all inputs. -/
theorem isBIBO_of_ctrl (hA : IsMRegressive T (fun _ ↦ A))
    (hr : (ctrlMatrix A B).rank = Fintype.card n)
    (h : IsBIBO T (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ (1 : Matrix n n 𝕂))) :
    IsBIBO T (fun _ ↦ A) (fun _ ↦ (1 : Matrix n n 𝕂)) (fun _ ↦ (1 : Matrix n n 𝕂)) := by
  classical
  obtain ⟨R, hR⟩ : ∃ R : Matrix (Fin (Fintype.card n) × m) n 𝕂, ctrlMatrix A B * R = 1 := by
    refine Matrix.mulVec_surjective_iff_exists_right_inverse.1 ?_
    have : LinearMap.range (ctrlMatrix A B).mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_pi]; exact hr)
    exact LinearMap.range_eq_top.1 this
  obtain ⟨η, hη, h⟩ := h
  refine ⟨∑ k : Fin (Fintype.card n), nrm (A ^ (k : ℕ)) * (η * nrm R),
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (nrm_nonneg _) (mul_nonneg hη (nrm_nonneg _)),
    fun t₀ h₀ f hf x hx hx0 M hM t ht h₀t ↦ ?_⟩
  let u : Fin (Fintype.card n) → ℝ → m → 𝕂 := fun k s j ↦ (R *ᵥ f s) (k, j)
  have hRf := rdMulVec (isRdContinuous_const T R) hf
  have hu : ∀ k, T.IsRdContinuous (u k) := fun k ↦
    isRdContinuous_pi.2 fun j ↦ isRdContinuous_pi.1 hRf (k, j)
  have hBu := fun k ↦ rdMulVec (isRdContinuous_const T B) (hu k)
  let X := fun k ↦ Systems.variationOfConstants T (fun _ ↦ A) (fun s ↦ B *ᵥ u k s) t₀ 0
  have hX := fun k ↦ variationOfConstants_isVSolution hA (hBu k) h₀ (0 : n → 𝕂)
  have hdecomp : ∀ s, f s = ∑ k : Fin (Fintype.card n), A ^ (k : ℕ) *ᵥ (B *ᵥ u k s) := by
    intro s
    have h1 : f s = ctrlMatrix A B *ᵥ (R *ᵥ f s) := by
      rw [Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]
    ext i
    rw [congrFun h1 i, Finset.sum_apply]
    refine (Fintype.sum_prod_type fun a : Fin (Fintype.card n) × m ↦
      ctrlMatrix A B i a * (R *ᵥ f s) a).trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [Matrix.mulVec_mulVec]
    rfl
  have hsum : IsVSolution T (fun _ ↦ A) f
      (fun s ↦ ∑ k : Fin (Fintype.card n), A ^ (k : ℕ) *ᵥ X k s) := by
    intro s hs
    have h1 := hasDeltaDerivAt_finset_sum Finset.univ
      (fun (k : Fin (Fintype.card n)) _ ↦
        IsVSolution.hasDeltaDerivAt_mulVec (hX k).1 (A ^ (k : ℕ)) hs)
    convert h1 using 1
    rw [Finset.sum_add_distrib, ← hdecomp, Matrix.mulVec_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.mulVec_mulVec, ← pow_succ', pow_succ]
  have hxX := IsVSolution.eq_of_eq hA hf (by simpa using hx) hsum h₀
    (by simp only [X, (hX _).2, Matrix.mulVec_zero, Finset.sum_const_zero, hx0]) t ht
  simp only [Matrix.one_mulVec]
  rw [hxX, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  refine (norm_mulVec_le _ _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (nrm_nonneg _)
  have h2 := h t₀ h₀ (u k) (hu k) (X k) (hX k).1 (hX k).2 (nrm R * M) (fun s hs h₀s ↦ ?_) t ht h₀t
  · simpa [mul_assoc] using h2
  · refine le_trans ?_ ((norm_mulVec_le R (f s)).trans
      (mul_le_mul_of_nonneg_left (hM s hs h₀s) (nrm_nonneg _)))
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j ↦
      norm_le_pi_norm (R *ᵥ f s) (k, j)

/-! ### The main equivalences -/

/-- For bounded `A(t)` and bounded graininess, uniform exponential stability is equivalent to
uniform BIBO stability of `x^Δ = A(t) x + u`, `y = x`. -/
theorem isUES_iff_isBIBO {A : ℝ → Matrix n n 𝕂} {H : ℝ} (hH : 0 < H) (hμ : ∀ t ∈ T, T.μ t ≤ H)
    (hA : IsMRegressive T A) {a : ℝ} (ha : ∀ t ∈ T, nrm (A t) ≤ a) : IsUES T A ↔
      IsBIBO T A (fun _ ↦ (1 : Matrix n n 𝕂)) (fun _ ↦ (1 : Matrix n n 𝕂)) := by
  constructor
  · exact fun h ↦ theorem_5_7 hH hμ hA (isRdContinuous_const T _) h (fun _ _ ↦ nrm_one_le)
      fun _ _ ↦ nrm_one_le
  · intro h
    obtain ⟨ρ, h⟩ := (theorem_5_6 hA (isRdContinuous_const T _)).1 h
    exact isUES_of_integral_sigma_le hH hμ hA ha (ρ := ρ) (by simpa using h)

/-- **Theorem 5.13 (Equivalence of BIBO and Exponential Stability)**, for the uniform notions, in
terms of the rank conditions. -/
theorem isBIBO_iff_isUES_of_rank {C : Matrix p n 𝕂} {H : ℝ} (hH : 0 < H)
    (hμ : ∀ t ∈ T, T.μ t ≤ H) (hA : IsMRegressive T (fun _ ↦ A))
    (hc : (ctrlMatrix A B).rank = Fintype.card n) (ho : (obsMatrix C A).rank = Fintype.card n) :
    IsBIBO T (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ C) ↔ IsUES T (fun _ ↦ A) := by
  constructor
  · intro h
    exact (isUES_iff_isBIBO hH hμ hA fun _ _ ↦ le_rfl).2
      (isBIBO_of_ctrl hA hc (isBIBO_of_obs ho fun k hk ↦ isBIBO_mul_pow hH hμ h hk))
  · exact fun h ↦ theorem_5_7 hH hμ hA (isRdContinuous_const T _) h (fun _ _ ↦ le_rfl)
      fun _ _ ↦ le_rfl

/-- **Theorem 5.13 (Equivalence of BIBO and Exponential Stability)**, for the uniform notions. If
the time invariant regressive system is controllable and observable on some interval, then it is
uniformly BIBO stable (Definition 5.5) iff it is uniformly exponentially stable. -/
theorem theorem_5_13 {C : Matrix p n 𝕂} {H : ℝ} (hH : 0 < H) (hμ : ∀ t ∈ T, T.μ t ≤ H)
    (hA : IsMRegressive T (fun _ ↦ A)) {t₀ tf : ℝ} (h₀ : t₀ ∈ T) (hf : tf ∈ T) (h : t₀ ≤ tf)
    (hc : Controllable T (fun _ ↦ A) (fun _ ↦ B) t₀ tf)
    (ho : Observable T (fun _ ↦ A) (fun _ ↦ C) t₀ tf) :
    IsBIBO T (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ C) ↔ IsUES T (fun _ ↦ A) :=
  isBIBO_iff_isUES_of_rank hH hμ hA (rank_of_controllable hA h₀ hf h hc)
    (rank_of_observable hA h₀ ho)

end Controllability
