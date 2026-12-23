/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import Controllability.StabilityBasic

/-!
# A quadratic Lyapunov test for uniform exponential stability

Example 5.8 of the paper uses a stability theorem of DaCunha with the quadratic Lyapunov function
`xᵀ Q(t) x`, `Q(t) = I`. We prove the case `Q = I`, which is all that is needed.

## Main statements

* `Controllability.isUES_of_quadratic`: if
  `2 xᵀ A(t) x + μ(t) ‖A(t) x‖² ≤ -c ‖x‖²` (Euclidean norms) for all `t ∈ T` and all `x`, where
  `c > 0` and `-c` is positively regressive, then `x^Δ = A(t) x` is uniformly exponentially stable.
-/

open Set Filter Topology Matrix TimeScale TimeScale.Systems

namespace Controllability

variable {n : Type*} [Fintype n] [DecidableEq n] {T : TimeScale} {A : ℝ → Matrix n n ℝ}

/-- The delta derivative of `x ↦ x ⬝ x` along a solution. -/
theorem hasDeltaDerivAt_dotProduct_self {x : ℝ → n → ℝ} (hx : IsVSolution T A 0 x) {t : ℝ}
    (ht : t ∈ T.kappa) : T.HasDeltaDerivAt (fun s ↦ x s ⬝ᵥ x s)
      (2 * (x t ⬝ᵥ (A t *ᵥ x t)) + T.μ t * ((A t *ᵥ x t) ⬝ᵥ (A t *ᵥ x t))) t := by
  have htT := T.kappa_subset ht
  have hx' : ∀ i, T.HasDeltaDerivAt (fun s ↦ x s i) ((A t *ᵥ x t) i) t := fun i ↦ by
    have := hasDeltaDerivAt_pi.1 (hx t ht) i
    simpa using this
  have h := hasDeltaDerivAt_finset_sum Finset.univ (fun i _ ↦ (hx' i).mul (hx' i) htT)
  convert h using 1
  · rfl
  simp only [dotProduct, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(hx' i).apply_sigma htT, smul_eq_mul]
  ring

/-- **Quadratic Lyapunov test** with `Q = I`. -/
theorem isUES_of_quadratic (hA : IsMRegressive T A) {c : ℝ} (hc : 0 < c)
    (hR : T.IsPosRegressive (fun _ ↦ -c))
    (h : ∀ t ∈ T, ∀ x : n → ℝ,
      2 * (x ⬝ᵥ (A t *ᵥ x)) + T.μ t * ((A t *ᵥ x) ⬝ᵥ (A t *ᵥ x)) ≤ -c * (x ⬝ᵥ x)) :
    IsUES T A := by
  set N : ℝ := (Fintype.card n : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨c / 2, by positivity, N + 1, by linarith, fun s hs t ht hst ↦ ?_⟩
  refine nrm_le_of_forall (by positivity) fun v ↦ ?_
  set x : ℝ → n → ℝ := fun r ↦ mExp T A r s *ᵥ v
  have hx : IsVSolution T A 0 x := by
    intro r hr
    have := (hasMDerivAt_mExp hA hs hr).mulVec_const (T.kappa_subset hr) v
    simpa [x, Matrix.mulVec_mulVec] using this
  have hxs : x s = v := by simp [x, mExp_self hA hs]
  have hxrd : T.IsRdContinuous x := .of_continuousOn (T.continuousOn_of_hasDeltaDerivAt hx)
  have hAx : T.IsRdContinuous (fun r ↦ A r *ᵥ x r) := rdMulVec hA.1 hxrd
  have hdot : ∀ {f g : ℝ → n → ℝ}, T.IsRdContinuous f → T.IsRdContinuous g →
      T.IsRdContinuous (fun r ↦ f r ⬝ᵥ g r) := fun hf hg ↦
    isRdContinuous_finset_sum _ fun i _ ↦ (isRdContinuous_pi.1 hf i).mul (isRdContinuous_pi.1 hg i)
  set V : ℝ → ℝ := fun r ↦ x r ⬝ᵥ x r
  set V' : ℝ → ℝ := fun r ↦
    2 * (x r ⬝ᵥ (A r *ᵥ x r)) + T.μ r * ((A r *ᵥ x r) ⬝ᵥ (A r *ᵥ x r))
  have hV' : T.IsRdContinuous V' := ((isRdContinuous_const T 2).mul (hdot hxrd hAx)).add
    (T.isRdContinuous_mu.mul (hdot hAx hAx))
  set E : ℝ → ℝ := fun r ↦ T.deltaExpReal (fun _ ↦ -c) s r
  have hE := rd_deltaExpReal_second hR hs
  have hW : ∀ r ∈ T.kappa, T.HasDeltaDerivAt (fun r ↦ E r * V r)
      (E (T.σ r) * (c * V r + V' r)) r := by
    intro r hr
    have hrT := T.kappa_subset hr
    have := (T.hasDeltaDerivAt_deltaExpReal_second hR.isRegressive hs hrT).mul
      (hasDeltaDerivAt_dotProduct_self hx hr) hrT
    convert this using 1
    simp only [E, V, V']
    ring
  have hrd : T.IsRdContinuous (fun r ↦ E (T.σ r) * (c * V r + V' r)) :=
    hE.mul (((isRdContinuous_const T c).mul (hdot hxrd hxrd)).add hV')
  have h1 := T.deltaIntegral_eq_sub_of_hasDeltaDerivAt hrd hW hs ht
  have h2 := T.deltaIntegral_mono hrd (isRdContinuous_const T 0) hs ht hst fun r hr ↦ by
    have h3 := h r hr.1 (x r)
    have h4 := T.deltaExpReal_pos hR hs (T.sigma_mem hr.1)
    exact mul_nonpos_of_nonneg_of_nonpos h4.le (by simp only [V, V']; linarith)
  rw [h1, T.deltaIntegral_const hs ht, smul_zero] at h2
  have h3 : V t ≤ Real.exp (-c * (t - s)) * (v ⬝ᵥ v) := by
    have h4 : E s * V s = v ⬝ᵥ v := by simp only [E, V, hxs, T.deltaExpReal_self, one_mul]
    have h5 := T.deltaExpReal_pos hR ht hs
    have h6 : T.deltaExpReal (fun _ ↦ -c) t s * E t = 1 := by
      rw [T.deltaExpReal_mul_deltaExpReal hR.isRegressive ht hs ht, T.deltaExpReal_self]
    have h7 : V t ≤ T.deltaExpReal (fun _ ↦ -c) t s * (v ⬝ᵥ v) := by
      calc V t = T.deltaExpReal (fun _ ↦ -c) t s * (E t * V t) := by rw [← mul_assoc, h6, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) h5.le
    refine h7.trans (mul_le_mul_of_nonneg_right (deltaExpReal_le_exp hR hs ht hst) ?_)
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have h4 : v ⬝ᵥ v ≤ N * ‖v‖ ^ 2 := by
    calc v ⬝ᵥ v ≤ ∑ _i : n, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [← sq, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm v i) 2
      _ = N * ‖v‖ ^ 2 := by simp [N]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  refine abs_le_of_sq_le_sq ?_ (by positivity) |>.trans' (le_of_eq (Real.norm_eq_abs _))
  have h5 : x t i ^ 2 ≤ V t := by
    rw [sq]
    exact Finset.single_le_sum (f := fun i ↦ x t i * x t i) (fun i _ ↦ mul_self_nonneg _)
      (Finset.mem_univ i)
  have h6 : Real.exp (-c * (t - s)) = Real.exp (-(c / 2) * (t - s)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  calc (mExp T A t s *ᵥ v) i ^ 2 ≤ Real.exp (-c * (t - s)) * (N * ‖v‖ ^ 2) :=
        h5.trans (h3.trans (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le))
    _ ≤ Real.exp (-c * (t - s)) * ((N + 1) ^ 2 * ‖v‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
          (Real.exp_pos _).le
        nlinarith
    _ = _ := by rw [h6]; ring

end Controllability
