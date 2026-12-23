/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import Controllability.Kalman
import Controllability.Realization
import Controllability.Lyapunov
import Controllability.Spectral

/-!
# The examples of the paper

* `Controllability.example_2_8`, `Controllability.example_3_6`: the system with
  `A = [-8/45, 1/30; -1/45, -1/10]`, `B = [2; 1]`, `C = [3, 4]` is controllable and observable.
* `Controllability.example_4_3`: two realizations of `G(t, σ(s)) = e_{-1/4}(t, σ(s))`, one with
  unbounded coefficients that is not uniformly exponentially stable, and one with constant
  coefficients that is.
* `Controllability.example_4_7`: the system of Example 2.8 is a minimal realization of
  `9 (37 + 300 z) / (5 + 75 z + 270 z²)`.
* `Controllability.example_5_8`: a time varying system that is uniformly BIBO stable by Theorem 5.7.
* `Controllability.example_5_14`: the system of Example 2.8 is uniformly exponentially stable and
  uniformly BIBO stable if `0 ≤ μ ≤ 4`.

## Differences from the printed statements

* The system of Examples 2.8, 3.6 and 4.7 is assumed to be regressive, as in the theorems that are
  used. This holds if `μ ≤ 4` (`Controllability.isMRegressive_exA`). The interval `[t₀, t_f]` has to
  satisfy `σ(t₀) < t_f`.
* In Example 4.3, the first realization is printed with `B(t) = e_{⊖(-1/4)}(t, 0)`. It should be
  `B(t) = e_{⊖(-1/4)}(σ(t), 0)`, which is `e_{-1/4}(0, σ(t))`.
* In Example 5.8, the bound of `C(t)` needs `t ≥ 0`, so `T ⊆ [0, ∞)` is assumed. The value
  `μ = 1/2` is allowed.
-/

open Set Filter Topology Matrix TimeScale TimeScale.Systems

namespace Controllability

variable {T : TimeScale} {t₀ tf : ℝ}

/-! ### Examples 2.8, 3.6 and 4.7 -/

/-- The matrix `A` of Example 2.8. -/
noncomputable def exA : Matrix (Fin 2) (Fin 2) ℝ := !![-8 / 45, 1 / 30; -1 / 45, -1 / 10]

/-- The matrix `B` of Example 2.8. -/
def exB : Matrix (Fin 2) (Fin 1) ℝ := !![2; 1]

/-- The matrix `C` of Example 2.8. -/
def exC : Matrix (Fin 1) (Fin 2) ℝ := !![3, 4]

theorem isMRegressive_exA (hμ : ∀ t ∈ T, T.μ t ≤ 4) : IsMRegressive T (fun _ ↦ exA) := by
  refine ⟨isRdContinuous_const _ _, ?_⟩
  intro t ht
  have h0 := T.mu_nonneg t
  have h1 := hμ t (T.kappa_subset ht)
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two, isUnit_iff_ne_zero]
  simp only [exA, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, ne_eq, zero_ne_one,
    one_ne_zero, not_false_eq_true, Matrix.one_apply_ne, zero_add, Matrix.cons_val_fin_one]
  have h2 : 0 < (1 - T.μ t / 9) * (1 - T.μ t / 6) := mul_pos (by linarith) (by linarith)
  intro h3
  nlinarith

theorem exA_mul_exB : exA * exB = !![-29 / 90; -13 / 90] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [exA, exB] <;> norm_num

theorem exC_mul_exA : exC * exA = !![-28 / 45, -3 / 10] := by
  ext i j; fin_cases i; fin_cases j <;> simp [exA, exC] <;> norm_num

/-- `rank [B, AB] = 2`. -/
theorem rank_ctrlMatrix_ex : (ctrlMatrix exA exB).rank = Fintype.card (Fin 2) := by
  refine rank_ctrlMatrix_iff.2 fun x hx ↦ ?_
  have h0 := congrFun (hx 0) 0
  have h1 := congrFun (hx 1) 0
  rw [pow_one, exA_mul_exB] at h1
  simp [exB, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h0 h1
  ext i; fin_cases i <;> simp <;> linarith

/-- `rank [C; CA] = 2`. -/
theorem rank_obsMatrix_ex : (obsMatrix exC exA).rank = Fintype.card (Fin 2) := by
  refine rank_obsMatrix_iff.2 fun x hx ↦ ?_
  have h0 := congrFun (hx 0) 0
  have h1 := congrFun (hx 1) 0
  rw [pow_one, exC_mul_exA] at h1
  simp [exC, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  ext i; fin_cases i <;> simp <;> linarith

/-- **Example 2.8.** The system is controllable on `[t₀, t_f]` if `σ(t₀) < t_f`. -/
theorem example_2_8 (hA : IsMRegressive T (fun _ ↦ exA)) (h₀ : t₀ ∈ T) (hf : tf ∈ T)
    (h : T.σ t₀ < tf) : Controllable T (fun _ ↦ exA) (fun _ ↦ exB) t₀ tf :=
  (theorem_2_7 hA h₀ hf (by simpa using h)).2 rank_ctrlMatrix_ex

/-- **Example 3.6.** The system is observable on `[t₀, t_f]` if `σ(t₀) < t_f`. -/
theorem example_3_6 (hA : IsMRegressive T (fun _ ↦ exA)) (h₀ : t₀ ∈ T) (hf : tf ∈ T)
    (h : T.σ t₀ < tf) : Observable T (fun _ ↦ exA) (fun _ ↦ exC) t₀ tf :=
  (theorem_3_5 hA h₀ hf (by simpa using h)).2 rank_obsMatrix_ex

/-- **Example 4.7**, the transfer function. -/
theorem transfer_ex : transfer exC exA exB = Matrix.of fun _ _ ↦
    9 * (37 + 300 * RatFunc.X) / (5 + 75 * RatFunc.X + 270 * RatFunc.X ^ 2) := by
  have hP : pencil exA = !![RatFunc.X + 8 / 45, -(1 / 30); 1 / 45, RatFunc.X + 1 / 10] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pencil, exA, map_div₀ (RatFunc.C (K := ℝ)), map_ofNat (RatFunc.C (K := ℝ)), neg_div]
  have hd : (5 + 75 * RatFunc.X + 270 * RatFunc.X ^ 2 : RatFunc ℝ) ≠ 0 := by
    have h1 : (5 + 75 * Polynomial.X + 270 * Polynomial.X ^ 2 : Polynomial ℝ) ≠ 0 := by
      intro h
      have := congrArg (Polynomial.eval 0) h
      simp at this
    have h2 := RatFunc.algebraMap_ne_zero h1
    simp only [map_add, map_mul, map_pow, map_ofNat, RatFunc.algebraMap_X] at h2
    exact h2
  have hdet : (pencil exA).det = (5 + 75 * RatFunc.X + 270 * RatFunc.X ^ 2) / 270 := by
    rw [hP, Matrix.det_fin_two_of]
    field_simp
    ring
  ext i j
  fin_cases i; fin_cases j
  rw [transfer, Matrix.inv_def, hdet, hP, Matrix.adjugate_fin_two_of, Ring.inverse_eq_inv]
  simp [Matrix.mul_apply, Fin.sum_univ_two, exB, exC, map_ofNat (RatFunc.C (K := ℝ))]
  field_simp
  ring

/-- **Example 4.7.** The system of Example 2.8 is a minimal realization of
`G(z) = 9 (37 + 300 z) / (5 + 75 z + 270 z²)`. -/
theorem example_4_7 (hA : IsMRegressive T (fun _ ↦ exA)) :
    (transfer exC exA exB = Matrix.of fun _ _ ↦
      9 * (37 + 300 * RatFunc.X) / (5 + 75 * RatFunc.X + 270 * RatFunc.X ^ 2)) ∧
    IsMinimalLTI T exC exA exB :=
  ⟨transfer_ex, (isMinimalLTI_iff_rank hA).2 ⟨rank_ctrlMatrix_ex, rank_obsMatrix_ex⟩⟩

/-! ### Example 4.3 -/

section Ex43

theorem isPosRegressive_quarter (hμ : ∀ t ∈ T, T.μ t ≤ 2) :
    T.IsPosRegressive (fun _ ↦ -(1 / 4)) :=
  ⟨isRdContinuous_const _ _, fun t ht ↦ by linarith [hμ t (T.kappa_subset ht)]⟩

/-- The exponential of a `1 × 1` matrix. -/
theorem mExp_smul_one {l : ℝ} (hl : T.IsRegressive (fun _ ↦ l)) {s t : ℝ} (hs : s ∈ T)
    (ht : t ∈ T) : mExp T (fun _ ↦ l • (1 : Matrix (Fin 1) (Fin 1) ℝ)) t s =
      T.deltaExpReal (fun _ ↦ l) t s • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  refine (eq_mExp ⟨isRdContinuous_const _ _, fun r hr ↦ ?_⟩
    (Y := fun r ↦ T.deltaExpReal (fun _ ↦ l) r s • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (fun r hr i j ↦ ?_) hs (by simp) t ht).symm
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one, isUnit_iff_ne_zero]
    simpa using hl.regressive r hr
  · have h := T.hasDeltaDerivAt_deltaExpReal hl hs (T.kappa_subset hr)
    fin_cases i; fin_cases j
    simpa [mul_comm] using h

/-- The weighting pattern `G(t, σ(s)) = e_{-1/4}(t, σ(s))` of Example 4.3. -/
noncomputable def exG (T : TimeScale) (t s : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  T.deltaExpReal (fun _ ↦ -(1 / 4)) t (T.σ s) • 1

/-- **Example 4.3.** Let `0 ∈ T` be unbounded above with `μ ≤ 2`. The weighting pattern
`e_{-1/4}(t, σ(s))` is realized by `x^Δ = e_{-1/4}(0, σ(t)) u`, `y = e_{-1/4}(t, 0) x`, which has an
unbounded coefficient and is not uniformly exponentially stable, and by `x^Δ = -x/4 + u`, `y = x`,
which has constant coefficients and is uniformly exponentially stable. -/
theorem example_4_3 (hT : UnboundedAbove T) (h0 : (0 : ℝ) ∈ T) (hμ : ∀ t ∈ T, T.μ t ≤ 2) :
    (IsRealization T (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ)
        (fun s ↦ T.deltaExpReal (fun _ ↦ -(1 / 4)) 0 (T.σ s) • 1)
        (fun t ↦ T.deltaExpReal (fun _ ↦ -(1 / 4)) t 0 • 1) (exG T) ∧
      (∀ M : ℝ, ∃ s ∈ T, M < T.deltaExpReal (fun _ ↦ -(1 / 4)) 0 (T.σ s)) ∧
      ¬IsUES T (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ)) ∧
    IsRealization T (fun _ ↦ (-(1 / 4) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ 1)
        (fun _ ↦ 1) (exG T) ∧
      IsUES T (fun _ ↦ (-(1 / 4) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  have hR := isPosRegressive_quarter hμ
  have hreg := hR.isRegressive
  have hsm : ∀ {f : ℝ → ℝ}, T.IsRdContinuous f →
      T.IsRdContinuous (fun t ↦ f t • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := fun hf ↦
    hf.comp_continuous (show Continuous fun r : ℝ ↦ r • (1 : Matrix (Fin 1) (Fin 1) ℝ) by fun_prop)
  refine ⟨⟨?_, fun M ↦ ?_, ?_⟩, ?_, ?_⟩
  · refine isRealization_of_factor (hsm (rd_deltaExpReal hR h0))
      (hsm (rd_deltaExpReal_second hR h0))
      fun t ht s hs ↦ ?_
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul,
      T.deltaExpReal_mul_deltaExpReal hreg ht h0 (T.sigma_mem hs), exG]
  · obtain ⟨s, hs, hMs⟩ := hT (max (4 * M) 0)
    refine ⟨s, hs, ?_⟩
    have hσ := T.sigma_mem hs
    have h1 : 0 ≤ T.σ s := ((le_max_right _ _).trans hMs.le).trans (T.le_sigma s)
    have h2 := deltaExpReal_le_exp hR h0 hσ h1
    have h3 := T.deltaExpReal_pos hR h0 hσ
    have h4 : T.deltaExpReal (fun _ ↦ -(1 / 4)) 0 (T.σ s) *
        T.deltaExpReal (fun _ ↦ -(1 / 4)) (T.σ s) 0 = 1 := by
      rw [T.deltaExpReal_mul_deltaExpReal hreg h0 hσ h0, T.deltaExpReal_self]
    have h5 : 1 ≤ T.deltaExpReal (fun _ ↦ -(1 / 4)) 0 (T.σ s) * Real.exp (-(1 / 4) * (T.σ s - 0)) :=
      h4.symm.le.trans (mul_le_mul_of_nonneg_left h2 h3.le)
    have h6 : Real.exp (1 / 4 * T.σ s) ≤ T.deltaExpReal (fun _ ↦ -(1 / 4)) 0 (T.σ s) := by
      have h7 := mul_le_mul_of_nonneg_right h5 (Real.exp_pos (1 / 4 * T.σ s)).le
      rw [mul_assoc, ← Real.exp_add, one_mul] at h7
      simpa using h7
    have h8 := Real.add_one_le_exp (1 / 4 * T.σ s)
    have h9 := (le_max_left (4 * M) 0).trans_lt (hMs.trans_le (T.le_sigma s))
    linarith
  · rintro ⟨α, hα, K, hK, h⟩
    obtain ⟨t, ht, hKt⟩ := hT (K / α)
    have hK0 : 0 < K := by linarith
    have ht0 : 0 < t := (div_pos hK0 hα).trans hKt
    have h1 := h 0 h0 t ht ht0.le
    rw [mExp_zero h0 t ht] at h1
    have h2 : (1 : ℝ) ≤ nrm (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      simpa using norm_entry_le (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
    have h3 : 1 ≤ K * Real.exp (-α * (t - 0)) := h2.trans h1
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (α * t)).le
    rw [mul_assoc, ← Real.exp_add, one_mul] at h4
    simp only [sub_zero, neg_mul, neg_add_cancel, Real.exp_zero, mul_one] at h4
    have h5 := Real.add_one_le_exp (α * t)
    rw [div_lt_iff₀ hα] at hKt
    linarith
  · refine ⟨⟨isRdContinuous_const _ _, fun r hr ↦ ?_⟩, isRdContinuous_const _ _,
      isRdContinuous_const _ _, fun t ht s hs ↦ ?_⟩
    · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one, isUnit_iff_ne_zero]
      simpa using hreg.regressive r hr
    · rw [mExp_smul_one hreg (T.sigma_mem hs) ht, Matrix.one_mul, Matrix.mul_one, exG]
  · refine ⟨1 / 4, by norm_num, 1, le_rfl, fun s hs t ht hst ↦ ?_⟩
    rw [mExp_smul_one hreg hs ht, one_mul]
    refine le_trans ?_ (deltaExpReal_le_exp hR hs ht hst)
    refine nrm_le_of_forall (T.deltaExpReal_pos hR ht hs).le fun v ↦ ?_
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, norm_smul, Real.norm_eq_abs,
      abs_of_pos (T.deltaExpReal_pos hR ht hs)]

end Ex43

/-! ### Example 5.8 -/

/-- **Example 5.8.** Let `0 ∈ T ⊆ [0, ∞)` with `μ ≤ 1/2`. The system with
`A(t) = [-2, 1; -1, -sin t - 2]`, `B(t) = [cos t; sin t]`, `C(t) = [1, e_{-1}(t, 0)]` is uniformly
exponentially stable and uniformly BIBO stable. -/
theorem example_5_8 (h0 : (0 : ℝ) ∈ T) (hT : ∀ t ∈ T, 0 ≤ t) (hμ : ∀ t ∈ T, T.μ t ≤ 1 / 2) :
    IsUES T (fun t ↦ !![-2, 1; -1, -Real.sin t - 2]) ∧
    IsBIBO T (fun t ↦ !![-2, 1; -1, -Real.sin t - 2]) (fun t ↦ !![Real.cos t; Real.sin t])
      (fun t ↦ !![1, T.deltaExpReal (fun _ ↦ -1) t 0]) := by
  have hrdA : T.IsRdContinuous (fun t ↦ !![-2, 1; -1, -Real.sin t - 2]) :=
    .of_continuousOn (Continuous.continuousOn (continuous_matrix fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp <;> fun_prop))
  have hrdB : T.IsRdContinuous (fun t ↦ !![Real.cos t; Real.sin t]) :=
    .of_continuousOn (Continuous.continuousOn (continuous_matrix fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp <;> fun_prop))
  have hA : IsMRegressive T (fun t ↦ !![-2, 1; -1, -Real.sin t - 2]) := by
    refine ⟨hrdA, ?_⟩
    intro t ht
    have h1 := T.mu_nonneg t
    have h2 := hμ t (T.kappa_subset ht)
    have h3 := Real.sin_le_one t
    have h4 := Real.neg_one_le_sin t
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two, isUnit_iff_ne_zero]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, ne_eq, zero_ne_one,
      one_ne_zero, not_false_eq_true, Matrix.one_apply_ne, zero_add, Matrix.cons_val_fin_one]
    have h5 : 0 ≤ T.μ t * (1 - 2 * T.μ t) * (1 - Real.sin t) :=
      mul_nonneg (mul_nonneg h1 (by linarith)) (by linarith)
    intro h6
    nlinarith [sq_nonneg (14 * T.μ t - 5)]
  have hR1 : T.IsPosRegressive (fun _ ↦ -(1 / 2 : ℝ)) :=
    ⟨isRdContinuous_const _ _, fun t ht ↦ by linarith [hμ t (T.kappa_subset ht)]⟩
  have hR2 : T.IsPosRegressive (fun _ ↦ (-1 : ℝ)) :=
    ⟨isRdContinuous_const _ _, fun t ht ↦ by linarith [hμ t (T.kappa_subset ht)]⟩
  have hU : IsUES T (fun t ↦ !![-2, 1; -1, -Real.sin t - 2]) := by
    refine isUES_of_quadratic hA (c := 1 / 2) (by norm_num) hR1 fun t ht x ↦ ?_
    have h1 := T.mu_nonneg t
    have h2 := hμ t ht
    have h3 := Real.sin_le_one t
    have h4 := Real.neg_one_le_sin t
    set s := Real.sin t
    set y := x 0
    set z := x 1
    have e : 2 * (x ⬝ᵥ (!![-2, 1; -1, -s - 2] *ᵥ x)) +
        T.μ t * ((!![-2, 1; -1, -s - 2] *ᵥ x) ⬝ᵥ (!![-2, 1; -1, -s - 2] *ᵥ x)) =
        2 * (-2 * y ^ 2 - (s + 2) * z ^ 2) +
          T.μ t * ((-2 * y + z) ^ 2 + (-y - (s + 2) * z) ^ 2) := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, y, z]
      ring
    have e2 : x ⬝ᵥ x = y ^ 2 + z ^ 2 := by simp [dotProduct, Fin.sum_univ_two, y, z, sq]
    rw [e, e2]
    have h5 : T.μ t * ((-2 * y + z) ^ 2 + (-y - (s + 2) * z) ^ 2) ≤
        1 / 2 * ((-2 * y + z) ^ 2 + (-y - (s + 2) * z) ^ 2) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    have h6 : 0 ≤ (1 - s) * (1 + s) * z ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg z)
    have h7 : 0 ≤ (1 - s) * (1 + s) * y ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg y)
    nlinarith [sq_nonneg (y - z), sq_nonneg (y + z), sq_nonneg (s * y - z),
      mul_nonneg (sub_nonneg.2 h3) (sq_nonneg (y + z)),
      mul_nonneg (sub_nonneg.2 h4) (sq_nonneg (y - z)),
      mul_nonneg (sub_nonneg.2 h3) (sq_nonneg (y - z)),
      mul_nonneg (sub_nonneg.2 h4) (sq_nonneg (y + z))]
  refine ⟨hU, theorem_5_7 (H := 1 / 2) (by norm_num) hμ hA hrdB hU (β := 2) (α := 2)
    (fun t _ ↦ ?_) fun t ht ↦ ?_⟩
  · refine (nrm_le_sum _).trans ?_
    simp only [Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton, Real.norm_eq_abs]
    have := Real.abs_cos_le_one t
    have := Real.abs_sin_le_one t
    simp
    linarith
  · refine (nrm_le_sum _).trans ?_
    have h1 := T.deltaExpReal_pos hR2 ht h0
    have h2 := (deltaExpReal_le_exp hR2 h0 ht (hT t ht)).trans
      (Real.exp_le_one_iff.2 (by linarith [hT t ht]))
    simp [Fin.sum_univ_two, abs_of_pos h1]
    linarith

/-! ### Example 5.14 -/

/-- `-a` lies in the stability region if `a > 0` and `1 - μ a > 0`. -/
theorem neg_mem_unifStabSet {a : ℝ} (ha : 0 < a) (h : ∀ t ∈ T, 0 < 1 - T.μ t * a) :
    (((-a : ℝ)) : ℂ) ∈ unifStabSet T := by
  refine ⟨⟨isRdContinuous_const _ _, fun t ht ↦ ?_⟩, a, ha, 0, fun s hs t ht _ hst ↦ ?_⟩
  · have h1 := h t (T.kappa_subset ht)
    have h2 : (1 : ℂ) + T.μ t • ((-a : ℝ) : ℂ) = ((1 - T.μ t * a : ℝ) : ℂ) := by
      rw [Complex.real_smul]; push_cast; ring
    rw [h2]
    exact_mod_cast h1.ne'
  · have h1 := T.deltaIntegral_mono (isRdContinuous_rate T ((-a : ℝ) : ℂ))
      (isRdContinuous_const T (-a)) hs ht hst fun r hr ↦ by
        have h2 := h r hr.1
        rw [rate, rate_neg h2]
        split_ifs with h0
        · exact le_rfl
        · have h3 := (T.mu_nonneg r).lt_of_ne' h0
          rw [div_le_iff₀ h3]
          linarith [Real.log_le_sub_one_of_pos h2]
    rw [T.deltaIntegral_const hs ht, smul_eq_mul] at h1
    linarith

/-- The eigenvalues of `A` are `-1/9` and `-1/6`. -/
theorem spectrum_exA : spectrum ℂ (exA.map Complex.ofRealHom) =
    {((-(1 / 9) : ℝ) : ℂ), ((-(1 / 6) : ℝ) : ℂ)} := by
  ext l
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_fin_two, Polynomial.IsRoot,
    mem_insert_iff, mem_singleton_iff]
  have : Polynomial.eval l (Polynomial.X ^ 2 -
      Polynomial.C (exA.map Complex.ofRealHom).trace * Polynomial.X +
        Polynomial.C (exA.map Complex.ofRealHom).det) =
      (l - ((-(1 / 9) : ℝ) : ℂ)) * (l - ((-(1 / 6) : ℝ) : ℂ)) := by
    simp [Matrix.trace_fin_two, Matrix.det_fin_two, exA]
    ring
  rw [this, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- **Example 5.14.** If `0 ≤ μ ≤ 4`, then the system of Example 2.8 is uniformly exponentially
stable and uniformly BIBO stable. -/
theorem example_5_14 (hμ : ∀ t ∈ T, T.μ t ≤ 4) : IsUES T (fun _ ↦ exA) ∧
    IsBIBO T (fun _ ↦ exA) (fun _ ↦ exB) (fun _ ↦ exC) := by
  have hA := isMRegressive_exA hμ
  have hU : IsUES T (fun _ ↦ exA) := by
    refine (theorem_5_4_real (H := 4) (by norm_num) hμ hA).2 ?_
    rw [spectrum_exA]
    rintro l (rfl | rfl)
    · exact neg_mem_unifStabSet (by norm_num) fun t ht ↦ by linarith [hμ t ht]
    · exact neg_mem_unifStabSet (by norm_num) fun t ht ↦ by linarith [hμ t ht]
  exact ⟨hU, (isBIBO_iff_isUES_of_rank (H := 4) (by norm_num) hμ hA rank_ctrlMatrix_ex
    rank_obsMatrix_ex).2 hU⟩

end Controllability
