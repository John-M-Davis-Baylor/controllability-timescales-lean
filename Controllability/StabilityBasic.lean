/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import Controllability.Gramian
import TimeScales.Systems.Asymptotic.DichotomyExamples

/-!
# Uniform exponential stability (Section 5.1)

## Main definitions

* `Controllability.nrm`: the matrix norm induced by the sup norm on vectors. All stability notions
  are independent of the norm.
* `Controllability.IsUES`: Definition 5.3 (Pötzsche, Siegmund, Wirth).
* `Controllability.IsUESDaCunha`: Definition 5.1 (DaCunha).

## Main statements

* `Controllability.isUESDaCunha_iff`: the two definitions agree on time scales with bounded
  graininess. (The paper says that only one implication holds in general. The implication from
  Definition 5.1 to Definition 5.3 needs no assumption on `T`.)
* `Controllability.isUES_of_integral_le`, `Controllability.isUES_of_integral_sigma_le`: bounds of
  the integral of the transition matrix, in either variable, imply uniform exponential stability.
* `Controllability.theorem_5_2`.
-/

open Set Filter Topology Matrix TimeScale TimeScale.Systems

namespace Controllability

variable {𝕂 : Type*} [RCLike 𝕂]
variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
variable {T : TimeScale} {A : ℝ → Matrix n n 𝕂}

/-! ### The matrix norm -/

section Norm

/-- The norm of a matrix, induced by the sup norm on vectors. -/
noncomputable def nrm (M : Matrix p m 𝕂) : ℝ :=
  letI := Matrix.linftyOpNormedAddCommGroup (m := p) (n := m) (α := 𝕂); ‖M‖

theorem nrm_eq (M : Matrix p m 𝕂) :
    nrm M = ((Finset.univ : Finset p).sup fun i ↦ ∑ j, ‖M i j‖₊ : NNReal) :=
  Matrix.linfty_opNorm_def M

theorem nrm_nonneg (M : Matrix p m 𝕂) : 0 ≤ nrm M := by rw [nrm_eq]; exact NNReal.coe_nonneg _

theorem continuous_nrm : Continuous (nrm : Matrix p m 𝕂 → ℝ) := by
  simp only [funext nrm_eq]
  refine NNReal.continuous_coe.comp (Continuous.finset_sup_apply fun i _ ↦ ?_)
  exact continuous_finsetSum _ fun j _ ↦ (continuous_id.matrix_elem i j).nnNorm

theorem norm_mulVec_le (M : Matrix p m 𝕂) (v : m → 𝕂) : ‖M *ᵥ v‖ ≤ nrm M * ‖v‖ :=
  Matrix.linfty_opNorm_mulVec M v

theorem nrm_mul_le (M : Matrix p n 𝕂) (N : Matrix n m 𝕂) : nrm (M * N) ≤ nrm M * nrm N :=
  Matrix.linfty_opNorm_mul M N

theorem nrm_add_le (M N : Matrix p m 𝕂) : nrm (M + N) ≤ nrm M + nrm N :=
  letI := Matrix.linftyOpNormedAddCommGroup (m := p) (n := m) (α := 𝕂); norm_add_le M N

theorem nrm_neg (M : Matrix p m 𝕂) : nrm (-M) = nrm M :=
  letI := Matrix.linftyOpNormedAddCommGroup (m := p) (n := m) (α := 𝕂); norm_neg M

theorem nrm_le_of_forall {M : Matrix p m 𝕂} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v, ‖M *ᵥ v‖ ≤ c * ‖v‖) : nrm M ≤ c := by
  classical
  have := Matrix.linfty_opNorm_eq_opNorm M
  rw [nrm, this]
  exact ContinuousLinearMap.opNorm_le_bound _ hc h

theorem norm_entry_le (M : Matrix p m 𝕂) (i : p) (j : m) : ‖M i j‖ ≤ nrm M := by
  rw [nrm_eq]
  have h1 : ‖M i j‖₊ ≤ ∑ j, ‖M i j‖₊ :=
    Finset.single_le_sum (f := fun j ↦ ‖M i j‖₊) (fun _ _ ↦ zero_le) (Finset.mem_univ j)
  exact_mod_cast h1.trans (Finset.le_sup (f := fun i ↦ ∑ j, ‖M i j‖₊) (Finset.mem_univ i))

theorem nrm_le_sum (M : Matrix p m 𝕂) : nrm M ≤ ∑ i, ∑ j, ‖M i j‖ := by
  rw [nrm_eq]
  have : ((Finset.univ : Finset p).sup fun i ↦ ∑ j, ‖M i j‖₊) ≤ ∑ i, ∑ j, ‖M i j‖₊ :=
    Finset.sup_le fun i hi ↦
      Finset.single_le_sum (f := fun i ↦ ∑ j, ‖M i j‖₊) (fun _ _ ↦ zero_le) hi
  have h2 := NNReal.coe_le_coe.2 this
  push_cast at h2
  simpa using h2

theorem nrm_one_le : nrm (1 : Matrix n n 𝕂) ≤ 1 :=
  nrm_le_of_forall zero_le_one fun v ↦ by simp

theorem rd_nrm {F : ℝ → Matrix p m 𝕂} (hF : T.IsRdContinuous F) :
    T.IsRdContinuous (fun t ↦ nrm (F t)) := hF.comp_continuous continuous_nrm

/-- The norm of an integral is at most the integral of the norm. -/
theorem nrm_mIntegral_le {F : ℝ → Matrix p m 𝕂} (hF : T.IsRdContinuous F) {a b : ℝ} (ha : a ∈ T)
    (hb : b ∈ T) (hab : a ≤ b) :
    nrm (mIntegral T F a b) ≤ T.deltaIntegral (fun t ↦ nrm (F t)) a b := by
  have h0 : 0 ≤ T.deltaIntegral (fun t ↦ nrm (F t)) a b := by
    have := T.deltaIntegral_mono (isRdContinuous_const T (0 : ℝ)) (rd_nrm hF) ha hb hab
      fun t _ ↦ nrm_nonneg (F t)
    simpa [T.deltaIntegral_const ha hb] using this
  refine nrm_le_of_forall h0 fun v ↦ ?_
  rw [mIntegral_mulVec hF ha hb]
  refine (T.norm_deltaIntegral_le_deltaIntegral_norm hab).trans ?_
  rw [mul_comm, ← T.deltaIntegral_const_mul]
  exact T.deltaIntegral_mono (rdMulVec hF (isRdContinuous_const T v)).norm
    ((isRdContinuous_const T _).mul (rd_nrm hF)) ha hb hab
    fun t _ ↦ (norm_mulVec_le _ _).trans_eq (mul_comm _ _)

end Norm

/-! ### Definitions -/

/-- **Definition 5.3** (Pötzsche, Siegmund, Wirth). Uniform exponential stability. -/
def IsUES (T : TimeScale) (A : ℝ → Matrix n n 𝕂) : Prop :=
  ∃ α > 0, ∃ K ≥ 1, ∀ t₀ ∈ T, ∀ t ∈ T, t₀ ≤ t →
    nrm (mExp T A t t₀) ≤ K * Real.exp (-α * (t - t₀))

/-- **Definition 5.1** (DaCunha). Uniform exponential stability, with a generalized exponential as
the bound. -/
def IsUESDaCunha (T : TimeScale) (A : ℝ → Matrix n n 𝕂) : Prop :=
  ∃ γ > 0, ∃ l > 0, T.IsPosRegressive (fun _ ↦ -l) ∧ ∀ x : ℝ → n → 𝕂, IsVSolution T A 0 x →
    ∀ t₀ ∈ T, ∀ t ∈ T, t₀ ≤ t → ‖x t‖ ≤ ‖x t₀‖ * γ * T.deltaExpReal (fun _ ↦ -l) t t₀

/-! ### The exponential `e_{-λ}` -/

section Exp

variable {l : ℝ} {s t : ℝ}

theorem rate_neg {h : ℝ} (hl : 0 < 1 - h * l) :
    hilgerGrowthRate h ((-l : ℝ) : ℂ) = if h = 0 then -l else Real.log (1 - h * l) / h := by
  split_ifs with h0
  · rw [h0, hilgerGrowthRate_zero, Complex.ofReal_re]
  · rw [hilgerGrowthRate_of_ne_zero h0]
    congr 2
    rw [show (1 + (h : ℂ) * ((-l : ℝ) : ℂ)) = ((1 - h * l : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg hl.le]

theorem deltaExpReal_eq_exp (hl : T.IsPosRegressive (fun _ ↦ -l)) (hs : s ∈ T) (ht : t ∈ T)
    (hst : s ≤ t) : T.deltaExpReal (fun _ ↦ -l) t s =
      Real.exp (T.deltaIntegral (fun r ↦ hilgerGrowthRate (T.μ r) ((-l : ℝ) : ℂ)) s t) := by
  have h := norm_deltaExp (T := T) (p := fun _ ↦ ((-l : ℝ) : ℂ)) (isRdContinuous_const T _) hs ht
    hst
  rw [← T.ofReal_deltaExpReal hl.isRegressive ht hs, Complex.norm_real,
    Real.norm_of_nonneg (T.deltaExpReal_pos hl ht hs).le] at h
  exact h

theorem rd_rate (l : ℝ) :
    T.IsRdContinuous (fun r ↦ hilgerGrowthRate (T.μ r) ((-l : ℝ) : ℂ)) :=
  (T.isRdContinuous_cylinder (isRdContinuous_const T _)).comp_continuous Complex.continuous_re

/-- `e_{-λ}(t, s) ≤ e^{-λ(t - s)}` for `s ≤ t`. -/
theorem deltaExpReal_le_exp (hl : T.IsPosRegressive (fun _ ↦ -l)) (hs : s ∈ T) (ht : t ∈ T)
    (hst : s ≤ t) : T.deltaExpReal (fun _ ↦ -l) t s ≤ Real.exp (-l * (t - s)) := by
  rw [deltaExpReal_eq_exp hl hs ht hst, Real.exp_le_exp]
  have := T.deltaIntegral_mono (rd_rate l) (isRdContinuous_const T (-l)) hs ht hst fun r hr ↦ by
    have h1 := hl.one_add_mu_mul_pos hr.1
    rw [rate_neg (by linarith)]
    split_ifs with h0
    · exact le_rfl
    · have hpos : 0 < T.μ r := lt_of_le_of_ne (T.mu_nonneg r) (Ne.symm h0)
      rw [div_le_iff₀ hpos]
      have := Real.log_le_sub_one_of_pos (show 0 < 1 - T.μ r * l by linarith)
      linarith
  rw [T.deltaIntegral_const hs ht, smul_eq_mul] at this
  linarith

/-- The rate `λ` with `1 - λ H = e^{-α H}`. -/
noncomputable def rateOf (α H : ℝ) : ℝ := (1 - Real.exp (-α * H)) / H

theorem rateOf_pos {α H : ℝ} (hα : 0 < α) (hH : 0 < H) : 0 < rateOf α H := by
  refine div_pos (sub_pos.2 ?_) hH
  rw [← Real.exp_zero, Real.exp_lt_exp]; nlinarith

theorem exp_le_one_sub {α H h : ℝ} (hH : 0 < H) (h0 : 0 ≤ h) (hh : h ≤ H) :
    Real.exp (-α * h) ≤ 1 - h * rateOf α H := by
  have := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (-α * H))
    (show 0 ≤ 1 - h / H from sub_nonneg.2 ((div_le_one hH).2 hh)) (div_nonneg h0 hH.le)
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at this
  rw [show h / H * (-α * H) = -α * h by field_simp] at this
  refine this.trans_eq ?_
  rw [rateOf]; ring

theorem isPosRegressive_rateOf {α H : ℝ} (hH : 0 < H) (hμ : ∀ t ∈ T, T.μ t ≤ H) :
    T.IsPosRegressive (fun _ ↦ -rateOf α H) :=
  ⟨isRdContinuous_const T _, fun t ht ↦ by
    have := exp_le_one_sub (α := α) hH (T.mu_nonneg t) (hμ t (T.kappa_subset ht))
    have := Real.exp_pos (-α * T.μ t)
    linarith⟩

/-- `e^{-α(t - s)} ≤ e_{-λ}(t, s)` for `s ≤ t`, where `1 - λ H = e^{-α H}` and `μ ≤ H`. -/
theorem exp_le_deltaExpReal {α H : ℝ} (hH : 0 < H) (hμ : ∀ t ∈ T, T.μ t ≤ H)
    (hs : s ∈ T) (ht : t ∈ T) (hst : s ≤ t) :
    Real.exp (-α * (t - s)) ≤ T.deltaExpReal (fun _ ↦ -rateOf α H) t s := by
  rw [deltaExpReal_eq_exp (isPosRegressive_rateOf hH hμ) hs ht hst, Real.exp_le_exp]
  have := T.deltaIntegral_mono (isRdContinuous_const T (-α)) (rd_rate (rateOf α H)) hs ht hst
    fun r hr ↦ by
      have h1 := exp_le_one_sub (α := α) hH (T.mu_nonneg r) (hμ r hr.1)
      have h2 := Real.exp_pos (-α * T.μ r)
      rw [rate_neg (h2.trans_le h1)]
      split_ifs with h0
      · rw [neg_le_neg_iff, rateOf, div_le_iff₀ hH]
        have := Real.add_one_le_exp (-α * H)
        linarith
      · have hpos : 0 < T.μ r := lt_of_le_of_ne (T.mu_nonneg r) (Ne.symm h0)
        rw [le_div_iff₀ hpos]
        exact (Real.le_log_iff_exp_le (h2.trans_le h1)).2 h1
  rw [T.deltaIntegral_const hs ht, smul_eq_mul] at this
  linarith

theorem rd_deltaExpReal (hl : T.IsPosRegressive (fun _ ↦ -l)) (hs : s ∈ T) :
    T.IsRdContinuous (fun r ↦ T.deltaExpReal (fun _ ↦ -l) r s) :=
  .of_continuousOn (T.continuousOn_of_hasDeltaDerivAt fun _ hr ↦
    T.hasDeltaDerivAt_deltaExpReal hl.isRegressive hs (T.kappa_subset hr))

theorem rd_deltaExpReal_second (hl : T.IsPosRegressive (fun _ ↦ -l)) (ht : t ∈ T) :
    T.IsRdContinuous (fun r ↦ T.deltaExpReal (fun _ ↦ -l) t (T.σ r)) :=
  (IsRdContinuous.of_continuousOn (T.continuousOn_of_hasDeltaDerivAt fun _ hr ↦
    T.hasDeltaDerivAt_deltaExpReal_second hl.isRegressive ht (T.kappa_subset hr))).sigmaComp

/-- `∫_τ^t e_{-λ}(s, τ) Δs ≤ 1/λ`. -/
theorem integral_deltaExpReal_le (hl0 : 0 < l) (hl : T.IsPosRegressive (fun _ ↦ -l)) (hs : s ∈ T)
    (ht : t ∈ T) : T.deltaIntegral (fun r ↦ T.deltaExpReal (fun _ ↦ -l) r s) s t ≤ 1 / l := by
  have h := T.deltaIntegral_eq_sub_of_hasDeltaDerivAt
    ((isRdContinuous_const T (-l)).mul (rd_deltaExpReal hl hs))
    (fun r hr ↦ T.hasDeltaDerivAt_deltaExpReal hl.isRegressive hs (T.kappa_subset hr)) hs ht
  rw [T.deltaIntegral_const_mul, T.deltaExpReal_self] at h
  have := T.deltaExpReal_pos hl ht hs
  rw [le_div_iff₀ hl0]
  linarith

/-- `∫_τ^t e_{-λ}(t, σ(s)) Δs ≤ 1/λ`. -/
theorem integral_deltaExpReal_second_le (hl0 : 0 < l) (hl : T.IsPosRegressive (fun _ ↦ -l))
    (hs : s ∈ T) (ht : t ∈ T) :
    T.deltaIntegral (fun r ↦ T.deltaExpReal (fun _ ↦ -l) t (T.σ r)) s t ≤ 1 / l := by
  have h := T.deltaIntegral_eq_sub_of_hasDeltaDerivAt
    ((isRdContinuous_const T (- -l)).mul (rd_deltaExpReal_second hl ht))
    (fun r hr ↦ T.hasDeltaDerivAt_deltaExpReal_second hl.isRegressive ht (T.kappa_subset hr)) hs ht
  rw [T.deltaIntegral_const_mul, T.deltaExpReal_self] at h
  have := T.deltaExpReal_pos hl ht hs
  rw [le_div_iff₀ hl0]
  linarith

end Exp

/-! ### Comparison of the definitions -/

/-- DaCunha's definition in terms of the transition matrix. -/
theorem isUESDaCunha_iff_nrm (hA : IsMRegressive T A) : IsUESDaCunha T A ↔
    ∃ γ > 0, ∃ l > 0, T.IsPosRegressive (fun _ ↦ -l) ∧ ∀ t₀ ∈ T, ∀ t ∈ T, t₀ ≤ t →
      nrm (mExp T A t t₀) ≤ γ * T.deltaExpReal (fun _ ↦ -l) t t₀ := by
  constructor
  · rintro ⟨γ, hγ, l, hl, hR, h⟩
    refine ⟨γ, hγ, l, hl, hR, fun t₀ h₀ t ht h₀t ↦ nrm_le_of_forall
      (mul_pos hγ (T.deltaExpReal_pos hR ht h₀)).le fun v ↦ ?_⟩
    have := h _ ((isMSolution_mExp hA h₀).mulVec v) t₀ h₀ t ht h₀t
    simp only [mExp_self hA h₀, Matrix.one_mulVec] at this
    linarith
  · rintro ⟨γ, hγ, l, hl, hR, h⟩
    refine ⟨γ, hγ, l, hl, hR, fun x hx t₀ h₀ t ht h₀t ↦ ?_⟩
    have key : x t = mExp T A t t₀ *ᵥ x t₀ :=
      hx.eq_of_eq hA (isRdContinuous_const T 0) ((isMSolution_mExp hA h₀).mulVec _) h₀
        (by simp [mExp_self hA h₀]) t ht
    rw [key]
    refine (norm_mulVec_le _ _).trans ?_
    have := mul_le_mul_of_nonneg_right (h t₀ h₀ t ht h₀t) (norm_nonneg (x t₀))
    linarith

/-- Definition 5.1 implies Definition 5.3, on every time scale. -/
theorem IsUESDaCunha.isUES (hA : IsMRegressive T A) (h : IsUESDaCunha T A) : IsUES T A := by
  obtain ⟨γ, hγ, l, hl, hR, h⟩ := (isUESDaCunha_iff_nrm hA).1 h
  refine ⟨l, hl, max γ 1, le_max_right _ _, fun t₀ h₀ t ht h₀t ↦ (h t₀ h₀ t ht h₀t).trans ?_⟩
  exact mul_le_mul (le_max_left _ _) (deltaExpReal_le_exp hR h₀ ht h₀t)
    (T.deltaExpReal_pos hR ht h₀).le (hγ.le.trans (le_max_left _ _))

/-- Definition 5.3 gives a bound by a generalized exponential, if the graininess is bounded. -/
theorem IsUES.exists_deltaExpReal {H : ℝ} (hH : 0 < H) (hμ : ∀ t ∈ T, T.μ t ≤ H)
    (h : IsUES T A) : ∃ γ > 0, ∃ l > 0, T.IsPosRegressive (fun _ ↦ -l) ∧
      ∀ t₀ ∈ T, ∀ t ∈ T, t₀ ≤ t →
        nrm (mExp T A t t₀) ≤ γ * T.deltaExpReal (fun _ ↦ -l) t t₀ := by
  obtain ⟨α, hα, K, hK, h⟩ := h
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  exact ⟨K, hK0, rateOf α H, rateOf_pos hα hH, isPosRegressive_rateOf hH hμ,
    fun t₀ h₀ t ht h₀t ↦ (h t₀ h₀ t ht h₀t).trans
      (mul_le_mul_of_nonneg_left (exp_le_deltaExpReal hH hμ h₀ ht h₀t) hK0.le)⟩

/-- **Definitions 5.1 and 5.3 agree** when the graininess is bounded. -/
theorem isUESDaCunha_iff {H : ℝ} (hH : 0 < H) (hμ : ∀ t ∈ T, T.μ t ≤ H)
    (hA : IsMRegressive T A) : IsUESDaCunha T A ↔ IsUES T A :=
  ⟨fun h ↦ h.isUES hA, fun h ↦ (isUESDaCunha_iff_nrm hA).2 (h.exists_deltaExpReal hH hμ)⟩

/-! ### Integral bounds -/

/-- If the graininess is at most `H`, there is a point of `T` in `[x, x + H]`. -/
theorem exists_mem_Icc {H : ℝ} (hH : 0 < H) (hμ : ∀ t ∈ T, T.μ t ≤ H) {r x t : ℝ} (hr : r ∈ T)
    (hrx : r ≤ x) (ht : t ∈ T) (hxt : x ≤ t) : ∃ s ∈ T, x ≤ s ∧ s ≤ x + H := by
  have hc : IsCompact ((T : Set ℝ) ∩ Icc r x) := isCompact_Icc.inter_left T.isClosed
  obtain ⟨y, ⟨hy, hry, hyx⟩, hmax⟩ := hc.exists_isGreatest ⟨r, hr, le_rfl, hrx⟩
  rcases eq_or_lt_of_le hyx with rfl | hlt
  · exact ⟨y, hy, le_rfl, by linarith⟩
  have hσ : x < T.σ y := by
    by_contra hle
    push Not at hle
    have h1 : T.σ y = y :=
      le_antisymm (hmax ⟨T.sigma_mem hy, hry.trans (T.le_sigma y), hle⟩) (T.le_sigma y)
    have hrd : T.IsRightDense y := ⟨hy, h1, t, ht, hlt.trans_le hxt⟩
    obtain ⟨s, hs, h2, h3⟩ := (T.isRightDense_iff hy).1 hrd (x - y) (sub_pos.2 hlt)
    exact absurd (hmax ⟨hs, hry.trans h2.le, by linarith⟩) (not_le.2 h2)
  refine ⟨T.σ y, T.sigma_mem hy, hσ.le, ?_⟩
  have h1 := hμ y hy
  have h2 : T.σ y = y + T.μ y := by simp [TimeScale.μ]
  linarith

/-- A submultiplicative bounded function that is at most `1/2` after time `L` decays
exponentially. -/
theorem exists_exp_bound {H : ℝ} (hH : 0 < H) (hμ : ∀ t ∈ T, T.μ t ≤ H) {f : ℝ → ℝ → ℝ}
    {K L : ℝ} (hK : 1 ≤ K) (hL : 0 < L) (h0 : ∀ t s, 0 ≤ f t s)
    (hmul : ∀ s ∈ T, ∀ r ∈ T, ∀ t ∈ T, s ≤ r → r ≤ t → f t s ≤ f t r * f r s)
    (hb : ∀ s ∈ T, ∀ t ∈ T, s ≤ t → f t s ≤ K)
    (hhalf : ∀ s ∈ T, ∀ t ∈ T, s + L ≤ t → f t s ≤ 1 / 2) :
    ∃ α > 0, ∃ K' ≥ 1, ∀ s ∈ T, ∀ t ∈ T, s ≤ t → f t s ≤ K' * Real.exp (-α * (t - s)) := by
  have hLH : 0 < L + H := by linarith
  have hiter : ∀ k : ℕ, ∀ s ∈ T, ∀ t ∈ T, s + k * (L + H) ≤ t → f t s ≤ K * (1 / 2) ^ k := by
    intro k
    induction k with
    | zero => intro s hs t ht h; simpa using hb s hs t ht (by simpa using h)
    | succ k ih =>
      intro s hs t ht h
      push_cast at h
      have hk : (0 : ℝ) ≤ k * (L + H) := by positivity
      obtain ⟨r, hr, h1, h2⟩ := exists_mem_Icc hH hμ hs (show s ≤ s + L by linarith) ht
        (by linarith)
      refine (hmul s hs r hr t ht (by linarith) (by linarith)).trans ?_
      rw [pow_succ, ← mul_assoc]
      exact mul_le_mul (ih r hr t ht (by linarith)) (hhalf s hs r hr h1) (h0 _ _)
        (by positivity)
  refine ⟨Real.log 2 / (L + H), div_pos (Real.log_pos one_lt_two) hLH, 2 * K, by linarith,
    fun s hs t ht hst ↦ ?_⟩
  set k := ⌊(t - s) / (L + H)⌋₊
  have h1 : (k : ℝ) ≤ (t - s) / (L + H) := Nat.floor_le (div_nonneg (sub_nonneg.2 hst) hLH.le)
  have h2 : (t - s) / (L + H) < k + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hLH] at h1
  refine (hiter k s hs t ht (by linarith)).trans ?_
  have h3 : ((1 : ℝ) / 2) ^ k = Real.exp (-Real.log 2 * k) := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_neg, Real.exp_log two_pos, one_div]
  have h4 : 2 * Real.exp (-(Real.log 2 / (L + H)) * (t - s)) =
      Real.exp (Real.log 2 - Real.log 2 * ((t - s) / (L + H))) := by
    rw [sub_eq_add_neg (Real.log 2), Real.exp_add, Real.exp_log two_pos]
    congr 2; ring
  have h5 : Real.exp (-Real.log 2 * k) ≤ 2 * Real.exp (-(Real.log 2 / (L + H)) * (t - s)) := by
    rw [h4, Real.exp_le_exp]
    nlinarith [Real.log_pos one_lt_two]
  rw [h3]
  nlinarith

/-- The fundamental theorem of calculus for matrix functions. -/
theorem mIntegral_eq_sub {F F' : ℝ → Matrix p m 𝕂} (hF' : T.IsRdContinuous F')
    (h : ∀ t ∈ T.kappa, HasMDerivAt T F (F' t) t) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) :
    mIntegral T F' a b = F b - F a := by
  ext i j
  exact T.deltaIntegral_eq_sub_of_hasDeltaDerivAt (hF'.entry i j) (fun t ht ↦ h t ht i j) ha hb

theorem integral_nonneg {f : ℝ → ℝ} (hf : T.IsRdContinuous f) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≤ b) (h : ∀ t ∈ T, a ≤ t → t < b → 0 ≤ f t) : 0 ≤ T.deltaIntegral f a b := by
  have := T.deltaIntegral_mono (isRdContinuous_const T (0 : ℝ)) hf ha hb hab
    fun t ht ↦ h t ht.1 ht.2.1 ht.2.2
  simpa [T.deltaIntegral_const ha hb] using this

theorem isUES_of_mul_le {H : ℝ} (hH : 0 < H) (hμ : ∀ t ∈ T, T.μ t ≤ H) (hA : IsMRegressive T A)
    {K M : ℝ} (hb : ∀ s ∈ T, ∀ t ∈ T, s ≤ t → nrm (mExp T A t s) ≤ K)
    (h : ∀ s ∈ T, ∀ t ∈ T, s ≤ t → (t - s) * nrm (mExp T A t s) ≤ M) : IsUES T A := by
  refine exists_exp_bound hH hμ (f := fun t s ↦ nrm (mExp T A t s)) (K := max K 1)
    (L := 2 * max M 1) (le_max_right _ _) (by positivity) (fun _ _ ↦ nrm_nonneg _) ?_ ?_ ?_
  · intro s hs r hr t ht _ _
    rw [← mExp_mul_mExp hA hs hr ht]
    exact nrm_mul_le _ _
  · exact fun s hs t ht hst ↦ (hb s hs t ht hst).trans (le_max_left _ _)
  · intro s hs t ht hst
    have h1 : 1 ≤ max M 1 := le_max_right _ _
    have h2 := (h s hs t ht (by linarith)).trans (le_max_left M 1)
    have h3 := nrm_nonneg (mExp T A t s)
    have h4 : 2 * max M 1 * nrm (mExp T A t s) ≤ max M 1 :=
      (mul_le_mul_of_nonneg_right (by linarith) h3).trans h2
    nlinarith

/-- If `∫_{t₀}^t ‖Φ_A(s, t₀)‖ Δs ≤ β` for all `t₀ ≤ t`, and `A` is bounded, then the system is
uniformly exponentially stable. -/
theorem isUES_of_integral_le {H : ℝ} (hH : 0 < H) (hμ : ∀ t ∈ T, T.μ t ≤ H)
    (hA : IsMRegressive T A) {a : ℝ} (ha : ∀ t ∈ T, nrm (A t) ≤ a) {β : ℝ}
    (h : ∀ t₀ ∈ T, ∀ t ∈ T, t₀ ≤ t → T.deltaIntegral (fun s ↦ nrm (mExp T A s t₀)) t₀ t ≤ β) :
    IsUES T A := by
  have hb : ∀ s ∈ T, ∀ t ∈ T, s ≤ t → nrm (mExp T A t s) ≤ a * β + 1 := by
    intro s hs t ht hst
    have hrd := rd_mExp hA hs
    have h1 := mIntegral_eq_sub (rdMul hA.rdContinuous hrd)
      (fun r hr ↦ hasMDerivAt_mExp hA hs hr) hs ht
    rw [mExp_self hA hs, eq_sub_iff_add_eq] at h1
    rw [← h1]
    have ha0 : 0 ≤ a := (nrm_nonneg _).trans (ha s hs)
    refine (nrm_add_le _ _).trans (add_le_add ?_ nrm_one_le)
    refine (nrm_mIntegral_le (rdMul hA.rdContinuous hrd) hs ht hst).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h s hs t ht hst) ha0)
    rw [← T.deltaIntegral_const_mul]
    exact T.deltaIntegral_mono (rd_nrm (rdMul hA.rdContinuous hrd))
      ((isRdContinuous_const T a).mul (rd_nrm hrd)) hs ht hst fun r hr ↦
        (nrm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (ha r hr.1) (nrm_nonneg _))
  refine isUES_of_mul_le hH hμ hA hb (M := (a * β + 1) * β) fun s hs t ht hst ↦ ?_
  have hK : 0 ≤ a * β + 1 := (nrm_nonneg _).trans (hb s hs s hs le_rfl)
  have hrd := rd_nrm (rd_mExp hA hs)
  rw [← smul_eq_mul, ← T.deltaIntegral_const hs ht]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h s hs t ht hst) hK)
  rw [← T.deltaIntegral_const_mul]
  refine T.deltaIntegral_mono (isRdContinuous_const T _) ((isRdContinuous_const T _).mul hrd)
    hs ht hst fun r hr ↦ ?_
  rw [← mExp_mul_mExp hA hs hr.1 ht]
  exact (nrm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hb r hr.1 t ht hr.2.2.le)
    (nrm_nonneg _))

/-- If `∫_τ^t ‖Φ_A(t, σ(s))‖ Δs ≤ ρ` for all `τ ≤ t`, and `A` is bounded, then the system is
uniformly exponentially stable. -/
theorem isUES_of_integral_sigma_le {H : ℝ} (hH : 0 < H) (hμ : ∀ t ∈ T, T.μ t ≤ H)
    (hA : IsMRegressive T A) {a : ℝ} (ha : ∀ t ∈ T, nrm (A t) ≤ a) {ρ : ℝ}
    (h : ∀ τ ∈ T, ∀ t ∈ T, τ ≤ t →
      T.deltaIntegral (fun s ↦ nrm (mExp T A t (T.σ s))) τ t ≤ ρ) : IsUES T A := by
  have hb : ∀ s ∈ T, ∀ t ∈ T, s ≤ t → nrm (mExp T A t s) ≤ a * ρ + 1 := by
    intro s hs t ht hst
    have hrd := rd_mExp_sigma hA ht
    have h1 := mIntegral_eq_sub (rdMul hrd hA.rdContinuous).neg
      (fun r hr ↦ hasMDerivAt_mExp_left hA ht hr) hs ht
    rw [mExp_self hA ht, eq_sub_iff_add_eq] at h1
    have h2 : mExp T A t s = -mIntegral T (fun r ↦ -(mExp T A t (T.σ r) * A r)) s t + 1 := by
      rw [← h1]; abel
    rw [h2]
    have ha0 : 0 ≤ a := (nrm_nonneg _).trans (ha s hs)
    refine (nrm_add_le _ _).trans (add_le_add ?_ nrm_one_le)
    rw [nrm_neg]
    refine (nrm_mIntegral_le (rdMul hrd hA.rdContinuous).neg hs ht hst).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h s hs t ht hst) ha0)
    rw [← T.deltaIntegral_const_mul]
    exact T.deltaIntegral_mono (rd_nrm (rdMul hrd hA.rdContinuous).neg)
      ((isRdContinuous_const T a).mul (rd_nrm hrd)) hs ht hst fun r hr ↦ by
        rw [nrm_neg, mul_comm a]
        exact (nrm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (ha r hr.1) (nrm_nonneg _))
  refine isUES_of_mul_le hH hμ hA hb (M := (a * ρ + 1) * ρ) fun s hs t ht hst ↦ ?_
  have hK : 0 ≤ a * ρ + 1 := (nrm_nonneg _).trans (hb s hs s hs le_rfl)
  have hrd := rd_nrm (rd_mExp_sigma hA ht)
  rw [← smul_eq_mul, ← T.deltaIntegral_const hs ht]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h s hs t ht hst) hK)
  rw [← T.deltaIntegral_const_mul]
  refine T.deltaIntegral_mono (isRdContinuous_const T _) ((isRdContinuous_const T _).mul hrd)
    hs ht hst fun r hr ↦ ?_
  have hσ := T.sigma_mem hr.1
  rw [← mExp_mul_mExp hA hs hσ ht, mul_comm (a * ρ + 1)]
  exact (nrm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
    (hb s hs _ hσ (hr.2.1.trans (T.le_sigma r))) (nrm_nonneg _))

/-- Uniform exponential stability bounds `∫_{t₀}^t ‖Φ_A(s, t₀)‖ Δs`. -/
theorem IsUES.integral_le {H : ℝ} (hH : 0 < H) (hμ : ∀ t ∈ T, T.μ t ≤ H)
    (hA : IsMRegressive T A) (h : IsUES T A) : ∃ β > 0, ∀ t₀ ∈ T, ∀ t ∈ T, t₀ ≤ t →
      T.deltaIntegral (fun s ↦ nrm (mExp T A s t₀)) t₀ t ≤ β := by
  obtain ⟨γ, hγ, l, hl, hR, h⟩ := h.exists_deltaExpReal hH hμ
  refine ⟨γ * (1 / l), by positivity, fun t₀ h₀ t ht h₀t ↦ ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (integral_deltaExpReal_le hl hR h₀ ht) hγ.le)
  rw [← T.deltaIntegral_const_mul]
  exact T.deltaIntegral_mono (rd_nrm (rd_mExp hA h₀))
    ((isRdContinuous_const T _).mul (rd_deltaExpReal hR h₀)) h₀ ht h₀t
    fun s hs ↦ h t₀ h₀ s hs.1 hs.2.1

/-- Uniform exponential stability bounds `∫_τ^t ‖Φ_A(t, σ(s))‖ Δs`. -/
theorem IsUES.integral_sigma_le {H : ℝ} (hH : 0 < H) (hμ : ∀ t ∈ T, T.μ t ≤ H)
    (hA : IsMRegressive T A) (h : IsUES T A) : ∃ ρ > 0, ∀ τ ∈ T, ∀ t ∈ T, τ ≤ t →
      T.deltaIntegral (fun s ↦ nrm (mExp T A t (T.σ s))) τ t ≤ ρ := by
  obtain ⟨γ, hγ, l, hl, hR, h⟩ := h.exists_deltaExpReal hH hμ
  refine ⟨γ * (1 / l), by positivity, fun τ hτ t ht hτt ↦ ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (integral_deltaExpReal_second_le hl hR hτ ht) hγ.le)
  rw [← T.deltaIntegral_const_mul]
  exact T.deltaIntegral_mono (rd_nrm (rd_mExp_sigma hA ht))
    ((isRdContinuous_const T _).mul (rd_deltaExpReal_second hR ht)) hτ ht hτt
    fun s hs ↦ h _ (T.sigma_mem hs.1) t ht (T.sigma_le_of_lt ht hs.2.2)

/-- **Theorem 5.2**, with a bound that is uniform in `t₀`. On a time scale with bounded graininess,
the time invariant regressive system is uniformly exponentially stable iff there is `β > 0` with
`∫_{t₀}^t ‖e_A(s, t₀)‖ Δs ≤ β` for all `t₀ ≤ t`. -/
theorem theorem_5_2 {A : Matrix n n 𝕂} {H : ℝ} (hH : 0 < H) (hμ : ∀ t ∈ T, T.μ t ≤ H)
    (hA : IsMRegressive T (fun _ ↦ A)) : IsUES T (fun _ ↦ A) ↔
      ∃ β > 0, ∀ t₀ ∈ T, ∀ t ∈ T, t₀ ≤ t →
        T.deltaIntegral (fun s ↦ nrm (mExp T (fun _ ↦ A) s t₀)) t₀ t ≤ β :=
  ⟨fun h ↦ h.integral_le hH hμ hA, fun ⟨_, _, h⟩ ↦
    isUES_of_integral_le hH hμ hA (fun _ _ ↦ le_rfl) h⟩

end Controllability
