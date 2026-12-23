/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import Controllability.Basic

/-!
# Gramian conditions (Theorems 2.2 and 3.2)

## Main definitions

* `Controllability.ctrlGramian`: `∫ Φ_A(t₀, σ(t)) B(t) B(t)ᴴ Φ_A(t₀, σ(t))ᴴ Δt`.
* `Controllability.obsGramian`: `∫ Φ_A(t, t₀)ᴴ C(t)ᴴ C(t) Φ_A(t, t₀) Δt`.

## Main statements

* `Controllability.theorem_2_2`: controllable iff the controllability Gramian is invertible.
* `Controllability.theorem_3_2`: observable iff the observability Gramian is invertible.
* `Controllability.ctrlGramian_posDef_iff`, `Controllability.obsGramian_posDef_iff`: the remarks
  that the Gramians are positive semidefinite, and positive definite exactly in the good case.
-/

open Set Filter Topology Matrix TimeScale TimeScale.Systems
open scoped ComplexOrder

namespace Controllability

variable {𝕂 : Type*} [RCLike 𝕂]
variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
variable {T : TimeScale} {A : ℝ → Matrix n n 𝕂} {B : ℝ → Matrix n m 𝕂} {C : ℝ → Matrix p n 𝕂}
variable {t₀ tf : ℝ}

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

/-- The function `t ↦ Φ_A(t₀, σ(t)) B(t)`. -/
noncomputable def ctrlKernel (T : TimeScale) (A : ℝ → Matrix n n 𝕂) (B : ℝ → Matrix n m 𝕂)
    (t₀ t : ℝ) :
    Matrix n m 𝕂 := mExp T A t₀ (T.σ t) * B t

/-- The controllability Gramian `G_C(t₀, t_f)`. -/
noncomputable def ctrlGramian (T : TimeScale) (A : ℝ → Matrix n n 𝕂) (B : ℝ → Matrix n m 𝕂)
    (t₀ tf : ℝ) : Matrix n n 𝕂 :=
  mIntegral T (fun t ↦ mExp T A t₀ (T.σ t) * B t * (B t)ᴴ * (mExp T A t₀ (T.σ t))ᴴ) t₀ tf

/-- The observability Gramian `G_O(t₀, t_f)`. -/
noncomputable def obsGramian (T : TimeScale) (A : ℝ → Matrix n n 𝕂) (C : ℝ → Matrix p n 𝕂)
    (t₀ tf : ℝ) : Matrix n n 𝕂 :=
  mIntegral T (fun t ↦ (mExp T A t t₀)ᴴ * (C t)ᴴ * C t * mExp T A t t₀) t₀ tf

theorem ctrlGramian_eq_gram :
    ctrlGramian T A B t₀ tf = gram T (fun t ↦ (ctrlKernel T A B t₀ t)ᴴ) t₀ tf := by
  simp only [ctrlGramian, gram, ctrlKernel, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

omit [Fintype m] in
theorem obsGramian_eq_gram :
    obsGramian T A C t₀ tf = gram T (fun t ↦ C t * mExp T A t t₀) t₀ tf := by
  simp only [obsGramian, gram, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem continuousOn_mExp_left (hA : IsMRegressive T A) {c : ℝ} (hc : c ∈ T) :
    ContinuousOn (fun r ↦ mExp T A c r) (T : Set ℝ) := fun r hr ↦
  continuousWithinAt_pi.mpr fun i ↦ continuousWithinAt_pi.mpr fun j ↦
    (T.continuousOn_of_hasDeltaDerivAt (fun _ hs ↦ hasMDerivAt_mExp_left hA hc hs i j)) r hr

theorem rd_mExp_sigma (hA : IsMRegressive T A) {c : ℝ} (hc : c ∈ T) :
    T.IsRdContinuous (fun t ↦ mExp T A c (T.σ t)) :=
  (IsRdContinuous.of_continuousOn (continuousOn_mExp_left hA hc)).sigmaComp

theorem rd_mExp (hA : IsMRegressive T A) {c : ℝ} (hc : c ∈ T) :
    T.IsRdContinuous (fun t ↦ mExp T A t c) :=
  .of_continuousOn (continuousOn_mExp hA hc)

theorem rd_ctrlKernel (hA : IsMRegressive T A) (hB : T.IsRdContinuous B) (h₀ : t₀ ∈ T) :
    T.IsRdContinuous (ctrlKernel T A B t₀) := rdMul (rd_mExp_sigma hA h₀) hB

/-- The final state produced by the input `u`. -/
theorem final_state (hA : IsMRegressive T A) (hB : T.IsRdContinuous B) (h₀ : t₀ ∈ T) (hf : tf ∈ T)
    {u : ℝ → m → 𝕂} (hu : T.IsRdContinuous u) {x : ℝ → n → 𝕂}
    (hx : IsVSolution T A (fun t ↦ B t *ᵥ u t) x) :
    x tf = mExp T A tf t₀ *ᵥ
      (x t₀ + T.deltaIntegral (fun t ↦ ctrlKernel T A B t₀ t *ᵥ u t) t₀ tf) := by
  have hBu := rdMulVec hB hu
  rw [eq_variationOfConstants hA hBu h₀ hx tf hf, variationOfConstants_eq hA hBu h₀ _ hf]
  simp only [ctrlKernel, Matrix.mulVec_mulVec]

/-- Controllability in terms of the reachable integrals `∫ Φ_A(t₀, σ(t)) B(t) u(t) Δt`. -/
theorem controllable_iff_surj (hA : IsMRegressive T A) (hB : T.IsRdContinuous B) (h₀ : t₀ ∈ T)
    (hf : tf ∈ T) : Controllable T A B t₀ tf ↔ ∀ w : n → 𝕂, ∃ u : ℝ → m → 𝕂, T.IsRdContinuous u ∧
      T.deltaIntegral (fun t ↦ ctrlKernel T A B t₀ t *ᵥ u t) t₀ tf = w := by
  constructor
  · intro h w
    obtain ⟨u, hu, x, hx, hx0, hxf⟩ := h (-w) 0
    refine ⟨u, hu, ?_⟩
    rw [final_state hA hB h₀ hf hu hx, hx0] at hxf
    have := isUnit_iff_mulVec_eq_zero.1 (isUnit_mExp hA h₀ hf) _ hxf
    rwa [neg_add_eq_zero, eq_comm] at this
  · intro h x₀ xf
    obtain ⟨u, hu, hw⟩ := h (mExp T A t₀ tf *ᵥ xf - x₀)
    obtain ⟨h1, h2⟩ := variationOfConstants_isVSolution hA (rdMulVec hB hu) h₀ x₀
    refine ⟨u, hu, _, h1, h2, ?_⟩
    rw [final_state hA hB h₀ hf hu h1, h2, hw, add_sub_cancel, Matrix.mulVec_mulVec,
      mExp_mul_mExp hA hf h₀ hf, mExp_self hA hf, Matrix.one_mulVec]

/-- **Theorem 2.2 (Controllability Gramian Condition).** The regressive system is controllable on
`[t₀, t_f]` iff `G_C(t₀, t_f)` is invertible. -/
theorem theorem_2_2 (hA : IsMRegressive T A) (hB : T.IsRdContinuous B) (h₀ : t₀ ∈ T) (hf : tf ∈ T)
    (h : t₀ ≤ tf) : Controllable T A B t₀ tf ↔ IsUnit (ctrlGramian T A B t₀ tf) := by
  have hK := rd_ctrlKernel hA hB h₀
  have hKs := rdConjTranspose hK
  rw [controllable_iff_surj hA hB h₀ hf]
  constructor
  · intro hc
    rw [ctrlGramian_eq_gram, isUnit_gram_iff hKs h₀ hf h]
    intro x hx
    obtain ⟨u, hu, hw⟩ := hc x
    have h1 : star x ⬝ᵥ T.deltaIntegral (fun t ↦ ctrlKernel T A B t₀ t *ᵥ u t) t₀ tf = 0 := by
      rw [dotProduct_deltaIntegral (rdMulVec hK hu) h₀ hf,
        T.deltaIntegral_congr_Ico (g := fun _ ↦ 0), T.deltaIntegral_const h₀ hf, smul_zero]
      rintro t ⟨ht, h1, h2⟩
      rw [min_eq_left h] at h1
      rw [max_eq_right h] at h2
      have := congrArg star (hx t ht h1 h2)
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, star_zero] at this
      rw [Matrix.dotProduct_mulVec, this, zero_dotProduct]
    rw [hw] at h1
    exact dotProduct_star_self_eq_zero.1 h1
  · intro hG w
    set G := ctrlGramian T A B t₀ tf
    refine ⟨fun t ↦ (ctrlKernel T A B t₀ t)ᴴ *ᵥ (G⁻¹ *ᵥ w),
      rdMulVec hKs (isRdContinuous_const T _), ?_⟩
    have h2 := mIntegral_mulVec (rdMul hK hKs) h₀ hf (G⁻¹ *ᵥ w)
    simp only [Matrix.mulVec_mulVec] at h2 ⊢
    simp only [Matrix.mul_assoc] at h2 ⊢
    rw [← h2]
    have h3 : mIntegral T (fun t ↦ ctrlKernel T A B t₀ t * (ctrlKernel T A B t₀ t)ᴴ) t₀ tf = G := by
      simp only [G, ctrlGramian_eq_gram, gram, Matrix.conjTranspose_conjTranspose]
    rw [h3, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hG), Matrix.one_mulVec]

/-- The explicit criterion behind Theorem 2.2: no nonzero vector annihilates the kernel on
`[t₀, t_f)`. -/
theorem controllable_iff_kernel (hA : IsMRegressive T A) (hB : T.IsRdContinuous B) (h₀ : t₀ ∈ T)
    (hf : tf ∈ T) (h : t₀ ≤ tf) : Controllable T A B t₀ tf ↔
      ∀ x : n → 𝕂, (∀ t ∈ T, t₀ ≤ t → t < tf → x ᵥ* ctrlKernel T A B t₀ t = 0) → x = 0 := by
  rw [theorem_2_2 hA hB h₀ hf h, ctrlGramian_eq_gram,
    isUnit_gram_iff (rdConjTranspose (rd_ctrlKernel hA hB h₀)) h₀ hf h]
  have key : ∀ (x : n → 𝕂) (K : Matrix n m 𝕂), Kᴴ *ᵥ x = 0 ↔ star x ᵥ* K = 0 := by
    intro x K
    rw [← star_eq_zero, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  simp only [key]
  constructor
  · intro hx x h1
    have := hx (star x) (by simpa using h1)
    simpa using this
  · intro hx x h1
    have := hx (star x) h1
    simpa using this

/-- Observability: no nonzero initial state is invisible on `[t₀, t_f)`. -/
theorem observable_iff_kernel (hA : IsMRegressive T A) (h₀ : t₀ ∈ T) :
    Observable T A C t₀ tf ↔
      ∀ x : n → 𝕂, (∀ t ∈ T, t₀ ≤ t → t < tf → (C t * mExp T A t t₀) *ᵥ x = 0) → x = 0 := by
  constructor
  · intro h x hx
    have := h _ (fun _ ↦ 0) ((isMSolution_mExp hA h₀).mulVec x)
      (fun t _ ↦ by simpa using hasDeltaDerivAt_const T (0 : n → 𝕂) t)
      (fun t ht h1 h2 ↦ by simpa [Matrix.mulVec_mulVec] using hx t ht h1 h2)
    simpa [mExp_self hA h₀] using this
  · intro h x z hx hz hxz
    have key : ∀ {w : ℝ → n → 𝕂}, IsVSolution T A 0 w → ∀ t ∈ T, w t = mExp T A t t₀ *ᵥ w t₀ :=
      fun hw ↦ hw.eq_of_eq hA (isRdContinuous_const T 0) ((isMSolution_mExp hA h₀).mulVec _) h₀
        (by simp [mExp_self hA h₀])
    rw [← sub_eq_zero]
    refine h _ fun t ht h1 h2 ↦ ?_
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_sub, ← key hx t ht, ← key hz t ht,
      Matrix.mulVec_sub, hxz t ht h1 h2, sub_self]

/-- **Theorem 3.2 (Observability Gramian Condition).** The regressive system is observable on
`[t₀, t_f]` iff `G_O(t₀, t_f)` is invertible. -/
theorem theorem_3_2 (hA : IsMRegressive T A) (hC : T.IsRdContinuous C) (h₀ : t₀ ∈ T) (hf : tf ∈ T)
    (h : t₀ ≤ tf) : Observable T A C t₀ tf ↔ IsUnit (obsGramian T A C t₀ tf) := by
  rw [observable_iff_kernel hA h₀, obsGramian_eq_gram,
    isUnit_gram_iff (rdMul hC (rd_mExp hA h₀)) h₀ hf h]

/-! ### Positive semidefiniteness -/

omit [DecidableEq n] in
theorem gram_posSemidef {W : ℝ → Matrix p n 𝕂} (hW : T.IsRdContinuous W) {a b : ℝ} (ha : a ∈ T)
    (hb : b ∈ T) (hab : a ≤ b) : (gram T W a b).PosSemidef := by
  classical
  have hWW : T.IsRdContinuous (fun t ↦ (W t)ᴴ * W t) := rdMul (rdConjTranspose hW) hW
  have hherm : (gram T W a b).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, gram, mIntegral, Matrix.of_apply]
    have h2 := T.deltaIntegral_eq_sub_of_hasDeltaDerivAt
      (F := fun s ↦ star (T.deltaIntegral (fun t ↦ ((W t)ᴴ * W t) j i) a s))
      (hWW.entry i j) (fun t ht ↦ ?_) ha hb
    · rw [h2]; simp
    · have h3 := (T.hasDeltaDerivAt_deltaIntegral (hWW.entry j i) ha (T.kappa_subset ht)).clm_comp
        (RCLike.conjCLE (K := 𝕂)).toContinuousLinearMap
      have h4 : ((W t)ᴴ * W t) i j = star (((W t)ᴴ * W t) j i) := by
        rw [← Matrix.conjTranspose_apply, (Matrix.isHermitian_conjTranspose_mul_self _).eq]
      rw [h4]
      simpa using h3
  refine posSemidef_of_re_nonneg hherm fun x ↦ ?_
  have hrd := rdMulVec hWW (isRdContinuous_const T x)
  have hrd2 : T.IsRdContinuous (fun t ↦ star x ⬝ᵥ (((W t)ᴴ * W t) *ᵥ x)) := by
    simp only [dotProduct]
    exact isRdContinuous_finset_sum _ fun i _ ↦
      (isRdContinuous_const T _).mul (isRdContinuous_pi.1 hrd i)
  rw [gram, mIntegral_mulVec hWW ha hb, dotProduct_deltaIntegral hrd ha hb,
    deltaIntegral_re hrd2 ha hb]
  have := T.deltaIntegral_mono (isRdContinuous_const T (0 : ℝ))
    (hrd2.comp_continuous RCLike.continuous_re) ha hb hab (fun t _ ↦
      (RCLike.nonneg_iff.1
      ((Matrix.posSemidef_conjTranspose_mul_self (W t)).dotProduct_mulVec_nonneg x)).1)
  simpa [T.deltaIntegral_const ha hb] using this

theorem ctrlGramian_posSemidef (hA : IsMRegressive T A) (hB : T.IsRdContinuous B) (h₀ : t₀ ∈ T)
    (hf : tf ∈ T) (h : t₀ ≤ tf) : (ctrlGramian T A B t₀ tf).PosSemidef := by
  rw [ctrlGramian_eq_gram]
  exact gram_posSemidef (rdConjTranspose (rd_ctrlKernel hA hB h₀)) h₀ hf h

theorem obsGramian_posSemidef (hA : IsMRegressive T A) (hC : T.IsRdContinuous C) (h₀ : t₀ ∈ T)
    (hf : tf ∈ T) (h : t₀ ≤ tf) : (obsGramian T A C t₀ tf).PosSemidef := by
  rw [obsGramian_eq_gram]
  exact gram_posSemidef (rdMul hC (rd_mExp hA h₀)) h₀ hf h

/-- The system is controllable iff the controllability Gramian is positive definite. -/
theorem ctrlGramian_posDef_iff (hA : IsMRegressive T A) (hB : T.IsRdContinuous B) (h₀ : t₀ ∈ T)
    (hf : tf ∈ T) (h : t₀ ≤ tf) :
    Controllable T A B t₀ tf ↔ (ctrlGramian T A B t₀ tf).PosDef := by
  rw [theorem_2_2 hA hB h₀ hf h, (ctrlGramian_posSemidef hA hB h₀ hf h).posDef_iff_isUnit]

/-- The system is observable iff the observability Gramian is positive definite. -/
theorem obsGramian_posDef_iff (hA : IsMRegressive T A) (hC : T.IsRdContinuous C) (h₀ : t₀ ∈ T)
    (hf : tf ∈ T) (h : t₀ ≤ tf) :
    Observable T A C t₀ tf ↔ (obsGramian T A C t₀ tf).PosDef := by
  rw [theorem_3_2 hA hC h₀ hf h, (obsGramian_posSemidef hA hC h₀ hf h).posDef_iff_isUnit]

/-- Controllability persists on a longer interval to the right. -/
theorem Controllable.mono_right (hA : IsMRegressive T A) (hB : T.IsRdContinuous B) (h₀ : t₀ ∈ T)
    (hf : tf ∈ T) {tg : ℝ} (hg : tg ∈ T) (h : t₀ ≤ tf) (hfg : tf ≤ tg)
    (hc : Controllable T A B t₀ tf) : Controllable T A B t₀ tg := by
  rw [controllable_iff_kernel hA hB h₀ hg (h.trans hfg)]
  rw [controllable_iff_kernel hA hB h₀ hf h] at hc
  exact fun x hx ↦ hc x fun t ht h1 h2 ↦ hx t ht h1 (h2.trans_le hfg)

/-- Controllability persists on a longer interval to the left. -/
theorem Controllable.mono_left (hA : IsMRegressive T A) (hB : T.IsRdContinuous B) (h₀ : t₀ ∈ T)
    (hf : tf ∈ T) {s₀ : ℝ} (hs : s₀ ∈ T) (h : t₀ ≤ tf) (hst : s₀ ≤ t₀)
    (hc : Controllable T A B t₀ tf) : Controllable T A B s₀ tf := by
  rw [controllable_iff_kernel hA hB hs hf (hst.trans h)]
  rw [controllable_iff_kernel hA hB h₀ hf h] at hc
  intro x hx
  have h1 : x ᵥ* mExp T A s₀ t₀ = 0 := hc _ fun t ht h1 h2 ↦ by
    have := hx t ht (hst.trans h1) h2
    rwa [ctrlKernel, Matrix.vecMul_vecMul, ← Matrix.mul_assoc,
      mExp_mul_mExp hA (T.sigma_mem ht) h₀ hs]
  have h2 := congrArg (· ᵥ* mExp T A t₀ s₀) h1
  simpa [Matrix.vecMul_vecMul, mExp_mul_mExp hA hs h₀ hs, mExp_self hA hs] using h2

end Controllability
