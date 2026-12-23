/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import TimeScales

/-!
# Linear systems on time scales: definitions and basic tools

The systems of the paper are

`x^Δ(t) = A(t) x(t) + B(t) u(t)`, `y(t) = C(t) x(t) + D(t) u(t)`.

Coefficients take values in `𝕂 = ℝ` or `ℂ`; for `𝕂 = ℝ` the conjugate transpose is the transpose of
the paper. The transition matrix `Φ_A(t, s)` is `TimeScale.Systems.mExp T A t s`, and "regressive"
is `TimeScale.Systems.IsMRegressive`, which includes rd-continuity of `A`.

## Main definitions

* `Controllability.Controllable` (Definition 2.1) and `Controllability.Observable` (Definition 3.1).
* `Controllability.gram W a b`: the matrix `∫_a^b W(t)ᴴ W(t) Δt`. Both Gramians have this form.

## Main statements

* `Controllability.eq_zero_of_deltaIntegral_eq_zero`: a nonnegative rd-continuous function with zero
  integral over `[a, b)` vanishes there.
* `Controllability.gram_mulVec_eq_zero_iff`, `Controllability.isUnit_gram_iff`: the kernel of a Gram
  matrix.
-/

open Set Filter Topology Matrix TimeScale TimeScale.Systems

namespace Controllability

/-- A time scale is unbounded above. -/
def UnboundedAbove (T : TimeScale) : Prop := ∀ r : ℝ, ∃ t ∈ T, r < t

theorem UnboundedAbove.mem_kappa {T : TimeScale} (hT : UnboundedAbove T) {t : ℝ} (ht : t ∈ T) :
    t ∈ T.kappa :=
  let ⟨_, hs, hts⟩ := hT t
  T.mem_kappa_of_lt ht hs hts

variable {𝕂 : Type*} [RCLike 𝕂]
variable {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
variable {T : TimeScale}

/-- **Definition 2.1.** The system `x^Δ = A(t) x + B(t) u` is controllable on `[t₀, t_f]` if every
initial state can be driven to every final state by an rd-continuous input. -/
def Controllable [DecidableEq n] (T : TimeScale) (A : ℝ → Matrix n n 𝕂) (B : ℝ → Matrix n m 𝕂) (t₀ tf : ℝ) : Prop :=
  ∀ x₀ xf : n → 𝕂, ∃ u : ℝ → m → 𝕂, T.IsRdContinuous u ∧
    ∃ x : ℝ → n → 𝕂, IsVSolution T A (fun t ↦ B t *ᵥ u t) x ∧ x t₀ = x₀ ∧ x tf = xf

/-- **Definition 3.1.** The system `x^Δ = A(t) x`, `y = C(t) x` is observable on `[t₀, t_f]` if the
response on `[t₀, t_f)` determines the initial state. -/
def Observable [DecidableEq n] (T : TimeScale) (A : ℝ → Matrix n n 𝕂) (C : ℝ → Matrix p n 𝕂) (t₀ tf : ℝ) : Prop :=
  ∀ x z : ℝ → n → 𝕂, IsVSolution T A 0 x → IsVSolution T A 0 z →
    (∀ t ∈ T, t₀ ≤ t → t < tf → C t *ᵥ x t = C t *ᵥ z t) → x t₀ = z t₀

/-! ### Vanishing derivatives and integrals -/

section Vanish

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `F` vanishes at `t`, at `σ(t)` and on `(t, b)`, then `F^Δ(t) = 0`. -/
theorem deriv_eq_zero_of_eqOn {F : ℝ → E} {F' : E} {t b : ℝ} (h : T.HasDeltaDerivAt F F' t)
    (ht : t ∈ T) (hb : b ∈ T) (htb : t < b) (h0 : F t = 0) (hσ : F (T.σ t) = 0)
    (hF : ∀ s ∈ T, t < s → s < b → F s = 0) : F' = 0 := by
  rcases T.isRightScattered_or_isRightDense_or_isGreatest ht with hs | hd | hg
  · rw [h.eq_inv_mu_smul_sub hs, h0, hσ, sub_self, smul_zero]
  · rw [← norm_le_zero_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have hev := h ε hε
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hev⟩ := hev
    obtain ⟨s, hsT, hts, hsδ⟩ := (T.isRightDense_iff ht).1 hd (min δ (b - t))
      (lt_min hδ (sub_pos.2 htb))
    have hs1 : s < t + δ := hsδ.trans_le (by gcongr; exact min_le_left _ _)
    have hs2 : s < b := hsδ.trans_le (by linarith [min_le_right δ (b - t)])
    have := hev (y := s) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith) hsT
    rw [hσ, hF s hsT hts hs2, hd.sigma_eq, sub_zero, zero_sub, norm_neg, norm_smul,
      Real.norm_eq_abs, mul_comm] at this
    exact le_of_mul_le_mul_right this (abs_pos.2 (by linarith))
  · exact absurd (hg.2 hb) (not_le.2 htb)

/-- A nonnegative rd-continuous function with zero integral over `[a, b)` vanishes on `[a, b)`. -/
theorem eq_zero_of_deltaIntegral_eq_zero {f : ℝ → ℝ} (hf : T.IsRdContinuous f) {a b : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) (h0 : ∀ t ∈ T, 0 ≤ f t) (hI : T.deltaIntegral f a b = 0) :
    ∀ t ∈ T, a ≤ t → t < b → f t = 0 := by
  have hnn : ∀ {c d : ℝ}, c ∈ T → d ∈ T → c ≤ d → 0 ≤ T.deltaIntegral f c d := by
    intro c d hc hd hcd
    have := T.deltaIntegral_mono (isRdContinuous_const T (0 : ℝ)) hf hc hd hcd
      (fun t ht ↦ h0 t ht.1)
    simpa [T.deltaIntegral_const hc hd] using this
  have hz : ∀ s ∈ T, a ≤ s → s ≤ b → T.deltaIntegral f a s = 0 := by
    intro s hs has hsb
    have := T.deltaIntegral_add_adjacent hf ha hs hb
    linarith [hnn ha hs has, hnn hs hb hsb]
  intro t ht hat htb
  exact deriv_eq_zero_of_eqOn (T.hasDeltaDerivAt_deltaIntegral hf ha ht) ht hb htb
    (hz t ht hat htb.le) (hz _ (T.sigma_mem ht) (hat.trans (T.le_sigma t)) (T.sigma_le_of_lt hb htb))
    (fun s hs hts hsb ↦ hz s hs (hat.trans hts.le) hsb.le)

/-- `σ^k` is monotone on `T`. -/
theorem sigma_iterate_mono (k : ℕ) {s t : ℝ} (ht : t ∈ T) (hst : s ≤ t) :
    T.σ^[k] s ≤ T.σ^[k] t := by
  induction k generalizing s t with
  | zero => exact hst
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (T.sigma_mem ht) (T.sigma_mono ht hst)

theorem le_sigma_iterate (k : ℕ) (t : ℝ) : t ≤ T.σ^[k] t := by
  induction k generalizing t with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply]; exact (T.le_sigma t).trans (ih _)

theorem sigma_iterate_mem (k : ℕ) {t : ℝ} (ht : t ∈ T) : T.σ^[k] t ∈ T := by
  induction k generalizing t with
  | zero => exact ht
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih (T.sigma_mem ht)

theorem sigma_iterate_le_succ (k : ℕ) (t : ℝ) : T.σ^[k] t ≤ T.σ^[k + 1] t := by
  rw [Function.iterate_succ_apply']; exact T.le_sigma _

theorem sigma_iterate_le_of_le {j k : ℕ} (h : j ≤ k) (t : ℝ) : T.σ^[j] t ≤ T.σ^[k] t :=
  monotone_nat_of_le_succ (f := fun k ↦ T.σ^[k] t) (fun k ↦ sigma_iterate_le_succ k t) h

/-- At a right-dense point `t < b`, some later point `s` still satisfies `σ^k(s) < b`. -/
theorem exists_gt_sigma_iterate_lt (k : ℕ) {t b : ℝ} (hd : T.IsRightDense t) (htb : t < b) :
    ∃ s ∈ T, t < s ∧ T.σ^[k] s < b := by
  induction k with
  | zero =>
    obtain ⟨s, hs, h1, h2⟩ := (T.isRightDense_iff hd.mem).1 hd (b - t) (sub_pos.2 htb)
    exact ⟨s, hs, h1, by simpa using h2⟩
  | succ k ih =>
    obtain ⟨s, hs, h1, h2⟩ := ih
    obtain ⟨r, hr, h3, h4⟩ := (T.isRightDense_iff hd.mem).1 hd (s - t) (sub_pos.2 h1)
    refine ⟨r, hr, h3, ?_⟩
    rw [Function.iterate_succ_apply]
    exact (sigma_iterate_mono k hs (T.sigma_le_of_lt hs (by linarith))).trans_lt h2

/-- **Propagation of zeros.** If `F₀ = 0` on `[a, b)` and `F_{j+1} = F_j^Δ` for `j < q`, then
`F_j(t) = 0` as long as `σ^j(t) < b`. The loss of one point of the time scale per derivative is what
the interval hypotheses in the corrected rank theorems are about. -/
theorem iterated_deriv_eq_zero {F : ℕ → ℝ → E} {a b : ℝ} (hb : b ∈ T) {q : ℕ}
    (h0 : ∀ t ∈ T, a ≤ t → t < b → F 0 t = 0)
    (hF : ∀ j < q, ∀ t ∈ T, a ≤ t → t < b → T.HasDeltaDerivAt (F j) (F (j + 1) t) t) :
    ∀ j ≤ q, ∀ t ∈ T, a ≤ t → T.σ^[j] t < b → F j t = 0 := by
  intro j
  induction j with
  | zero => intro _ t ht hat htb; exact h0 t ht hat htb
  | succ j ih =>
    intro hj t ht hat htb
    have ih := ih (Nat.le_of_succ_le hj)
    have htb' : t < b := (le_sigma_iterate _ t).trans_lt htb
    have hσ : F j (T.σ t) = 0 := ih _ (T.sigma_mem ht) (hat.trans (T.le_sigma t))
      (by rwa [← Function.iterate_succ_apply])
    have h1 : F j t = 0 := ih t ht hat ((sigma_iterate_le_succ j t).trans_lt htb)
    have hd := hF j hj t ht hat htb'
    rcases T.isRightScattered_or_isRightDense_or_isGreatest ht with hs | hrd | hg
    · rw [hd.eq_inv_mu_smul_sub hs, h1, hσ, sub_self, smul_zero]
    · obtain ⟨r, hr, h2, h3⟩ := exists_gt_sigma_iterate_lt j hrd htb'
      exact deriv_eq_zero_of_eqOn hd ht hr h2 h1 hσ fun s hs hts hsr ↦
        ih s hs (hat.trans hts.le) ((sigma_iterate_mono j hr hsr.le).trans_lt h3)
    · exact absurd (hg.2 hb) (not_le.2 htb')

end Vanish

/-! ### Entrywise calculus -/

theorem _root_.TimeScale.IsRdContinuous.entry {F : ℝ → Matrix n m 𝕂} (h : T.IsRdContinuous F)
    (i : n) (j : m) : T.IsRdContinuous (fun t ↦ F t i j) :=
  isRdContinuous_matrix_iff.1 h i j

theorem isRdContinuous_pi {ι : Type*} {f : ℝ → ι → 𝕂} :
    T.IsRdContinuous f ↔ ∀ i, T.IsRdContinuous (fun t ↦ f t i) := by
  constructor
  · exact fun h i ↦ h.comp_continuous (continuous_apply i)
  · intro h
    refine ⟨fun s hs hσ ↦ continuousWithinAt_pi.2 fun i ↦
      (h i).continuousWithinAt_of_sigma_eq s hs hσ, fun s hld ↦ ?_⟩
    choose l hl using fun i ↦ (h i).exists_left_limit s hld
    exact ⟨l, tendsto_pi_nhds.2 hl⟩

theorem isRdContinuous_finset_sum {ι E : Type*} [NormedAddCommGroup E] (s : Finset ι)
    {f : ι → ℝ → E} (h : ∀ i ∈ s, T.IsRdContinuous (f i)) :
    T.IsRdContinuous (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRdContinuous_const T (0 : E)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi ↦ h i (by simp [hi]))

theorem rdMul {F : ℝ → Matrix p n 𝕂} {G : ℝ → Matrix n m 𝕂} (hF : T.IsRdContinuous F)
    (hG : T.IsRdContinuous G) : T.IsRdContinuous (fun t ↦ F t * G t) := by
  refine isRdContinuous_matrix_iff.2 fun i j ↦ ?_
  simp only [Matrix.mul_apply]
  exact isRdContinuous_finset_sum _ fun k _ ↦ (hF.entry i k).mul (hG.entry k j)

theorem rdMulVec {F : ℝ → Matrix p n 𝕂} {v : ℝ → n → 𝕂} (hF : T.IsRdContinuous F)
    (hv : T.IsRdContinuous v) : T.IsRdContinuous (fun t ↦ F t *ᵥ v t) := by
  refine isRdContinuous_pi.2 fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  exact isRdContinuous_finset_sum _ fun k _ ↦ (hF.entry i k).mul (isRdContinuous_pi.1 hv k)

omit [Fintype n] [Fintype m] in
theorem rdConjTranspose {F : ℝ → Matrix n m 𝕂} (hF : T.IsRdContinuous F) :
    T.IsRdContinuous (fun t ↦ (F t)ᴴ) :=
  hF.comp_continuous (continuous_id.matrix_conjTranspose)

/-- The integral of a vector function, coordinate by coordinate. -/
theorem deltaIntegral_apply {ι : Type*} [Fintype ι] {f : ℝ → ι → 𝕂} (hf : T.IsRdContinuous f)
    {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (i : ι) :
    T.deltaIntegral f a b i = T.deltaIntegral (fun t ↦ f t i) a b := by
  have h := fun {t : ℝ} (ht : t ∈ T) ↦ T.hasDeltaDerivAt_deltaIntegral hf ha ht
  have h2 := T.deltaIntegral_eq_sub_of_hasDeltaDerivAt (F := fun s ↦ T.deltaIntegral f a s i)
    (isRdContinuous_pi.1 hf i)
    (fun t ht ↦ (hasDeltaDerivAt_pi.1 (h (T.kappa_subset ht))) i) ha hb
  simp [h2]

theorem deltaIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → 𝕂}
    (hf : ∀ i ∈ s, T.IsRdContinuous (f i)) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) :
    T.deltaIntegral (fun t ↦ ∑ i ∈ s, f i t) a b = ∑ i ∈ s, T.deltaIntegral (f i) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [T.deltaIntegral_const ha hb]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [T.deltaIntegral_add (hf i (by simp))
      (isRdContinuous_finset_sum _ fun j hj ↦ hf j (by simp [hj])) ha hb,
      ih fun j hj ↦ hf j (by simp [hj])]

/-- The entrywise integral of a matrix function. -/
noncomputable def mIntegral (T : TimeScale) (F : ℝ → Matrix n m 𝕂) (a b : ℝ) : Matrix n m 𝕂 :=
  Matrix.of fun i j ↦ T.deltaIntegral (fun t ↦ F t i j) a b

theorem mIntegral_mulVec {F : ℝ → Matrix n m 𝕂} (hF : T.IsRdContinuous F) {a b : ℝ} (ha : a ∈ T)
    (hb : b ∈ T) (v : m → 𝕂) :
    mIntegral T F a b *ᵥ v = T.deltaIntegral (fun t ↦ F t *ᵥ v) a b := by
  ext i
  rw [deltaIntegral_apply (rdMulVec hF (isRdContinuous_const T v)) ha hb]
  simp only [Matrix.mulVec, dotProduct, mIntegral, Matrix.of_apply]
  rw [deltaIntegral_finset_sum _ (fun j _ ↦ (hF.entry i j).mul (isRdContinuous_const T _)) ha hb]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [mul_comm _ (v j)]
  rw [T.deltaIntegral_const_mul]

theorem dotProduct_deltaIntegral {f : ℝ → n → 𝕂} (hf : T.IsRdContinuous f) {a b : ℝ} (ha : a ∈ T)
    (hb : b ∈ T) (v : n → 𝕂) :
    v ⬝ᵥ T.deltaIntegral f a b = T.deltaIntegral (fun t ↦ v ⬝ᵥ f t) a b := by
  simp only [dotProduct]
  rw [deltaIntegral_finset_sum _ (fun j _ ↦ (isRdContinuous_const T _).mul
    (isRdContinuous_pi.1 hf j)) ha hb]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [T.deltaIntegral_const_mul, deltaIntegral_apply hf ha hb]

/-! ### Gram matrices -/

/-- The Gram matrix `∫_a^b W(t)ᴴ W(t) Δt`. -/
noncomputable def gram (T : TimeScale) (W : ℝ → Matrix p n 𝕂) (a b : ℝ) : Matrix n n 𝕂 :=
  mIntegral T (fun t ↦ (W t)ᴴ * W t) a b

theorem deltaIntegral_re {f : ℝ → 𝕂} (hf : T.IsRdContinuous f) {a b : ℝ} (ha : a ∈ T)
    (hb : b ∈ T) : RCLike.re (T.deltaIntegral f a b) = T.deltaIntegral (fun t ↦ RCLike.re (f t)) a b := by
  have h := fun {t : ℝ} (ht : t ∈ T) ↦ T.hasDeltaDerivAt_deltaIntegral hf ha ht
  have := T.deltaIntegral_eq_sub_of_hasDeltaDerivAt
    (F := fun s ↦ RCLike.re (T.deltaIntegral f a s)) (hf.comp_continuous RCLike.continuous_re)
    (fun t ht ↦ (h (T.kappa_subset ht)).clm_comp (RCLike.reCLM (K := 𝕂))) ha hb
  simpa [T.deltaIntegral_self] using this.symm

theorem gram_mulVec_eq_zero_iff {W : ℝ → Matrix p n 𝕂} (hW : T.IsRdContinuous W) {a b : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) (x : n → 𝕂) :
    gram T W a b *ᵥ x = 0 ↔ ∀ t ∈ T, a ≤ t → t < b → W t *ᵥ x = 0 := by
  have hWW : T.IsRdContinuous (fun t ↦ (W t)ᴴ * W t) := rdMul (rdConjTranspose hW) hW
  rw [gram, mIntegral_mulVec hWW ha hb]
  constructor
  · intro h
    have hq : ∀ t, RCLike.re (star x ⬝ᵥ (((W t)ᴴ * W t) *ᵥ x)) = ∑ i, ‖(W t *ᵥ x) i‖ ^ 2 := by
      intro t
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, dotProduct,
        map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.star_apply, RCLike.star_def, RCLike.conj_mul]
      norm_cast
    have hrd := rdMulVec hWW (isRdContinuous_const T x)
    have hrd2 : T.IsRdContinuous (fun t ↦ star x ⬝ᵥ (((W t)ᴴ * W t) *ᵥ x)) := by
      simp only [dotProduct]
      exact isRdContinuous_finset_sum _ fun i _ ↦
        (isRdContinuous_const T _).mul (isRdContinuous_pi.1 hrd i)
    have h2 := congrArg (fun v ↦ RCLike.re (star x ⬝ᵥ v)) h
    simp only [dotProduct_zero, map_zero] at h2
    rw [dotProduct_deltaIntegral hrd ha hb, deltaIntegral_re hrd2 ha hb] at h2
    have h3 := eq_zero_of_deltaIntegral_eq_zero (hrd2.comp_continuous RCLike.continuous_re) ha hb
      (fun t _ ↦ by rw [hq]; positivity) h2
    intro t ht hat htb
    have h4 := h3 t ht hat htb
    rw [hq, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by positivity)] at h4
    ext i
    simpa using h4 i (Finset.mem_univ i)
  · intro h
    rw [T.deltaIntegral_congr_Ico (g := fun _ ↦ 0), T.deltaIntegral_const ha hb, smul_zero]
    rintro t ⟨ht, h1, h2⟩
    rw [min_eq_left hab] at h1
    rw [max_eq_right hab] at h2
    rw [← Matrix.mulVec_mulVec, h t ht h1 h2, Matrix.mulVec_zero]

theorem isUnit_iff_mulVec_eq_zero [DecidableEq n] {M : Matrix n n 𝕂} :
    IsUnit M ↔ ∀ x, M *ᵥ x = 0 → x = 0 := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  exact injective_iff_map_eq_zero (Matrix.mulVecLin M)

/-- A Gram matrix is invertible iff `W(t) x = 0` on `[a, b)` forces `x = 0`. -/
theorem isUnit_gram_iff [DecidableEq n] {W : ℝ → Matrix p n 𝕂} (hW : T.IsRdContinuous W) {a b : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) :
    IsUnit (gram T W a b) ↔ ∀ x, (∀ t ∈ T, a ≤ t → t < b → W t *ᵥ x = 0) → x = 0 := by
  rw [isUnit_iff_mulVec_eq_zero]
  exact forall_congr' fun x ↦ by rw [gram_mulVec_eq_zero_iff hW ha hb hab]

end Controllability
