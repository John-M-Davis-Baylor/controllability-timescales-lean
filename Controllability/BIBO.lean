/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import Controllability.StabilityBasic

/-!
# Bounded-input, bounded-output stability (Section 5.2)

## Main definitions

* `Controllability.IsBIBO`: Definition 5.5.

## Main statements

* `Controllability.theorem_5_6`: uniform BIBO stability is equivalent to a uniform bound of
  `∫_τ^t ‖G(t, σ(s))‖ Δs`.
* `Controllability.theorem_5_7`: uniformly exponentially stable systems with bounded `B` and `C` are
  uniformly BIBO stable.

## Remarks

The test input in the paper is the sign of `G_{ij}(t, σ(s))`, which is not rd-continuous in general.
The proof here uses `g / (|g| + ε)` instead. Theorem 5.7 is stated in the paper with
`‖B‖ ≤ β`, `‖C‖ ≤ α`, "constants `β` and `γ`"; `γ` should be `α`.
-/

open Set Filter Topology Matrix TimeScale TimeScale.Systems
open scoped ComplexOrder

namespace Controllability

variable {𝕂 : Type*} [RCLike 𝕂]
variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
variable {T : TimeScale} {A : ℝ → Matrix n n 𝕂} {B : ℝ → Matrix n m 𝕂} {C : ℝ → Matrix p n 𝕂}

/-- **Definition 5.5.** Uniform bounded-input, bounded-output stability: there is a constant `η`,
independent of `t₀` and of the input, such that `‖u(t)‖ ≤ M` for `t ≥ t₀` implies `‖y(t)‖ ≤ η M` for
`t ≥ t₀`, for the zero-state response `y`. -/
def IsBIBO (T : TimeScale) (A : ℝ → Matrix n n 𝕂) (B : ℝ → Matrix n m 𝕂) (C : ℝ → Matrix p n 𝕂) :
    Prop :=
  ∃ η ≥ 0, ∀ t₀ ∈ T, ∀ u : ℝ → m → 𝕂, T.IsRdContinuous u → ∀ x : ℝ → n → 𝕂,
    IsVSolution T A (fun t ↦ B t *ᵥ u t) x → x t₀ = 0 →
      ∀ M : ℝ, (∀ t ∈ T, t₀ ≤ t → ‖u t‖ ≤ M) → ∀ t ∈ T, t₀ ≤ t → ‖C t *ᵥ x t‖ ≤ η * M

/-- The zero-state response is `y(t) = ∫_{t₀}^t C(t) Φ_A(t, σ(s)) B(s) u(s) Δs`. -/
theorem response_eq (hA : IsMRegressive T A) (hB : T.IsRdContinuous B) {t₀ t : ℝ} (h₀ : t₀ ∈ T)
    (ht : t ∈ T) {u : ℝ → m → 𝕂} (hu : T.IsRdContinuous u) {x : ℝ → n → 𝕂}
    (hx : IsVSolution T A (fun t ↦ B t *ᵥ u t) x) (hx0 : x t₀ = 0) :
    C t *ᵥ x t = T.deltaIntegral (fun s ↦ (C t * mExp T A t (T.σ s) * B s) *ᵥ u s) t₀ t := by
  have hBu := rdMulVec hB hu
  rw [eq_variationOfConstants hA hBu h₀ hx t ht, hx0, Systems.variationOfConstants,
    Matrix.mulVec_zero, zero_add]
  have hrd : T.IsRdContinuous (fun τ ↦ mExp T A t (T.σ τ) *ᵥ (B τ *ᵥ u τ)) :=
    rdMulVec (rd_mExp_sigma hA ht) hBu
  ext i
  rw [deltaIntegral_apply (rdMulVec (rdMul (rdMul (isRdContinuous_const T (C t))
    (rd_mExp_sigma hA ht)) hB) hu) h₀ ht]
  have := dotProduct_deltaIntegral hrd h₀ ht (C t i)
  simp only [Matrix.mulVec_mulVec] at this ⊢
  simp only [Matrix.mul_assoc]
  refine this.trans ?_
  simp only [← Matrix.mulVec_mulVec]
  rfl

theorem rd_kernel (hA : IsMRegressive T A) (hB : T.IsRdContinuous B) {t : ℝ} (ht : t ∈ T)
    (M : Matrix p n 𝕂) : T.IsRdContinuous (fun s ↦ M * mExp T A t (T.σ s) * B s) :=
  rdMul (rdMul (isRdContinuous_const T M) (rd_mExp_sigma hA ht)) hB

/-- If `‖∫_τ^t G(s) u(s) Δs‖ ≤ η` for all inputs with `‖u‖ ≤ 1`, then `∫_τ^t ‖G(s)‖ Δs` is at most
`η` times the number of entries of `G`. -/
theorem integral_nrm_le_of_forall_input {G : ℝ → Matrix p m 𝕂} (hG : T.IsRdContinuous G) {τ t : ℝ}
    (hτ : τ ∈ T) (ht : t ∈ T) (hτt : τ ≤ t) {η : ℝ}
    (h : ∀ u : ℝ → m → 𝕂, T.IsRdContinuous u → (∀ s, ‖u s‖ ≤ 1) →
      ‖T.deltaIntegral (fun s ↦ G s *ᵥ u s) τ t‖ ≤ η) :
    T.deltaIntegral (fun s ↦ nrm (G s)) τ t ≤ ∑ _i : p, ∑ _j : m, η := by
  classical
  have hent : ∀ i j, T.deltaIntegral (fun s ↦ ‖G s i j‖) τ t ≤ η := by
    intro i j
    set g : ℝ → 𝕂 := fun s ↦ G s i j with hg
    have hgrd : T.IsRdContinuous g := hG.entry i j
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨ε, hε, hεδ⟩ : ∃ ε > 0, ε * (t - τ) ≤ δ := by
      refine ⟨δ / (t - τ + 1), by have := sub_nonneg.2 hτt; positivity, ?_⟩
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    have hφ : Continuous (fun z : 𝕂 ↦ star z * (((‖z‖ + ε)⁻¹ : ℝ) : 𝕂)) :=
      continuous_star.mul (RCLike.continuous_ofReal.comp
        ((continuous_norm.add continuous_const).inv₀ fun z ↦
          (add_pos_of_nonneg_of_pos (norm_nonneg z) hε).ne'))
    let c : ℝ → 𝕂 := fun s ↦ star (g s) * (((‖g s‖ + ε)⁻¹ : ℝ) : 𝕂)
    have hc : T.IsRdContinuous c := hgrd.comp_continuous hφ
    let u : ℝ → m → 𝕂 := fun s ↦ Pi.single j (c s)
    have hu : T.IsRdContinuous u := isRdContinuous_pi.2 fun k ↦ by
      by_cases hk : k = j
      · subst hk; simpa [u] using hc
      · simpa [u, Pi.single_eq_of_ne hk] using isRdContinuous_const T (0 : 𝕂)
    have hu1 : ∀ s, ‖u s‖ ≤ 1 := by
      intro s
      have h1 : ‖c s‖ ≤ 1 := by
        have h2 : 0 < ‖g s‖ + ε := by positivity
        rw [norm_mul, norm_star, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 h2),
          ← div_eq_mul_inv, div_le_one h2]
        linarith
      rw [Pi.norm_single]; exact h1
    have h3 := h u hu hu1
    have h4 := (norm_le_pi_norm _ i).trans h3
    rw [deltaIntegral_apply (rdMulVec hG hu) hτ ht] at h4
    have h5 : ∀ s, (G s *ᵥ u s) i =
        ((‖g s‖ ^ 2 * (‖g s‖ + ε)⁻¹ : ℝ) : 𝕂) := by
      intro s
      rw [Matrix.mulVec_single]
      simp only [Pi.smul_apply, Matrix.col_apply, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op]
      change g s * (star (g s) * _) = _
      rw [← mul_assoc, RCLike.star_def, RCLike.mul_conj]
      push_cast; ring
    simp only [h5] at h4
    have hrd2 : T.IsRdContinuous (fun s ↦ ((‖g s‖ ^ 2 * (‖g s‖ + ε)⁻¹ : ℝ))) :=
      hgrd.comp_continuous (show Continuous fun z : 𝕂 ↦ ‖z‖ ^ 2 * (‖z‖ + ε)⁻¹ from
        (continuous_norm.pow 2).mul
        ((continuous_norm.add continuous_const).inv₀ fun z ↦
          (add_pos_of_nonneg_of_pos (norm_nonneg z) hε).ne'))
    have h6 := (RCLike.re_le_norm _).trans h4
    rw [deltaIntegral_re (hrd2.comp_continuous RCLike.continuous_ofReal) hτ ht] at h6
    simp only [RCLike.ofReal_re] at h6
    have h7 := T.deltaIntegral_mono (hgrd.norm.sub (isRdContinuous_const T ε)) hrd2 hτ ht hτt
      fun s _ ↦ by
        have h2 : 0 < ‖g s‖ + ε := by positivity
        rw [← div_eq_mul_inv, le_div_iff₀ h2]
        nlinarith [sq_nonneg ε]
    rw [T.deltaIntegral_sub hgrd.norm (isRdContinuous_const T ε) hτ ht,
      T.deltaIntegral_const hτ ht, smul_eq_mul] at h7
    linarith
  have hent2 : ∀ i j, T.IsRdContinuous fun s ↦ ‖G s i j‖ :=
    fun i j ↦ (hG.entry i j).norm
  refine (T.deltaIntegral_mono (rd_nrm hG) (isRdContinuous_finset_sum _ fun i _ ↦
    isRdContinuous_finset_sum _ fun j _ ↦ hent2 i j) hτ ht hτt fun s _ ↦ nrm_le_sum _).trans ?_
  rw [deltaIntegral_finset_sum _ (fun i _ ↦ isRdContinuous_finset_sum _ fun j _ ↦ hent2 i j) hτ ht]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [deltaIntegral_finset_sum _ (fun j _ ↦ hent2 i j) hτ ht]
  exact Finset.sum_le_sum fun j _ ↦ hent i j

/-- **Theorem 5.6.** The system is uniformly BIBO stable iff there is `ρ` with
`∫_τ^t ‖G(t, σ(s))‖ Δs ≤ ρ` for all `τ ≤ t`, where `G(t, σ(s)) = C(t) Φ_A(t, σ(s)) B(s)`. -/
theorem theorem_5_6 (hA : IsMRegressive T A) (hB : T.IsRdContinuous B) :
    IsBIBO T A B C ↔ ∃ ρ : ℝ, ∀ τ ∈ T, ∀ t ∈ T, τ ≤ t →
      T.deltaIntegral (fun s ↦ nrm (C t * mExp T A t (T.σ s) * B s)) τ t ≤ ρ := by
  classical
  constructor
  · rintro ⟨η, hη, h⟩
    refine ⟨∑ _i : p, ∑ _j : m, η, fun τ hτ t ht hτt ↦ ?_⟩
    refine integral_nrm_le_of_forall_input (rd_kernel hA hB ht (C t)) hτ ht hτt fun u hu hu1 ↦ ?_
    obtain ⟨hx, hx0⟩ := variationOfConstants_isVSolution hA (rdMulVec hB hu) hτ (0 : n → 𝕂)
    have h3 := h τ hτ u hu _ hx hx0 1 (fun s _ _ ↦ hu1 s) t ht hτt
    rwa [response_eq hA hB hτ ht hu hx hx0, mul_one] at h3
  · rintro ⟨ρ, h⟩
    refine ⟨max ρ 0, le_max_right _ _, fun t₀ h₀ u hu x hx hx0 M hM t ht h₀t ↦ ?_⟩
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM t₀ h₀ le_rfl)
    have hG := rd_kernel hA hB ht (C t)
    rw [response_eq hA hB h₀ ht hu hx hx0]
    refine (T.norm_deltaIntegral_le_deltaIntegral_norm h₀t).trans ?_
    refine (T.deltaIntegral_mono (rdMulVec hG hu).norm ((isRdContinuous_const T M).mul (rd_nrm hG))
      h₀ ht h₀t fun s hs ↦ ?_).trans ?_
    · rw [mul_comm]
      exact (norm_mulVec_le _ _).trans
        (mul_le_mul_of_nonneg_left (hM s hs.1 hs.2.1) (nrm_nonneg _))
    · rw [T.deltaIntegral_const_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((h t₀ h₀ t ht h₀t).trans (le_max_left _ _)) hM0

/-- **Theorem 5.7.** On a time scale with bounded graininess, a uniformly exponentially stable
system with bounded `B` and `C` is uniformly BIBO stable. -/
theorem theorem_5_7 {H : ℝ} (hH : 0 < H) (hμ : ∀ t ∈ T, T.μ t ≤ H) (hA : IsMRegressive T A)
    (hB : T.IsRdContinuous B) (h : IsUES T A) {α β : ℝ} (hBb : ∀ t ∈ T, nrm (B t) ≤ β)
    (hCb : ∀ t ∈ T, nrm (C t) ≤ α) : IsBIBO T A B C := by
  obtain ⟨ρ, hρ, h⟩ := h.integral_sigma_le hH hμ hA
  refine (theorem_5_6 hA hB).2 ⟨α * β * ρ, fun τ hτ t ht hτt ↦ ?_⟩
  have hα : 0 ≤ α := (nrm_nonneg _).trans (hCb t ht)
  have hβ : 0 ≤ β := (nrm_nonneg _).trans (hBb t ht)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h τ hτ t ht hτt) (mul_nonneg hα hβ))
  rw [← T.deltaIntegral_const_mul]
  refine T.deltaIntegral_mono (rd_nrm (rd_kernel hA hB ht (C t)))
    ((isRdContinuous_const T _).mul (rd_nrm (rd_mExp_sigma hA ht))) hτ ht hτt fun s hs ↦ ?_
  have h0 := nrm_nonneg (mExp T A t (T.σ s))
  calc nrm (C t * mExp T A t (T.σ s) * B s)
      ≤ nrm (C t) * nrm (mExp T A t (T.σ s)) * nrm (B s) :=
        (nrm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (nrm_mul_le _ _) (nrm_nonneg _))
    _ ≤ α * nrm (mExp T A t (T.σ s)) * β :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hCb t ht) h0) (hBb s hs.1) (nrm_nonneg _)
          (mul_nonneg hα h0)
    _ = α * β * nrm (mExp T A t (T.σ s)) := by ring

end Controllability
