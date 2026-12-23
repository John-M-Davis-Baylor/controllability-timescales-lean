/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import Controllability.BIBO

/-!
# BIBO stability over all shifts of the input (Definition 5.11 and Theorem 5.12)

## Main definitions

* `Controllability.weighting T A B C t`: the weighting pattern `G(t) = C e_A(t, 0) B`.
* `Controllability.IsShiftBIBO`: Definition 5.11, for the response
  `y(t) = ∫_0^t G(s) w(t, s) Δs` to a two-variable input `w(t, s)`, which stands for the shift
  `u(t, σ(s))`.

## Main statements

* `Controllability.theorem_5_12`: `IsShiftBIBO` holds iff `∫_0^∞ ‖G(t)‖ Δt < ∞`.
* `Controllability.theorem_5_12_sufficiency`: the printed sufficiency, for an input `u` and its
  shift `w`, given the convolution identity that the paper takes from its references [13, 19].

## Differences from the printed statements

The paper defines the shift `u(t, σ(s))` through the Laplace transform, and in the proof of the
converse it *prescribes* the values of `u(t, σ(s))`, as the signs of `G_{ij}(s)`. A shift is
determined by the one-variable function `u`, so its values cannot be prescribed. The argument of the
paper proves the statement for general two-variable inputs `w(t, s)`, and this is what is formalized.
-/

open Set Filter Topology Matrix TimeScale TimeScale.Systems

namespace Controllability

variable {𝕂 : Type*} [RCLike 𝕂]
variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
variable {T : TimeScale}

/-- The weighting pattern `G(t) = C e_A(t, 0) B` of a time invariant system. -/
noncomputable def weighting (T : TimeScale) (A : Matrix n n 𝕂) (B : Matrix n m 𝕂)
    (C : Matrix p n 𝕂) (t : ℝ) : Matrix p m 𝕂 := C * mExp T (fun _ ↦ A) t 0 * B

/-- **Definition 5.11.** The response `y(t) = ∫_0^t G(s) w(t, s) Δs` is bounded by
`η sup_{t ≥ 0} sup_{s ≥ 0} ‖w(t, s)‖`, with `η` independent of `w`. Here `w(t, s)` stands for the
shift `u(t, σ(s))` of the input. -/
def IsShiftBIBO (T : TimeScale) (A : Matrix n n 𝕂) (B : Matrix n m 𝕂) (C : Matrix p n 𝕂) : Prop :=
  ∃ η ≥ 0, ∀ w : ℝ → ℝ → m → 𝕂, (∀ t ∈ T, T.IsRdContinuous (w t)) →
    ∀ M : ℝ, (∀ t ∈ T, 0 ≤ t → ∀ s ∈ T, 0 ≤ s → ‖w t s‖ ≤ M) → ∀ t ∈ T, 0 ≤ t →
      ‖T.deltaIntegral (fun s ↦ weighting T A B C s *ᵥ w t s) 0 t‖ ≤ η * M

variable {A : Matrix n n 𝕂} {B : Matrix n m 𝕂} {C : Matrix p n 𝕂}

theorem rd_weighting (hA : IsMRegressive T (fun _ ↦ A)) (h0 : (0 : ℝ) ∈ T) :
    T.IsRdContinuous (weighting T A B C) :=
  rdMul (rdMul (isRdContinuous_const T C) (rd_mExp hA h0)) (isRdContinuous_const T B)

/-- **Theorem 5.12.** The time invariant system is BIBO stable over all shifts of the input iff
`∫_0^∞ ‖G(t)‖ Δt < ∞`, that is, the integrals `∫_0^t ‖G(s)‖ Δs` are bounded. -/
theorem theorem_5_12 (hA : IsMRegressive T (fun _ ↦ A)) (h0 : (0 : ℝ) ∈ T) :
    IsShiftBIBO T A B C ↔ ∃ β > 0, ∀ t ∈ T, 0 ≤ t →
      T.deltaIntegral (fun s ↦ nrm (weighting T A B C s)) 0 t ≤ β := by
  have hG := rd_weighting (B := B) (C := C) hA h0
  constructor
  · rintro ⟨η, hη, h⟩
    have hS : 0 ≤ ∑ _i : p, ∑ _j : m, η :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hη
    refine ⟨(∑ _i : p, ∑ _j : m, η) + 1, by linarith, fun t ht h0t ↦ ?_⟩
    refine (integral_nrm_le_of_forall_input hG h0 ht h0t fun u hu hu1 ↦ ?_).trans
      (le_add_of_nonneg_right zero_le_one)
    simpa using h (fun _ ↦ u) (fun _ _ ↦ hu) 1 (fun _ _ _ s _ _ ↦ hu1 s) t ht h0t
  · rintro ⟨β, hβ, h⟩
    refine ⟨β, hβ.le, fun w hw M hM t ht h0t ↦ ?_⟩
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM t ht h0t t ht h0t)
    refine (T.norm_deltaIntegral_le_deltaIntegral_norm h0t).trans ?_
    refine (T.deltaIntegral_mono (rdMulVec hG (hw t ht)).norm
      ((isRdContinuous_const T M).mul (rd_nrm hG)) h0 ht h0t fun s hs ↦ ?_).trans ?_
    · rw [mul_comm]
      exact (norm_mulVec_le _ _).trans
        (mul_le_mul_of_nonneg_left (hM t ht h0t s hs.1 hs.2.1) (nrm_nonneg _))
    · rw [T.deltaIntegral_const_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (h t ht h0t) hM0

/-- **Theorem 5.12**, sufficiency for a genuine input `u` with shift `w(t, s) = u(t, σ(s))`. The
hypothesis `hconv` is the convolution identity
`∫_0^t G(t, σ(s)) u(s) Δs = ∫_0^t G(s) u(t, σ(s)) Δs` which the paper takes from its references. -/
theorem theorem_5_12_sufficiency (hA : IsMRegressive T (fun _ ↦ A)) (h0 : (0 : ℝ) ∈ T) {β : ℝ}
    (hβ : ∀ t ∈ T, 0 ≤ t → T.deltaIntegral (fun s ↦ nrm (weighting T A B C s)) 0 t ≤ β)
    {u : ℝ → m → 𝕂} (hu : T.IsRdContinuous u) {w : ℝ → ℝ → m → 𝕂}
    (hw : ∀ t ∈ T, T.IsRdContinuous (w t))
    (hconv : ∀ t ∈ T, 0 ≤ t →
      T.deltaIntegral (fun s ↦ (C * mExp T (fun _ ↦ A) t (T.σ s) * B) *ᵥ u s) 0 t =
        T.deltaIntegral (fun s ↦ weighting T A B C s *ᵥ w t s) 0 t)
    {x : ℝ → n → 𝕂} (hx : IsVSolution T (fun _ ↦ A) (fun t ↦ B *ᵥ u t) x) (hx0 : x 0 = 0) {M : ℝ}
    (hM : ∀ t ∈ T, 0 ≤ t → ∀ s ∈ T, 0 ≤ s → ‖w t s‖ ≤ M) :
    ∀ t ∈ T, 0 ≤ t → ‖C *ᵥ x t‖ ≤ β * M := by
  intro t ht h0t
  have hG := rd_weighting (B := B) (C := C) hA h0
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM t ht h0t t ht h0t)
  rw [response_eq (B := fun _ ↦ B) (C := fun _ ↦ C) hA (isRdContinuous_const T B) h0 ht hu hx hx0,
    hconv t ht h0t]
  refine (T.norm_deltaIntegral_le_deltaIntegral_norm h0t).trans ?_
  refine (T.deltaIntegral_mono (rdMulVec hG (hw t ht)).norm
    ((isRdContinuous_const T M).mul (rd_nrm hG)) h0 ht h0t fun s hs ↦ ?_).trans ?_
  · rw [mul_comm]
    exact (norm_mulVec_le _ _).trans
      (mul_le_mul_of_nonneg_left (hM t ht h0t s hs.1 hs.2.1) (nrm_nonneg _))
  · rw [T.deltaIntegral_const_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hβ t ht h0t) hM0

end Controllability
