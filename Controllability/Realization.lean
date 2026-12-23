/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import Controllability.Gramian
import Controllability.Decomposition

/-!
# Realizations of weighting patterns (Section 4.1)

A weighting pattern is a function of two variables. We write `G t s` for the value `G(t, σ(s))`.

## Main definitions

* `Controllability.IsRealization T A B C G`: Definition 4.1.
* `Controllability.IsMinimalRealization`: no realization has a smaller dimension.

## Main statements

* `Controllability.theorem_4_2`: `G` is realizable iff it factors.
* `Controllability.theorem_4_4`: a realization is minimal iff it is controllable and observable on
  some interval `[t₀, t_f]`.

## Differences from the printed statements

Theorem 4.2 is printed with the factorization `G(t, σ(s)) = H(t) F(σ(s))`. The realization that the
proof exhibits has `G(t, σ(s)) = H(t) F(s)`, and this is the correct condition: `B` may take two
different values at points `s` with the same `σ(s)`. See
`Controllability.Counterexamples.theorem_4_2_false`.

Theorem 4.4 needs `T` unbounded above. If `T` has a maximum `M`, then `G(t, σ(M))` contains `B(M)`,
which controllability on intervals `[t₀, t_f]` never sees.
-/

open Set Filter Topology Matrix Module TimeScale TimeScale.Systems

namespace Controllability

variable {𝕂 : Type*} [RCLike 𝕂]
variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
variable {T : TimeScale} {A : ℝ → Matrix n n 𝕂} {B : ℝ → Matrix n m 𝕂} {C : ℝ → Matrix p n 𝕂}

/-- **Definition 4.1.** The regressive system `(A, B, C)` is a realization of the weighting pattern
`G(t, σ(s)) = C(t) Φ_A(t, σ(s)) B(s)`. -/
structure IsRealization (T : TimeScale) (A : ℝ → Matrix n n 𝕂) (B : ℝ → Matrix n m 𝕂)
    (C : ℝ → Matrix p n 𝕂) (G : ℝ → ℝ → Matrix p m 𝕂) : Prop where
  regressive : IsMRegressive T A
  rdB : T.IsRdContinuous B
  rdC : T.IsRdContinuous C
  eq : ∀ t ∈ T, ∀ s ∈ T, G t s = C t * mExp T A t (T.σ s) * B s

/-- **Definition 4.1.** A realization is minimal if no realization has a smaller dimension. -/
structure IsMinimalRealization (T : TimeScale) (A : ℝ → Matrix n n 𝕂) (B : ℝ → Matrix n m 𝕂)
    (C : ℝ → Matrix p n 𝕂) (G : ℝ → ℝ → Matrix p m 𝕂) : Prop extends
    IsRealization T A B C G where
  le : ∀ (k : ℕ) (A' : ℝ → Matrix (Fin k) (Fin k) 𝕂) (B' : ℝ → Matrix (Fin k) m 𝕂)
    (C' : ℝ → Matrix p (Fin k) 𝕂), IsRealization T A' B' C' G → Fintype.card n ≤ k

/-- A factorization gives a realization with `A = 0`. -/
theorem isRealization_of_factor {G : ℝ → ℝ → Matrix p m 𝕂} {H : ℝ → Matrix p n 𝕂}
    {F : ℝ → Matrix n m 𝕂} (hH : T.IsRdContinuous H) (hF : T.IsRdContinuous F)
    (h : ∀ t ∈ T, ∀ s ∈ T, G t s = H t * F s) : IsRealization T (0 : ℝ → Matrix n n 𝕂) F H G where
  regressive := isMRegressive_zero
  rdB := hF
  rdC := hH
  eq t ht s hs := by rw [h t ht s hs, mExp_zero (T.sigma_mem hs) t ht, Matrix.mul_one]

/-- The factorization of a realizable weighting pattern. -/
theorem IsRealization.factor {G : ℝ → ℝ → Matrix p m 𝕂} (h : IsRealization T A B C G) {c : ℝ}
    (hc : c ∈ T) : ∀ t ∈ T, ∀ s ∈ T, G t s = C t * mExp T A t c * ctrlKernel T A B c s := by
  intro t ht s hs
  rw [h.eq t ht s hs, ← mExp_mul_mExp h.regressive (T.sigma_mem hs) hc ht, ctrlKernel]
  simp only [Matrix.mul_assoc]

/-- **Theorem 4.2 (Factorization of `G(t, σ(s))`)**, corrected. The weighting pattern has a
realization of dimension `n` iff `G(t, σ(s)) = H(t) F(s)` with rd-continuous `H` (of size `p × n`)
and `F` (of size `n × m`). -/
theorem theorem_4_2 {G : ℝ → ℝ → Matrix p m 𝕂} :
    (∃ (A : ℝ → Matrix n n 𝕂) (B : ℝ → Matrix n m 𝕂) (C : ℝ → Matrix p n 𝕂),
      IsRealization T A B C G) ↔
    ∃ (H : ℝ → Matrix p n 𝕂) (F : ℝ → Matrix n m 𝕂), T.IsRdContinuous H ∧ T.IsRdContinuous F ∧
      ∀ t ∈ T, ∀ s ∈ T, G t s = H t * F s := by
  constructor
  · rintro ⟨A, B, C, h⟩
    obtain ⟨c, hc⟩ := T.nonempty
    exact ⟨_, _, rdMul h.rdC (rd_mExp h.regressive hc), rd_ctrlKernel h.regressive h.rdB hc,
      h.factor hc⟩
  · rintro ⟨H, F, hH, hF, h⟩
    exact ⟨_, _, _, isRealization_of_factor hH hF h⟩

/-! ### Controllable and observable realizations are minimal -/

/-- A constant matrix can be moved into the integral of a matrix function. -/
theorem mul_mIntegral {k : Type*} [Fintype k] (M : Matrix p k 𝕂) {F : ℝ → Matrix k m 𝕂}
    (hF : T.IsRdContinuous F) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) :
    M * mIntegral T F a b = mIntegral T (fun t ↦ M * F t) a b := by
  ext i j
  simp only [mIntegral, Matrix.mul_apply, Matrix.of_apply]
  rw [deltaIntegral_finset_sum _ (fun k _ ↦ (isRdContinuous_const T _).mul (hF.entry k j)) ha hb]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [T.deltaIntegral_const_mul]

/-- If one factorization is controllable and observable, then every factorization has at least the
same dimension. -/
theorem card_le_of_factor {k : Type*} [Fintype k] {F : ℝ → Matrix n m 𝕂} {H : ℝ → Matrix p n 𝕂}
    {R : ℝ → Matrix k m 𝕂} {S : ℝ → Matrix p k 𝕂} (hF : T.IsRdContinuous F)
    (hR : T.IsRdContinuous R) (hHF : ∀ t ∈ T, ∀ s ∈ T, H t * F s = S t * R s) {a b : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b)
    (hc : ∀ x : n → 𝕂, (∀ t ∈ T, a ≤ t → t < b → x ᵥ* F t = 0) → x = 0)
    (ho : ∀ x : n → 𝕂, (∀ t ∈ T, a ≤ t → t < b → H t *ᵥ x = 0) → x = 0) :
    Fintype.card n ≤ Fintype.card k := by
  by_contra hlt
  push Not at hlt
  have hFs := rdConjTranspose hF
  set L : Matrix k n 𝕂 := mIntegral T (fun s ↦ R s * (F s)ᴴ) a b
  obtain ⟨v, hv, hv0⟩ : ∃ v : n → 𝕂, L *ᵥ v = 0 ∧ v ≠ 0 := by
    have := LinearMap.ker_ne_bot_of_finrank_lt (f := L.mulVecLin) (by simpa using hlt)
    exact (Submodule.ne_bot_iff _).1 this
  refine hv0 ?_
  have h1 : gram T (fun s ↦ (F s)ᴴ) a b *ᵥ v = 0 := by
    refine ho _ fun t ht _ _ ↦ ?_
    simp only [gram, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mulVec_mulVec, mul_mIntegral _ (rdMul hF hFs) ha hb]
    have : mIntegral T (fun s ↦ H t * (F s * (F s)ᴴ)) a b = S t * L := by
      rw [mul_mIntegral _ (rdMul hR hFs) ha hb]
      ext i j
      simp only [mIntegral, Matrix.of_apply]
      refine T.deltaIntegral_congr_Ico fun s hs ↦ ?_
      rw [← Matrix.mul_assoc, hHF t ht s hs.1, Matrix.mul_assoc]
    rw [this, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  rw [gram_mulVec_eq_zero_iff hFs ha hb hab] at h1
  have := hc (star v) fun t ht h2 h3 ↦ by
    have := congrArg star (h1 t ht h2 h3)
    simpa [Matrix.star_mulVec] using this
  simpa using this

/-! ### Minimal realizations are controllable and observable -/

/-- If finitely many or infinitely many linear conditions on `𝕂ⁿ` have only the solution `0`, then
the conditions from some interval suffice. -/
theorem exists_interval {S : ℝ → Submodule 𝕂 (n → 𝕂)}
    (hT : UnboundedAbove T) (h : ∀ x, (∀ s ∈ T, x ∈ S s) → x = 0) :
    ∃ a ∈ T, ∃ b ∈ T, a < b ∧ ∀ x, (∀ s ∈ T, a ≤ s → s < b → x ∈ S s) → x = 0 := by
  let N : ℝ × ℝ → Submodule 𝕂 (n → 𝕂) := fun q ↦
    ⨅ (s : ℝ) (_ : s ∈ T) (_ : q.1 ≤ s) (_ : s < q.2), S s
  have hN : ∀ q x, x ∈ N q ↔ ∀ s ∈ T, q.1 ≤ s → s < q.2 → x ∈ S s := by
    intro q x; simp [N]
  let I : ℝ × ℝ → Prop := fun q ↦ q.1 ∈ T ∧ q.2 ∈ T ∧ q.1 < q.2
  obtain ⟨c, hc⟩ := T.nonempty
  obtain ⟨d, hd, hcd⟩ := hT c
  obtain ⟨q, hq, hmin⟩ := exists_minimalFor_of_wellFoundedLT I (fun q ↦ finrank 𝕂 (N q))
    ⟨(c, d), hc, hd, hcd⟩
  refine ⟨q.1, hq.1, q.2, hq.2.1, hq.2.2, fun x hx ↦ h x fun s hs ↦ ?_⟩
  obtain ⟨e, he, hse⟩ := hT (max q.2 s)
  have hq' : I (min q.1 s, e) := by
    refine ⟨?_, he, ?_⟩
    · rcases min_choice q.1 s with h1 | h1 <;> simp only [h1]
      exacts [hq.1, hs]
    · exact (min_le_right _ _).trans_lt ((le_max_right _ _).trans_lt hse)
  have hle : N (min q.1 s, e) ≤ N q := by
    intro y hy
    rw [hN] at hy ⊢
    exact fun r hr h1 h2 ↦ hy r hr ((min_le_left _ _).trans h1)
      (h2.trans ((le_max_left _ _).trans_lt hse))
  have heq : N (min q.1 s, e) = N q :=
    Submodule.eq_of_le_of_finrank_le hle (hmin hq' (Submodule.finrank_mono hle))
  have : x ∈ N (min q.1 s, e) := by rw [heq, hN]; exact hx
  exact (hN _ _).1 this s hs (min_le_right _ _) ((le_max_right _ _).trans_lt hse)

/-- If `x ≠ 0`, the hyperplane orthogonal to `x` can be parametrized by `n - 1` coordinates. -/
theorem exists_reduce {x : n → 𝕂} (hx : x ≠ 0) :
    ∃ (U : Matrix n (Fin (Fintype.card n - 1)) 𝕂) (V : Matrix (Fin (Fintype.card n - 1)) n 𝕂),
      ∀ w, x ⬝ᵥ w = 0 → U *ᵥ (V *ᵥ w) = w := by
  set φ : Module.Dual 𝕂 (n → 𝕂) := dotProductEquiv 𝕂 n x
  have hφ : φ ≠ 0 := by simpa [φ] using hx
  have hφw : ∀ w, φ w = x ⬝ᵥ w := fun w ↦ rfl
  have hdim : finrank 𝕂 (LinearMap.ker φ) = finrank 𝕂 (Fin (Fintype.card n - 1) → 𝕂) := by
    have := Module.Dual.finrank_ker_add_one_of_ne_zero hφ
    rw [Module.finrank_pi] at this
    rw [Module.finrank_fin_fun]; omega
  let e := LinearEquiv.ofFinrankEq _ _ hdim
  obtain ⟨P, hP⟩ := (LinearMap.ker φ).subtype.exists_leftInverse_of_injective (by simp)
  refine ⟨LinearMap.toMatrix' ((LinearMap.ker φ).subtype ∘ₗ e.symm.toLinearMap),
    LinearMap.toMatrix' (e.toLinearMap ∘ₗ P), fun w hw ↦ ?_⟩
  have h1 : P w = ⟨w, by rw [LinearMap.mem_ker, hφw, hw]⟩ :=
    LinearMap.congr_fun hP ⟨w, by rw [LinearMap.mem_ker, hφw, hw]⟩
  simp [LinearMap.toMatrix'_mulVec, h1]

theorem mul_mul_eq_of_vecMul_eq_zero {l : Type*} {k : Type*} [Fintype k] {x : n → 𝕂}
    {U : Matrix n k 𝕂} {V : Matrix k n 𝕂} (h : ∀ w, x ⬝ᵥ w = 0 → U *ᵥ (V *ᵥ w) = w)
    {M : Matrix n l 𝕂} (hM : x ᵥ* M = 0) : U * (V * M) = M := by
  ext i j
  have := congrFun (h (fun i ↦ M i j) (congrFun hM j)) i
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this

/-- In a minimal realization no `x ≠ 0` annihilates all `F(s)`, or all `H(t)`. -/
theorem IsMinimalRealization.annihilator {G : ℝ → ℝ → Matrix p m 𝕂}
    (h : IsMinimalRealization T A B C G) {c : ℝ} (hc : c ∈ T) :
    (∀ x, (∀ s ∈ T, x ᵥ* ctrlKernel T A B c s = 0) → x = 0) ∧
      ∀ x, (∀ t ∈ T, (C t * mExp T A t c) *ᵥ x = 0) → x = 0 := by
  have hF := rd_ctrlKernel h.regressive h.rdB hc
  have hH := rdMul h.rdC (rd_mExp h.regressive hc)
  have hfac := h.factor hc
  have hpos : ∀ x : n → 𝕂, x ≠ 0 → ¬ Fintype.card n ≤ Fintype.card n - 1 := by
    intro x hx
    have : 0 < Fintype.card n := by
      rw [Fintype.card_pos_iff]
      by_contra hne
      rw [not_nonempty_iff] at hne
      exact hx (Subsingleton.elim _ _)
    omega
  constructor
  · intro x hx
    by_contra hx0
    obtain ⟨U, V, hUV⟩ := exists_reduce hx0
    refine hpos x hx0 (h.le _ _ _ _ (isRealization_of_factor
      (rdMul hH (isRdContinuous_const T U)) (rdMul (isRdContinuous_const T V) hF)
      fun t ht s hs ↦ ?_))
    rw [hfac t ht s hs, Matrix.mul_assoc _ U, mul_mul_eq_of_vecMul_eq_zero hUV (hx s hs)]
  · intro x hx
    by_contra hx0
    obtain ⟨U, V, hUV⟩ := exists_reduce hx0
    refine hpos x hx0 (h.le _ _ _ _ (isRealization_of_factor
      (rdMul hH (isRdContinuous_const T Vᵀ)) (rdMul (isRdContinuous_const T Uᵀ) hF)
      fun t ht s hs ↦ ?_))
    have h1 := congrArg Matrix.transpose (mul_mul_eq_of_vecMul_eq_zero hUV
      (M := (C t * mExp T A t c)ᵀ) (by rw [Matrix.vecMul_transpose, hx t ht]))
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose] at h1
    rw [hfac t ht s hs, ← Matrix.mul_assoc, h1]

/-- **Theorem 4.4 (Characterization of Minimal Realizations).** On a time scale that is unbounded
above, a realization is minimal iff the state equation is both controllable and observable on some
interval `[t₀, t_f]`, `t₀ < t_f`. -/
theorem theorem_4_4 (hT : UnboundedAbove T) {G : ℝ → ℝ → Matrix p m 𝕂}
    (h : IsRealization T A B C G) : IsMinimalRealization T A B C G ↔
      ∃ t₀ ∈ T, ∃ tf ∈ T, t₀ < tf ∧ Controllable T A B t₀ tf ∧ Observable T A C t₀ tf := by
  have hA := h.regressive
  constructor
  · intro hm
    obtain ⟨c, hc⟩ := T.nonempty
    obtain ⟨h1, h2⟩ := hm.annihilator hc
    obtain ⟨a, ha, b, hb, hab, hF⟩ := exists_interval hT
      (S := fun s ↦ LinearMap.ker (ctrlKernel T A B c s).vecMulLinear) (by simpa using h1)
    obtain ⟨a', ha', b', hb', hab', hH⟩ := exists_interval hT
      (S := fun t ↦ LinearMap.ker (C t * mExp T A t c).mulVecLin) (by simpa using h2)
    simp only [LinearMap.mem_ker, Matrix.vecMulLinear_apply, Matrix.mulVecLin_apply] at hF hH
    have hmin : min a a' ∈ T := by rcases min_choice a a' with h | h <;> rw [h] <;> assumption
    have hmax : max b b' ∈ T := by rcases max_choice b b' with h | h <;> rw [h] <;> assumption
    have hlt : min a a' < max b b' := (min_le_left _ _).trans_lt (hab.trans_le (le_max_left _ _))
    refine ⟨_, hmin, _, hmax, hlt, ?_, ?_⟩
    · rw [controllable_iff_kernel hA h.rdB hmin hmax hlt.le]
      intro x hx
      have := hF (x ᵥ* mExp T A (min a a') c) fun s hs h3 h4 ↦ by
        have := hx s hs ((min_le_left _ _).trans h3) (h4.trans_le (le_max_left _ _))
        rw [ctrlKernel, ← mExp_mul_mExp hA (T.sigma_mem hs) hc hmin] at this
        simpa [ctrlKernel, Matrix.vecMul_vecMul, Matrix.mul_assoc] using this
      obtain ⟨W, hW⟩ := isUnit_mExp hA hc hmin
      have := congrArg (· ᵥ* (↑W⁻¹ : Matrix n n 𝕂)) this
      simpa [Matrix.vecMul_vecMul, ← hW] using this
    · rw [observable_iff_kernel hA hmin]
      intro x hx
      refine isUnit_iff_mulVec_eq_zero.1 (isUnit_mExp hA hmin hc) x (hH _ fun t ht h3 h4 ↦ ?_)
      have := hx t ht ((min_le_right _ _).trans h3) (h4.trans_le (le_max_right _ _))
      rwa [Matrix.mulVec_mulVec, Matrix.mul_assoc, mExp_mul_mExp hA hmin hc ht]
  · rintro ⟨a, ha, b, hb, hab, h1, h2⟩
    refine ⟨h, fun k A' B' C' h' ↦ ?_⟩
    rw [controllable_iff_kernel hA h.rdB ha hb hab.le] at h1
    rw [observable_iff_kernel hA ha] at h2
    have := card_le_of_factor (rd_ctrlKernel hA h.rdB ha) (rd_ctrlKernel h'.regressive h'.rdB ha)
      (H := fun t ↦ C t * mExp T A t a) (S := fun t ↦ C' t * mExp T A' t a)
      (fun t ht s hs ↦ by rw [← h.factor ha t ht s hs, h'.factor ha t ht s hs]) ha hb hab.le h1 h2
    simpa using this

end Controllability
