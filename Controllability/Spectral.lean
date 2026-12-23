/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import Controllability.BIBOLTI
import Controllability.RealizationLTI

/-!
# The spectral characterization of exponential stability (Theorem 5.4)

## Main definitions

* `Controllability.IsUESScalar T l`: the scalar equation `x^Δ = l x` is uniformly exponentially
  stable.
* `Controllability.unifStabSet T`: the regressive `l` for which the average of
  `lim_{s ↘ μ(t)} log |1 + s l| / s` over `[t₀, t]` is at most `-c < 0` as soon as `t - t₀ ≥ R`,
  with `c` and `R` independent of `t₀`.
* `Controllability.stabSet T`: the regressive set of exponential stability `S(T)` of the paper.

## Main statements

* `Controllability.mem_unifStabSet_iff`: `l ∈ unifStabSet T` iff `x^Δ = l x` is uniformly
  exponentially stable and `l` is regressive.
* `Controllability.theorem_5_4`: `x^Δ = A x` is uniformly exponentially stable iff
  `spec(A) ⊆ unifStabSet T`; `Controllability.theorem_5_4_real` is the version for real matrices.
* `Controllability.theorem_5_15`: the transfer function characterization of uniform BIBO stability;
  `Controllability.theorem_5_15_real` is the version for real systems.
* `Controllability.theorem_5_4_necessity`: uniform exponential stability implies `spec(A) ⊆ S(T)`.

## Differences from the printed statements

Theorem 5.4 is printed with `S(T)`, where the average over `[t₀, t]` has a negative limit superior
for each `t₀`. This is not enough for the uniform exponential stability of Definition 5.3, already
for scalar equations: see `Controllability.Counterexamples`. The average has to be controlled
uniformly in `t₀`. The same change is needed in Theorem 5.15 (where the paper writes `S(ℂ)` for the
stability region of `T`), which then holds for uniform BIBO stability. No controllability or
observability is needed there.
-/

open Set Filter Topology Matrix TimeScale TimeScale.Systems

namespace Controllability

variable {n m p q : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p] [Fintype q]
variable {T : TimeScale}

/-! ### Scalar equations -/

/-- The scalar equation `x^Δ = l x` is uniformly exponentially stable. -/
def IsUESScalar (T : TimeScale) (l : ℂ) : Prop :=
  ∃ α > 0, ∃ K ≥ 1, ∀ t₀ ∈ T, ∀ t ∈ T, t₀ ≤ t →
    ‖T.deltaExp (fun _ ↦ l) t t₀‖ ≤ K * Real.exp (-α * (t - t₀))

/-- `lim_{s ↘ μ(t)} log |1 + s l| / s`: this is `Re l` if `μ(t) = 0`, and `log |1 + μ(t) l| / μ(t)`
otherwise. -/
noncomputable def rate (T : TimeScale) (l : ℂ) (t : ℝ) : ℝ := hilgerGrowthRate (T.μ t) l

/-- The regressive set of exponential stability, with a rate that is uniform in the initial
time. -/
def unifStabSet (T : TimeScale) : Set ℂ :=
  {l | T.IsRegressive (fun _ ↦ l) ∧ ∃ c > 0, ∃ R : ℝ, ∀ t₀ ∈ T, ∀ t ∈ T, t₀ + R ≤ t → t₀ ≤ t →
    T.deltaIntegral (rate T l) t₀ t ≤ -c * (t - t₀)}

/-- The set `S(T)` of the paper: for each `t₀`, the average of the rate over `[t₀, t]` is eventually
below a negative constant. -/
def stabSet (T : TimeScale) : Set ℂ :=
  {l | T.IsRegressive (fun _ ↦ l) ∧ ∀ t₀ ∈ T, ∃ c > 0, ∃ R : ℝ, ∀ t ∈ T, R ≤ t → t₀ ≤ t →
    T.deltaIntegral (rate T l) t₀ t ≤ -c * (t - t₀)}

theorem unifStabSet_subset_stabSet : unifStabSet T ⊆ stabSet T := by
  rintro l ⟨hl, c, hc, R, h⟩
  exact ⟨hl, fun t₀ h₀ ↦ ⟨c, hc, t₀ + R, fun t ht h₁ h₂ ↦ h t₀ h₀ t ht h₁ h₂⟩⟩

theorem isRdContinuous_rate (T : TimeScale) (l : ℂ) : T.IsRdContinuous (rate T l) :=
  isRdContinuous_cylRe (isRdContinuous_const T l)

theorem norm_deltaExp_const {l : ℂ} {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) (hst : s ≤ t) :
    ‖T.deltaExp (fun _ ↦ l) t s‖ = Real.exp (T.deltaIntegral (rate T l) s t) :=
  norm_deltaExp (isRdContinuous_const T l) hs ht hst

theorem rate_le (l : ℂ) {t : ℝ} : rate T l t ≤ ‖l‖ := by
  rw [rate]
  rcases (T.mu_nonneg t).eq_or_lt with h | h
  · rw [← h, hilgerGrowthRate_zero]; exact Complex.re_le_norm l
  · rw [hilgerGrowthRate_of_ne_zero h.ne', div_le_iff₀ h]
    have h1 : ‖1 + (T.μ t : ℂ) * l‖ ≤ 1 + ‖l‖ * T.μ t := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg h.le, mul_comm]
    rcases (norm_nonneg (1 + (T.μ t : ℂ) * l)).eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero]; positivity
    · have := Real.log_le_sub_one_of_pos h0
      linarith

theorem mem_unifStabSet_iff {l : ℂ} :
    l ∈ unifStabSet T ↔ T.IsRegressive (fun _ ↦ l) ∧ IsUESScalar T l := by
  refine and_congr_right fun hl ↦ ⟨?_, ?_⟩
  · rintro ⟨c, hc, R, h⟩
    refine ⟨c, hc, Real.exp ((‖l‖ + c) * |R|), Real.one_le_exp (by positivity),
      fun s hs t ht hst ↦ ?_⟩
    rw [norm_deltaExp_const hs ht hst, ← Real.exp_add, Real.exp_le_exp]
    have h0 : 0 ≤ (‖l‖ + c) * |R| := by positivity
    rcases le_or_gt (s + R) t with h1 | h1
    · linarith [h s hs t ht h1 hst]
    · have h2 := T.deltaIntegral_mono (isRdContinuous_rate T l) (isRdContinuous_const T ‖l‖) hs ht
        hst fun r _ ↦ rate_le l
      rw [T.deltaIntegral_const hs ht, smul_eq_mul] at h2
      have h3 : t - s ≤ |R| := by linarith [le_abs_self R]
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ ‖l‖ + c by positivity)
      linarith
  · rintro ⟨α, hα, K, hK, h⟩
    refine ⟨α / 2, by positivity, 2 * Real.log K / α, fun s hs t ht h1 hst ↦ ?_⟩
    have h2 := h s hs t ht hst
    have hK0 : 0 < K := by linarith
    rw [norm_deltaExp_const hs ht hst, ← Real.exp_log hK0, ← Real.exp_add, Real.exp_le_exp] at h2
    have h3 : 2 * Real.log K ≤ (t - s) * α := by
      rw [← div_le_iff₀ hα]; linarith
    linarith

/-! ### The filter `u^Δ = l u + g` -/

theorem IsUESScalar.norm_le {H : ℝ} (hH : 0 < H) (hμ : ∀ t ∈ T, T.μ t ≤ H) {l : ℂ}
    (hl : T.IsRegressive (fun _ ↦ l)) (h : IsUESScalar T l) : ∃ c ≥ 0, ∀ (u g : ℝ → ℂ) (t₀ M : ℝ),
      T.IsRdContinuous g → (∀ t ∈ T.kappa, T.HasDeltaDerivAt u (l * u t + g t) t) → t₀ ∈ T →
      u t₀ = 0 → (∀ t ∈ T, t₀ ≤ t → ‖g t‖ ≤ M) → ∀ t ∈ T, t₀ ≤ t → ‖u t‖ ≤ c * M := by
  obtain ⟨α, hα, K, hK, h⟩ := h
  have hK0 : 0 < K := by linarith
  have hR := isPosRegressive_rateOf (α := α) hH hμ
  have hr := rateOf_pos hα hH
  refine ⟨K * (1 / rateOf α H), by positivity, fun u g t₀ M hg hu h₀ hu0 hM t ht h₀t ↦ ?_⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM t₀ h₀ le_rfl)
  have hrd : T.IsRdContinuous (fun s ↦ T.deltaExp (fun _ ↦ l) t (T.σ s) * g s) :=
    ((IsRdContinuous.of_continuousOn (T.continuousOn_deltaExp_second hl ht)).sigmaComp).mul hg
  have hE := rd_deltaExpReal_second hR ht
  rw [T.eq_variationOfConstants_of_hasDeltaDerivAt hl hg hu h₀ ht, hu0,
    TimeScale.variationOfConstants, mul_zero, zero_add]
  refine (T.norm_deltaIntegral_le_deltaIntegral_norm h₀t).trans ?_
  refine (T.deltaIntegral_mono hrd.norm ((isRdContinuous_const T (K * M)).mul hE) h₀ ht h₀t
    fun s hs ↦ ?_).trans ?_
  · have hσ := T.sigma_mem hs.1
    have h1 := (h (T.σ s) hσ t ht (T.sigma_le_of_lt ht hs.2.2)).trans
      (mul_le_mul_of_nonneg_left
        (exp_le_deltaExpReal hH hμ hσ ht (T.sigma_le_of_lt ht hs.2.2)) hK0.le)
    rw [norm_mul]
    calc _ ≤ (K * T.deltaExpReal (fun _ ↦ -rateOf α H) t (T.σ s)) * M :=
          mul_le_mul h1 (hM s hs.1 hs.2.1) (norm_nonneg _) ((norm_nonneg _).trans h1)
      _ = _ := by ring
  · rw [T.deltaIntegral_const_mul]
    have := mul_le_mul_of_nonneg_left (integral_deltaExpReal_second_le hr hR h₀ ht)
      (mul_nonneg hK0.le hM0)
    linarith

variable {A : Matrix n n ℂ} {B : Matrix n m ℂ}

/-- If `P A = l P + Q` where `l` is stable and the output `Q x` has bounded response, then so has
`P x`. -/
theorem isBIBO_step_complex {H : ℝ} (hH : 0 < H) (hμ : ∀ t ∈ T, T.μ t ≤ H) {l : ℂ}
    (hl : l ∈ unifStabSet T) {P Q : Matrix q n ℂ} (hPA : P * A = l • P + Q)
    (hQ : IsBIBO T (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ Q)) :
    IsBIBO T (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ P) := by
  obtain ⟨a, ha, hQ⟩ := hQ
  obtain ⟨hlR, hlU⟩ := mem_unifStabSet_iff.1 hl
  obtain ⟨c, hc, hlU⟩ := hlU.norm_le hH hμ hlR
  refine ⟨c * (a + nrm (P * B)), mul_nonneg hc (add_nonneg ha (nrm_nonneg _)),
    fun t₀ h₀ u hu x hx hx0 M hM t ht h₀t ↦ ?_⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM t₀ h₀ le_rfl)
  rw [mul_assoc, pi_norm_le_iff_of_nonneg (by have := nrm_nonneg (P * B); positivity)]
  intro i
  have hg : T.IsRdContinuous (fun s ↦ Q *ᵥ x s + (P * B) *ᵥ u s) :=
    (rdMulVec (isRdContinuous_const T Q) (IsVSolution.rd hx)).add
      (rdMulVec (isRdContinuous_const T _) hu)
  refine hlU (fun s ↦ (P *ᵥ x s) i) (fun s ↦ (Q *ᵥ x s + (P * B) *ᵥ u s) i) t₀ _
    (isRdContinuous_pi.1 hg i) (fun s hs ↦ ?_) h₀ (by simp [hx0]) (fun s hs h₀s ↦ ?_) t ht h₀t
  · have := hasDeltaDerivAt_pi.1 (IsVSolution.hasDeltaDerivAt_mulVec hx P hs) i
    rw [hPA, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec, add_assoc] at this
    exact this
  · refine (norm_le_pi_norm (Q *ᵥ x s + (P * B) *ᵥ u s) i).trans ((norm_add_le _ _).trans ?_)
    rw [add_mul]
    exact add_le_add (hQ t₀ h₀ u hu x hx hx0 M hM s hs h₀s) ((norm_mulVec_le _ _).trans
      (mul_le_mul_of_nonneg_left (hM s hs h₀s) (nrm_nonneg _)))

/-! ### Theorem 5.4 -/

theorem isBIBO_of_prod {H : ℝ} (hH : 0 < H) (hμ : ∀ t ∈ T, T.μ t ≤ H) (L : List ℂ)
    (hL : ∀ l ∈ L, l ∈ unifStabSet T) (P : Matrix q n ℂ)
    (h : IsBIBO T (fun _ ↦ A) (fun _ ↦ B)
      (fun _ ↦ P * (L.map fun l ↦ A - l • (1 : Matrix n n ℂ)).prod)) :
    IsBIBO T (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ P) := by
  induction L generalizing P with
  | nil => simpa using h
  | cons l L ih =>
    rw [List.map_cons, List.prod_cons, ← Matrix.mul_assoc] at h
    refine isBIBO_step_complex hH hμ (hL l List.mem_cons_self) (Q := P * (A - l • 1)) ?_
      (ih (fun k hk ↦ hL k (List.mem_cons_of_mem _ hk)) _ h)
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
    abel

/-- **Theorem 5.4 (Spectral Characterization of Exponential Stability)**, corrected. On a time
scale with bounded graininess, the regressive time invariant system `x^Δ = A x` is uniformly
exponentially stable iff every eigenvalue of `A` lies in the (uniform) regressive set of exponential
stability. -/
theorem theorem_5_4 {H : ℝ} (hH : 0 < H) (hμ : ∀ t ∈ T, T.μ t ≤ H)
    (hA : IsMRegressive T (fun _ ↦ A)) :
    IsUES T (fun _ ↦ A) ↔ spectrum ℂ A ⊆ unifStabSet T := by
  constructor
  · intro h l hl
    have hev : Module.End.HasEigenvalue (Matrix.toLin' A) l := by
      rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin']; exact hl
    obtain ⟨v, hv⟩ := hev.exists_hasEigenvector
    have hv0 := hv.2
    have hAv : A *ᵥ v = l • v := by simpa using hv.apply_eq_smul
    refine mem_unifStabSet_iff.2 ⟨isRegressive_of_eigen hA hv0 hAv, ?_⟩
    obtain ⟨α, hα, K, hK, h⟩ := h
    refine ⟨α, hα, K, hK, fun s hs t ht hst ↦ ?_⟩
    have h1 : T.deltaExp (fun _ ↦ l) t s • v = mExp T (fun _ ↦ A) t s *ᵥ v := by
      have := eq_variationOfConstants hA (isRdContinuous_const T (0 : n → ℂ)) hs
        (eigen_isVSolution hA hv0 hAv hs) t ht
      simpa [Systems.variationOfConstants, T.deltaIntegral_const hs ht] using this
    have h2 := (norm_mulVec_le (mExp T (fun _ ↦ A) t s) v).trans
      (mul_le_mul_of_nonneg_right (h s hs t ht hst) (norm_nonneg v))
    rw [← h1, norm_smul] at h2
    exact le_of_mul_le_mul_right h2 (norm_pos_iff.2 hv0)
  · intro h
    refine (isUES_iff_isBIBO hH hμ hA fun _ _ ↦ le_rfl).2 ?_
    refine isBIBO_of_prod hH hμ A.charpoly.roots.toList (fun l hl ↦ h ?_) 1 ?_
    · rw [Multiset.mem_toList, Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero] at hl
      exact Matrix.mem_spectrum_iff_isRoot_charpoly.2 hl
    · have h1 := (IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic (Matrix.charpoly_monic A)
      have h2 := Matrix.aeval_self_charpoly A
      rw [h1, ← Multiset.coe_toList A.charpoly.roots, Multiset.map_coe, Multiset.prod_coe,
        map_list_prod, List.map_map] at h2
      have h3 : (A.charpoly.roots.toList.map fun l ↦ A - l • (1 : Matrix n n ℂ)).prod = 0 := by
        rw [← h2]
        congr 2
        ext1 l
        simp [Algebra.algebraMap_eq_smul_one]
      rw [h3, Matrix.mul_zero]
      exact isBIBO_zero

/-- **Theorem 5.4**, the printed necessity: uniform exponential stability implies
`spec(A) ⊆ S(T)`. -/
theorem theorem_5_4_necessity {H : ℝ} (hH : 0 < H) (hμ : ∀ t ∈ T, T.μ t ≤ H)
    (hA : IsMRegressive T (fun _ ↦ A)) (h : IsUES T (fun _ ↦ A)) : spectrum ℂ A ⊆ stabSet T :=
  ((theorem_5_4 hH hμ hA).1 h).trans unifStabSet_subset_stabSet

/-! ### Real matrices -/

theorem nrm_map_ofReal (M : Matrix p m ℝ) : nrm (M.map Complex.ofRealHom) = nrm M := by
  simp [nrm_eq]

theorem isMRegressive_map {A : Matrix n n ℝ} (hA : IsMRegressive T (fun _ ↦ A)) :
    IsMRegressive T (fun _ ↦ A.map Complex.ofRealHom) := by
  refine ⟨isRdContinuous_const T _, fun t ht ↦ ?_⟩
  have := (hA.2 t ht).map (Complex.ofRealHom.mapMatrix (m := n))
  convert this using 1
  ext i j
  by_cases h : i = j <;> simp [h]

theorem mExp_map {A : Matrix n n ℝ} (hA : IsMRegressive T (fun _ ↦ A)) {s t : ℝ} (hs : s ∈ T)
    (ht : t ∈ T) : mExp T (fun _ ↦ A.map Complex.ofRealHom) t s =
      (mExp T (fun _ ↦ A) t s).map Complex.ofRealHom := by
  refine (eq_mExp (isMRegressive_map hA)
    (Y := fun r ↦ (mExp T (fun _ ↦ A) r s).map Complex.ofRealHom) (fun r hr ↦ ?_) hs ?_ t ht).symm
  · intro i j
    have h2 := (hasMDerivAt_mExp hA hs hr i j).clm_comp Complex.ofRealCLM
    convert h2 using 1
    · rfl
    change (A.map Complex.ofRealHom * (mExp T (fun _ ↦ A) r s).map Complex.ofRealHom) i j = _
    rw [← Matrix.map_mul]
    rfl
  · rw [mExp_self hA hs]; simp

theorem isUES_map_iff {A : Matrix n n ℝ} (hA : IsMRegressive T (fun _ ↦ A)) :
    IsUES T (fun _ ↦ A.map Complex.ofRealHom) ↔ IsUES T (fun _ ↦ A) := by
  refine exists_congr fun α ↦ and_congr_right fun _ ↦ exists_congr fun K ↦ and_congr_right fun _ ↦
    forall₂_congr fun s hs ↦ forall₂_congr fun t ht ↦ ?_
  rw [mExp_map hA hs ht, nrm_map_ofReal]

/-- **Theorem 5.4** for a real matrix `A`, as in the paper; the eigenvalues are the complex
eigenvalues of `A`. -/
theorem theorem_5_4_real {A : Matrix n n ℝ} {H : ℝ} (hH : 0 < H) (hμ : ∀ t ∈ T, T.μ t ≤ H)
    (hA : IsMRegressive T (fun _ ↦ A)) :
    IsUES T (fun _ ↦ A) ↔ spectrum ℂ (A.map Complex.ofRealHom) ⊆ unifStabSet T := by
  rw [← isUES_map_iff hA, theorem_5_4 hH hμ (isMRegressive_map hA)]

/-! ### Theorem 5.15 -/

section Transfer

variable {𝕂 : Type*} [RCLike 𝕂] {k : Type*} [Fintype k] [DecidableEq k]

/-- Zero-state responses of two time invariant systems with the same transfer function agree. -/
theorem response_eq_of_transfer_eq {A : Matrix n n 𝕂} {B : Matrix n m 𝕂} {C : Matrix p n 𝕂}
    {A' : Matrix k k 𝕂} {B' : Matrix k m 𝕂} {C' : Matrix p k 𝕂}
    (hA : IsMRegressive T (fun _ ↦ A)) (hA' : IsMRegressive T (fun _ ↦ A'))
    (h : transfer C A B = transfer C' A' B') {u : ℝ → m → 𝕂} (hu : T.IsRdContinuous u)
    {x : ℝ → n → 𝕂} {x' : ℝ → k → 𝕂} (hx : IsVSolution T (fun _ ↦ A) (fun t ↦ B *ᵥ u t) x)
    (hx' : IsVSolution T (fun _ ↦ A') (fun t ↦ B' *ᵥ u t) x') {t₀ t : ℝ} (h₀ : t₀ ∈ T) (ht : t ∈ T)
    (hx0 : x t₀ = 0) (hx0' : x' t₀ = 0) : C *ᵥ x t = C' *ᵥ x' t := by
  rw [transfer_eq_iff] at h
  let F : Matrix (n ⊕ k) (n ⊕ k) 𝕂 := Matrix.fromBlocks A 0 0 A'
  let G : Matrix (n ⊕ k) m 𝕂 := Matrix.fromRows B B'
  let L : Matrix p (n ⊕ k) 𝕂 := Matrix.fromCols C (-C')
  have hF : IsMRegressive T (fun _ ↦ F) := by
    refine ⟨isRdContinuous_const T _, fun t ht ↦ ?_⟩
    have h1 : (1 : Matrix (n ⊕ k) (n ⊕ k) 𝕂) + T.μ t • F =
        Matrix.fromBlocks (1 + T.μ t • A) 0 0 (1 + T.μ t • A') := by
      rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
      simp
    rw [h1, Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₂₁]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 (hA.isUnit t ht)).mul
      ((Matrix.isUnit_iff_isUnit_det _).1 (hA'.isUnit t ht))
  have hz : IsVSolution T (fun _ ↦ F) (fun t ↦ G *ᵥ u t) (fun t ↦ Sum.elim (x t) (x' t)) := by
    intro s hs
    rw [hasDeltaDerivAt_pi]
    rintro (i | i)
    · have := hasDeltaDerivAt_pi.1 (hx s hs) i
      convert this using 1
      · rfl
      change (F *ᵥ Sum.elim (x s) (x' s) + G *ᵥ u s) (Sum.inl i) = (A *ᵥ x s + B *ᵥ u s) i
      simp only [F, G, Matrix.fromBlocks_mulVec, Matrix.fromRows_mulVec, Pi.add_apply]
      simp
    · have := hasDeltaDerivAt_pi.1 (hx' s hs) i
      convert this using 1
      · rfl
      change (F *ᵥ Sum.elim (x s) (x' s) + G *ᵥ u s) (Sum.inr i) = (A' *ᵥ x' s + B' *ᵥ u s) i
      simp only [F, G, Matrix.fromBlocks_mulVec, Matrix.fromRows_mulVec, Pi.add_apply]
      simp
  have hFk : ∀ j, F ^ j = Matrix.fromBlocks (A ^ j) 0 0 (A' ^ j) := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ih, Matrix.fromBlocks_multiply]; simp [pow_succ]
  have hzero : ∀ s ∈ T, L * mExp T (fun _ ↦ F) t (T.σ s) * G = 0 := by
    intro s hs
    obtain ⟨γ, -, hγ⟩ := theorem_2_5 hF (T.sigma_mem hs)
    rw [hγ t ht, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, hFk]
    have : L * Matrix.fromBlocks (A ^ (j : ℕ)) 0 0 (A' ^ (j : ℕ)) * G =
        C * A ^ (j : ℕ) * B - C' * A' ^ (j : ℕ) * B' := by
      simp [L, G, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows, sub_eq_add_neg]
    rw [this, h, sub_self, smul_zero]
  have h1 := response_eq (C := fun _ ↦ L) hF (isRdContinuous_const T G) h₀ ht hu hz (by
    ext (i | i) <;> simp [hx0, hx0'])
  rw [T.deltaIntegral_congr_on (g := fun _ ↦ 0)
    (fun s hs ↦ by simp only [hzero s hs, Matrix.zero_mulVec]) t₀ t] at h1
  have h2 : C *ᵥ x t - C' *ᵥ x' t = 0 := by
    have h3 : L *ᵥ Sum.elim (x t) (x' t) = C *ᵥ x t - C' *ᵥ x' t := by
      simp [L, Matrix.fromCols_mulVec, sub_eq_add_neg, Matrix.neg_mulVec]
    rw [← h3, h1, T.deltaIntegral_const h₀ ht, smul_zero]
  exact sub_eq_zero.1 h2

/-- Uniform BIBO stability only depends on the transfer function. -/
theorem isBIBO_of_transfer_eq {A : Matrix n n 𝕂} {B : Matrix n m 𝕂} {C : Matrix p n 𝕂}
    {A' : Matrix k k 𝕂} {B' : Matrix k m 𝕂} {C' : Matrix p k 𝕂}
    (hA : IsMRegressive T (fun _ ↦ A)) (hA' : IsMRegressive T (fun _ ↦ A'))
    (h : transfer C A B = transfer C' A' B')
    (hB : IsBIBO T (fun _ ↦ A') (fun _ ↦ B') (fun _ ↦ C')) :
    IsBIBO T (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ C) := by
  obtain ⟨η, hη, hB⟩ := hB
  refine ⟨η, hη, fun t₀ h₀ u hu x hx hx0 M hM t ht h₀t ↦ ?_⟩
  obtain ⟨hx', hx0'⟩ := variationOfConstants_isVSolution hA'
    (rdMulVec (isRdContinuous_const T B') hu) h₀ (0 : k → 𝕂)
  rw [response_eq_of_transfer_eq hA hA' h hu hx hx' h₀ ht hx0 hx0']
  exact hB t₀ h₀ u hu _ hx' hx0' M hM t ht h₀t

/-- Every time invariant regressive system has the transfer function of a regressive system that
satisfies both rank conditions. -/
theorem exists_minimal {A : Matrix n n 𝕂} {B : Matrix n m 𝕂} {C : Matrix p n 𝕂}
    (hA : IsMRegressive T (fun _ ↦ A)) :
    ∃ (N : ℕ) (C' : Matrix p (Fin N) 𝕂) (A' : Matrix (Fin N) (Fin N) 𝕂) (B' : Matrix (Fin N) m 𝕂),
      IsMRegressive T (fun _ ↦ A') ∧ transfer C' A' B' = transfer C A B ∧
      (ctrlMatrix A' B').rank = Fintype.card (Fin N) ∧
      (obsMatrix C' A').rank = Fintype.card (Fin N) := by
  classical
  have hex : ∃ N : ℕ, ∃ (C' : Matrix p (Fin N) 𝕂) (A' : Matrix (Fin N) (Fin N) 𝕂)
      (B' : Matrix (Fin N) m 𝕂), IsMRegressive T (fun _ ↦ A') ∧
        transfer C' A' B' = transfer C A B := by
    obtain ⟨C', A', B', h1, h2⟩ := exists_reduced (C := C) (B := B) hA
    exact ⟨_, C', A', B', h1, h2⟩
  obtain ⟨C', A', B', h1, h2⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, C', A', B', h1, h2,
    (isMinimalLTI_iff_rank h1).1 fun k C'' A'' B'' h3 h4 ↦ ?_⟩
  rw [Fintype.card_fin]
  exact Nat.find_min' hex ⟨C'', A'', B'', h3, h4.trans h2⟩

end Transfer

/-- **Theorem 5.15 (Transfer Function Characterization of BIBO Stability)**, corrected. On a time
scale with bounded graininess, a time invariant regressive system is uniformly BIBO stable iff all
poles of the entries of the transfer function `G(z) = C (zI - A)⁻¹ B` lie in the (uniform)
regressive set of exponential stability. -/
theorem theorem_5_15 {C : Matrix p n ℂ} {H : ℝ} (hH : 0 < H) (hμ : ∀ t ∈ T, T.μ t ≤ H)
    (hA : IsMRegressive T (fun _ ↦ A)) : IsBIBO T (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ C) ↔
      ∀ i j z, (transfer C A B i j).denom.IsRoot z → z ∈ unifStabSet T := by
  classical
  constructor
  · intro h i j z hz
    obtain ⟨N, C', A', B', h1, h2, h3, h4⟩ := exists_minimal (C := C) (B := B) hA
    have h5 := isBIBO_of_transfer_eq h1 hA h2 h
    have h6 := (theorem_5_4 hH hμ h1).1 ((isBIBO_iff_isUES_of_rank hH hμ h1 h3 h4).1 h5)
    refine h6 (Matrix.mem_spectrum_iff_isRoot_charpoly.2 ?_)
    rw [← h2] at hz
    exact hz.dvd (denom_dvd_charpoly C' A' B' i j)
  · intro h
    obtain ⟨d, N, hd, h1, h2, h3⟩ := exists_common_denom (strictlyProper_transfer C A B)
    have h4 : transfer (blockOut d N) (blockComp m d) (blockIn m d) = transfer C A B := by
      rw [transfer_block hd h1]; ext i j; exact (h2 i j).symm
    have hroot : ∀ l, Module.End.HasEigenvalue (Matrix.toLin' (blockComp m d)) l →
        l ∈ unifStabSet T := fun l hl ↦ by
      obtain ⟨i, j, hij⟩ := h3 l (isRoot_of_blockComp hd hl)
      exact h i j l hij
    have hR : IsMRegressive T (fun _ ↦ blockComp m d) := by
      refine ⟨isRdContinuous_const T _, fun t ht ↦ (isUnit_one_add_smul_iff _ _).2 fun l hl ↦ ?_⟩
      have := (hroot l hl).1.regressive t ht
      simpa using this
    have hU : IsUES T (fun _ ↦ blockComp m d) := (theorem_5_4 hH hμ hR).2 fun l hl ↦ hroot l (by
      rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin']; exact hl)
    exact isBIBO_of_transfer_eq hA hR h4.symm (theorem_5_7 hH hμ hR (isRdContinuous_const T _) hU
      (fun _ _ ↦ le_rfl) fun _ _ ↦ le_rfl)

/-- Uniform BIBO stability of a real time invariant system does not change if the system is viewed
as a complex system. -/
theorem isBIBO_map_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    (hA : IsMRegressive T (fun _ ↦ A)) :
    IsBIBO T (fun _ ↦ A.map Complex.ofRealHom) (fun _ ↦ B.map Complex.ofRealHom)
      (fun _ ↦ C.map Complex.ofRealHom) ↔ IsBIBO T (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ C) := by
  rw [theorem_5_6 (isMRegressive_map hA) (isRdContinuous_const T _),
    theorem_5_6 hA (isRdContinuous_const T _)]
  refine exists_congr fun ρ ↦ forall₂_congr fun s hs ↦ forall₂_congr fun t ht ↦ ?_
  rw [T.deltaIntegral_congr_on (fun r hr ↦ ?_) s t]
  rw [mExp_map hA (T.sigma_mem hr) ht, ← Matrix.map_mul, ← Matrix.map_mul, nrm_map_ofReal]

/-- **Theorem 5.15** for a real system, as in the paper. -/
theorem theorem_5_15_real {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {H : ℝ}
    (hH : 0 < H) (hμ : ∀ t ∈ T, T.μ t ≤ H) (hA : IsMRegressive T (fun _ ↦ A)) :
    IsBIBO T (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ C) ↔
      ∀ i j z, (transfer (C.map Complex.ofRealHom) (A.map Complex.ofRealHom)
        (B.map Complex.ofRealHom) i j).denom.IsRoot z → z ∈ unifStabSet T := by
  rw [← isBIBO_map_iff hA, theorem_5_15 hH hμ (isMRegressive_map hA)]

end Controllability
