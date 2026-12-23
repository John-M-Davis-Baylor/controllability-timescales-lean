/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import Controllability.Spectral
import Controllability.ShiftBIBO

/-!
# Counterexamples to the printed statements of Section 5

* `Controllability.Counterexamples.theorem_5_4_false`: a time scale with graininess `1` or `2` where
  `-3/2 ∈ S(T)`, but `x^Δ = -(3/2) x` is not uniformly exponentially stable.
* `Controllability.Counterexamples.theorem_5_2_false`, `theorem_5_13_false`: on the same time scale,
  `∫_0^∞ ‖e_A(t, 0)‖ Δt < ∞` does not give uniform exponential stability, so in Theorem 5.2 the
  bound must be uniform in `t₀`, and in Theorem 5.13 BIBO stability must be the uniform notion of
  Definition 5.5.

The time scale is `T = {p_0 < p_1 < …}` with `p_0 = 0` and steps `p_{n+1} - p_n ∈ {1, 2}`. A step
`n` is *long* if `n = s² + a` with `0 ≤ a ≤ 2s` and `2a < s`. For `λ = -3/2`, the factor `1 + μ λ`
is `-1/2` for a short step and `-2` for a long step. The long steps come in arbitrarily long runs,
which excludes uniform exponential stability, but they make up only about a quarter of all steps.
-/

open Set Filter Topology Matrix TimeScale TimeScale.Systems

namespace Controllability.Counterexamples

/-! ### Combinatorics -/

/-- The position `(s, a)` of `n = s² + a`, `0 ≤ a ≤ 2s`. -/
def st : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 => if (st n).2 < 2 * (st n).1 then ((st n).1, (st n).2 + 1) else ((st n).1 + 1, 0)

/-- The length of the step `n`. -/
def len (n : ℕ) : ℕ := if 2 * (st n).2 < (st n).1 then 2 else 1

/-- The points of the time scale. -/
def pos : ℕ → ℕ
  | 0 => 0
  | n + 1 => pos n + len n

/-- `|e_λ(p_n, 0)| = 2 ^ en n`. -/
def en : ℕ → ℤ
  | 0 => 0
  | n + 1 => en n + (if 2 * (st n).2 < (st n).1 then 1 else -1)

theorem st_inv (n : ℕ) : n = (st n).1 * (st n).1 + (st n).2 ∧ (st n).2 ≤ 2 * (st n).1 := by
  induction n with
  | zero => simp [st]
  | succ n ih =>
    rw [st]
    split_ifs with h
    · exact ⟨by dsimp only; omega, h⟩
    · refine ⟨?_, Nat.zero_le _⟩
      have : (st n).2 = 2 * (st n).1 := by omega
      dsimp only
      have h1 := ih.1
      rw [this] at h1
      conv_lhs => rw [h1]
      ring

theorem st_eq {s a : ℕ} (h : a ≤ 2 * s) : st (s * s + a) = (s, a) := by
  obtain ⟨h1, h2⟩ := st_inv (s * s + a)
  set s' := (st (s * s + a)).1
  set a' := (st (s * s + a)).2
  have hs : s' = s := by
    rcases lt_trichotomy s' s with h3 | h3 | h3
    · exfalso; nlinarith [Nat.mul_le_mul h3 h3]
    · exact h3
    · exfalso; nlinarith [Nat.mul_le_mul h3 h3]
  have ha : a' = a := by rw [hs] at h1; omega
  exact Prod.ext hs ha

theorem en_inv (n : ℕ) :
    2 * en n ≤ ((st n).1 : ℤ) * (st n).1 + (st n).1 + 4 * (st n).2 - 2 * n ∧
      2 * en n ≤ ((st n).1 : ℤ) * (st n).1 + 3 * (st n).1 + 2 - 2 * n := by
  induction n with
  | zero => simp [st, en]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 := (st_inv n).2
    rw [en, st]
    set s := (st n).1
    set a := (st n).2
    split_ifs with hb hl hl
    · dsimp only; push_cast; constructor <;> omega
    · omega
    · dsimp only; push_cast; constructor <;> omega
    · dsimp only; push_cast
      have h4 : ((s : ℤ) + 1) * (s + 1) = s * s + 2 * s + 1 := by ring
      rw [h4]
      constructor <;> omega

/-- The long steps are a small part of all steps. -/
theorem en_le (n : ℕ) : 4 * en n ≤ 13 - n := by
  have h1 := (en_inv n).2
  have h2 : (n : ℤ) = (st n).1 * (st n).1 + (st n).2 := by exact_mod_cast (st_inv n).1
  nlinarith [sq_nonneg (((st n).1 : ℤ) - 3)]

theorem neg_le_en (n : ℕ) : -(n : ℤ) ≤ en n := by
  induction n with
  | zero => simp [en]
  | succ n ih => rw [en]; push_cast; split_ifs <;> omega

theorem len_pos (n : ℕ) : 1 ≤ len n := by rw [len]; split_ifs <;> omega

theorem len_le (n : ℕ) : len n ≤ 2 := by rw [len]; split_ifs <;> omega

theorem pos_strictMono : StrictMono pos :=
  strictMono_nat_of_lt_succ fun n ↦ by rw [pos]; have := len_pos n; omega

theorem le_pos (n : ℕ) : n ≤ pos n := pos_strictMono.le_apply

theorem pos_le (n : ℕ) : pos n ≤ 2 * n := by
  induction n with
  | zero => simp [pos]
  | succ n ih => rw [pos]; have := len_le n; omega

/-- There are runs of long steps of any length. -/
theorem en_run (k : ℕ) {a : ℕ} (ha : a ≤ k) :
    en (2 * k * (2 * k) + a) = en (2 * k * (2 * k)) + a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [← Nat.add_assoc, en, ih (by omega), st_eq (by omega), ite_eq_left (by dsimp only; omega)]
    push_cast; ring

/-! ### The time scale -/

/-- The time scale `{p_0, p_1, …}`. -/
def jump : TimeScale where
  carrier := range fun n ↦ (pos n : ℝ)
  isClosed' := by
    have : (range fun n ↦ (pos n : ℝ)) = Nat.cast '' range pos := by
      rw [← range_comp]; rfl
    rw [this]
    exact Nat.isClosedEmbedding_coe_real.isClosedMap _ (isClosed_discrete _)
  nonempty' := range_nonempty _

theorem pos_mem (n : ℕ) : (pos n : ℝ) ∈ jump := ⟨n, rfl⟩

theorem zero_mem_jump : (0 : ℝ) ∈ jump := ⟨0, by simp [pos]⟩

theorem sigma_pos (n : ℕ) : jump.σ (pos n) = pos (n + 1) := by
  have hlt : (pos n : ℝ) < pos (n + 1) := by exact_mod_cast pos_strictMono n.lt_succ_self
  refine le_antisymm (jump.sigma_le_of_lt (pos_mem _) hlt) ?_
  rw [jump.sigma_eq_sInf ⟨_, pos_mem _, hlt⟩]
  refine le_csInf ⟨_, pos_mem _, hlt⟩ ?_
  rintro _ ⟨⟨m, rfl⟩, h⟩
  dsimp only at h ⊢
  have h1 : pos n < pos m := by exact_mod_cast h
  have h2 := pos_strictMono.lt_iff_lt.1 h1
  exact_mod_cast pos_strictMono.monotone h2

theorem mu_pos (n : ℕ) : jump.μ (pos n) = len n := by
  rw [TimeScale.μ, sigma_pos, pos]; push_cast; ring

theorem mu_le_two : ∀ t ∈ jump, jump.μ t ≤ 2 := by
  rintro _ ⟨n, rfl⟩
  rw [mu_pos]; exact_mod_cast len_le n

/-- The number `λ = -3/2`. -/
noncomputable def lam : ℂ := -3 / 2

theorem norm_factor (n : ℕ) : ‖1 + jump.μ (pos n) • lam‖ =
    (2 : ℝ) ^ (if 2 * (st n).2 < (st n).1 then (1 : ℤ) else -1) := by
  rw [mu_pos, len]
  split_ifs
  · rw [show (1 : ℂ) + ((2 : ℕ) : ℝ) • lam = ((-2 : ℝ) : ℂ) by
      rw [lam, Complex.real_smul]; push_cast; ring, Complex.norm_real]
    norm_num
  · rw [show (1 : ℂ) + ((1 : ℕ) : ℝ) • lam = ((-(1 / 2) : ℝ) : ℂ) by
      rw [lam, Complex.real_smul]; push_cast; ring, Complex.norm_real]
    norm_num

theorem isRegressive_lam : jump.IsRegressive (fun _ ↦ lam) := by
  refine ⟨isRdContinuous_const _ _, ?_⟩
  intro t ht
  obtain ⟨n, rfl⟩ := jump.kappa_subset ht
  have h := norm_factor n
  intro h0
  rw [h0, norm_zero] at h
  exact (zpow_pos (by norm_num : (0 : ℝ) < 2) _).ne h

theorem norm_exp_lam (n k : ℕ) :
    ‖jump.deltaExp (fun _ ↦ lam) (pos (n + k)) (pos n)‖ = (2 : ℝ) ^ (en (n + k) - en n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, ← sigma_pos, jump.deltaExp_sigma isRegressive_lam (pos_mem _) (pos_mem _),
      norm_mul, ih, norm_factor, ← zpow_add₀ (by norm_num), en]
    congr 1
    ring

theorem integral_rate (n k : ℕ) : jump.deltaIntegral (rate jump lam) (pos n) (pos (n + k)) =
    (en (n + k) - en n : ℤ) * Real.log 2 := by
  have h1 := norm_deltaExp_const (l := lam) (pos_mem n) (pos_mem (n + k))
    (by exact_mod_cast pos_strictMono.monotone (Nat.le_add_right n k))
  rw [norm_exp_lam] at h1
  rw [← Real.log_exp (jump.deltaIntegral _ _ _), ← h1, Real.log_zpow]

/-- `-3/2` lies in the set `S(T)` of the paper. -/
theorem lam_mem_stabSet : lam ∈ stabSet jump := by
  refine ⟨isRegressive_lam, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.log 2 / 16, by positivity, 60 + 16 * n, ?_⟩
  rintro _ ⟨m, rfl⟩ hR hnm
  dsimp only at hR hnm ⊢
  have hnm' : n ≤ m := pos_strictMono.le_iff_le.1 (by exact_mod_cast hnm)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm'
  rw [integral_rate]
  have h1 : (4 * en (n + k) : ℝ) ≤ 13 - (n + k : ℕ) := by exact_mod_cast en_le (n + k)
  have h2 : -(n : ℝ) ≤ en n := by exact_mod_cast neg_le_en n
  have h3 : (pos (n + k) : ℝ) ≤ 2 * (n + k : ℕ) := by exact_mod_cast pos_le (n + k)
  have h4 : (0 : ℝ) ≤ pos n := by positivity
  have h5 : ((en (n + k) - en n : ℤ) : ℝ) ≤ -(1 / 16) * ((pos (n + k) : ℝ) - pos n) := by
    push_cast at h1 h3 hR ⊢
    linarith
  calc _ ≤ -(1 / 16) * ((pos (n + k) : ℝ) - pos n) * Real.log 2 :=
        mul_le_mul_of_nonneg_right h5 hlog.le
    _ = _ := by ring

theorem not_isUESScalar_lam : ¬IsUESScalar jump lam := by
  rintro ⟨α, hα, K, hK, h⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt K (one_lt_two : (1 : ℝ) < 2)
  have hle : (pos (2 * k * (2 * k)) : ℝ) ≤ pos (2 * k * (2 * k) + k) := by
    exact_mod_cast pos_strictMono.monotone (Nat.le_add_right _ k)
  have h1 := h _ (pos_mem (2 * k * (2 * k))) _ (pos_mem (2 * k * (2 * k) + k)) hle
  rw [norm_exp_lam, en_run k le_rfl, add_sub_cancel_left, zpow_natCast] at h1
  have h2 : Real.exp (-α * ((pos (2 * k * (2 * k) + k) : ℝ) - pos (2 * k * (2 * k)))) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith)
  nlinarith

/-! ### The counterexamples -/

/-- The matrix `[-3/2]`. -/
noncomputable def lamA : Matrix (Fin 1) (Fin 1) ℝ := !![-3 / 2]

theorem lamA_map : lamA.map Complex.ofRealHom = lam • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext i j; fin_cases i; fin_cases j; simp [lamA, lam]

theorem isMRegressive_lamA : IsMRegressive jump (fun _ ↦ lamA) := by
  refine ⟨isRdContinuous_const _ _, ?_⟩
  intro t ht
  have h1 := isRegressive_lam.regressive t ht
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one, isUnit_iff_ne_zero]
  intro h2
  refine h1 ?_
  have h3 := congrArg (fun x : ℝ ↦ (x : ℂ)) h2
  simpa [lamA, lam] using h3

theorem mExp_lamA {s t : ℝ} (hs : s ∈ jump) (ht : t ∈ jump) :
    mExp jump (fun _ ↦ lamA.map Complex.ofRealHom) t s =
      jump.deltaExp (fun _ ↦ lam) t s • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  refine (eq_mExp (isMRegressive_map isMRegressive_lamA)
    (Y := fun r ↦ jump.deltaExp (fun _ ↦ lam) r s • (1 : Matrix (Fin 1) (Fin 1) ℂ))
    (fun r hr i j ↦ ?_) hs (by simp) t ht).symm
  have h := jump.hasDeltaDerivAt_deltaExp isRegressive_lam hs (jump.kappa_subset hr)
  fin_cases i; fin_cases j
  simpa [lamA_map, mul_comm] using h

theorem nrm_mExp_lamA {s t : ℝ} (hs : s ∈ jump) (ht : t ∈ jump) :
    nrm (mExp jump (fun _ ↦ lamA) t s) = ‖jump.deltaExp (fun _ ↦ lam) t s‖ := by
  rw [← nrm_map_ofReal, ← mExp_map isMRegressive_lamA hs ht, mExp_lamA hs ht, nrm_eq]
  simp

theorem not_isUES_lamA : ¬IsUES jump (fun _ ↦ lamA) := by
  rintro ⟨α, hα, K, hK, h⟩
  refine not_isUESScalar_lam ⟨α, hα, K, hK, fun s hs t ht hst ↦ ?_⟩
  rw [← nrm_mExp_lamA hs ht]
  exact h s hs t ht hst

/-- **Theorem 5.4 is false as printed**: on a time scale that is unbounded above and has bounded
graininess, `spec(A) ⊆ S(T)` does not imply uniform exponential stability. -/
theorem theorem_5_4_false : ∃ (T : TimeScale) (A : Matrix (Fin 1) (Fin 1) ℝ),
    UnboundedAbove T ∧ (∀ t ∈ T, T.μ t ≤ 2) ∧ IsMRegressive T (fun _ ↦ A) ∧
      spectrum ℂ (A.map Complex.ofRealHom) ⊆ stabSet T ∧ ¬IsUES T (fun _ ↦ A) := by
  refine ⟨jump, lamA, fun t ↦ ?_, mu_le_two, isMRegressive_lamA, ?_, not_isUES_lamA⟩
  · obtain ⟨n, hn⟩ := exists_nat_gt t
    exact ⟨pos n, pos_mem n, hn.trans_le (by exact_mod_cast le_pos n)⟩
  · intro l hl
    rw [lamA_map, Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly,
      Matrix.det_fin_one] at hl
    have : l = lam := by
      rw [Matrix.charmatrix_apply_eq] at hl
      simpa [sub_eq_zero] using hl
    rw [this]; exact lam_mem_stabSet

theorem norm_exp_lam_le (n : ℕ) :
    ‖jump.deltaExp (fun _ ↦ lam) (pos n) 0‖ ≤ 16 * ((2 : ℝ) ^ (-(1 / 4) : ℝ)) ^ n := by
  have h := norm_exp_lam 0 n
  simp only [Nat.zero_add, en, sub_zero, pos, Nat.cast_zero] at h
  rw [h, ← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have h1 : (4 * en n : ℝ) ≤ 13 - n := by exact_mod_cast en_le n
  linarith

/-- `∫_0^∞ |e_λ(t, 0)| Δt < ∞`. -/
theorem integral_lam_le : ∃ β > 0, ∀ t ∈ jump, 0 ≤ t →
    jump.deltaIntegral (fun s ↦ nrm (mExp jump (fun _ ↦ lamA) s 0)) 0 t ≤ β := by
  set r : ℝ := (2 : ℝ) ^ (-(1 / 4) : ℝ)
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hrd := rd_nrm (rd_mExp isMRegressive_lamA zero_mem_jump)
  have key : ∀ n, jump.deltaIntegral (fun s ↦ nrm (mExp jump (fun _ ↦ lamA) s 0)) 0 (pos n) ≤
      ∑ i ∈ Finset.range n, 32 * r ^ i := by
    intro n
    induction n with
    | zero => simp [pos]
    | succ n ih =>
      rw [← jump.deltaIntegral_add_adjacent hrd zero_mem_jump (pos_mem n) (pos_mem (n + 1)),
        Finset.sum_range_succ, ← sigma_pos, jump.deltaIntegral_sigma _ (pos_mem n),
        nrm_mExp_lamA zero_mem_jump (pos_mem n), smul_eq_mul]
      have h1 := mu_le_two _ (pos_mem n)
      have h2 := norm_exp_lam_le n
      have h3 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_two
      linarith
  refine ⟨32 * (1 - r)⁻¹, by have := sub_pos.2 hr1; positivity, ?_⟩
  rintro _ ⟨n, rfl⟩ -
  refine (key n).trans ?_
  rw [← Finset.mul_sum, ← tsum_geometric_of_lt_one hr0.le hr1]
  exact mul_le_mul_of_nonneg_left ((summable_geometric_of_lt_one hr0.le hr1).sum_le_tsum _
    fun i _ ↦ by positivity) (by norm_num)

/-- **Theorem 5.2 is false for a single initial time**: `∫_{t₀}^∞ ‖e_A(t, t₀)‖ Δt < ∞` for `t₀ = 0`
does not imply uniform exponential stability. -/
theorem theorem_5_2_false : ∃ (T : TimeScale) (A : Matrix (Fin 1) (Fin 1) ℝ),
    (0 : ℝ) ∈ T ∧ (∀ t ∈ T, T.μ t ≤ 2) ∧ IsMRegressive T (fun _ ↦ A) ∧
      (∃ β > 0, ∀ t ∈ T, 0 ≤ t →
        T.deltaIntegral (fun s ↦ nrm (mExp T (fun _ ↦ A) s 0)) 0 t ≤ β) ∧ ¬IsUES T (fun _ ↦ A) :=
  ⟨jump, lamA, zero_mem_jump, mu_le_two, isMRegressive_lamA, integral_lam_le, not_isUES_lamA⟩

/-- **Theorem 5.13 is false with Definition 5.11 and uniform exponential stability**: there is a
time invariant system that satisfies both rank conditions and is BIBO stable over all shifts of the
input, but is not uniformly exponentially stable. -/
theorem theorem_5_13_false : ∃ (T : TimeScale) (A B C : Matrix (Fin 1) (Fin 1) ℝ),
    (0 : ℝ) ∈ T ∧ (∀ t ∈ T, T.μ t ≤ 2) ∧ IsMRegressive T (fun _ ↦ A) ∧
      (ctrlMatrix A B).rank = Fintype.card (Fin 1) ∧ (obsMatrix C A).rank = Fintype.card (Fin 1) ∧
      IsShiftBIBO T A B C ∧ ¬IsUES T (fun _ ↦ A) := by
  refine ⟨jump, lamA, 1, 1, zero_mem_jump, mu_le_two, isMRegressive_lamA,
    rank_ctrlMatrix_iff.2 fun x hx ↦ by simpa using hx 0,
    rank_obsMatrix_iff.2 fun x hx ↦ by simpa using hx 0, ?_, not_isUES_lamA⟩
  refine (theorem_5_12 isMRegressive_lamA zero_mem_jump).2 ?_
  simpa [weighting] using integral_lam_le

end Controllability.Counterexamples
