import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# Fixed-Length Feedback Reliability Function of `BSC(p)`: Core Definitions

A code uses exactly $n$ binary symbols. At time $j$, the input depends on the message
and only the first $j$ received symbols. We minimize average error for a uniform message
and a single-output decoder. Logarithms in the rate and the exponent are base two.

See `G4-BSC`, sections 2 and 8, and the
[zero-rate model](https://arxiv.org/abs/2210.06751) for background.
-/

namespace InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport

/-! ### 1. Causal Fixed-Length Feedback Coding Model -/

/-- A strictly causal deterministic fixed-length `(n, m)` feedback encoder.
At channel use `j : Fin n`, given true message `i : Fin m` and previously
received channel outputs `y_prev : Fin j → Bool`, `enc j i y_prev` is the
transmitted bit. -/
abbrev FeedbackEncoder (m n : ℕ) := (j : Fin n) → Fin m → (Fin j → Bool) → Bool

/-- A deterministic block decoder mapping the `n` received bits to a single
message estimate in `Fin m`. -/
abbrev Decoder (m n : ℕ) := (Fin n → Bool) → Fin m

/-- Prefix of length `j` of a received block `y : Fin n → Bool`. -/
def prefixOf {n : ℕ} (y : Fin n → Bool) (j : Fin n) : Fin j → Bool :=
  fun k => y ⟨k.1, lt_trans k.2 j.2⟩

/-- Number of bit flips (mismatches) required for message `i` to produce output
sequence `y` under causal feedback encoder `enc`. -/
def mismatchCount {m n : ℕ} (enc : FeedbackEncoder m n) (i : Fin m)
    (y : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin n => enc j i (prefixOf y j) ≠ y j).card

/-- Exact channel likelihood `P_enc(y | i)` over `BSC(p)` with crossover
probability `p`. -/
noncomputable def bscProb {m n : ℕ} (p : ℝ) (enc : FeedbackEncoder m n)
    (i : Fin m) (y : Fin n → Bool) : ℝ :=
  ∏ j : Fin n, if y j = enc j i (prefixOf y j) then (1 - p) else p

/-- Average decoding error probability of `(enc, dec)` under uniform prior on
`Fin m`. -/
noncomputable def avgErrorProb {m n : ℕ} (p : ℝ) (enc : FeedbackEncoder m n)
    (dec : Decoder m n) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m, ∑ y : Fin n → Bool,
    if dec y ≠ i then bscProb p enc i y else 0

/-- Minimum achievable average decoding error probability over all fixed-length
`(n, m)` causal feedback codes. -/
noncomputable def minAvgErrorProb (p : ℝ) (n m : ℕ) : ℝ :=
  sInf { e : ℝ | ∃ (enc : FeedbackEncoder m n) (dec : Decoder m n),
    e = avgErrorProb p enc dec }

/-- Number of messages `⌈2^(nR)⌉` at blocklength `n` and rate `R`. -/
noncomputable def msgCount (n : ℕ) (R : ℝ) : ℕ :=
  Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))

/-- Centered score `x_i(y) = n - 2 * c_i(y)`. -/
def scoreOf {m n : ℕ} (enc : FeedbackEncoder m n) (y : Fin n → Bool)
    (i : Fin m) : ℝ :=
  (n : ℝ) - 2 * (mismatchCount enc i y : ℝ)

/-! ### 2. Base-2 Logarithm and Information-Theoretic Quantities -/

/-- Base-2 logarithm `log₂ x = ln x / ln 2` (with `log2 0 = 0`). -/
noncomputable def log2 (x : ℝ) : ℝ := Real.log x / Real.log 2

lemma log2_pos_denom : 0 < Real.log 2 := Real.log_pos (by norm_num)

@[simp] lemma log2_zero : log2 0 = 0 := by simp [log2]

@[simp] lemma log2_one : log2 1 = 0 := by simp [log2]

@[simp] lemma log2_two : log2 2 = 1 := by
  unfold log2
  exact div_self (ne_of_gt log2_pos_denom)

lemma log2_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log2 (x * y) = log2 x + log2 y := by
  unfold log2
  rw [Real.log_mul hx hy, add_div]

lemma log2_div {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log2 (x / y) = log2 x - log2 y := by
  unfold log2
  rw [Real.log_div hx hy, sub_div]

lemma log2_pow (x : ℝ) (k : ℕ) : log2 (x ^ k) = (k : ℝ) * log2 x := by
  unfold log2
  rw [Real.log_pow, mul_div_assoc]

lemma log2_rpow {x : ℝ} (hx : 0 < x) (r : ℝ) : log2 (x ^ r) = r * log2 x := by
  unfold log2
  rw [Real.log_rpow hx, mul_div_assoc]

lemma log2_two_rpow (r : ℝ) : log2 ((2 : ℝ) ^ r) = r := by
  rw [log2_rpow (by norm_num), log2_two, mul_one]

lemma log2_le_log2 {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log2 x ≤ log2 y := by
  unfold log2
  exact div_le_div_of_nonneg_right (Real.log_le_log hx hxy) (le_of_lt log2_pos_denom)

lemma log2_lt_log2 {x y : ℝ} (hx : 0 < x) (hxy : x < y) : log2 x < log2 y := by
  unfold log2
  exact div_lt_div_of_pos_right (Real.log_lt_log hx hxy) log2_pos_denom

/-- Binary entropy function `h₂(x)` in bits, with `0 * log₂ 0 = 0`. -/
noncomputable def binEntropy (x : ℝ) : ℝ :=
  -(x * log2 x + (1 - x) * log2 (1 - x))

/-- Binary Kullback–Leibler divergence `D₂(z ‖ p)` in bits. -/
noncomputable def klBernBits (z p : ℝ) : ℝ :=
  z * log2 (z / p) + (1 - z) * log2 ((1 - z) / (1 - p))

/-- Shannon capacity `C(p) = 1 - h₂(p)` of `BSC(p)` in bits. -/
noncomputable def bscCapacity (p : ℝ) : ℝ := 1 - binEntropy p

/-- Zero-rate fixed-length feedback error exponent of `BSC(p)` in bits:
`E₀(p) = -log₂(p^(1/3)(1-p)^(2/3) + p^(2/3)(1-p)^(1/3))`. -/
noncomputable def zeroRateExp (p : ℝ) : ℝ :=
  -log2 (p ^ ((1 : ℝ) / 3) * (1 - p) ^ ((2 : ℝ) / 3) +
         p ^ ((2 : ℝ) / 3) * (1 - p) ^ ((1 : ℝ) / 3))

/-- Log-likelihood half-ratio `κ = (1/2) ln((1 - p) / p)`. -/
noncomputable def kappa (p : ℝ) : ℝ := (1 / 2) * Real.log ((1 - p) / p)

/-- Helper `g(v) = ln(cosh v)`. -/
noncomputable def logCosh (v : ℝ) : ℝ := Real.log (Real.cosh v)

/-- Dual auxiliary exponent `B(a) = (g(κ) - a g(κ / a)) / ln 2`. -/
noncomputable def B_func (p a : ℝ) : ℝ :=
  (logCosh (kappa p) - a * logCosh (kappa p / a)) / Real.log 2

/-- Left inverse `h₂⁻¹ : [0, 1] → [0, 1/2]` of binary entropy `binEntropy`. -/
noncomputable def h2InvLeft (y : ℝ) : ℝ :=
  sSup { z : ℝ | z ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ binEntropy z ≤ y }

/-- Sphere-packing exponent `S(r) = D₂(h₂⁻¹(1 - r) ‖ p)` in bits. -/
noncomputable def spherePackingExp (p r : ℝ) : ℝ :=
  klBernBits (h2InvLeft (1 - r)) p

/-- Straight-line tangent upper/lower curve (Equation (1)):
`inf_{R/C ≤ t ≤ 1} ((1 - t) E₀ + t S(R / t))`. -/
noncomputable def tangentBound (p R : ℝ) : ℝ :=
  sInf { val : ℝ | ∃ t ∈ Set.Icc (R / bscCapacity p) 1,
    val = (1 - t) * zeroRateExp p + t * spherePackingExp p (R / t) }

/-! ### 3. Descending Order Statistics -/

/-- Permutation sorting `x : Fin m → ℝ` into non-increasing order. -/
noncomputable def descPerm {m : ℕ} (x : Fin m → ℝ) : Equiv.Perm (Fin m) :=
  Tuple.sort (fun i => -x i)

/-- Descending order statistics of `x : Fin m → ℝ`. -/
noncomputable def sortedDesc {m : ℕ} (x : Fin m → ℝ) : Fin m → ℝ :=
  x ∘ descPerm x

lemma sortedDesc_antitone {m : ℕ} (x : Fin m → ℝ) : Antitone (sortedDesc x) := by
  intro i j hij
  have h := Tuple.monotone_sort (fun k => -x k) hij
  change -x (descPerm x i) ≤ -x (descPerm x j) at h
  change x (descPerm x j) ≤ x (descPerm x i)
  linarith

lemma sortedDesc_zero_ge {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ) (i : Fin m) :
    x i ≤ sortedDesc x ⟨0, hm⟩ := by
  let k : Fin m := (descPerm x).symm i
  have hk : (⟨0, hm⟩ : Fin m) ≤ k := Nat.zero_le k.val
  have hanti := sortedDesc_antitone x hk
  simpa [sortedDesc, k] using hanti

/-! ### 4. Basic Channel Likelihood Identities -/

/-- Split `Fin (n + 1) → Bool` into prefix `Fin n → Bool` and last bit. -/
def finSuccBoolEquiv (n : ℕ) : (Fin (n + 1) → Bool) ≃ (Fin n → Bool) × Bool where
  toFun y := (Fin.init y, y (Fin.last n))
  invFun p := Fin.snoc p.1 p.2
  left_inv y := Fin.snoc_init_self y
  right_inv p := by
    ext i
    · simp [Fin.init]
    · simp

lemma sum_fin_succ_bool {n : ℕ} (F : (Fin (n + 1) → Bool) → ℝ) :
    ∑ y : Fin (n + 1) → Bool, F y =
      ∑ y₀ : Fin n → Bool, (F (Fin.snoc y₀ false) + F (Fin.snoc y₀ true)) := by
  rw [← (finSuccBoolEquiv n).symm.sum_comp]
  simp only [finSuccBoolEquiv, Equiv.coe_fn_symm_mk]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y₀ _ => ?_
  simp [add_comm]

/-- Restrict a length-`(n+1)` feedback encoder to its first `n` steps. -/
def initEncoder {m n : ℕ} (enc : FeedbackEncoder m (n + 1)) : FeedbackEncoder m n :=
  fun j i y_prev => enc j.castSucc i y_prev

lemma prefixOf_snoc_castSucc {n : ℕ} (y₀ : Fin n → Bool) (b : Bool) (j : Fin n) :
    prefixOf (Fin.snoc y₀ b) j.castSucc = prefixOf y₀ j := by
  ext k
  unfold prefixOf
  have hk : (⟨k.1, lt_trans k.2 j.castSucc.2⟩ : Fin (n + 1)) =
      (⟨k.1, lt_trans k.2 j.2⟩ : Fin n).castSucc := rfl
  rw [hk, Fin.snoc_castSucc]

lemma prefixOf_snoc_last {n : ℕ} (y₀ : Fin n → Bool) (b : Bool) :
    prefixOf (Fin.snoc y₀ b) (Fin.last n) = y₀ := by
  ext k
  have hk : (⟨k.1, lt_trans k.2 (Fin.last n).2⟩ : Fin (n + 1)) = k.castSucc := rfl
  simp [prefixOf, hk]

lemma bscProb_snoc {m n : ℕ} (p : ℝ) (enc : FeedbackEncoder m (n + 1))
    (i : Fin m) (y₀ : Fin n → Bool) (b : Bool) :
    bscProb p enc i (Fin.snoc y₀ b) =
      bscProb p (initEncoder enc) i y₀ *
        (if b = enc (Fin.last n) i y₀ then (1 - p) else p) := by
  unfold bscProb initEncoder
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fin.snoc_castSucc, prefixOf_snoc_castSucc]
  · rw [Fin.snoc_last, prefixOf_snoc_last]

lemma bscProb_nonneg {m n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (enc : FeedbackEncoder m n) (i : Fin m) (y : Fin n → Bool) :
    0 ≤ bscProb p enc i y := by
  unfold bscProb
  refine Finset.prod_nonneg fun j _ => ?_
  split_ifs <;> linarith

lemma sum_bscProb_eq_one {m n : ℕ} (p : ℝ) (enc : FeedbackEncoder m n) (i : Fin m) :
    ∑ y : Fin n → Bool, bscProb p enc i y = 1 := by
  induction n with
  | zero =>
    simp [bscProb]
  | succ n ih =>
    rw [sum_fin_succ_bool]
    have hstep : ∀ y₀ : Fin n → Bool,
        bscProb p enc i (Fin.snoc y₀ false) + bscProb p enc i (Fin.snoc y₀ true) =
          bscProb p (initEncoder enc) i y₀ := by
      intro y₀
      rw [bscProb_snoc, bscProb_snoc, ← mul_add]
      cases enc (Fin.last n) i y₀ <;> simp
    simp_rw [hstep]
    exact ih (initEncoder enc)

lemma mismatchCount_le {m n : ℕ} (enc : FeedbackEncoder m n) (i : Fin m)
    (y : Fin n → Bool) : mismatchCount enc i y ≤ n := by
  unfold mismatchCount
  calc (Finset.univ.filter fun j : Fin n => enc j i (prefixOf y j) ≠ y j).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

lemma bscProb_eq_pow {m n : ℕ} (p : ℝ) (enc : FeedbackEncoder m n)
    (i : Fin m) (y : Fin n → Bool) :
    bscProb p enc i y =
      p ^ (mismatchCount enc i y) * (1 - p) ^ (n - mismatchCount enc i y) := by
  unfold bscProb mismatchCount
  let S := Finset.univ.filter fun j : Fin n => enc j i (prefixOf y j) ≠ y j
  have hpart : (∏ j : Fin n, if y j = enc j i (prefixOf y j) then 1 - p else p) =
      (∏ j ∈ S, if y j = enc j i (prefixOf y j) then 1 - p else p) *
      (∏ j ∈ Sᶜ, if y j = enc j i (prefixOf y j) then 1 - p else p) := by
    rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]
  rw [hpart]
  have h1 : (∏ j ∈ S, if y j = enc j i (prefixOf y j) then 1 - p else p) = p ^ S.card := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : enc j i (prefixOf y j) ≠ y j := (Finset.mem_filter.mp hj).2
    have hne' : y j ≠ enc j i (prefixOf y j) := Ne.symm hne
    simp [hne']
  have h2 : (∏ j ∈ Sᶜ, if y j = enc j i (prefixOf y j) then 1 - p else p) =
      (1 - p) ^ (n - S.card) := by
    have hcard : Sᶜ.card = n - S.card := by
      rw [Finset.card_compl, Fintype.card_fin]
    rw [← hcard, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun j hj => ?_
    have heq : enc j i (prefixOf y j) = y j := by
      have hnot := (Finset.mem_compl.mp hj)
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
      exact hnot
    simp [heq]
  rw [h1, h2]

/-! ### 5. Algebraic Identities for `κ`, `E₀`, and Exact Error Sum (Equation (3)) -/

lemma kappa_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) : 0 < kappa p := by
  unfold kappa
  have hgt : 1 < (1 - p) / p := by
    rw [one_lt_div hp0]; linarith
  have hlog : 0 < Real.log ((1 - p) / p) := Real.log_pos hgt
  linarith

lemma exp_kappa {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    Real.exp (kappa p) = Real.sqrt ((1 - p) / p) := by
  unfold kappa
  have hpos : 0 < (1 - p) / p := div_pos (by linarith) hp0
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos, mul_comm]

lemma exp_neg_kappa {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    Real.exp (-kappa p) = Real.sqrt (p / (1 - p)) := by
  rw [Real.exp_neg, exp_kappa hp0 hp1, ← Real.sqrt_inv, inv_div]

lemma cosh_kappa {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    Real.cosh (kappa p) = 1 / (2 * Real.sqrt (p * (1 - p))) := by
  rw [Real.cosh_eq, exp_kappa hp0 hp1, exp_neg_kappa hp0 hp1]
  have hq : 0 < 1 - p := by linarith
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.2 hp0
  have hsq : 0 < Real.sqrt (1 - p) := Real.sqrt_pos.2 hq
  rw [Real.sqrt_div (le_of_lt hq), Real.sqrt_div (le_of_lt hp0),
      Real.sqrt_mul (le_of_lt hp0)]
  field_simp [ne_of_gt hsp, ne_of_gt hsq]
  rw [Real.sq_sqrt (le_of_lt hq), Real.sq_sqrt (le_of_lt hp0)]
  ring

lemma two_sqrt_pq_mul_cosh_kappa {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    2 * Real.sqrt (p * (1 - p)) * Real.cosh (kappa p) = 1 := by
  rw [cosh_kappa hp0 hp1]
  have hq : 0 < 1 - p := by linarith
  have hpos : 0 < 2 * Real.sqrt (p * (1 - p)) :=
    mul_pos (by norm_num) (Real.sqrt_pos.2 (mul_pos hp0 hq))
  rw [mul_one_div, div_self (ne_of_gt hpos)]

lemma zeroRateExp_eq_logCosh {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    zeroRateExp p = (logCosh (kappa p) - logCosh (kappa p / 3)) / Real.log 2 := by
  have hq : 0 < 1 - p := by linarith
  have hsum : p ^ ((1 : ℝ) / 3) * (1 - p) ^ ((2 : ℝ) / 3) +
              p ^ ((2 : ℝ) / 3) * (1 - p) ^ ((1 : ℝ) / 3) =
              Real.cosh (kappa p / 3) / Real.cosh (kappa p) := by
    have h1 : Real.exp (kappa p / 3) = ((1 - p) / p) ^ ((1 : ℝ) / 6) := by
      unfold kappa
      rw [Real.rpow_def_of_pos (div_pos hq hp0)]
      ring_nf
    have h2 : Real.exp (-(kappa p / 3)) = ((1 - p) / p) ^ (-(1 : ℝ) / 6) := by
      unfold kappa
      rw [Real.rpow_def_of_pos (div_pos hq hp0)]
      ring_nf
    have hc3 : Real.cosh (kappa p / 3) =
        (((1 - p) / p) ^ ((1 : ℝ) / 6) + ((1 - p) / p) ^ (-(1 : ℝ) / 6)) / 2 := by
      rw [Real.cosh_eq, h1, h2]
    rw [hc3, cosh_kappa hp0 hp1, div_div_eq_mul_div, div_one]
    rw [Real.sqrt_eq_rpow, Real.mul_rpow (le_of_lt hp0) (le_of_lt hq)]
    rw [Real.div_rpow (le_of_lt hq) (le_of_lt hp0),
        Real.div_rpow (le_of_lt hq) (le_of_lt hp0)]
    have hdiv1 : (1 - p) ^ ((1 : ℝ) / 6) / p ^ ((1 : ℝ) / 6) *
        (p ^ ((1 : ℝ) / 2) * (1 - p) ^ ((1 : ℝ) / 2)) =
        p ^ ((1 : ℝ) / 3) * (1 - p) ^ ((2 : ℝ) / 3) := by
      have hpne : p ^ ((1 : ℝ) / 6) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hp0 _)
      rw [div_mul_eq_mul_div, div_eq_iff hpne]
      calc (1 - p) ^ ((1 : ℝ) / 6) * (p ^ ((1 : ℝ) / 2) * (1 - p) ^ ((1 : ℝ) / 2))
          = p ^ ((1 : ℝ) / 2) * ((1 - p) ^ ((1 : ℝ) / 6) * (1 - p) ^ ((1 : ℝ) / 2)) := by ring
        _ = p ^ ((1 : ℝ) / 2) * (1 - p) ^ ((1 : ℝ) / 6 + (1 : ℝ) / 2) := by
            rw [← Real.rpow_add hq]
        _ = p ^ ((1 : ℝ) / 3 + (1 : ℝ) / 6) * (1 - p) ^ ((2 : ℝ) / 3) := by norm_num
        _ = (p ^ ((1 : ℝ) / 3) * p ^ ((1 : ℝ) / 6)) * (1 - p) ^ ((2 : ℝ) / 3) := by
            rw [Real.rpow_add hp0]
        _ = p ^ ((1 : ℝ) / 3) * (1 - p) ^ ((2 : ℝ) / 3) * p ^ ((1 : ℝ) / 6) := by ring
    have hdiv2 : (1 - p) ^ (-(1 : ℝ) / 6) / p ^ (-(1 : ℝ) / 6) *
        (p ^ ((1 : ℝ) / 2) * (1 - p) ^ ((1 : ℝ) / 2)) =
        p ^ ((2 : ℝ) / 3) * (1 - p) ^ ((1 : ℝ) / 3) := by
      have hpne : p ^ (-(1 : ℝ) / 6) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hp0 _)
      rw [div_mul_eq_mul_div, div_eq_iff hpne]
      calc (1 - p) ^ (-(1 : ℝ) / 6) * (p ^ ((1 : ℝ) / 2) * (1 - p) ^ ((1 : ℝ) / 2))
          = p ^ ((1 : ℝ) / 2) * ((1 - p) ^ (-(1 : ℝ) / 6) * (1 - p) ^ ((1 : ℝ) / 2)) := by ring
        _ = p ^ ((1 : ℝ) / 2) * (1 - p) ^ (-(1 : ℝ) / 6 + (1 : ℝ) / 2) := by
            rw [← Real.rpow_add hq]
        _ = p ^ ((2 : ℝ) / 3 + (-(1 : ℝ) / 6)) * (1 - p) ^ ((1 : ℝ) / 3) := by norm_num
        _ = (p ^ ((2 : ℝ) / 3) * p ^ (-(1 : ℝ) / 6)) * (1 - p) ^ ((1 : ℝ) / 3) := by
            rw [Real.rpow_add hp0]
        _ = p ^ ((2 : ℝ) / 3) * (1 - p) ^ ((1 : ℝ) / 3) * p ^ (-(1 : ℝ) / 6) := by ring
    calc p ^ ((1 : ℝ) / 3) * (1 - p) ^ ((2 : ℝ) / 3) +
            p ^ ((2 : ℝ) / 3) * (1 - p) ^ ((1 : ℝ) / 3)
        = (1 - p) ^ ((1 : ℝ) / 6) / p ^ ((1 : ℝ) / 6) * (p ^ ((1 : ℝ) /
            2) * (1 - p) ^ ((1 : ℝ) / 2)) +
          (1 - p) ^ (-(1 : ℝ) / 6) / p ^ (-(1 : ℝ) / 6) * (p ^ ((1 : ℝ) /
              2) * (1 - p) ^ ((1 : ℝ) / 2)) := by
            rw [hdiv1, hdiv2]
      _ = (((1 - p) ^ ((1 : ℝ) / 6) / p ^ ((1 : ℝ) / 6) +
            (1 - p) ^ (-(1 : ℝ) / 6) / p ^ (-(1 : ℝ) / 6)) / 2) *
            (2 * (p ^ ((1 : ℝ) / 2) * (1 - p) ^ ((1 : ℝ) / 2))) := by ring
  unfold zeroRateExp log2 logCosh
  rw [hsum, Real.log_div (ne_of_gt (Real.cosh_pos _)) (ne_of_gt (Real.cosh_pos _))]
  ring

lemma bscProb_eq_exp_score {m n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (enc : FeedbackEncoder m n) (i : Fin m) (y : Fin n → Bool) :
    bscProb p enc i y =
      (Real.sqrt (p * (1 - p))) ^ n * Real.exp (kappa p * scoreOf enc y i) := by
  rw [bscProb_eq_pow]
  have hq : 0 < 1 - p := by linarith
  have hc : mismatchCount enc i y ≤ n := mismatchCount_le enc i y
  set c := mismatchCount enc i y
  have hexp : Real.exp (kappa p * scoreOf enc y i) =
      ((1 - p) / p) ^ (((n : ℝ) - 2 * (c : ℝ)) / 2) := by
    unfold kappa scoreOf
    rw [Real.rpow_def_of_pos (div_pos hq hp0)]
    congr 1
    change (1 / 2) * Real.log ((1 - p) / p) * ((n : ℝ) - 2 * (c : ℝ)) =
      Real.log ((1 - p) / p) * (((n : ℝ) - 2 * (c : ℝ)) / 2)
    ring
  rw [hexp, Real.div_rpow (le_of_lt hq) (le_of_lt hp0),
      Real.sqrt_eq_rpow, Real.mul_rpow (le_of_lt hp0) (le_of_lt hq),
      mul_pow, ← Real.rpow_natCast (p ^ ((1 : ℝ) / 2)), ← Real.rpow_mul (le_of_lt hp0),
      ← Real.rpow_natCast ((1 - p) ^ ((1 : ℝ) / 2)), ← Real.rpow_mul (le_of_lt hq)]
  have hsub : ((n - c : ℕ) : ℝ) = (n : ℝ) - (c : ℝ) := Nat.cast_sub hc
  rw [← Real.rpow_natCast p c, ← Real.rpow_natCast (1 - p) (n - c), hsub]
  have hpne : p ^ (((n : ℝ) - 2 * (c : ℝ)) / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hp0 _)
  rw [mul_div_assoc', eq_div_iff hpne]
  calc p ^ (c : ℝ) * (1 - p) ^ ((n : ℝ) - (c : ℝ)) * p ^ (((n : ℝ) - 2 * (c : ℝ)) / 2)
      = (p ^ (c : ℝ) * p ^ (((n : ℝ) - 2 * (c : ℝ)) / 2)) * (1 - p) ^ ((n : ℝ) - (c : ℝ)) := by ring
    _ = p ^ ((c : ℝ) + ((n : ℝ) - 2 * (c : ℝ)) / 2) * (1 - p) ^ ((n : ℝ) - (c : ℝ)) := by
        rw [← Real.rpow_add hp0]
    _ = p ^ ((1 : ℝ) / 2 * (n : ℝ)) * (1 - p) ^ ((1 : ℝ) / 2 * (n : ℝ) +
        ((n : ℝ) - 2 * (c : ℝ)) / 2) := by
        congr 1 <;> congr 1 <;> ring
    _ = p ^ ((1 : ℝ) / 2 * (n : ℝ)) *
          ((1 - p) ^ ((1 : ℝ) / 2 * (n : ℝ)) * (1 - p) ^ (((n : ℝ) - 2 * (c : ℝ)) / 2)) := by
        rw [Real.rpow_add hq]
    _ = p ^ ((1 : ℝ) / 2 * (n : ℝ)) * (1 - p) ^ ((1 : ℝ) / 2 * (n : ℝ)) *
          (1 - p) ^ (((n : ℝ) - 2 * (c : ℝ)) / 2) := by ring

/-- Maximum-likelihood decoder choosing the message with highest score `scoreOf`. -/
noncomputable def mlDecoder {m n : ℕ} (hm : 0 < m) (enc : FeedbackEncoder m n) :
    Decoder m n :=
  fun y => descPerm (scoreOf enc y) ⟨0, hm⟩

/-- Equation (3) of `G4-BSC`: Exact average error probability of ML decoding
expressed as the uniform average over all `2^n` output strings of the sum of all
non-maximum message likelihoods (including ties). -/
lemma avgErrorProb_mlDecoder {m n : ℕ} (hm : 0 < m) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (enc : FeedbackEncoder m n) :
    avgErrorProb p enc (mlDecoder hm enc) =
      ((2 * Real.sqrt (p * (1 - p))) ^ n / (m : ℝ)) *
        ((1 / (2 : ℝ) ^ n) * ∑ y : Fin n → Bool,
          ∑ k ∈ Finset.univ.filter (fun k : Fin m => 0 < k.val),
            Real.exp (kappa p * sortedDesc (scoreOf enc y) k)) := by
  unfold avgErrorProb
  rw [Finset.sum_comm]
  have hinner : ∀ y : Fin n → Bool,
      (∑ i : Fin m, if mlDecoder hm enc y ≠ i then bscProb p enc i y else 0) =
        (Real.sqrt (p * (1 - p))) ^ n *
          ∑ k ∈ Finset.univ.filter (fun k : Fin m => 0 < k.val),
            Real.exp (kappa p * sortedDesc (scoreOf enc y) k) := by
    intro y
    let π := descPerm (scoreOf enc y)
    rw [← Equiv.sum_comp π]
    have hrew : ∀ k : Fin m,
        (if mlDecoder hm enc y ≠ π k then bscProb p enc (π k) y else 0) =
          if 0 < k.val then (Real.sqrt (p * (1 - p))) ^ n *
            Real.exp (kappa p * sortedDesc (scoreOf enc y) k) else 0 := by
      intro k
      have hiff : (mlDecoder hm enc y ≠ π k) ↔ (0 < k.val) := by
        unfold mlDecoder
        change (π ⟨0, hm⟩ ≠ π k) ↔ 0 < k.val
        rw [ne_eq, Equiv.apply_eq_iff_eq, Fin.ext_iff]
        simp only [Nat.pos_iff_ne_zero]
        omega
      simp only [hiff]
      split_ifs
      · rw [bscProb_eq_exp_score hp0 hp1]; rfl
      · rfl
    simp_rw [hrew, ← Finset.sum_filter, ← Finset.mul_sum]
  simp_rw [hinner, ← Finset.mul_sum]
  have h2n : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  rw [mul_pow]
  field_simp [h2n]

lemma avgErrorProb_nonneg {m n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (enc : FeedbackEncoder m n) (dec : Decoder m n) :
    0 ≤ avgErrorProb p enc dec := by
  unfold avgErrorProb
  refine mul_nonneg (by positivity) ?_
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun y _ => ?_
  split_ifs
  · exact bscProb_nonneg hp0 hp1 enc i y
  · exact le_rfl

lemma minAvgErrorProb_le {m n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (enc : FeedbackEncoder m n) (dec : Decoder m n) :
    minAvgErrorProb p n m ≤ avgErrorProb p enc dec := by
  unfold minAvgErrorProb
  refine csInf_le ?_ ⟨enc, dec, rfl⟩
  refine ⟨0, ?_⟩
  rintro e ⟨enc', dec', rfl⟩
  exact avgErrorProb_nonneg hp0 hp1 enc' dec'

lemma minAvgErrorProb_nonneg {m n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ minAvgErrorProb p n m := by
  unfold minAvgErrorProb
  by_cases hm : m = 0
  · subst hm
    have hemp : { e : ℝ | ∃ (enc : FeedbackEncoder 0 n) (dec : Decoder 0 n),
        e = avgErrorProb p enc dec } = ∅ := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      intro _ dec _
      exact Fin.elim0 (dec (fun _ => false))
    rw [hemp, Real.sInf_empty]
  · refine le_csInf ?_ ?_
    · have hm0 : 0 < m := Nat.pos_of_ne_zero hm
      exact ⟨avgErrorProb p (fun _ _ _ => false) (fun _ => ⟨0, hm0⟩),
        ⟨fun _ _ _ => false, fun _ => ⟨0, hm0⟩, rfl⟩⟩
    · rintro e ⟨enc, dec, rfl⟩
      exact avgErrorProb_nonneg hp0 hp1 enc dec

lemma le_minAvgErrorProb {m n : ℕ} (hm : 0 < m) {p c : ℝ}
    (h : ∀ (enc : FeedbackEncoder m n) (dec : Decoder m n), c ≤ avgErrorProb p enc dec) :
    c ≤ minAvgErrorProb p n m := by
  unfold minAvgErrorProb
  refine le_csInf ?_ ?_
  · exact ⟨avgErrorProb p (fun _ _ _ => false) (fun _ => ⟨0, hm⟩),
      ⟨fun _ _ _ => false, fun _ => ⟨0, hm⟩, rfl⟩⟩
  · rintro e ⟨enc, dec, rfl⟩
    exact h enc dec

lemma avgErrorProb_mlDecoder_le {m n : ℕ} (hm : 0 < m) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (enc : FeedbackEncoder m n) (dec : Decoder m n) :
    avgErrorProb p enc (mlDecoder hm enc) ≤ avgErrorProb p enc dec := by
  unfold avgErrorProb
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun y _ => ?_
  have hrew : ∀ (d : Fin m),
      (∑ i : Fin m, if d ≠ i then bscProb p enc i y else 0) =
        (∑ i : Fin m, bscProb p enc i y) - bscProb p enc d y := by
    intro d
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin m))
      (fun i => bscProb p enc i y) (Finset.mem_univ d)
    have hfilt : (∑ i : Fin m, if d ≠ i then bscProb p enc i y else 0) =
        ∑ i ∈ Finset.univ.erase d, bscProb p enc i y := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i
      simp [ne_comm]
    rw [hfilt]
    linarith
  rw [hrew (mlDecoder hm enc y), hrew (dec y)]
  have hmax : bscProb p enc (dec y) y ≤ bscProb p enc (mlDecoder hm enc y) y := by
    rw [bscProb_eq_exp_score hp0 hp1, bscProb_eq_exp_score hp0 hp1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.exp_le_exp]
    have hkp : 0 < kappa p := kappa_pos hp0 hp1
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hkp)
    exact sortedDesc_zero_ge hm (scoreOf enc y) (dec y)
  linarith

end InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport
