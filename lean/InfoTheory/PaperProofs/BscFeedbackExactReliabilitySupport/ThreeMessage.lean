import InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport.Defs

/-!
# Three-Message Fixed-Length Feedback Lower Bound (Lemmas 1 & 2 of `G4-BSC`)

This module proves:
1. `three_msg_greedy_optimal` (Lemma 1, Exchange): For 3 messages starting from
   any integer mismatch counts `d : Fin 3 → ℕ`, isolating a minimum-mismatch
   message at every round maximizes the leaf maximum-likelihood sum (hence
   minimizes average error probability).
2. `three_msg_lower_bound` (Lemma 2): There exists an explicit `c_p > 0`
   depending only on `p ∈ (0, 1/2)` such that for every horizon `h : ℕ`,
   `minAvgErrorProb p h 3 ≥ c_p * 2 ^ (-h * zeroRateExp p)`.

See `Counterexample` for the exact finite-length calculation at $p=1/9$ and $n=2$.
-/

namespace InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport

/-! ### 1. Recursive Decomposition of Feedback Encoders from Round 0 -/

/-- First-round transmitted bits of an `(h + 1)`-round encoder. -/
def rootBits {m h : ℕ} (enc : FeedbackEncoder m (h + 1)) : Fin m → Bool :=
  fun i => enc ⟨0, Nat.zero_lt_succ h⟩ i Fin.elim0

/-- Continuation encoder after observing first bit `b`. -/
def tailEnc {m h : ℕ} (enc : FeedbackEncoder m (h + 1)) (b : Bool) :
    FeedbackEncoder m h :=
  fun j i y_prev => enc j.succ i (Fin.cons b y_prev)

/-- Construct an `(h + 1)`-round encoder from root bits `s` and two continuations. -/
def consEnc {m h : ℕ} (s : Fin m → Bool)
    (fF fT : FeedbackEncoder m h) : FeedbackEncoder m (h + 1) :=
  fun j => Fin.cases (fun i _ => s i)
    (fun j' i y_prev =>
      if y_prev ⟨0, Nat.zero_lt_succ j'.1⟩ then fT j' i (Fin.tail y_prev)
      else fF j' i (Fin.tail y_prev)) j

@[simp] lemma rootBits_consEnc {m h : ℕ} (s : Fin m → Bool)
    (fF fT : FeedbackEncoder m h) :
    rootBits (consEnc s fF fT) = s := by
  ext i; rfl

@[simp] lemma tailEnc_consEnc_false {m h : ℕ} (s : Fin m → Bool)
    (fF fT : FeedbackEncoder m h) :
    tailEnc (consEnc s fF fT) false = fF := by
  funext j i y_prev
  unfold tailEnc consEnc
  have h1 : Fin.cases (motive := fun x : Fin (h + 1) => Fin m → (Fin x.1 → Bool) → Bool)
      (fun i _ => s i)
      (fun j' i y_p => if y_p ⟨0, Nat.zero_lt_succ j'.1⟩ then fT j' i (Fin.tail y_p)
        else fF j' i (Fin.tail y_p)) j.succ =
      (fun i y_p => if y_p ⟨0, Nat.zero_lt_succ j.1⟩ then fT j i (Fin.tail y_p)
        else fF j i (Fin.tail y_p)) := Fin.cases_succ j
  rw [h1]
  simp [Fin.cons_zero, Fin.tail_cons]

@[simp] lemma tailEnc_consEnc_true {m h : ℕ} (s : Fin m → Bool)
    (fF fT : FeedbackEncoder m h) :
    tailEnc (consEnc s fF fT) true = fT := by
  funext j i y_prev
  unfold tailEnc consEnc
  have h1 : Fin.cases (motive := fun x : Fin (h + 1) => Fin m → (Fin x.1 → Bool) → Bool)
      (fun i _ => s i)
      (fun j' i y_p => if y_p ⟨0, Nat.zero_lt_succ j'.1⟩ then fT j' i (Fin.tail y_p)
        else fF j' i (Fin.tail y_p)) j.succ =
      (fun i y_p => if y_p ⟨0, Nat.zero_lt_succ j.1⟩ then fT j i (Fin.tail y_p)
        else fF j i (Fin.tail y_p)) := Fin.cases_succ j
  rw [h1]
  simp [Fin.cons_zero, Fin.tail_cons]

/-- Permute the message labels of an encoder by `σ`. -/
def permEnc {m h : ℕ} (σ : Equiv.Perm (Fin m)) (enc : FeedbackEncoder m h) :
    FeedbackEncoder m h :=
  fun j i y_prev => enc j (σ i) y_prev

@[simp] lemma rootBits_permEnc {m h : ℕ} (σ : Equiv.Perm (Fin m))
    (enc : FeedbackEncoder m (h + 1)) :
    rootBits (permEnc σ enc) = rootBits enc ∘ σ := rfl

@[simp] lemma tailEnc_permEnc {m h : ℕ} (σ : Equiv.Perm (Fin m))
    (enc : FeedbackEncoder m (h + 1)) (b : Bool) :
    tailEnc (permEnc σ enc) b = permEnc σ (tailEnc enc b) := rfl

/-- Split `Fin (h + 1) → Bool` into first bit `Bool` and tail `Fin h → Bool`. -/
def finConsBoolEquiv (h : ℕ) : (Fin (h + 1) → Bool) ≃ Bool × (Fin h → Bool) where
  toFun y := (y ⟨0, Nat.zero_lt_succ h⟩, Fin.tail y)
  invFun p := Fin.cons p.1 p.2
  left_inv y := Fin.cons_self_tail y
  right_inv p := by
    ext
    · simp [Fin.cons_zero]
    · simp [Fin.tail_cons]

lemma sum_fin_cons_bool {h : ℕ} (F : (Fin (h + 1) → Bool) → ℝ) :
    ∑ y : Fin (h + 1) → Bool, F y =
      ∑ y_t : Fin h → Bool, (F (Fin.cons false y_t) + F (Fin.cons true y_t)) := by
  rw [← (finConsBoolEquiv h).symm.sum_comp]
  simp only [finConsBoolEquiv]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y_t _ => ?_
  simp [add_comm]

lemma prefixOf_cons_zero {h : ℕ} (b : Bool) (y_t : Fin h → Bool) :
    prefixOf (Fin.cons b y_t) (0 : Fin (h + 1)) = Fin.elim0 := by
  ext k; exact Fin.elim0 k

lemma prefixOf_cons_succ {h : ℕ} (b : Bool) (y_t : Fin h → Bool) (j : Fin h) :
    prefixOf (Fin.cons b y_t) j.succ = Fin.cons (α := fun _ => Bool) b (prefixOf y_t j) := by
  ext k
  refine Fin.cases ?_ ?_ k
  · simp [prefixOf, Fin.cons_zero]
  · intro k'
    unfold prefixOf
    have hk : (⟨k'.1 + 1, lt_trans k'.succ.2 j.succ.2⟩ : Fin (h + 1)) =
        (⟨k'.1, lt_trans k'.2 j.2⟩ : Fin h).succ := rfl
    change (Fin.cons (α := fun _ => Bool) b y_t) ⟨k'.1 + 1, _⟩ =
      (Fin.cons (α := fun _ => Bool) b (prefixOf y_t j)) k'.succ
    rw [hk, Fin.cons_succ, Fin.cons_succ]
    rfl

lemma mismatchCount_cons {m h : ℕ} (enc : FeedbackEncoder m (h + 1)) (i : Fin m)
    (b : Bool) (y_t : Fin h → Bool) :
    mismatchCount enc i (Fin.cons b y_t) =
      (if rootBits enc i = b then 0 else 1) + mismatchCount (tailEnc enc b) i y_t := by
  unfold mismatchCount
  let P : Fin (h + 1) → Prop :=
    fun j => enc j i (prefixOf (Fin.cons b y_t) j) ≠ (Fin.cons b y_t : Fin (h + 1) → Bool) j
  have hcard : (Finset.univ.filter P).card =
      (if P 0 then 1 else 0) + (Finset.univ.filter fun j : Fin h => P j.succ).card := by
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  rw [hcard]
  congr 1
  · have hP0 : P 0 ↔ rootBits enc i ≠ b := by
      simp only [P, rootBits, prefixOf_cons_zero, Fin.cons_zero]; rfl
    by_cases h : rootBits enc i = b
    · have hnot : ¬P 0 := by rw [hP0]; exact not_not.mpr h
      simp [h, hnot]
    · have hyes : P 0 := hP0.mpr h
      simp [h, hyes]
  · congr 1
    apply Finset.filter_congr
    intro j _
    simp [P, tailEnc, prefixOf_cons_succ, Fin.cons_succ]

/-! ### 2. Three-Message Leaf Max-Likelihood Sum & Lemma 1 (Exchange) -/

/-- Update 3-message mismatch counts after sending `s` and receiving `b`. -/
def stepCount (d : Fin 3 → ℕ) (s : Fin 3 → Bool) (b : Bool) : Fin 3 → ℕ :=
  fun i => d i + if s i = b then 0 else 1

/-- Maximum of three real numbers. -/
def max3 (a b c : ℝ) : ℝ := max a (max b c)

lemma max3_perm (a b c : ℝ) :
    max3 a b c = max3 a c b ∧ max3 a b c = max3 b a c ∧ max3 a b c = max3 c b a := by
  unfold max3
  refine ⟨?_, ?_, ?_⟩
  · rw [max_comm b c]
  · rw [← max_assoc, max_comm a b, max_assoc]
  · rw [max_comm b c, ← max_assoc, max_comm a c, max_assoc, max_comm a b]

lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  match x with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)

lemma max3_comp_perm (f : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) :
    max3 (f (σ 0)) (f (σ 1)) (f (σ 2)) = max3 (f 0) (f 1) (f 2) := by
  have hle : ∀ g : Fin 3 → ℝ, ∀ τ : Equiv.Perm (Fin 3),
      max3 (g (τ 0)) (g (τ 1)) (g (τ 2)) ≤ max3 (g 0) (g 1) (g 2) := by
    intro g τ
    have hmem : ∀ i : Fin 3, g i ≤ max3 (g 0) (g 1) (g 2) := by
      intro i
      rcases fin3_cases i with rfl | rfl | rfl <;> unfold max3
      · exact le_max_left _ _
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
    unfold max3
    exact max_le (hmem (τ 0)) (max_le (hmem (τ 1)) (hmem (τ 2)))
  refine le_antisymm (hle f σ) ?_
  have h2 := hle (f ∘ σ) σ.symm
  simpa using h2

/-- Recursive sum of leaf max-likelihoods (normalized by `(1-p)^h`) with
ratio `r = p / (1 - p)`. -/
def leafMaxSum (r : ℝ) : ∀ (h : ℕ), (Fin 3 → ℕ) → FeedbackEncoder 3 h → ℝ
  | 0, d, _ => max3 (r ^ d 0) (r ^ d 1) (r ^ d 2)
  | h + 1, d, enc =>
      leafMaxSum r h (stepCount d (rootBits enc) false) (tailEnc enc false) +
      leafMaxSum r h (stepCount d (rootBits enc) true) (tailEnc enc true)

lemma leafMaxSum_eq_sum (r : ℝ) : ∀ (h : ℕ) (d : Fin 3 → ℕ) (enc : FeedbackEncoder 3 h),
    leafMaxSum r h d enc =
      ∑ y : Fin h → Bool,
        max3 (r ^ (d 0 + mismatchCount enc 0 y))
             (r ^ (d 1 + mismatchCount enc 1 y))
             (r ^ (d 2 + mismatchCount enc 2 y))
  | 0, d, enc => by
    simp [leafMaxSum, mismatchCount]
  | h + 1, d, enc => by
    rw [leafMaxSum, sum_fin_cons_bool, Finset.sum_add_distrib]
    rw [leafMaxSum_eq_sum r h, leafMaxSum_eq_sum r h]
    congr 1 <;> refine Finset.sum_congr rfl fun y_t _ => ?_
    · simp only [mismatchCount_cons, stepCount, add_assoc]
    · simp only [mismatchCount_cons, stepCount, add_assoc]

lemma leafMaxSum_perm (r : ℝ) : ∀ (h : ℕ) (d : Fin 3 → ℕ) (enc : FeedbackEncoder 3 h)
    (σ : Equiv.Perm (Fin 3)),
    leafMaxSum r h (d ∘ σ) (permEnc σ enc) = leafMaxSum r h d enc
  | 0, d, _, σ => by
    simpa [leafMaxSum] using max3_comp_perm (fun i => r ^ d i) σ
  | h + 1, d, enc, σ => by
    simp only [leafMaxSum, rootBits_permEnc, tailEnc_permEnc]
    have hstep : ∀ b : Bool, stepCount (d ∘ σ) (rootBits enc ∘ σ) b =
        stepCount d (rootBits enc) b ∘ σ := by
      intro b; ext i; rfl
    rw [hstep false, hstep true, leafMaxSum_perm r h, leafMaxSum_perm r h]

/-- Bit-flip invariance: negating the root bits swaps the two branches and
preserves `leafMaxSum`. -/
lemma leafMaxSum_flip_root (r : ℝ) (h : ℕ) (d : Fin 3 → ℕ) (s : Fin 3 → Bool)
    (fF fT : FeedbackEncoder 3 h) :
    leafMaxSum r (h + 1) d (consEnc (fun i => !(s i)) fT fF) =
      leafMaxSum r (h + 1) d (consEnc s fF fT) := by
  simp only [leafMaxSum, rootBits_consEnc, tailEnc_consEnc_false, tailEnc_consEnc_true]
  have hf : stepCount d (fun i => !(s i)) false = stepCount d s true := by
    ext i; cases s i <;> simp [stepCount]
  have ht : stepCount d (fun i => !(s i)) true = stepCount d s false := by
    ext i; cases s i <;> simp [stepCount]
  rw [hf, ht, add_comm]

/-- Canonical minimum-mismatch index in `Fin 3`. -/
def minIdx3 (d : Fin 3 → ℕ) : Fin 3 :=
  if d 0 ≤ d 1 ∧ d 0 ≤ d 2 then 0
  else if d 1 ≤ d 2 then 1 else 2

lemma minIdx3_le (d : Fin 3 → ℕ) (j : Fin 3) : d (minIdx3 d) ≤ d j := by
  unfold minIdx3
  split_ifs with h1 h2
  · fin_cases j <;> dsimp <;> omega
  · fin_cases j <;> dsimp <;> omega
  · fin_cases j <;> dsimp <;> omega

/-- Bit assignment isolating a single message `i₀ : Fin 3`. -/
def isoBit (i₀ : Fin 3) : Fin 3 → Bool := fun i => decide (i = i₀)

/-- Greedy 3-message encoder isolating `minIdx3 d` at every step. -/
def greedyEnc : ∀ (h : ℕ), (Fin 3 → ℕ) → FeedbackEncoder 3 h
  | 0, _ => fun j => j.elim0
  | h + 1, d =>
      let s := isoBit (minIdx3 d)
      consEnc s (greedyEnc h (stepCount d s false)) (greedyEnc h (stepCount d s true))

/-- Value `optVal r h d` achieved by `greedyEnc h d`. -/
def optVal (r : ℝ) : ℕ → (Fin 3 → ℕ) → ℝ
  | 0, d => max3 (r ^ d 0) (r ^ d 1) (r ^ d 2)
  | h + 1, d =>
      let s := isoBit (minIdx3 d)
      optVal r h (stepCount d s false) + optVal r h (stepCount d s true)

lemma leafMaxSum_greedyEnc (r : ℝ) : ∀ (h : ℕ) (d : Fin 3 → ℕ),
    leafMaxSum r h d (greedyEnc h d) = optVal r h d
  | 0, _ => rfl
  | h + 1, d => by
    simp only [greedyEnc, leafMaxSum, rootBits_consEnc, tailEnc_consEnc_false,
      tailEnc_consEnc_true, optVal, leafMaxSum_greedyEnc r h]

/-- Base case `h = 1`: isolating a minimum-mismatch message maximizes the
one-step sum of leaf max-likelihoods. -/
lemma greedy_step_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (d : Fin 3 → ℕ)
    (s : Fin 3 → Bool) :
    max3 (r ^ stepCount d s false 0) (r ^ stepCount d s false 1) (r ^ stepCount d s false 2) +
    max3 (r ^ stepCount d s true 0) (r ^ stepCount d s true 1) (r ^ stepCount d s true 2) ≤
      optVal r 1 d := by
  -- Reduce to `d 0 ≤ d 1 ≤ d 2` by sorting via a permutation `σ`
  have hmono : ∀ a b : ℕ, a ≤ b → r ^ b ≤ r ^ a := fun a b hab =>
    pow_le_pow_of_le_one (le_of_lt hr0) (le_of_lt hr1) hab
  -- Direct check for any `i₀` achieving the minimum: isolating `i₀` beats every `s`
  have hiso_eq : ∀ i₀ : Fin 3, (∀ j, d i₀ ≤ d j) →
      max3 (r ^ stepCount d (isoBit i₀) false 0) (r ^ stepCount d (isoBit i₀) false 1)
           (r ^ stepCount d (isoBit i₀) false 2) +
      max3 (r ^ stepCount d (isoBit i₀) true 0) (r ^ stepCount d (isoBit i₀) true 1)
           (r ^ stepCount d (isoBit i₀) true 2) =
      let a := min (d 0) (min (d 1) (d 2))
      let b := max (min (d 0) (d 1)) (min (max (d 0) (d 1)) (d 2))
      max (r ^ (a + 1)) (r ^ b) + r ^ a := by
    intro i₀ hi₀
    -- Check all 3 choices of `i₀` and all 6 orderings of `d 0, d 1, d 2`
    have hpow : ∀ x y : ℕ, max (r ^ x) (r ^ y) = r ^ (min x y) := by
      intro x y
      rcases le_total x y with h | h
      · rw [min_eq_left h, max_eq_left (hmono x y h)]
      · rw [min_eq_right h, max_eq_right (hmono y x h)]
    have hmax3 : ∀ x y z : ℕ, max3 (r ^ x) (r ^ y) (r ^ z) = r ^ (min x (min y z)) := by
      intro x y z; unfold max3; rw [hpow, hpow]
    dsimp only; rw [hmax3, hmax3, hpow]
    have h0 := hi₀ 0; have h1 := hi₀ 1; have h2 := hi₀ 2
    rcases fin3_cases i₀ with rfl | rfl | rfl <;>
      simp only [stepCount, isoBit, Fin.reduceEq, decide_true, decide_false,
        Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, add_zero]
    · congr 1 <;> congr 1 <;> omega
    · congr 1 <;> congr 1 <;> omega
    · congr 1 <;> congr 1 <;> omega
  have hopt_val : optVal r 1 d =
      let a := min (d 0) (min (d 1) (d 2))
      let b := max (min (d 0) (d 1)) (min (max (d 0) (d 1)) (d 2))
      max (r ^ (a + 1)) (r ^ b) + r ^ a := by
    simpa [optVal] using hiso_eq (minIdx3 d) (minIdx3_le d)
  rw [hopt_val]
  have hpow : ∀ x y : ℕ, max (r ^ x) (r ^ y) = r ^ (min x y) := by
    intro x y
    rcases le_total x y with h | h
    · rw [min_eq_left h, max_eq_left (hmono x y h)]
    · rw [min_eq_right h, max_eq_right (hmono y x h)]
  have hmax3 : ∀ x y z : ℕ, max3 (r ^ x) (r ^ y) (r ^ z) = r ^ (min x (min y z)) := by
    intro x y z; unfold max3; rw [hpow, hpow]
  dsimp only; rw [hmax3, hmax3, hpow]
  set a := min (d 0) (min (d 1) (d 2))
  set b := max (min (d 0) (d 1)) (min (max (d 0) (d 1)) (d 2))
  set u := min (stepCount d s false 0) (min (stepCount d s false 1) (stepCount d s false 2))
  set v := min (stepCount d s true 0) (min (stepCount d s true 1) (stepCount d s true 2))
  have ha_le_u : a ≤ u := by
    simp only [a, u, stepCount]
    exact min_le_min (Nat.le_add_right _ _) (min_le_min (Nat.le_add_right _ _)
        (Nat.le_add_right _ _))
  have ha_le_v : a ≤ v := by
    simp only [a, v, stepCount]
    exact min_le_min (Nat.le_add_right _ _) (min_le_min (Nat.le_add_right _ _)
        (Nat.le_add_right _ _))
  have hdisj : min (a + 1) b ≤ u ∨ min (a + 1) b ≤ v := by
    have hcase : ∀ (x y z : ℕ) (b0 b1 b2 : Bool), x ≤ y → x ≤ z →
        min (x + 1) (min y z) ≤ min (x + if b0 = false then 0 else 1)
          (min (y + if b1 = false then 0 else 1) (z + if b2 = false then 0 else 1)) ∨
        min (x + 1) (min y z) ≤ min (x + if b0 = true then 0 else 1)
          (min (y + if b1 = true then 0 else 1) (z + if b2 = true then 0 else 1)) := by
      intro x y z b0 b1 b2 _ _
      cases b0
      · right
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact le_min (min_le_left _ _)
          (le_min (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (Nat.le_add_right _ _)))
                  (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
                      (Nat.le_add_right _ _))))
      · left
        simp only [Bool.true_eq_false, ↓reduceIte]
        exact le_min (min_le_left _ _)
          (le_min (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (Nat.le_add_right _ _)))
                  (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
                      (Nat.le_add_right _ _))))
    by_cases h01 : d 0 ≤ d 1
    · by_cases h02 : d 0 ≤ d 2
      · have ha0 : a = d 0 := by simp [a, h01, h02]
        have hb0 : b = min (d 1) (d 2) := by
          simp only [b, min_eq_left h01, max_eq_right h01]
          exact max_eq_right (le_min h01 h02)
        rw [ha0, hb0]; exact hcase (d 0) (d 1) (d 2) (s 0) (s 1) (s 2) h01 h02
      · push Not at h02
        have h20 : d 2 ≤ d 0 := le_of_lt h02
        have h21 : d 2 ≤ d 1 := le_trans h20 h01
        have ha2 : a = d 2 := by
          simp only [a, min_eq_right h21, min_eq_right h20]
        have hb2 : b = min (d 0) (d 1) := by
          simp only [b, min_eq_left h01, max_eq_right h01, min_eq_right h21, max_eq_left h20]
        rw [ha2, hb2]
        have hc := hcase (d 2) (d 0) (d 1) (s 2) (s 0) (s 1) h20 h21
        have hperm_u : u =
            min (stepCount d s false 2) (min (stepCount d s false 0) (stepCount d s false 1)) := by
          simp only [u]; ac_rfl
        have hperm_v : v =
            min (stepCount d s true 2) (min (stepCount d s true 0) (stepCount d s true 1)) := by
          simp only [v]; ac_rfl
        rw [hperm_u, hperm_v]; exact hc
    · push Not at h01
      have h10 : d 1 ≤ d 0 := le_of_lt h01
      by_cases h12 : d 1 ≤ d 2
      · have ha1 : a = d 1 := by
          simp only [a, min_eq_left h12, min_eq_right h10]
        have hb1 : b = min (d 0) (d 2) := by
          simp only [b, min_eq_right h10, max_eq_left h10]
          exact max_eq_right (le_min h10 h12)
        rw [ha1, hb1]
        have hc := hcase (d 1) (d 0) (d 2) (s 1) (s 0) (s 2) h10 h12
        have hperm_u : u =
            min (stepCount d s false 1) (min (stepCount d s false 0) (stepCount d s false 2)) := by
          simp only [u]; ac_rfl
        have hperm_v : v =
            min (stepCount d s true 1) (min (stepCount d s true 0) (stepCount d s true 2)) := by
          simp only [v]; ac_rfl
        rw [hperm_u, hperm_v]; exact hc
      · push Not at h12
        have h21 : d 2 ≤ d 1 := le_of_lt h12
        have h20 : d 2 ≤ d 0 := le_trans h21 h10
        have ha2 : a = d 2 := by
          simp only [a, min_eq_right h21, min_eq_right h20]
        have hb2 : b = min (d 0) (d 1) := by
          simp only [b, min_eq_right h10, max_eq_left h10, min_eq_right h20, max_eq_left h21]
        rw [ha2, hb2]
        have hc := hcase (d 2) (d 0) (d 1) (s 2) (s 0) (s 1) h20 h21
        have hperm_u : u =
            min (stepCount d s false 2) (min (stepCount d s false 0) (stepCount d s false 1)) := by
          simp only [u]; ac_rfl
        have hperm_v : v =
            min (stepCount d s true 2) (min (stepCount d s true 0) (stepCount d s true 1)) := by
          simp only [v]; ac_rfl
        rw [hperm_u, hperm_v]; exact hc
  rcases hdisj with hu | hv
  · exact add_le_add (hmono _ _ hu) (hmono _ _ ha_le_v)
  · rw [add_comm (r ^ u)]
    exact add_le_add (hmono _ _ hv) (hmono _ _ ha_le_u)

/-- Helper for Lemma 1: if a root split `s` causes a minimum index `idx` to lose
minimality in one of the two branches, then `s` (or `!s`) isolates some minimum index `j₀`. -/
lemma exists_min_iso_of_not_stay (d : Fin 3 → ℕ) (s : Fin 3 → Bool) (idx : Fin 3)
    (hi₀ : ∀ j, d idx ≤ d j)
    (hnot : ¬((∀ j, d idx + (if s idx = false then 0 else 1) ≤ d j +
        (if s j = false then 0 else 1)) ∧
              (∀ j, d idx + (if s idx = true then 0 else 1) ≤ d j + (if s j =
                  true then 0 else 1)))) :
    ∃ j₀ : Fin 3, (∀ j, d j₀ ≤ d j) ∧ (s = isoBit j₀ ∨ s = fun i => !(isoBit j₀ i)) := by
  have h0 := hi₀ 0; have h1 := hi₀ 1; have h2 := hi₀ 2
  generalize hs0 : s 0 = b0
  generalize hs1 : s 1 = b1
  generalize hs2 : s 2 = b2
  have hs_eq : ∀ f : Fin 3 → Bool, (b0 = f 0 ∧ b1 = f 1 ∧ b2 = f 2) → s = f := by
    intro f ⟨e0, e1, e2⟩
    ext x; rcases fin3_cases x with rfl | rfl | rfl <;> simp [hs0, hs1, hs2, e0, e1, e2]
  have hcontra_all : (∀ j, d idx + (if s idx = false then 0 else 1) ≤ d j +
      (if s j = false then 0 else 1)) →
      (∀ j, d idx + (if s idx = true then 0 else 1) ≤ d j + (if s j =
          true then 0 else 1)) → False :=
    fun hf ht => hnot ⟨hf, ht⟩
  cases b0 <;> cases b1 <;> cases b2
  · exfalso; apply hnot; constructor <;>
      (intro j; rcases fin3_cases idx with rfl | rfl | rfl <;>
        rcases fin3_cases j with rfl | rfl | rfl <;>
        simp only [hs0, hs1, hs2, Bool.false_eq_true, ↓reduceIte, add_zero] <;> omega)
  · refine ⟨2, ?_, Or.inl (hs_eq (isoBit 2) (by decide))⟩
    have hd2 : d 2 ≤ d idx := by
      by_contra hlt; push Not at hlt
      apply hnot; constructor <;>
        (intro j; rcases fin3_cases idx with rfl | rfl | rfl <;>
          rcases fin3_cases j with rfl | rfl | rfl <;>
          simp only [hs0, hs1, hs2, Bool.false_eq_true, Bool.true_eq_false,
              ↓reduceIte, add_zero] <;> omega)
    intro j; exact le_trans hd2 (hi₀ j)
  · refine ⟨1, ?_, Or.inl (hs_eq (isoBit 1) (by decide))⟩
    have hd1 : d 1 ≤ d idx := by
      by_contra hlt; push Not at hlt
      apply hnot; constructor <;>
        (intro j; rcases fin3_cases idx with rfl | rfl | rfl <;>
          rcases fin3_cases j with rfl | rfl | rfl <;>
          simp only [hs0, hs1, hs2, Bool.false_eq_true, Bool.true_eq_false,
              ↓reduceIte, add_zero] <;> omega)
    intro j; exact le_trans hd1 (hi₀ j)
  · refine ⟨0, ?_, Or.inr (hs_eq (fun i => !(isoBit 0 i)) (by decide))⟩
    have hd0 : d 0 ≤ d idx := by
      by_contra hlt; push Not at hlt
      apply hnot; constructor <;>
        (intro j; rcases fin3_cases idx with rfl | rfl | rfl <;>
          rcases fin3_cases j with rfl | rfl | rfl <;>
          simp only [hs0, hs1, hs2, Bool.false_eq_true, Bool.true_eq_false,
              ↓reduceIte, add_zero] <;> omega)
    intro j; exact le_trans hd0 (hi₀ j)
  · refine ⟨0, ?_, Or.inl (hs_eq (isoBit 0) (by decide))⟩
    have hd0 : d 0 ≤ d idx := by
      by_contra hlt; push Not at hlt
      apply hnot; constructor <;>
        (intro j; rcases fin3_cases idx with rfl | rfl | rfl <;>
          rcases fin3_cases j with rfl | rfl | rfl <;>
          simp only [hs0, hs1, hs2, Bool.false_eq_true, Bool.true_eq_false,
              ↓reduceIte, add_zero] <;> omega)
    intro j; exact le_trans hd0 (hi₀ j)
  · refine ⟨1, ?_, Or.inr (hs_eq (fun i => !(isoBit 1 i)) (by decide))⟩
    have hd1 : d 1 ≤ d idx := by
      by_contra hlt; push Not at hlt
      apply hnot; constructor <;>
        (intro j; rcases fin3_cases idx with rfl | rfl | rfl <;>
          rcases fin3_cases j with rfl | rfl | rfl <;>
          simp only [hs0, hs1, hs2, Bool.false_eq_true, Bool.true_eq_false,
              ↓reduceIte, add_zero] <;> omega)
    intro j; exact le_trans hd1 (hi₀ j)
  · refine ⟨2, ?_, Or.inr (hs_eq (fun i => !(isoBit 2 i)) (by decide))⟩
    have hd2 : d 2 ≤ d idx := by
      by_contra hlt; push Not at hlt
      apply hnot; constructor <;>
        (intro j; rcases fin3_cases idx with rfl | rfl | rfl <;>
          rcases fin3_cases j with rfl | rfl | rfl <;>
          simp only [hs0, hs1, hs2, Bool.false_eq_true, Bool.true_eq_false,
              ↓reduceIte, add_zero] <;> omega)
    intro j; exact le_trans hd2 (hi₀ j)
  · exfalso; apply hnot; constructor <;>
      (intro j; rcases fin3_cases idx with rfl | rfl | rfl <;>
        rcases fin3_cases j with rfl | rfl | rfl <;>
        simp only [hs0, hs1, hs2, Bool.true_eq_false, ↓reduceIte, add_zero] <;> omega)

/-- **Lemma 1 (Exchange optimality of greedy singleton isolation for 3 messages).**
For every `0 < r < 1`, horizon `h`, initial mismatch counts `d : Fin 3 → ℕ`, and
arbitrary causal encoder `enc`, `leafMaxSum r h d enc ≤ optVal r h d`. -/
theorem three_msg_greedy_optimal {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∀ (h : ℕ) (d : Fin 3 → ℕ) (enc : FeedbackEncoder 3 h),
      leafMaxSum r h d enc ≤ optVal r h d := by
  intro h
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    -- Permutation invariance of `optVal r k` for any `k < h`
    have hopt_perm : ∀ k, k < h → ∀ (d : Fin 3 → ℕ) (σ : Equiv.Perm (Fin 3)),
        optVal r k (d ∘ σ) = optVal r k d := by
      intro k hk d σ
      refine le_antisymm ?_ ?_
      · rw [← leafMaxSum_greedyEnc, ← leafMaxSum_perm r k (d ∘ σ) (greedyEnc k (d ∘ σ)) σ.symm]
        have hcomp : (d ∘ σ) ∘ σ.symm = d := by ext i; simp
        rw [hcomp]
        exact ih k hk d _
      · rw [← leafMaxSum_greedyEnc, ← leafMaxSum_perm r k d (greedyEnc k d) σ]
        exact ih k hk (d ∘ σ) _
    -- Any minimum-index isolation at step 0 achieves `optVal r (k + 1)` when `k + 1 < h`
    have hopt_iso : ∀ k, k + 1 < h → ∀ (d : Fin 3 → ℕ) (i₀ : Fin 3), (∀ j, d i₀ ≤ d j) →
        optVal r k (stepCount d (isoBit i₀) false) + optVal r k (stepCount d (isoBit i₀) true) =
          optVal r (k + 1) d := by
      intro k hk d i₀ hi₀
      let σ : Equiv.Perm (Fin 3) := Equiv.swap i₀ (minIdx3 d)
      have hdσ : d ∘ σ = d := by
        ext j
        have hmin : d i₀ = d (minIdx3 d) := le_antisymm (hi₀ (minIdx3 d)) (minIdx3_le d i₀)
        by_cases hj1 : j = i₀
        · subst hj1; simp [σ, hmin]
        · by_cases hj2 : j = minIdx3 d
          · subst hj2; simp [σ, hmin]
          · simp [σ, Equiv.swap_apply_of_ne_of_ne hj1 hj2]
      have hisoσ : isoBit (minIdx3 d) ∘ σ = isoBit i₀ := by
        ext j
        simp only [Function.comp_apply, isoBit, σ]
        by_cases hj1 : j = i₀
        · subst hj1; simp
        · by_cases hj2 : j = minIdx3 d
          · subst hj2; simp [hj1, Ne.symm hj1]
          · simp [Equiv.swap_apply_of_ne_of_ne hj1 hj2, hj1, hj2]
      have hstep : ∀ b : Bool,
          stepCount d (isoBit i₀) b = stepCount d (isoBit (minIdx3 d)) b ∘ σ := by
        intro b; ext j
        simp only [stepCount, Function.comp_apply]
        have hdj : d (σ j) = d j := congrFun hdσ j
        have hsj : isoBit (minIdx3 d) (σ j) = isoBit i₀ j := congrFun hisoσ j
        rw [hdj, hsj]
      rw [hstep false, hstep true, hopt_perm k (by omega), hopt_perm k (by omega)]
      rfl
    cases h with
    | zero =>
      intro d enc
      simp [leafMaxSum, optVal]
    | succ h' =>
      cases h' with
      | zero =>
        intro d enc
        simpa [leafMaxSum] using greedy_step_one hr0 hr1 d (rootBits enc)
      | succ k =>
        -- Horizon is `k + 2`
        intro d enc
        -- Step A: if root isolates any minimum index `i₀`, IH directly finishes
        have h_iso_min : ∀ (s : Fin 3 → Bool) (fF fT : FeedbackEncoder 3 (k + 1)) (i₀ : Fin 3),
            (∀ j, d i₀ ≤ d j) → (s = isoBit i₀ ∨ s = fun i => !(isoBit i₀ i)) →
            leafMaxSum r (k + 2) d (consEnc s fF fT) ≤ optVal r (k + 2) d := by
          intro s fF fT i₀ hi₀ hs
          -- Reduce flipped case via `leafMaxSum_flip_root`
          have hcore : ∀ (gF gT : FeedbackEncoder 3 (k + 1)),
              leafMaxSum r (k + 2) d (consEnc (isoBit i₀) gF gT) ≤ optVal r (k + 2) d := by
            intro gF gT
            rw [leafMaxSum, rootBits_consEnc, tailEnc_consEnc_false, tailEnc_consEnc_true]
            have hle1 := ih (k + 1) (by omega) (stepCount d (isoBit i₀) false) gF
            have hle2 := ih (k + 1) (by omega) (stepCount d (isoBit i₀) true) gT
            have hstep_eq : optVal r (k + 1) (stepCount d (isoBit i₀) false) +
                optVal r (k + 1) (stepCount d (isoBit i₀) true) = optVal r (k + 2) d := by
              let σ : Equiv.Perm (Fin 3) := Equiv.swap i₀ (minIdx3 d)
              have hdσ : d ∘ σ = d := by
                ext j
                have hmin : d i₀ = d (minIdx3 d) := le_antisymm (hi₀ (minIdx3 d)) (minIdx3_le d i₀)
                by_cases hj1 : j = i₀
                · subst hj1; simp [σ, hmin]
                · by_cases hj2 : j = minIdx3 d
                  · subst hj2; simp [σ, hmin]
                  · simp [σ, Equiv.swap_apply_of_ne_of_ne hj1 hj2]
              have hisoσ : isoBit (minIdx3 d) ∘ σ = isoBit i₀ := by
                ext j
                simp only [Function.comp_apply, isoBit, σ]
                by_cases hj1 : j = i₀
                · subst hj1; simp
                · by_cases hj2 : j = minIdx3 d
                  · subst hj2; simp [hj1, Ne.symm hj1]
                  · simp [Equiv.swap_apply_of_ne_of_ne hj1 hj2, hj1, hj2]
              have hstep : ∀ b : Bool,
                  stepCount d (isoBit i₀) b = stepCount d (isoBit (minIdx3 d)) b ∘ σ := by
                intro b; ext j
                simp only [stepCount, Function.comp_apply]
                have hdj : d (σ j) = d j := congrFun hdσ j
                have hsj : isoBit (minIdx3 d) (σ j) = isoBit i₀ j := congrFun hisoσ j
                rw [hdj, hsj]
              rw [hstep false, hstep true, hopt_perm (k + 1) (by omega),
                  hopt_perm (k + 1) (by omega)]
              rfl
            linarith
          rcases hs with rfl | rfl
          · exact hcore fF fT
          · rw [leafMaxSum_flip_root]
            exact hcore fT fF
        -- Step B: for arbitrary root `s`, let `i₀ := minIdx3 d`
        let i₀ := minIdx3 d
        have hi₀ : ∀ j, d i₀ ≤ d j := minIdx3_le d
        let s := rootBits enc
        -- Check whether `i₀` remains a minimum in BOTH branches `stepCount d s false` and `true`
        by_cases hstay : (∀ j, stepCount d s false i₀ ≤ stepCount d s false j) ∧
                         (∀ j, stepCount d s true i₀ ≤ stepCount d s true j)
        · -- Swap round 0 (`s`) with round 1 (`isoBit i₀`).
          have hbranch : ∀ b : Bool,
              leafMaxSum r (k + 1) (stepCount d s b) (tailEnc enc b) ≤
                optVal r k (stepCount (stepCount d s b) (isoBit i₀) false) +
                optVal r k (stepCount (stepCount d s b) (isoBit i₀) true) := by
            intro b
            have hle := ih (k + 1) (by omega) (stepCount d s b) (tailEnc enc b)
            have hminb : ∀ j, stepCount d s b i₀ ≤ stepCount d s b j := by
              cases b
              · exact hstay.1
              · exact hstay.2
            rw [← hopt_iso k (by omega) (stepCount d s b) i₀ hminb] at hle
            exact hle
          have hcomm : ∀ b0 b1 : Bool,
              stepCount (stepCount d s b0) (isoBit i₀) b1 =
                stepCount (stepCount d (isoBit i₀) b1) s b0 := by
            intro b0 b1; ext j; simp [stepCount]; omega
          -- Build the swapped `(k+2)`-round encoder isolating `i₀` first, then `s`, then `greedyEnc
          -- k`
          let gF : FeedbackEncoder 3 (k + 1) :=
            consEnc s (greedyEnc k (stepCount (stepCount d (isoBit i₀) false) s false))
                      (greedyEnc k (stepCount (stepCount d (isoBit i₀) false) s true))
          let gT : FeedbackEncoder 3 (k + 1) :=
            consEnc s (greedyEnc k (stepCount (stepCount d (isoBit i₀) true) s false))
                      (greedyEnc k (stepCount (stepCount d (isoBit i₀) true) s true))
          have hswap_val :
              leafMaxSum r (k + 2) d (consEnc (isoBit i₀) gF gT) =
                (optVal r k (stepCount (stepCount d s false) (isoBit i₀) false) +
                 optVal r k (stepCount (stepCount d s false) (isoBit i₀) true)) +
                (optVal r k (stepCount (stepCount d s true) (isoBit i₀) false) +
                 optVal r k (stepCount (stepCount d s true) (isoBit i₀) true)) := by
            simp only [leafMaxSum, rootBits_consEnc, tailEnc_consEnc_false,
              tailEnc_consEnc_true, gF, gT, leafMaxSum_greedyEnc]
            rw [hcomm false false, hcomm false true, hcomm true false, hcomm true true]
            ring
          have hle_enc : leafMaxSum r (k + 2) d enc ≤
              leafMaxSum r (k + 2) d (consEnc (isoBit i₀) gF gT) := by
            rw [hswap_val]
            exact add_le_add (hbranch false) (hbranch true)
          exact le_trans hle_enc (h_iso_min (isoBit i₀) gF gT i₀ hi₀ (Or.inl rfl))
        · -- If `i₀` does NOT stay minimal in both branches, then some `j` with `d j = d i₀`
          -- is isolated by `s` (or `!s`).
          have hex_iso : ∃ j₀ : Fin 3, (∀ j, d j₀ ≤ d j) ∧
              (s = isoBit j₀ ∨ s = fun i => !(isoBit j₀ i)) :=
            exists_min_iso_of_not_stay d s i₀ hi₀ hstay
          rcases hex_iso with ⟨j₀, hj₀, hsj₀⟩
          have henc_eq : leafMaxSum r (k + 2) d enc =
              leafMaxSum r (k + 2) d (consEnc s (tailEnc enc false) (tailEnc enc true)) := by
            simp [leafMaxSum, s]
          rw [henc_eq]
          exact h_iso_min s (tailEnc enc false) (tailEnc enc true) j₀ hj₀ hsj₀

/-! ### 3. Exponential Tilt, Drift Bound, and Lemma 2 (`P_3^*(h) ≥ c_p 2^(-h E₀)`) -/

/-- Minimum of three natural numbers. -/
def min3Nat (d : Fin 3 → ℕ) : ℕ := min (d 0) (min (d 1) (d 2))

/-- Median (second smallest) of three natural numbers. -/
def mid3Nat (d : Fin 3 → ℕ) : ℕ := max (min (d 0) (d 1)) (min (max (d 0) (d 1)) (d 2))

/-- Maximum of three natural numbers. -/
def max3Nat (d : Fin 3 → ℕ) : ℕ := max (d 0) (max (d 1) (d 2))

/-- Gap `Z(d) = d_{(2)} - d_{(1)}` between second-smallest and smallest mismatch count. -/
def gapZ (d : Fin 3 → ℕ) : ℕ := mid3Nat d - min3Nat d

lemma sum_eq_sorted_three (d : Fin 3 → ℕ) :
    d 0 + d 1 + d 2 = min3Nat d + mid3Nat d + max3Nat d := by
  unfold min3Nat mid3Nat max3Nat; omega

lemma min3Nat_le_mid3Nat (d : Fin 3 → ℕ) : min3Nat d ≤ mid3Nat d := by
  unfold min3Nat mid3Nat; omega

lemma mid3Nat_le_max3Nat (d : Fin 3 → ℕ) : mid3Nat d ≤ max3Nat d := by
  unfold mid3Nat max3Nat; omega

lemma greedy_step_sum_false (d : Fin 3 → ℕ) :
    let d' := stepCount d (isoBit (minIdx3 d)) false
    d' 0 + d' 1 + d' 2 = d 0 + d 1 + d 2 + 1 := by
  unfold minIdx3 stepCount isoBit
  split_ifs <;> simp <;> omega

lemma greedy_step_sum_true (d : Fin 3 → ℕ) :
    let d' := stepCount d (isoBit (minIdx3 d)) true
    d' 0 + d' 1 + d' 2 = d 0 + d 1 + d 2 + 2 := by
  unfold minIdx3 stepCount isoBit
  split_ifs <;> simp <;> omega

lemma greedy_step_gapZ_false (d : Fin 3 → ℕ) :
    let d' := stepCount d (isoBit (minIdx3 d)) false
    (gapZ d = 0 → gapZ d' ≤ 1) ∧ (0 < gapZ d → gapZ d' = gapZ d - 1) := by
  unfold gapZ min3Nat mid3Nat minIdx3 stepCount isoBit
  split_ifs <;> simp <;> omega

lemma greedy_step_gapZ_true (d : Fin 3 → ℕ) :
    let d' := stepCount d (isoBit (minIdx3 d)) true
    (gapZ d = 0 → gapZ d' ≤ 1) ∧ (0 < gapZ d → gapZ d' = gapZ d + 1) := by
  unfold gapZ min3Nat mid3Nat minIdx3 stepCount isoBit
  split_ifs <;> simp <;> omega

/-- Tilted expectation `E_Q` over the `h`-step greedy tree with step probabilities
`u = e^(κ/3) / (2 cosh(κ/3))` (branch `false`, Δx̄ = +1/3) and
`v = e^(-κ/3) / (2 cosh(κ/3))` (branch `true`, Δx̄ = -1/3). -/
noncomputable def tiltedExp (κ : ℝ) : ℕ → (Fin 3 → ℕ) → ((Fin 3 → ℕ) → ℝ) → ℝ
  | 0, d, f => f d
  | h + 1, d, f =>
      let u := Real.exp (κ / 3) / (2 * Real.cosh (κ / 3))
      let v := Real.exp (-(κ / 3)) / (2 * Real.cosh (κ / 3))
      let s := isoBit (minIdx3 d)
      u * tiltedExp κ h (stepCount d s false) f +
      v * tiltedExp κ h (stepCount d s true) f

lemma tiltedExp_const (κ : ℝ) (c : ℝ) : ∀ (h : ℕ) (d : Fin 3 → ℕ),
    tiltedExp κ h d (fun _ => c) = c
  | 0, _ => rfl
  | h + 1, d => by
    simp only [tiltedExp, tiltedExp_const κ c h]
    have hch : Real.cosh (κ / 3) ≠ 0 := ne_of_gt (Real.cosh_pos _)
    have huv : Real.exp (κ / 3) / (2 * Real.cosh (κ / 3)) +
               Real.exp (-(κ / 3)) / (2 * Real.cosh (κ / 3)) = 1 := by
      rw [← add_div, Real.cosh_eq]
      field_simp [hch]
    calc Real.exp (κ / 3) / (2 * Real.cosh (κ / 3)) * c +
         Real.exp (-(κ / 3)) / (2 * Real.cosh (κ / 3)) * c
        = (Real.exp (κ / 3) / (2 * Real.cosh (κ / 3)) +
           Real.exp (-(κ / 3)) / (2 * Real.cosh (κ / 3))) * c := by ring
      _ = c := by rw [huv, one_mul]

lemma tiltedExp_mono (κ : ℝ) {f g : (Fin 3 → ℕ) → ℝ} (hfg : ∀ d, f d ≤ g d) :
    ∀ (h : ℕ) (d : Fin 3 → ℕ), tiltedExp κ h d f ≤ tiltedExp κ h d g
  | 0, d => hfg d
  | h + 1, d => by
    simp only [tiltedExp]
    have hu : 0 ≤ Real.exp (κ / 3) / (2 * Real.cosh (κ / 3)) := by
      exact div_nonneg (le_of_lt (Real.exp_pos _)) (by linarith [Real.cosh_pos (κ / 3)])
    have hv : 0 ≤ Real.exp (-(κ / 3)) / (2 * Real.cosh (κ / 3)) := by
      exact div_nonneg (le_of_lt (Real.exp_pos _)) (by linarith [Real.cosh_pos (κ / 3)])
    exact add_le_add
      (mul_le_mul_of_nonneg_left (tiltedExp_mono κ hfg h _) hu)
      (mul_le_mul_of_nonneg_left (tiltedExp_mono κ hfg h _) hv)

lemma tiltedExp_add (κ : ℝ) (f g : (Fin 3 → ℕ) → ℝ) :
    ∀ (h : ℕ) (d : Fin 3 → ℕ),
      tiltedExp κ h d (fun x => f x + g x) = tiltedExp κ h d f + tiltedExp κ h d g
  | 0, _ => rfl
  | h + 1, d => by
    simp only [tiltedExp, tiltedExp_add κ f g h]
    ring

lemma tiltedExp_mul_const (κ : ℝ) (c : ℝ) (f : (Fin 3 → ℕ) → ℝ) :
    ∀ (h : ℕ) (d : Fin 3 → ℕ),
      tiltedExp κ h d (fun x => c * f x) = c * tiltedExp κ h d f
  | 0, _ => rfl
  | h + 1, d => by
    simp only [tiltedExp, tiltedExp_mul_const κ c f h]
    ring

/-- Cauchy–Schwarz for `tiltedExp`: `(E_Q[f * g])^2 ≤ E_Q[f^2] * E_Q[g^2]`. -/
lemma tiltedExp_sq_mul_le (κ : ℝ) (f g : (Fin 3 → ℕ) → ℝ) :
    ∀ (h : ℕ) (d : Fin 3 → ℕ),
      (tiltedExp κ h d (fun x => f x * g x)) ^ 2 ≤
        tiltedExp κ h d (fun x => (f x) ^ 2) * tiltedExp κ h d (fun x => (g x) ^ 2)
  | 0, d => by
    simp only [tiltedExp]; ring_nf; exact le_rfl
  | h + 1, d => by
    simp only [tiltedExp]
    set u := Real.exp (κ / 3) / (2 * Real.cosh (κ / 3))
    set v := Real.exp (-(κ / 3)) / (2 * Real.cosh (κ / 3))
    have hu : 0 ≤ u := div_nonneg (le_of_lt (Real.exp_pos _)) (by linarith [Real.cosh_pos (κ / 3)])
    have hv : 0 ≤ v := div_nonneg (le_of_lt (Real.exp_pos _)) (by linarith [Real.cosh_pos (κ / 3)])
    set s := isoBit (minIdx3 d)
    set af := tiltedExp κ h (stepCount d s false) (fun x => (f x) ^ 2)
    set ag := tiltedExp κ h (stepCount d s false) (fun x => (g x) ^ 2)
    set am := tiltedExp κ h (stepCount d s false) (fun x => f x * g x)
    set bf := tiltedExp κ h (stepCount d s true) (fun x => (f x) ^ 2)
    set bg := tiltedExp κ h (stepCount d s true) (fun x => (g x) ^ 2)
    set bm := tiltedExp κ h (stepCount d s true) (fun x => f x * g x)
    have h1 : am ^ 2 ≤ af * ag := tiltedExp_sq_mul_le κ f g h (stepCount d s false)
    have h2 : bm ^ 2 ≤ bf * bg := tiltedExp_sq_mul_le κ f g h (stepCount d s true)
    have haf : 0 ≤ af := by
      rw [← tiltedExp_const κ 0 h (stepCount d s false)]
      exact tiltedExp_mono κ (fun _ => sq_nonneg _) h _
    have hag : 0 ≤ ag := by
      rw [← tiltedExp_const κ 0 h (stepCount d s false)]
      exact tiltedExp_mono κ (fun _ => sq_nonneg _) h _
    have hbf : 0 ≤ bf := by
      rw [← tiltedExp_const κ 0 h (stepCount d s true)]
      exact tiltedExp_mono κ (fun _ => sq_nonneg _) h _
    have hbg : 0 ≤ bg := by
      rw [← tiltedExp_const κ 0 h (stepCount d s true)]
      exact tiltedExp_mono κ (fun _ => sq_nonneg _) h _
    have hcs2 : (u * |am| + v * |bm|) ^ 2 ≤ (u * af + v * bf) * (u * ag + v * bg) := by
      have ha_abs : |am| ≤ Real.sqrt (af * ag) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1
      have hb_abs : |bm| ≤ Real.sqrt (bf * bg) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h2
      have hsq : u * |am| + v * |bm| ≤
          Real.sqrt (u * af) * Real.sqrt (u * ag) + Real.sqrt (v * bf) * Real.sqrt (v * bg) := by
        have h1' : u * |am| ≤ Real.sqrt (u * af) * Real.sqrt (u * ag) := by
          rw [← Real.sqrt_mul (mul_nonneg hu haf)]
          have : u * af * (u * ag) = u ^ 2 * (af * ag) := by ring
          rw [this, Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu]
          exact mul_le_mul_of_nonneg_left ha_abs hu
        have h2' : v * |bm| ≤ Real.sqrt (v * bf) * Real.sqrt (v * bg) := by
          rw [← Real.sqrt_mul (mul_nonneg hv hbf)]
          have : v * bf * (v * bg) = v ^ 2 * (bf * bg) := by ring
          rw [this, Real.sqrt_mul (sq_nonneg v), Real.sqrt_sq hv]
          exact mul_le_mul_of_nonneg_left hb_abs hv
        linarith
      have hnn1 : 0 ≤ u * |am| + v * |bm| := by positivity
      have h2x2 : (Real.sqrt (u * af) * Real.sqrt (u * ag) +
                   Real.sqrt (v * bf) * Real.sqrt (v * bg)) ^ 2 ≤
          (u * af + v * bf) * (u * ag + v * bg) := by
        have hdiff : (u * af + v * bf) * (u * ag + v * bg) -
            (Real.sqrt (u * af) * Real.sqrt (u * ag) +
             Real.sqrt (v * bf) * Real.sqrt (v * bg)) ^ 2 =
            (Real.sqrt (u * af) * Real.sqrt (v * bg) -
             Real.sqrt (v * bf) * Real.sqrt (u * ag)) ^ 2 := by
          have s1 := Real.sq_sqrt (mul_nonneg hu haf)
          have s2 := Real.sq_sqrt (mul_nonneg hu hag)
          have s3 := Real.sq_sqrt (mul_nonneg hv hbf)
          have s4 := Real.sq_sqrt (mul_nonneg hv hbg)
          nlinarith
        nlinarith [sq_nonneg (Real.sqrt (u * af) * Real.sqrt (v * bg) -
            Real.sqrt (v * bf) * Real.sqrt (u * ag))]
      exact le_trans (pow_le_pow_left₀ hnn1 hsq 2) h2x2
    have habs : |u * am + v * bm| ≤ u * |am| + v * |bm| := by
      calc |u * am + v * bm| ≤ |u * am| + |v * bm| := abs_add_le _ _
        _ = u * |am| + v * |bm| := by rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
    calc (u * am + v * bm) ^ 2 = |u * am + v * bm| ^ 2 := (sq_abs _).symm
      _ ≤ (u * |am| + v * |bm|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ ≤ (u * af + v * bf) * (u * ag + v * bg) := hcs2

/-- Inverse-square Jensen via Cauchy–Schwarz: if `X > 0` everywhere, then
`E_Q[X^(-2)] ≥ (E_Q[X])^(-2)`. -/
lemma tiltedExp_inv_sq_ge (κ : ℝ) {X : (Fin 3 → ℕ) → ℝ} (hX : ∀ d, 0 < X d)
    (h : ℕ) (d : Fin 3 → ℕ) :
    (tiltedExp κ h d X)⁻¹ ^ 2 ≤ tiltedExp κ h d (fun x => (X x)⁻¹ ^ 2) := by
  have h1 : (1 : ℝ) ^ 2 ≤
      tiltedExp κ h d X * tiltedExp κ h d (fun x => (X x)⁻¹) := by
    have hcs := tiltedExp_sq_mul_le κ (fun x => Real.sqrt (X x))
      (fun x => (Real.sqrt (X x))⁻¹) h d
    have hprod : (fun x => Real.sqrt (X x) * (Real.sqrt (X x))⁻¹) = fun _ => 1 := by
      ext x; exact mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.2 (hX x)))
    have hsq1 : (fun x => Real.sqrt (X x) ^ 2) = X := by
      ext x; exact Real.sq_sqrt (le_of_lt (hX x))
    have hsq2 : (fun x => (Real.sqrt (X x))⁻¹ ^ 2) = fun x => (X x)⁻¹ := by
      ext x; rw [inv_pow, Real.sq_sqrt (le_of_lt (hX x))]
    rw [hprod, hsq1, hsq2, tiltedExp_const] at hcs
    exact hcs
  have h2 : (tiltedExp κ h d (fun x => (X x)⁻¹)) ^ 2 ≤
      tiltedExp κ h d (fun x => (X x)⁻¹ ^ 2) := by
    have hcs := tiltedExp_sq_mul_le κ (fun _ => 1) (fun x => (X x)⁻¹) h d
    simp only [one_mul, one_pow, tiltedExp_const] at hcs
    exact hcs
  have hEX_pos : 0 < tiltedExp κ h d X := by
    -- Positive because `E_Q[X] * E_Q[X⁻¹] ≥ 1` and both are nonnegative
    have hnn1 : 0 ≤ tiltedExp κ h d X := by
      rw [← tiltedExp_const κ 0 h d]; exact tiltedExp_mono κ (fun x => le_of_lt (hX x)) h d
    have hnn2 : 0 ≤ tiltedExp κ h d (fun x => (X x)⁻¹) := by
      rw [← tiltedExp_const κ 0 h d]
      exact tiltedExp_mono κ (fun x => le_of_lt (inv_pos.2 (hX x))) h d
    by_contra hle; push Not at hle
    have h0 : tiltedExp κ h d X = 0 := le_antisymm hle hnn1
    rw [h0, zero_mul] at h1
    norm_num at h1
  have hinv_le : (tiltedExp κ h d X)⁻¹ ≤ tiltedExp κ h d (fun x => (X x)⁻¹) := by
    rw [inv_le_iff_one_le_mul₀ hEX_pos]
    linarith
  exact le_trans (pow_le_pow_left₀ (le_of_lt (inv_pos.2 hEX_pos)) hinv_le 2) h2

/-- Geometric drift bound under `Q`: for `w = exp(κ/3) > 1` and `γ = (cosh(κ/3))⁻¹ < 1`,
`E_Q[w ^ Z(h)] ≤ 1 + w / (1 - γ)`. -/
lemma tiltedExp_gapZ_drift {κ : ℝ} (hκ : 0 < κ) :
    let w := Real.exp (κ / 3)
    let γ := (Real.cosh (κ / 3))⁻¹
    ∀ (h : ℕ) (d : Fin 3 → ℕ),
      tiltedExp κ h d (fun x => w ^ gapZ x) ≤
        γ ^ h * w ^ gapZ d + w * (1 - γ ^ h) / (1 - γ) := by
  intro w γ h
  have hw_pos : 0 < w := Real.exp_pos _
  have hch_gt : 1 < Real.cosh (κ / 3) := by
    rw [Real.cosh_eq]
    have hpos : 0 < κ / 3 := by linarith
    have hexp_ne : Real.exp (κ / 3) ≠ 1 := ne_of_gt (Real.one_lt_exp_iff.2 hpos)
    have hprod : Real.exp (κ / 3) * Real.exp (-(κ / 3)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hsq : 0 < (Real.exp (κ / 3) - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hexp_ne)
    have hsum : 2 < Real.exp (κ / 3) + Real.exp (-(κ / 3)) := by
      have : Real.exp (κ / 3) * (Real.exp (κ / 3) + Real.exp (-(κ / 3)) - 2) =
          (Real.exp (κ / 3) - 1) ^ 2 := by nlinarith
      nlinarith [Real.exp_pos (κ / 3)]
    linarith
  have hγ_pos : 0 < γ := inv_pos.2 (by linarith)
  have hγ_lt1 : γ < 1 := inv_lt_one_of_one_lt₀ hch_gt
  have h1mγ : 0 < 1 - γ := by linarith
  -- One-step drift: `E_Q^1[w^Z] ≤ γ * w^(Z d) + w`
  have h1step : ∀ d : Fin 3 → ℕ,
      tiltedExp κ 1 d (fun x => w ^ gapZ x) ≤ γ * w ^ gapZ d + w := by
    intro d
    simp only [tiltedExp]
    set u := Real.exp (κ / 3) / (2 * Real.cosh (κ / 3))
    set v := Real.exp (-(κ / 3)) / (2 * Real.cosh (κ / 3))
    have hu : 0 ≤ u := div_nonneg (le_of_lt (Real.exp_pos _)) (by linarith)
    have hv : 0 ≤ v := div_nonneg (le_of_lt (Real.exp_pos _)) (by linarith)
    have huv : u + v = 1 := by
      rw [← add_div, Real.cosh_eq]
      have hch : Real.cosh (κ / 3) ≠ 0 := ne_of_gt (Real.cosh_pos _)
      field_simp [hch]
    have hwg : 1 ≤ w := Real.one_le_exp (by linarith)
    by_cases hz : gapZ d = 0
    · have hf := (greedy_step_gapZ_false d).1 hz
      have ht := (greedy_step_gapZ_true d).1 hz
      have hwf : w ^ gapZ (stepCount d (isoBit (minIdx3 d)) false) ≤ w := by
        calc w ^ gapZ (stepCount d (isoBit (minIdx3 d)) false) ≤ w ^ 1 :=
              pow_le_pow_right₀ hwg hf
          _ = w := pow_one w
      have hwt : w ^ gapZ (stepCount d (isoBit (minIdx3 d)) true) ≤ w := by
        calc w ^ gapZ (stepCount d (isoBit (minIdx3 d)) true) ≤ w ^ 1 :=
              pow_le_pow_right₀ hwg ht
          _ = w := pow_one w
      have hsum_le : u * w ^ gapZ (stepCount d (isoBit (minIdx3 d)) false) +
          v * w ^ gapZ (stepCount d (isoBit (minIdx3 d)) true) ≤ (u + v) * w := by
        nlinarith
      rw [huv, one_mul] at hsum_le
      have hγw : 0 ≤ γ * w ^ gapZ d := by positivity
      linarith
    · have hzpos : 0 < gapZ d := Nat.pos_of_ne_zero hz
      have hf := (greedy_step_gapZ_false d).2 hzpos
      have ht := (greedy_step_gapZ_true d).2 hzpos
      rw [hf, ht]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hz
      rw [hk, Nat.succ_sub_one]
      have hprod : Real.exp (κ / 3) * Real.exp (-(κ / 3)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hid : u * w ^ k + v * w ^ (k + 2) = γ * w ^ (k + 1) := by
        change Real.exp (κ / 3) / (2 * Real.cosh (κ / 3)) * w ^ k +
               Real.exp (-(κ / 3)) / (2 * Real.cosh (κ / 3)) * w ^ (k + 2) =
               (Real.cosh (κ / 3))⁻¹ * w ^ (k + 1)
        have hch : Real.cosh (κ / 3) ≠ 0 := ne_of_gt (Real.cosh_pos _)
        have hwdef : w = Real.exp (κ / 3) := rfl
        rw [pow_succ, pow_succ]
        field_simp [hch]
        nlinarith [hwdef, hprod]
      rw [show k.succ + 1 = k + 2 from rfl, show k.succ = k + 1 from rfl, hid]
      linarith
  induction h with
  | zero =>
    intro d
    simp [tiltedExp]
  | succ h ih =>
    intro d
    -- Expand `tiltedExp κ (h + 1)` as 1 step followed by `tiltedExp κ h`
    have hsplit : tiltedExp κ (h + 1) d (fun x => w ^ gapZ x) =
        tiltedExp κ 1 d (fun y => tiltedExp κ h y (fun x => w ^ gapZ x)) := rfl
    rw [hsplit]
    have hle1 : tiltedExp κ 1 d (fun y => tiltedExp κ h y (fun x => w ^ gapZ x)) ≤
        tiltedExp κ 1 d (fun y => γ ^ h * w ^ gapZ y + w * (1 - γ ^ h) / (1 - γ)) :=
      tiltedExp_mono κ (fun y => ih y) 1 d
    rw [tiltedExp_add, tiltedExp_mul_const, tiltedExp_const] at hle1
    have hstep := h1step d
    have hle2 : γ ^ h * tiltedExp κ 1 d (fun y => w ^ gapZ y) ≤
        γ ^ h * (γ * w ^ gapZ d + w) :=
      mul_le_mul_of_nonneg_left hstep (pow_nonneg (le_of_lt hγ_pos) h)
    have halg : γ ^ h * (γ * w ^ gapZ d + w) + w * (1 - γ ^ h) / (1 - γ) =
        γ ^ (h + 1) * w ^ gapZ d + w * (1 - γ ^ (h + 1)) / (1 - γ) := by
      have hne : 1 - γ ≠ 0 := ne_of_gt h1mγ
      rw [pow_succ]
      field_simp [hne]
      ring
    linarith

/-- Change of measure from uniform sum over `Fin h → Bool` on `greedyEnc` to `tiltedExp`. -/
lemma greedy_uniform_to_tilted (κ : ℝ) :
    ∀ (h : ℕ) (d : Fin 3 → ℕ) (f : (Fin 3 → ℕ) → ℝ),
      (∑ y : Fin h → Bool,
        f (fun i => d i + mismatchCount (greedyEnc h d) i y)) =
      (2 * Real.cosh (κ / 3)) ^ h *
        tiltedExp κ h d (fun d' =>
          Real.exp (-κ * ((h : ℝ) - (2 / 3) * (((d' 0 + d' 1 + d' 2 : ℕ) : ℝ) -
            ((d 0 + d 1 + d 2 : ℕ) : ℝ)))) * f d')
  | 0, d, f => by
    simp [tiltedExp, mismatchCount]
  | h + 1, d, f => by
    rw [sum_fin_cons_bool, Finset.sum_add_distrib]
    set s := isoBit (minIdx3 d)
    set dF := stepCount d s false
    set dT := stepCount d s true
    have hF_rew : (∑ y_t : Fin h → Bool,
        f (fun i => d i + mismatchCount (greedyEnc (h + 1) d) i (Fin.cons false y_t))) =
        ∑ y_t : Fin h → Bool,
          f (fun i => dF i + mismatchCount (greedyEnc h dF) i y_t) := by
      refine Finset.sum_congr rfl fun y_t _ => ?_
      congr 1; ext i
      simp only [greedyEnc, mismatchCount_cons, rootBits_consEnc, tailEnc_consEnc_false,
        dF, s, stepCount, add_assoc]
    have hT_rew : (∑ y_t : Fin h → Bool,
        f (fun i => d i + mismatchCount (greedyEnc (h + 1) d) i (Fin.cons true y_t))) =
        ∑ y_t : Fin h → Bool,
          f (fun i => dT i + mismatchCount (greedyEnc h dT) i y_t) := by
      refine Finset.sum_congr rfl fun y_t _ => ?_
      congr 1; ext i
      simp only [greedyEnc, mismatchCount_cons, rootBits_consEnc, tailEnc_consEnc_true,
        dT, s, stepCount, add_assoc]
    rw [hF_rew, hT_rew, greedy_uniform_to_tilted κ h dF f, greedy_uniform_to_tilted κ h dT f]
    simp only [tiltedExp]
    have hsumF : ((dF 0 + dF 1 + dF 2 : ℕ) : ℝ) = ((d 0 + d 1 + d 2 : ℕ) : ℝ) + 1 := by
      have := greedy_step_sum_false d
      exact_mod_cast this
    have hsumT : ((dT 0 + dT 1 + dT 2 : ℕ) : ℝ) = ((d 0 + d 1 + d 2 : ℕ) : ℝ) + 2 := by
      have := greedy_step_sum_true d
      exact_mod_cast this
    have hfacF : ∀ d' : Fin 3 → ℕ,
        Real.exp (-κ * (((h + 1 : ℕ) : ℝ) - (2 / 3) * (((d' 0 + d' 1 + d' 2 : ℕ) : ℝ) -
          ((d 0 + d 1 + d 2 : ℕ) : ℝ)))) =
        Real.exp (-(κ / 3)) *
        Real.exp (-κ * ((h : ℝ) - (2 / 3) * (((d' 0 + d' 1 + d' 2 : ℕ) : ℝ) -
          ((dF 0 + dF 1 + dF 2 : ℕ) : ℝ)))) := by
      intro d'
      rw [← Real.exp_add, hsumF, Nat.cast_succ]
      congr 1; ring
    have hfacT : ∀ d' : Fin 3 → ℕ,
        Real.exp (-κ * (((h + 1 : ℕ) : ℝ) - (2 / 3) * (((d' 0 + d' 1 + d' 2 : ℕ) : ℝ) -
          ((d 0 + d 1 + d 2 : ℕ) : ℝ)))) =
        Real.exp (κ / 3) *
        Real.exp (-κ * ((h : ℝ) - (2 / 3) * (((d' 0 + d' 1 + d' 2 : ℕ) : ℝ) -
          ((dT 0 + dT 1 + dT 2 : ℕ) : ℝ)))) := by
      intro d'
      rw [← Real.exp_add, hsumT, Nat.cast_succ]
      congr 1; ring
    have heqF : tiltedExp κ h dF (fun d' =>
        Real.exp (-κ * (((h + 1 : ℕ) : ℝ) - (2 / 3) * (((d' 0 + d' 1 + d' 2 : ℕ) : ℝ) -
          ((d 0 + d 1 + d 2 : ℕ) : ℝ)))) * f d') =
        Real.exp (-(κ / 3)) * tiltedExp κ h dF (fun d' =>
          Real.exp (-κ * ((h : ℝ) - (2 / 3) * (((d' 0 + d' 1 + d' 2 : ℕ) : ℝ) -
            ((dF 0 + dF 1 + dF 2 : ℕ) : ℝ)))) * f d') := by
      rw [← tiltedExp_mul_const]
      congr 1; ext d'; rw [hfacF, mul_assoc]
    have heqT : tiltedExp κ h dT (fun d' =>
        Real.exp (-κ * (((h + 1 : ℕ) : ℝ) - (2 / 3) * (((d' 0 + d' 1 + d' 2 : ℕ) : ℝ) -
          ((d 0 + d 1 + d 2 : ℕ) : ℝ)))) * f d') =
        Real.exp (κ / 3) * tiltedExp κ h dT (fun d' =>
          Real.exp (-κ * ((h : ℝ) - (2 / 3) * (((d' 0 + d' 1 + d' 2 : ℕ) : ℝ) -
            ((dT 0 + dT 1 + dT 2 : ℕ) : ℝ)))) * f d') := by
      rw [← tiltedExp_mul_const]
      congr 1; ext d'; rw [hfacT, mul_assoc]
    change (2 * Real.cosh (κ / 3)) ^ h * _ + (2 * Real.cosh (κ / 3)) ^ h * _ =
      (2 * Real.cosh (κ / 3)) ^ (h + 1) * (
        Real.exp (κ / 3) / (2 * Real.cosh (κ / 3)) * tiltedExp κ h dF _ +
        Real.exp (-(κ / 3)) / (2 * Real.cosh (κ / 3)) * tiltedExp κ h dT _)
    rw [heqF, heqT]
    have hprod : Real.exp (κ / 3) * Real.exp (-(κ / 3)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hch : 2 * Real.cosh (κ / 3) ≠ 0 := ne_of_gt (by linarith [Real.cosh_pos (κ / 3)])
    have hstep_alg : ∀ A B : ℝ,
        (2 * Real.cosh (κ / 3)) ^ h * A + (2 * Real.cosh (κ / 3)) ^ h * B =
        (2 * Real.cosh (κ / 3)) ^ (h + 1) *
          (Real.exp (κ / 3) / (2 * Real.cosh (κ / 3)) * (Real.exp (-(κ / 3)) * A) +
           Real.exp (-(κ / 3)) / (2 * Real.cosh (κ / 3)) * (Real.exp (κ / 3) * B)) := by
      intro A B
      have h1 : Real.exp (κ / 3) / (2 * Real.cosh (κ / 3)) * (Real.exp (-(κ / 3)) * A) =
          A / (2 * Real.cosh (κ / 3)) := by
        calc Real.exp (κ / 3) / (2 * Real.cosh (κ / 3)) * (Real.exp (-(κ / 3)) * A)
            = (Real.exp (κ / 3) * Real.exp (-(κ / 3))) * A / (2 * Real.cosh (κ / 3)) := by ring
          _ = A / (2 * Real.cosh (κ / 3)) := by rw [hprod, one_mul]
      have h2 : Real.exp (-(κ / 3)) / (2 * Real.cosh (κ / 3)) * (Real.exp (κ / 3) * B) =
          B / (2 * Real.cosh (κ / 3)) := by
        calc Real.exp (-(κ / 3)) / (2 * Real.cosh (κ / 3)) * (Real.exp (κ / 3) * B)
            = (Real.exp (κ / 3) * Real.exp (-(κ / 3))) * B / (2 * Real.cosh (κ / 3)) := by ring
          _ = B / (2 * Real.cosh (κ / 3)) := by rw [hprod, one_mul]
      rw [h1, h2, ← add_div, pow_succ, mul_assoc, mul_div_cancel₀ _ hch]
      ring
    exact hstep_alg _ _

/-- Explicit uniform prefactor `c_p = 1 / (3 * B_p^2)` of Lemma 2. -/
noncomputable def threeMsgConst (p : ℝ) : ℝ :=
  let w := Real.exp (kappa p / 3)
  let γ := (Real.cosh (kappa p / 3))⁻¹
  let B := 1 + w / (1 - γ)
  1 / (3 * B ^ 2)

lemma threeMsgConst_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    0 < threeMsgConst p := by
  unfold threeMsgConst
  have hκ : 0 < kappa p := kappa_pos hp0 hp1
  have hch_gt : 1 < Real.cosh (kappa p / 3) := by
    rw [Real.cosh_eq]
    have hpos : 0 < kappa p / 3 := by linarith
    have hexp_ne : Real.exp (kappa p / 3) ≠ 1 := ne_of_gt (Real.one_lt_exp_iff.2 hpos)
    have hprod : Real.exp (kappa p / 3) * Real.exp (-(kappa p / 3)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hsq : 0 < (Real.exp (kappa p / 3) - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hexp_ne)
    have hsum : 2 < Real.exp (kappa p / 3) + Real.exp (-(kappa p / 3)) := by
      have : Real.exp (kappa p / 3) * (Real.exp (kappa p / 3) + Real.exp (-(kappa p / 3)) - 2) =
          (Real.exp (kappa p / 3) - 1) ^ 2 := by nlinarith
      nlinarith [Real.exp_pos (kappa p / 3)]
    linarith
  have hγ_lt1 : (Real.cosh (kappa p / 3))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hch_gt
  have h1mγ : 0 < 1 - (Real.cosh (kappa p / 3))⁻¹ := by linarith
  have hB : 0 < 1 + Real.exp (kappa p / 3) / (1 - (Real.cosh (kappa p / 3))⁻¹) := by
    have : 0 < Real.exp (kappa p / 3) / (1 - (Real.cosh (kappa p / 3))⁻¹) :=
      div_pos (Real.exp_pos _) h1mγ
    linarith
  positivity

/-- Exact relation between 3-message ML average error and `leafMaxSum`. -/
lemma avgErrorProb_three_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (h : ℕ) (enc : FeedbackEncoder 3 h) :
    avgErrorProb p enc (mlDecoder (by norm_num) enc) =
      1 - ((1 - p) ^ h / 3) * leafMaxSum (p / (1 - p)) h (fun _ => 0) enc := by
  have hq : 0 < 1 - p := by linarith
  have hqne : 1 - p ≠ 0 := ne_of_gt hq
  unfold avgErrorProb
  have hsum_all : (∑ i : Fin 3, ∑ y : Fin h → Bool, bscProb p enc i y) = 3 := by
    have h1 : ∀ i : Fin 3, (∑ y : Fin h → Bool, bscProb p enc i y) = 1 :=
      fun i => sum_bscProb_eq_one p enc i
    simp [h1]
  have hrew : (∑ i : Fin 3, ∑ y : Fin h → Bool,
      if mlDecoder (by norm_num) enc y ≠ i then bscProb p enc i y else 0) =
      (∑ i : Fin 3, ∑ y : Fin h → Bool, bscProb p enc i y) -
      ∑ y : Fin h → Bool, bscProb p enc (mlDecoder (by norm_num) enc y) y := by
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin 3))
      (fun i => bscProb p enc i y) (Finset.mem_univ (mlDecoder (by norm_num) enc y))
    have hfilt : (∑ i : Fin 3, if mlDecoder (by norm_num) enc y ≠ i then bscProb p enc i y else 0) =
        ∑ i ∈ Finset.univ.erase (mlDecoder (by norm_num) enc y), bscProb p enc i y := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i; simp [ne_comm]
    rw [hfilt]; linarith
  rw [hrew, hsum_all, leafMaxSum_eq_sum]
  have hterm : ∀ y : Fin h → Bool,
      bscProb p enc (mlDecoder (by norm_num) enc y) y =
        (1 - p) ^ h * max3 ((p / (1 - p)) ^ mismatchCount enc 0 y)
                           ((p / (1 - p)) ^ mismatchCount enc 1 y)
                           ((p / (1 - p)) ^ mismatchCount enc 2 y) := by
    intro y
    have hbsc_r : ∀ i : Fin 3, bscProb p enc i y = (1 - p) ^ h * (p / (1 -
        p)) ^ mismatchCount enc i y := by
      intro i
      rw [bscProb_eq_pow, div_pow]
      have hle := mismatchCount_le enc i y
      have hpow : (1 - p) ^ h = (1 - p) ^ mismatchCount enc i y * (1 -
          p) ^ (h - mismatchCount enc i y) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      rw [hpow]
      field_simp [hqne]
    -- Show `mlDecoder` achieves `max3`
    have hle_ml : ∀ i : Fin 3, bscProb p enc i y ≤ bscProb p enc (mlDecoder
        (by norm_num) enc y) y := by
      intro i
      rw [bscProb_eq_exp_score hp0 hp1, bscProb_eq_exp_score hp0 hp1]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left (sortedDesc_zero_ge (by norm_num) (scoreOf enc y) i)
        (le_of_lt (kappa_pos hp0 hp1))
    have hmax_eq : bscProb p enc (mlDecoder (by norm_num) enc y) y =
        max3 (bscProb p enc 0 y) (bscProb p enc 1 y) (bscProb p enc 2 y) := by
      refine le_antisymm ?_ ?_
      · generalize hml : mlDecoder (by norm_num) enc y = hi
        fin_cases hi <;> unfold max3
        · exact le_max_left _ _
        · exact le_trans (le_max_left _ _) (le_max_right _ _)
        · exact le_trans (le_max_right _ _) (le_max_right _ _)
      · unfold max3
        exact max_le (hle_ml 0) (max_le (hle_ml 1) (hle_ml 2))
    rw [hmax_eq, hbsc_r 0, hbsc_r 1, hbsc_r 2]
    unfold max3
    rw [mul_max_of_nonneg _ _ (pow_nonneg (le_of_lt hq) h),
        mul_max_of_nonneg _ _ (pow_nonneg (le_of_lt hq) h)]
  simp_rw [zero_add]
  have hsum_eq : (∑ y : Fin h → Bool, bscProb p enc (mlDecoder (by norm_num) enc y) y) =
      (1 - p) ^ h * ∑ y : Fin h → Bool,
        max3 ((p / (1 - p)) ^ mismatchCount enc 0 y)
             ((p / (1 - p)) ^ mismatchCount enc 1 y)
             ((p / (1 - p)) ^ mismatchCount enc 2 y) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => hterm y
  rw [hsum_eq]
  norm_num
  ring

/-- **Lemma 2 (Uniform finite-length lower bound for 3 messages).**
For all `0 < p < 1/2` and every horizon `h : ℕ`,
`minAvgErrorProb p h 3 ≥ threeMsgConst p * 2 ^ (-(h : ℝ) * zeroRateExp p)`. -/
theorem three_msg_lower_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (h : ℕ) :
    threeMsgConst p * (2 : ℝ) ^ (-(h : ℝ) * zeroRateExp p) ≤ minAvgErrorProb p h 3 := by
  have hq : 0 < 1 - p := by linarith
  have hr0 : 0 < p / (1 - p) := div_pos hp0 hq
  have hr1 : p / (1 - p) < 1 := by rw [div_lt_one hq]; linarith
  have hκ : 0 < kappa p := kappa_pos hp0 hp1
  refine le_minAvgErrorProb (by norm_num) fun enc dec => ?_
  -- Step 1: reduce to greedy encoder + ML decoder via Lemma 1
  have hle_greedy : avgErrorProb p (greedyEnc h (fun _ => 0))
      (mlDecoder (by norm_num) (greedyEnc h (fun _ => 0))) ≤ avgErrorProb p enc dec := by
    refine le_trans ?_ (avgErrorProb_mlDecoder_le (by norm_num) hp0 hp1 enc dec)
    rw [avgErrorProb_three_eq hp0 hp1, avgErrorProb_three_eq hp0 hp1]
    have hopt := three_msg_greedy_optimal hr0 hr1 h (fun _ => 0) enc
    rw [← leafMaxSum_greedyEnc] at hopt
    have hcoeff : 0 ≤ (1 - p) ^ h / 3 := by positivity
    nlinarith
  refine le_trans ?_ hle_greedy
  -- Step 2: lower bound greedy ML error by the median-mismatch candidate `mid3Nat`
  set genc := greedyEnc h (fun _ => 0)
  have herr_ge_mid :
      ((Real.sqrt (p * (1 - p))) ^ h / 3) *
        ∑ y : Fin h → Bool,
          Real.exp (kappa p * ((h : ℝ) - 2 * (mid3Nat (fun i => mismatchCount genc i y) : ℝ))) ≤
      avgErrorProb p genc (mlDecoder (by norm_num) genc) := by
    rw [avgErrorProb_mlDecoder (by norm_num) hp0 hp1]
    have h2n : ((2 : ℝ) ^ h) ≠ 0 := by positivity
    rw [mul_pow, Nat.cast_ofNat]
    have hsimp : (2 ^ h * Real.sqrt (p * (1 - p)) ^ h / (3 : ℝ)) * (1 / 2 ^ h) =
        Real.sqrt (p * (1 - p)) ^ h / 3 := by
      field_simp [h2n]
    rw [← mul_assoc, hsimp]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Finset.sum_le_sum fun y _ => ?_
    -- `k = 1` term in `∑_{k > 0} exp(κ * sortedDesc (scoreOf genc y) k)` equals `exp(κ * (h - 2 *
    -- mid3Nat))`
    have h1mem : (⟨1, by norm_num⟩ : Fin 3) ∈
        Finset.univ.filter (fun k : Fin 3 => 0 < k.val) := by simp
    have hle_sum := Finset.single_le_sum
      (f := fun k : Fin 3 => Real.exp (kappa p * sortedDesc (scoreOf genc y) k))
      (fun _ _ => le_of_lt (Real.exp_pos _)) h1mem
    refine le_trans ?_ hle_sum
    have hmid_eq : sortedDesc (scoreOf genc y) ⟨1, by norm_num⟩ =
        (h : ℝ) - 2 * (mid3Nat (fun i => mismatchCount genc i y) : ℝ) := by
      -- Sorted descending scores correspond to ascending mismatch counts; index 1 is the median
      let d := fun i : Fin 3 => mismatchCount genc i y
      let sc := scoreOf genc y
      have hsc_def : ∀ i, sc i = (h : ℝ) - 2 * (d i : ℝ) := fun _ => rfl
      -- Since `sortedDesc sc 0 ≥ sortedDesc sc 1 ≥ sortedDesc sc 2` is a permutation of `sc 0, sc
      -- 1, sc 2`,
      -- its middle value equals `max (min (sc 0) (sc 1)) (min (max (sc 0) (sc 1)) (sc 2))`.
      have hmed_perm : ∀ (v : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)),
          v (σ 2) ≤ v (σ 1) → v (σ 1) ≤ v (σ 0) →
          v (σ 1) = max (min (v 0) (v 1)) (min (max (v 0) (v 1)) (v 2)) := by
        intro v σ h21 h10
        have h01 : σ 0 ≠ σ 1 := fun e => by have := σ.injective e; omega
        have h02 : σ 0 ≠ σ 2 := fun e => by have := σ.injective e; omega
        have h12 : σ 1 ≠ σ 2 := fun e => by have := σ.injective e; omega
        generalize ha : σ 0 = a at h10 h01 h02
        generalize hb : σ 1 = b at h21 h10 h01 h12
        generalize hc : σ 2 = c at h21 h02 h12
        rcases fin3_cases a with rfl | rfl | rfl <;>
        rcases fin3_cases b with rfl | rfl | rfl <;>
        rcases fin3_cases c with rfl | rfl | rfl
        all_goals
          first
          | exact False.elim (h01 rfl)
          | exact False.elim (h02 rfl)
          | exact False.elim (h12 rfl)
          | (simp only [le_antisymm_iff]; constructor <;>
              first | exact le_max_of_le_left (le_min (by linarith) (by linarith))
                    | exact le_max_of_le_right (le_min (le_max_of_le_left
                          (by linarith)) (by linarith))
                    | exact le_max_of_le_right (le_min (le_max_of_le_right
                          (by linarith)) (by linarith))
                    | exact max_le (min_le_of_left_le (by linarith)) (min_le_of_right_le
                          (by linarith))
                    | exact max_le (min_le_of_right_le (by linarith)) (min_le_of_right_le
                          (by linarith))
                    | exact max_le (min_le_of_left_le
                          (by linarith)) (min_le_of_left_le (max_le (by linarith) (by linarith))))
      have hanti := sortedDesc_antitone sc
      have h21 : sc (descPerm sc 2) ≤ sc (descPerm sc 1) :=
        hanti (by decide : (1 : Fin 3) ≤ 2)
      have h10 : sc (descPerm sc 1) ≤ sc (descPerm sc 0) :=
        hanti (by decide : (0 : Fin 3) ≤ 1)
      change sc (descPerm sc 1) = (h : ℝ) - 2 * (mid3Nat d : ℝ)
      rw [hmed_perm sc (descPerm sc) h21 h10, hsc_def 0, hsc_def 1, hsc_def 2]
      unfold mid3Nat
      have hmin_aff : ∀ x y : ℝ, min ((h : ℝ) - 2 * x) ((h :
          ℝ) - 2 * y) = (h : ℝ) - 2 * max x y := by
        intro x y
        rcases le_total x y with hxy | hyx
        · rw [max_eq_right hxy, min_eq_right (by linarith)]
        · rw [max_eq_left hyx, min_eq_left (by linarith)]
      have hmax_aff : ∀ x y : ℝ, max ((h : ℝ) - 2 * x) ((h :
          ℝ) - 2 * y) = (h : ℝ) - 2 * min x y := by
        intro x y
        rcases le_total x y with hxy | hyx
        · rw [min_eq_left hxy, max_eq_left (by linarith)]
        · rw [min_eq_right hyx, max_eq_right (by linarith)]
      have hmed_dual : ∀ x y z : ℝ,
          min (max x y) (max (min x y) z) = max (min x y) (min (max x y) z) := by
        intro x y z
        rcases le_total x y with hxy | hyx
        · rw [min_eq_left hxy, max_eq_right hxy]
          rcases le_total x z with hxz | hzx
          · rw [max_eq_right hxz]
            rcases le_total y z with hyz | hzy
            · rw [min_eq_left hyz, max_eq_right hxy]
            · rw [min_eq_right hzy, max_eq_right hxz]
          · rw [max_eq_left hzx, min_eq_right hxy, min_eq_right (le_trans hzx hxy), max_eq_left hzx]
        · rw [min_eq_right hyx, max_eq_left hyx]
          rcases le_total y z with hyz | hzy
          · rw [max_eq_right hyz]
            rcases le_total x z with hxz | hzx
            · rw [min_eq_left hxz, max_eq_right hyx]
            · rw [min_eq_right hzx, max_eq_right hyz]
          · rw [max_eq_left hzy, min_eq_right hyx, min_eq_right (le_trans hzy hyx), max_eq_left hzy]
      rw [hmin_aff, hmax_aff, hmin_aff, hmax_aff, hmed_dual]
      simp only [Nat.cast_max, Nat.cast_min]
    rw [hmid_eq]
  refine le_trans ?_ herr_ge_mid
  -- Step 3: apply change of measure `greedy_uniform_to_tilted` at `d = 0`
  have hchg := greedy_uniform_to_tilted (kappa p) h (fun _ => 0)
    (fun d' => Real.exp (kappa p * ((h : ℝ) - 2 * (mid3Nat d' : ℝ))))
  simp only [zero_add, add_zero, Nat.cast_zero, sub_zero] at hchg
  rw [hchg]
  -- Pointwise lower bound on the tilted integrand: `exp(...) ≥ (w ^ gapZ d')^(-2)`
  set w := Real.exp (kappa p / 3)
  set γ := (Real.cosh (kappa p / 3))⁻¹
  set B := 1 + w / (1 - γ)
  have hpoint : ∀ d' : Fin 3 → ℕ,
      (w ^ gapZ d')⁻¹ ^ 2 ≤
      Real.exp (-kappa p * ((h : ℝ) - 2 / 3 * ((d' 0 + d' 1 + d' 2 : ℕ) : ℝ))) *
        Real.exp (kappa p * ((h : ℝ) - 2 * (mid3Nat d' : ℝ))) := by
    intro d'
    rw [← Real.exp_add]
    have hpow_eq : (w ^ gapZ d')⁻¹ ^ 2 = Real.exp (-(2 / 3) * kappa p * (gapZ d' : ℝ)) := by
      change ((Real.exp (kappa p / 3)) ^ gapZ d')⁻¹ ^ 2 = _
      rw [← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_nat_mul]
      congr 1; ring
    rw [hpow_eq, Real.exp_le_exp]
    have hsum := sum_eq_sorted_three d'
    have hle1 := min3Nat_le_mid3Nat d'
    have hle2 := mid3Nat_le_max3Nat d'
    have hsumR : ((d' 0 + d' 1 + d' 2 : ℕ) : ℝ) =
        (min3Nat d' : ℝ) + (mid3Nat d' : ℝ) + (max3Nat d' : ℝ) := by exact_mod_cast hsum
    have hgapR : (gapZ d' : ℝ) = (mid3Nat d' : ℝ) - (min3Nat d' : ℝ) := by
      unfold gapZ; exact Nat.cast_sub hle1
    have hle2R : (mid3Nat d' : ℝ) ≤ (max3Nat d' : ℝ) := Nat.cast_le.mpr hle2
    rw [hsumR, hgapR]
    nlinarith
  have htilted_ge1 : tiltedExp (kappa p) h (fun _ => 0) (fun d' => (w ^ gapZ d')⁻¹ ^ 2) ≤
      tiltedExp (kappa p) h (fun _ => 0) (fun d' =>
        Real.exp (-kappa p * ((h : ℝ) - 2 / 3 * ((d' 0 + d' 1 + d' 2 : ℕ) : ℝ))) *
          Real.exp (kappa p * ((h : ℝ) - 2 * (mid3Nat d' : ℝ)))) :=
    tiltedExp_mono (kappa p) hpoint h (fun _ => 0)
  -- Apply inverse-square Cauchy-Schwarz + drift bound
  have hcs := tiltedExp_inv_sq_ge (kappa p) (X := fun d' => w ^ gapZ d')
    (fun d' => pow_pos (Real.exp_pos (kappa p / 3)) (gapZ d')) h (fun _ => 0)
  have hdrift := tiltedExp_gapZ_drift hκ h (fun _ => 0)
  have hgap0 : gapZ (fun _ : Fin 3 => 0) = 0 := by decide
  rw [hgap0, pow_zero, mul_one] at hdrift
  have hch_gt : 1 < Real.cosh (kappa p / 3) := by
    rw [Real.cosh_eq]
    have hpos : 0 < kappa p / 3 := by linarith
    have hexp_ne : Real.exp (kappa p / 3) ≠ 1 := ne_of_gt (Real.one_lt_exp_iff.2 hpos)
    have hprod : Real.exp (kappa p / 3) * Real.exp (-(kappa p / 3)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hsq : 0 < (Real.exp (kappa p / 3) - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hexp_ne)
    have hsum : 2 < Real.exp (kappa p / 3) + Real.exp (-(kappa p / 3)) := by
      have : Real.exp (kappa p / 3) * (Real.exp (kappa p / 3) + Real.exp (-(kappa p / 3)) - 2) =
          (Real.exp (kappa p / 3) - 1) ^ 2 := by nlinarith
      nlinarith [Real.exp_pos (kappa p / 3)]
    linarith
  have hγ_pos : 0 < γ := inv_pos.2 (by linarith)
  have hγ_lt1 : γ < 1 := inv_lt_one_of_one_lt₀ hch_gt
  have h1mγ : 0 < 1 - γ := by linarith
  have hγh_le1 : γ ^ h ≤ 1 := pow_le_one₀ (le_of_lt hγ_pos) (le_of_lt hγ_lt1)
  have hγh_nn : 0 ≤ γ ^ h := pow_nonneg (le_of_lt hγ_pos) h
  have hEX_le_B : tiltedExp (kappa p) h (fun _ => 0) (fun x => w ^ gapZ x) ≤ B := by
    refine le_trans hdrift ?_
    have hfrac : w * (1 - γ ^ h) / (1 - γ) ≤ w / (1 - γ) := by
      refine div_le_div_of_nonneg_right ?_ (le_of_lt h1mγ)
      nlinarith [Real.exp_pos (kappa p / 3)]
    linarith
  have hEX_pos : 0 < tiltedExp (kappa p) h (fun _ => 0) (fun x => w ^ gapZ x) := by
    have h1 : (1 : ℝ) ≤ tiltedExp (kappa p) h (fun _ => 0) (fun x => w ^ gapZ x) := by
      rw [← tiltedExp_const (kappa p) 1 h (fun _ => 0)]
      exact tiltedExp_mono (kappa p) (fun x => one_le_pow₀ (Real.one_le_exp (by linarith))) h _
    linarith
  have hB_inv_le : B⁻¹ ^ 2 ≤ (tiltedExp (kappa p) h (fun _ => 0) (fun x => w ^ gapZ x))⁻¹ ^ 2 := by
    have hinv : B⁻¹ ≤ (tiltedExp (kappa p) h (fun _ => 0) (fun x => w ^ gapZ x))⁻¹ :=
      inv_anti₀ hEX_pos hEX_le_B
    exact pow_le_pow_left₀ (by positivity) hinv 2
  -- Combine prefactor `(√(pq))^h / 3 * (2 cosh(κ/3))^h = 2^(-h E₀) / 3`
  have hbase : Real.sqrt (p * (1 - p)) * (2 * Real.cosh (kappa p / 3)) =
      (2 : ℝ) ^ (-zeroRateExp p) := by
    rw [zeroRateExp_eq_logCosh hp0 hp1]
    unfold logCosh
    have h2pos : (0 : ℝ) < 2 := by norm_num
    rw [Real.rpow_def_of_pos h2pos]
    have hlog2ne : Real.log 2 ≠ 0 := ne_of_gt log2_pos_denom
    have hexp_arg : Real.log 2 * -((Real.log (Real.cosh (kappa p)) -
        Real.log (Real.cosh (kappa p / 3))) / Real.log 2) =
        Real.log (Real.cosh (kappa p / 3) / Real.cosh (kappa p)) := by
      rw [Real.log_div (ne_of_gt (Real.cosh_pos _)) (ne_of_gt (Real.cosh_pos _))]
      field_simp [hlog2ne]
      ring
    rw [hexp_arg, Real.exp_log (div_pos (Real.cosh_pos _) (Real.cosh_pos _))]
    have hprod := two_sqrt_pq_mul_cosh_kappa hp0 hp1
    have hchne : Real.cosh (kappa p) ≠ 0 := ne_of_gt (Real.cosh_pos _)
    field_simp [hchne]
    linarith
  have hpow2 : (Real.sqrt (p * (1 - p))) ^ h * (2 * Real.cosh (kappa p / 3)) ^ h =
      (2 : ℝ) ^ (-(h : ℝ) * zeroRateExp p) := by
    rw [← mul_pow, hbase, ← Real.rpow_natCast ((2 : ℝ) ^ (-zeroRateExp p)) h,
        ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have hchain : B⁻¹ ^ 2 ≤ tiltedExp (kappa p) h (fun _ => 0) (fun d' =>
      Real.exp (-kappa p * ((h : ℝ) - 2 / 3 * ((d' 0 + d' 1 + d' 2 : ℕ) : ℝ))) *
        Real.exp (kappa p * ((h : ℝ) - 2 * (mid3Nat d' : ℝ)))) :=
    le_trans hB_inv_le (le_trans hcs htilted_ge1)
  have hlhs_eq : threeMsgConst p * (2 : ℝ) ^ (-(h : ℝ) * zeroRateExp p) =
      ((Real.sqrt (p * (1 - p))) ^ h / 3) * ((2 * Real.cosh (kappa p / 3)) ^ h * B⁻¹ ^ 2) := by
    rw [← hpow2]
    unfold threeMsgConst
    change 1 / (3 * B ^ 2) * _ = _
    rw [inv_pow]
    ring_nf
  rw [hlhs_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact mul_le_mul_of_nonneg_left hchain (pow_nonneg (by linarith [Real.cosh_pos (kappa p / 3)]) h)

end InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport
