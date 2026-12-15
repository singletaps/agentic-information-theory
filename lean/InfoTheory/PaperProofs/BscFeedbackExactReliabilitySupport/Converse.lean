import InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport.ThreeMessage
import InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport.Analytics

/-!
# Converse for Fixed-Length Feedback over `BSC(p)` (Lemma 3 & Equation (6))

This module proves:
1. `sum_prefix_mismatch_eq_choose`: Causal feedback bijection between flip
   indicator strings and output strings, giving `∑_{y^j} m_y = m * C(j, k)`.
2. `triplet_converse_bound` (Lemma 3, Equation (5)): Partitioning equal-flip
   messages into disjoint triplets at every prefix `y^j` yields
   `minAvgErrorProb p n m ≥ minAvgErrorProb p (n - j) 3 * p^k * (1 - p)^(j - k) * max 0 (C(j, k) -
   2^(j + 1) / m)`.
3. `bsc_feedback_converse` (Equation (6)): For every `0 < p < 1/2`,
   `0 < R < bscCapacity p`, and `ε > 0`, eventually for all large `n`,
   `-(log2 (minAvgErrorProb p n (msgCount n R))) / n ≤ tangentBound p R + ε`.
-/

namespace InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport

/-! ### 1. Causal Feedback Flip-to-Output Bijection -/

/-- Map a flip-indicator string `z : Fin j → Bool` (`true` = channel flip) to
the unique output sequence `y : Fin j → Bool` produced by `enc` on message `i`. -/
def flipToOutput {m : ℕ} : ∀ {j : ℕ}, FeedbackEncoder m j → Fin m → (Fin j → Bool) → (Fin j → Bool)
  | 0, _, _, z => z
  | j + 1, enc, i, z =>
      let y₀ := flipToOutput (initEncoder enc) i (Fin.init z)
      let pred := enc (Fin.last j) i y₀
      Fin.snoc y₀ (if z (Fin.last j) then !pred else pred)

/-- Inverse map recovering the flip-indicator string from an output sequence `y`. -/
def outputToFlip {m j : ℕ} (enc : FeedbackEncoder m j) (i : Fin m)
    (y : Fin j → Bool) : Fin j → Bool :=
  fun t => decide (enc t i (prefixOf y t) ≠ y t)

lemma outputToFlip_snoc_init {m j : ℕ} (enc : FeedbackEncoder m (j + 1)) (i : Fin m)
    (y₀ : Fin j → Bool) (b : Bool) :
    Fin.init (outputToFlip enc i (Fin.snoc y₀ b)) = outputToFlip (initEncoder enc) i y₀ := by
  ext t
  simp only [Fin.init, outputToFlip, initEncoder, prefixOf_snoc_castSucc, Fin.snoc_castSucc]
  rfl

lemma outputToFlip_flipToOutput {m : ℕ} :
    ∀ {j : ℕ} (enc : FeedbackEncoder m j) (i : Fin m) (z : Fin j → Bool),
      outputToFlip enc i (flipToOutput enc i z) = z
  | 0, _, _, z => by ext t; exact Fin.elim0 t
  | j + 1, enc, i, z => by
    have hinit := outputToFlip_snoc_init enc i (flipToOutput (initEncoder enc) i (Fin.init z))
      (if z (Fin.last j) then !(enc (Fin.last j) i (flipToOutput (initEncoder enc) i (Fin.init z)))
       else enc (Fin.last j) i (flipToOutput (initEncoder enc) i (Fin.init z)))
    rw [outputToFlip_flipToOutput (initEncoder enc) i (Fin.init z)] at hinit
    ext t
    refine Fin.lastCases ?_ (fun t₀ => ?_) t
    · simp only [flipToOutput, outputToFlip, prefixOf_snoc_last, Fin.snoc_last]
      cases enc (Fin.last j) i (flipToOutput (initEncoder enc) i (Fin.init z)) <;>
        cases z (Fin.last j) <;> rfl
    · have ht := congrFun hinit t₀
      simpa [Fin.init, flipToOutput] using ht

lemma flipToOutput_outputToFlip {m : ℕ} :
    ∀ {j : ℕ} (enc : FeedbackEncoder m j) (i : Fin m) (y : Fin j → Bool),
      flipToOutput enc i (outputToFlip enc i y) = y
  | 0, _, _, y => by ext t; exact Fin.elim0 t
  | j + 1, enc, i, y => by
    have hy : y = Fin.snoc (Fin.init y) (y (Fin.last j)) := (Fin.snoc_init_self y).symm
    conv_lhs => rw [hy]
    simp only [flipToOutput]
    rw [outputToFlip_snoc_init, flipToOutput_outputToFlip (initEncoder enc) i (Fin.init y)]
    conv_rhs => rw [hy]
    congr 1
    simp only [outputToFlip, prefixOf_snoc_last, Fin.snoc_last]
    cases enc (Fin.last j) i (Fin.init y) <;> cases y (Fin.last j) <;> rfl

/-- Bijection between flip-indicator strings and received output strings for a fixed message `i`. -/
def flipEquiv {m j : ℕ} (enc : FeedbackEncoder m j) (i : Fin m) :
    (Fin j → Bool) ≃ (Fin j → Bool) where
  toFun := flipToOutput enc i
  invFun := outputToFlip enc i
  left_inv := outputToFlip_flipToOutput enc i
  right_inv := flipToOutput_outputToFlip enc i

lemma mismatchCount_eq_card_flip {m j : ℕ} (enc : FeedbackEncoder m j) (i : Fin m)
    (y : Fin j → Bool) :
    mismatchCount enc i y =
      (Finset.univ.filter fun t : Fin j => outputToFlip enc i y t = true).card := by
  unfold mismatchCount outputToFlip
  simp

/-- Count of boolean strings of length `j` with Hamming weight `k` equals `Nat.choose j k`. -/
lemma card_bool_weight (j k : ℕ) :
    (Finset.univ.filter fun z : Fin j → Bool =>
      (Finset.univ.filter fun t : Fin j => z t = true).card = k).card = Nat.choose j k := by
  let e : (Fin j → Bool) ≃ Finset (Fin j) :=
    { toFun := fun z => Finset.univ.filter fun t => z t = true
      invFun := fun s t => decide (t ∈ s)
      left_inv := fun z => by ext t; cases h : z t <;> simp [h]
      right_inv := fun s => by ext t; simp }
  have hbij : (Finset.univ.filter fun z : Fin j → Bool => (e z).card = k).card =
      ((Finset.univ : Finset (Finset (Fin j))).filter fun s => s.card = k).card := by
    refine Finset.card_bij (fun z _ => e z) ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact hz
    · intro z1 _ z2 _ h; exact e.injective h
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      exact ⟨e.symm s, by simp [hs], e.apply_symm_apply s⟩
  have hpow : ((Finset.univ : Finset (Finset (Fin j))).filter fun s => s.card = k) =
      Finset.powersetCard k (Finset.univ : Finset (Fin j)) := by
    ext s; simp [Finset.mem_powersetCard]
  calc (Finset.univ.filter fun z : Fin j → Bool =>
          (Finset.univ.filter fun t : Fin j => z t = true).card = k).card
      = (Finset.univ.filter fun z : Fin j → Bool => (e z).card = k).card := rfl
    _ = ((Finset.univ : Finset (Finset (Fin j))).filter fun s => s.card = k).card := hbij
    _ = Nat.choose j k := by rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma card_output_mismatch_eq_choose {m j : ℕ} (enc : FeedbackEncoder m j) (i : Fin m) (k : ℕ) :
    (Finset.univ.filter fun y : Fin j → Bool => mismatchCount enc i y = k).card =
      Nat.choose j k := by
  rw [← card_bool_weight j k]
  refine Finset.card_bij (fun y _ => outputToFlip enc i y) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [← mismatchCount_eq_card_flip enc i y]
    exact hy
  · intro y1 _ y2 _ h
    exact (flipEquiv enc i).symm.injective h
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    refine ⟨flipToOutput enc i z, ?_, outputToFlip_flipToOutput enc i z⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [mismatchCount_eq_card_flip, outputToFlip_flipToOutput]
    exact hz

/-- Exact double-counting identity: `∑_{y^j} m_y = m * C(j, k)`. -/
lemma sum_prefix_mismatch_eq_choose {m j : ℕ} (enc : FeedbackEncoder m j) (k : ℕ) :
    ∑ y : Fin j → Bool,
      (Finset.univ.filter fun i : Fin m => mismatchCount enc i y = k).card =
      m * Nat.choose j k := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ i : Fin m,
      ∑ y : Fin j → Bool, (if mismatchCount enc i y = k then (1 : ℕ) else 0) = Nat.choose j k := by
    intro i
    rw [← Finset.card_filter]
    exact card_output_mismatch_eq_choose enc i k
  simp [hinner]

/-! ### 2. Prefix–Suffix Splitting & Lemma 3 (Triplet Partition Converse) -/

/-- Concatenate prefix `y₁ : Fin j → Bool` and suffix `y₂ : Fin (n - j) → Bool`. -/
def joinBits {j n : ℕ} (hj : j ≤ n) (y₁ : Fin j → Bool) (y₂ : Fin (n - j) → Bool) :
    Fin n → Bool :=
  fun t => if h : t.1 < j then y₁ ⟨t.1, h⟩ else y₂ ⟨t.1 - j, by omega⟩

/-- Split `y : Fin n → Bool` into prefix `Fin j → Bool` and suffix `Fin (n - j) → Bool`. -/
def splitBitsEquiv {j n : ℕ} (hj : j ≤ n) :
    (Fin n → Bool) ≃ (Fin j → Bool) × (Fin (n - j) → Bool) where
  toFun y := (fun t => y ⟨t.1, lt_of_lt_of_le t.2 hj⟩,
              fun t => y ⟨j + t.1, by omega⟩)
  invFun p := joinBits hj p.1 p.2
  left_inv y := by
    ext t
    simp only [joinBits]
    split_ifs with h
    · rfl
    · congr 1; ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨p1, p2⟩
    refine Prod.ext ?_ ?_
    · ext t; simp [joinBits, t.2]
    · ext t
      simp only [joinBits]
      have hnot : ¬(j + t.1 < j) := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1; ext; dsimp; omega

/-- Prefix encoder obtained by restricting `enc : FeedbackEncoder m n` to its first `j` rounds. -/
def prefixEnc {m j n : ℕ} (enc : FeedbackEncoder m n) (hj : j ≤ n) : FeedbackEncoder m j :=
  fun t i y_prev => enc ⟨t.1, lt_of_lt_of_le t.2 hj⟩ i y_prev

/-- Suffix encoder conditioned on fixed prefix `y₁ : Fin j → Bool`. -/
def suffixEnc {m j n : ℕ} (enc : FeedbackEncoder m n) (hj : j ≤ n)
    (y₁ : Fin j → Bool) : FeedbackEncoder m (n - j) :=
  fun t i y₂_prev =>
    enc ⟨j + t.1, by omega⟩ i
      (fun r => if h : r.1 < j then y₁ ⟨r.1, h⟩ else
        y₂_prev ⟨r.1 - j, by
          have hr : r.1 < j + t.1 := r.2
          omega⟩)

lemma enc_eq_of_fin_eq {m n : ℕ} (enc : FeedbackEncoder m n) (i : Fin m)
    {t1 t2 : Fin n} (ht : t1 = t2) {y1 : Fin t1.1 → Bool} {y2 : Fin t2.1 → Bool}
    (hy : ∀ (k : ℕ) (h1 : k < t1.1) (h2 : k < t2.1), y1 ⟨k, h1⟩ = y2 ⟨k, h2⟩) :
    enc t1 i y1 = enc t2 i y2 := by
  subst ht
  congr 1
  ext ⟨k, hk⟩
  exact hy k hk hk

lemma bscProb_joinBits {m j n : ℕ} (hj : j ≤ n) (p : ℝ)
    (enc : FeedbackEncoder m n) (i : Fin m)
    (y₁ : Fin j → Bool) (y₂ : Fin (n - j) → Bool) :
    bscProb p enc i (joinBits hj y₁ y₂) =
      bscProb p (prefixEnc enc hj) i y₁ * bscProb p (suffixEnc enc hj y₁) i y₂ := by
  unfold bscProb
  let f : Fin n → ℝ := fun t =>
    if joinBits hj y₁ y₂ t = enc t i (prefixOf (joinBits hj y₁ y₂) t) then 1 - p else p
  have hpart : ∏ t : Fin n, f t =
      (∏ t ∈ Finset.univ.filter (fun t : Fin n => t.1 < j), f t) *
      (∏ t ∈ Finset.univ.filter (fun t : Fin n => ¬(t.1 < j)), f t) :=
    (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t : Fin n => t.1 < j) f).symm
  change ∏ t : Fin n, f t = _
  rw [hpart]
  congr 1
  · refine Finset.prod_bij (fun t ht => (⟨t.1, (Finset.mem_filter.mp ht).2⟩ : Fin j))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin j → ℕ) h))
      (fun a _ => ⟨⟨a.1, lt_of_lt_of_le a.2 hj⟩, by simp [a.2], rfl⟩)
      (fun t ht => ?_)
    have hlt : t.1 < j := (Finset.mem_filter.mp ht).2
    simp only [f, prefixEnc, joinBits, hlt, ↓reduceDIte]
    have hcast_enc : enc ⟨t.1, lt_of_lt_of_le hlt hj⟩ i (prefixOf y₁ ⟨t.1, hlt⟩) =
        enc t i (prefixOf (joinBits hj y₁ y₂) t) := by
      refine enc_eq_of_fin_eq enc i (Fin.ext rfl) ?_
      intro k h1 h2
      have hk : k < j := lt_trans h1 hlt
      simp only [prefixOf, joinBits, hk, ↓reduceDIte]
    simp only [hcast_enc]
  · refine Finset.prod_bij
      (fun t ht => (⟨t.1 - j, by have := (Finset.mem_filter.mp ht).2; omega⟩ : Fin (n - j)))
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb h => by
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        have hv : a.1 - j = b.1 - j := congrArg (Fin.val : Fin (n - j) → ℕ) h
        exact Fin.ext (by omega))
      (fun a _ => ⟨⟨j + a.1, by omega⟩, by simp, Fin.ext (by dsimp; omega)⟩)
      (fun t ht => ?_)
    have hge : ¬(t.1 < j) := (Finset.mem_filter.mp ht).2
    have hteq : (⟨j + (t.1 - j), by omega⟩ : Fin n) = t := Fin.ext (by dsimp; omega)
    simp only [f, suffixEnc, joinBits, hge, ↓reduceDIte]
    have hcast_enc : enc ⟨j + (t.1 - j), by omega⟩ i
        (fun r => if h : r.1 < j then y₁ ⟨r.1, h⟩
          else prefixOf y₂ ⟨t.1 - j, by omega⟩ ⟨r.1 - j, by
            have hr : r.1 < j + (t.1 - j) := r.2
            show r.1 - j < t.1 - j
            omega⟩) =
        enc t i (prefixOf (joinBits hj y₁ y₂) t) := by
      refine enc_eq_of_fin_eq enc i hteq ?_
      intro k h1 h2
      by_cases hk : k < j <;> simp [prefixOf, joinBits, hk]
    simp only [hcast_enc]

/-- **Lemma 3 (Triplet Partition Converse, Equation (5)).**
For every `0 < p < 1/2`, `0 < m`, `k ≤ j ≤ n`, and every `(n, m)` causal feedback code:
`avgErrorProb p enc dec ≥ minAvgErrorProb p (n - j) 3 * p^k * (1 - p)^(j - k) * max 0 (C(j, k) -
2^(j + 1) / m)`. -/
theorem triplet_converse_bound {m n j k : ℕ} (hm : 0 < m) (_hkj : k ≤ j) (hjn : j ≤ n)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (enc : FeedbackEncoder m n) (dec : Decoder m n) :
    minAvgErrorProb p (n - j) 3 * p ^ k * (1 - p) ^ (j - k) *
      max 0 ((Nat.choose j k : ℝ) - (2 : ℝ) ^ (j + 1) / (m : ℝ)) ≤
      avgErrorProb p enc dec := by
  have hp0' : 0 ≤ p := le_of_lt hp0
  have hp1' : p ≤ 1 := by linarith
  have h1mp : 0 < 1 - p := by linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  -- Handle trivial case when `C(j, k) - 2^(j+1)/m ≤ 0`
  by_cases hpos_gap : (Nat.choose j k : ℝ) - (2 : ℝ) ^ (j + 1) / (m : ℝ) ≤ 0
  · rw [max_eq_left hpos_gap, mul_zero]
    exact avgErrorProb_nonneg hp0' hp1' enc dec
  push Not at hpos_gap
  rw [max_eq_right (le_of_lt hpos_gap)]
  -- Work with `m * avgErrorProb p enc dec`
  unfold avgErrorProb
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hm_pos]
  -- Rewrite double sum over `(i, y)` as sum over `y₁ : Fin j → Bool`, then `i`, then `y₂`
  have hsplit_sum :
      (∑ i : Fin m, ∑ y : Fin n → Bool, if dec y ≠ i then bscProb p enc i y else 0) =
      ∑ y₁ : Fin j → Bool, ∑ i : Fin m, ∑ y₂ : Fin (n - j) → Bool,
        if dec (joinBits hjn y₁ y₂) ≠ i then
          bscProb p (prefixEnc enc hjn) i y₁ * bscProb p (suffixEnc enc hjn y₁) i y₂
        else 0 := by
    have hinner : ∀ i : Fin m,
        (∑ y : Fin n → Bool, if dec y ≠ i then bscProb p enc i y else 0) =
        ∑ y₁ : Fin j → Bool, ∑ y₂ : Fin (n - j) → Bool,
          if dec (joinBits hjn y₁ y₂) ≠ i then
            bscProb p (prefixEnc enc hjn) i y₁ * bscProb p (suffixEnc enc hjn y₁) i y₂
          else 0 := by
      intro i
      rw [← (splitBitsEquiv hjn).symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
      change (if dec (joinBits hjn y₁ y₂) ≠ i then bscProb p enc i (joinBits hjn y₁ y₂) else 0) = _
      rw [bscProb_joinBits hjn p enc i y₁ y₂]
    simp_rw [hinner]
    rw [Finset.sum_comm]
  rw [hsplit_sum]
  -- At each prefix `y₁`, restrict to messages `S y₁` with exactly `k` prefix flips and partition
  -- into `q = |S y₁| / 3` disjoint triplets
  let S : (Fin j → Bool) → Finset (Fin m) := fun y₁ =>
    Finset.univ.filter fun i : Fin m => mismatchCount (prefixEnc enc hjn) i y₁ = k
  have hper_prefix : ∀ y₁ : Fin j → Bool,
      minAvgErrorProb p (n - j) 3 * (p ^ k * (1 - p) ^ (j - k)) * ((3 *
          ((S y₁).card / 3) : ℕ) : ℝ) ≤
      ∑ i : Fin m, ∑ y₂ : Fin (n - j) → Bool,
        if dec (joinBits hjn y₁ y₂) ≠ i then
          bscProb p (prefixEnc enc hjn) i y₁ * bscProb p (suffixEnc enc hjn y₁) i y₂
        else 0 := by
    intro y₁
    -- Restrict sum over `i : Fin m` to `i ∈ S y₁` (terms are ≥ 0)
    have hsub_S : ∑ i ∈ S y₁, ∑ y₂ : Fin (n - j) → Bool,
        (if dec (joinBits hjn y₁ y₂) ≠ i then
          bscProb p (prefixEnc enc hjn) i y₁ * bscProb p (suffixEnc enc hjn y₁) i y₂ else 0) ≤
      ∑ i : Fin m, ∑ y₂ : Fin (n - j) → Bool,
        (if dec (joinBits hjn y₁ y₂) ≠ i then
          bscProb p (prefixEnc enc hjn) i y₁ * bscProb p (suffixEnc enc hjn y₁) i y₂ else 0) := by
      refine Finset.sum_le_univ_sum_of_nonneg fun i => Finset.sum_nonneg fun y₂ _ => ?_
      split_ifs
      · exact mul_nonneg (bscProb_nonneg hp0' hp1' _ _ _) (bscProb_nonneg hp0' hp1' _ _ _)
      · exact le_rfl
    refine le_trans ?_ hsub_S
    -- Index `S y₁` by `e : S y₁ ≃ Fin (S y₁).card` and sum over `g : Fin ((S y₁).card / 3)` and `a
    -- : Fin 3`
    let q := (S y₁).card / 3
    let e : { i : Fin m // i ∈ S y₁ } ≃ Fin (S y₁).card := (S y₁).equivFin
    let ι : Fin q → Fin 3 → Fin m := fun g a => (e.symm ⟨3 * g.1 + a.1, by omega⟩).val
    have hι_mem : ∀ g a, ι g a ∈ S y₁ := fun g a => (e.symm _).property
    have hι_inj : Function.Injective (fun p : Fin q × Fin 3 => ι p.1 p.2) := by
      rintro ⟨g1, a1⟩ ⟨g2, a2⟩ h
      have hsub : e.symm ⟨3 * g1.1 + a1.1, by omega⟩ = e.symm ⟨3 * g2.1 + a2.1, by omega⟩ :=
        Subtype.ext h
      have hfin := e.symm.injective hsub
      have hval : 3 * g1.val + a1.val = 3 * g2.val + a2.val := by simpa using congrArg Fin.val hfin
      have ha1 : a1.val < 3 := a1.isLt
      have ha2 : a2.val < 3 := a2.isLt
      have hg : g1.val = g2.val := by omega
      have ha : a1.val = a2.val := by omega
      exact Prod.ext (Fin.ext hg) (Fin.ext ha)
    -- Image of `(Fin q × Fin 3)` inside `S y₁`
    let img : Finset (Fin m) := Finset.univ.image (fun x : Fin q × Fin 3 => ι x.1 x.2)
    have himg_sub : img ⊆ S y₁ := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨⟨g, a⟩, _, rfl⟩
      exact hι_mem g a
    have hsub_img : ∑ i ∈ img, ∑ y₂ : Fin (n - j) → Bool,
        (if dec (joinBits hjn y₁ y₂) ≠ i then
          bscProb p (prefixEnc enc hjn) i y₁ * bscProb p (suffixEnc enc hjn y₁) i y₂ else 0) ≤
      ∑ i ∈ S y₁, ∑ y₂ : Fin (n - j) → Bool,
        (if dec (joinBits hjn y₁ y₂) ≠ i then
          bscProb p (prefixEnc enc hjn) i y₁ * bscProb p (suffixEnc enc hjn y₁) i y₂ else 0) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg himg_sub
          fun i _ _ => Finset.sum_nonneg fun y₂ _ => ?_
      split_ifs
      · exact mul_nonneg (bscProb_nonneg hp0' hp1' _ _ _) (bscProb_nonneg hp0' hp1' _ _ _)
      · exact le_rfl
    refine le_trans ?_ hsub_img
    rw [Finset.sum_image (fun x _ y _ h => hι_inj h), Fintype.sum_prod_type]
    -- Bound each triplet `g : Fin q` by `3 * minAvgErrorProb p (n - j) 3 * (p^k (1-p)^(j-k))`
    have htriplet : ∀ g : Fin q,
        3 * minAvgErrorProb p (n - j) 3 * (p ^ k * (1 - p) ^ (j - k)) ≤
        ∑ a : Fin 3, ∑ y₂ : Fin (n - j) → Bool,
          if dec (joinBits hjn y₁ y₂) ≠ ι g a then
            bscProb p (prefixEnc enc hjn) (ι g a) y₁ *
              bscProb p (suffixEnc enc hjn y₁) (ι g a) y₂
          else 0 := by
      intro g
      -- Factor out the common prefix likelihood `p^k (1-p)^(j-k)`
      have hpref_eq : ∀ a : Fin 3,
          bscProb p (prefixEnc enc hjn) (ι g a) y₁ = p ^ k * (1 - p) ^ (j - k) := by
        intro a
        rw [bscProb_eq_pow]
        have hmem := hι_mem g a
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        rw [hmem]
      -- Construct valid 3-message suffix code `(enc_g, dec_g)`
      let enc_g : FeedbackEncoder 3 (n - j) := fun t a y₂_prev =>
        suffixEnc enc hjn y₁ t (ι g a) y₂_prev
      let dec_g : Decoder 3 (n - j) := fun y₂ =>
        if dec (joinBits hjn y₁ y₂) = ι g 0 then 0
        else if dec (joinBits hjn y₁ y₂) = ι g 1 then 1
        else 2
      have hprob_eq : ∀ a y₂, bscProb p (suffixEnc enc hjn y₁) (ι g a) y₂ = bscProb p enc_g a y₂ :=
        fun _ _ => rfl
      have herr_imp : ∀ (a : Fin 3) (y₂ : Fin (n - j) → Bool),
          dec_g y₂ ≠ a → dec (joinBits hjn y₁ y₂) ≠ ι g a := by
        intro a y₂ hne heq
        apply hne
        have hinj_a : ∀ a1 a2 : Fin 3, ι g a1 = ι g a2 → a1 = a2 := fun a1 a2 h =>
          congrArg Prod.snd (hι_inj (a₁ := (g, a1)) (a₂ := (g, a2)) h)
        dsimp [dec_g]
        fin_cases a
        · simp [heq]
        · have h10 : ι g 1 ≠ ι g 0 := fun h => by have := hinj_a 1 0 h; omega
          simp [heq, h10]
        · have h20 : ι g 2 ≠ ι g 0 := fun h => by have := hinj_a 2 0 h; omega
          have h21 : ι g 2 ≠ ι g 1 := fun h => by have := hinj_a 2 1 h; omega
          simp [heq, h20, h21]
      have hsum_ge :
          (p ^ k * (1 - p) ^ (j - k)) * (3 * avgErrorProb p enc_g dec_g) ≤
          ∑ a : Fin 3, ∑ y₂ : Fin (n - j) → Bool,
            if dec (joinBits hjn y₁ y₂) ≠ ι g a then
              bscProb p (prefixEnc enc hjn) (ι g a) y₁ *
                bscProb p (suffixEnc enc hjn y₁) (ι g a) y₂
            else 0 := by
        unfold avgErrorProb
        have h3c : (3 : ℝ) * (1 / (3 : ℝ) * ∑ a : Fin 3, ∑ y₂ : Fin (n - j) → Bool,
            if dec_g y₂ ≠ a then bscProb p enc_g a y₂ else 0) =
            ∑ a : Fin 3, ∑ y₂ : Fin (n - j) → Bool,
              if dec_g y₂ ≠ a then bscProb p enc_g a y₂ else 0 := by ring
        rw [Nat.cast_ofNat, h3c, Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun y₂ _ => ?_
        rw [hpref_eq a, hprob_eq a y₂]
        split_ifs with h1 h2
        · exact le_rfl
        · exact False.elim (h2 (herr_imp a y₂ h1))
        · rw [mul_zero]
          exact mul_nonneg (mul_nonneg (pow_nonneg hp0' k) (pow_nonneg (le_of_lt h1mp) (j - k)))
            (bscProb_nonneg hp0' hp1' enc_g a y₂)
        · rw [mul_zero]
      have hmin_le := minAvgErrorProb_le hp0' hp1' enc_g dec_g
      have hnn : 0 ≤ p ^ k * (1 - p) ^ (j - k) :=
        mul_nonneg (pow_nonneg hp0' k) (pow_nonneg (le_of_lt h1mp) (j - k))
      calc 3 * minAvgErrorProb p (n - j) 3 * (p ^ k * (1 - p) ^ (j - k))
          = (p ^ k * (1 - p) ^ (j - k)) * (3 * minAvgErrorProb p (n - j) 3) := by ring
        _ ≤ (p ^ k * (1 - p) ^ (j - k)) * (3 * avgErrorProb p enc_g dec_g) := by
            exact mul_le_mul_of_nonneg_left (by linarith) hnn
        _ ≤ _ := hsum_ge
    calc minAvgErrorProb p (n - j) 3 * (p ^ k * (1 - p) ^ (j - k)) * ((3 * q : ℕ) : ℝ)
        = (q : ℝ) * (3 * minAvgErrorProb p (n - j) 3 * (p ^ k * (1 - p) ^ (j - k))) := by
          push_cast; ring
      _ = ∑ _g : Fin q, (3 * minAvgErrorProb p (n - j) 3 * (p ^ k * (1 - p) ^ (j - k))) := by
          simp
      _ ≤ ∑ g : Fin q, ∑ a : Fin 3, ∑ y₂ : Fin (n - j) → Bool,
            if dec (joinBits hjn y₁ y₂) ≠ ι g a then
              bscProb p (prefixEnc enc hjn) (ι g a) y₁ *
                bscProb p (suffixEnc enc hjn y₁) (ι g a) y₂
            else 0 := Finset.sum_le_sum fun g _ => htriplet g
  -- Sum `hper_prefix` over all `2^j` prefixes `y₁ : Fin j → Bool`
  have hsum_prefixes := Finset.sum_le_sum fun y₁ (_ : y₁ ∈ Finset.univ) => hper_prefix y₁
  rw [← Finset.mul_sum] at hsum_prefixes
  -- Lower bound `∑ y₁, 3 * (|S y₁| / 3) ≥ m * C(j, k) - 2^(j + 1)`
  have hcount_lb : (m : ℝ) * (Nat.choose j k : ℝ) - (2 : ℝ) ^ (j + 1) ≤
      ∑ y₁ : Fin j → Bool, ((3 * ((S y₁).card / 3) : ℕ) : ℝ) := by
    have hnat_per : ∀ y₁ : Fin j → Bool, ((S y₁).card : ℝ) - 2 ≤ ((3 *
        ((S y₁).card / 3) : ℕ) : ℝ) := by
      intro y₁
      have hdiv : (S y₁).card ≤ 3 * ((S y₁).card / 3) + 2 := by omega
      have hcast : ((S y₁).card : ℝ) ≤ ((3 * ((S y₁).card / 3) + 2 : ℕ) : ℝ) := Nat.cast_le.mpr hdiv
      push_cast at hcast ⊢
      linarith
    have hsum1 := Finset.sum_le_sum fun y₁ (_ : y₁ ∈ Finset.univ) => hnat_per y₁
    rw [Finset.sum_sub_distrib] at hsum1
    have hcard_bool : (∑ _y₁ : Fin j → Bool, (2 : ℝ)) = (2 : ℝ) ^ (j + 1) := by
      simp [Fintype.card_pi, pow_succ, mul_comm]
    have hsum_S : (∑ y₁ : Fin j → Bool, ((S y₁).card : ℝ)) = (m : ℝ) * (Nat.choose j k : ℝ) := by
      have hnat := sum_prefix_mismatch_eq_choose (prefixEnc enc hjn) k
      have hcast : ((∑ y₁ : Fin j → Bool, (S y₁).card : ℕ) : ℝ) = ((m * Nat.choose j k : ℕ) : ℝ) :=
        congrArg Nat.cast hnat
      push_cast at hcast
      exact hcast
    rw [hcard_bool, hsum_S] at hsum1
    exact hsum1
  have hcoeff_nn : 0 ≤ minAvgErrorProb p (n - j) 3 * (p ^ k * (1 - p) ^ (j - k)) :=
    mul_nonneg (minAvgErrorProb_nonneg hp0' hp1')
      (mul_nonneg (pow_nonneg hp0' k) (pow_nonneg (le_of_lt h1mp) (j - k)))
  have hmul_gap : ((Nat.choose j k : ℝ) - (2 : ℝ) ^ (j + 1) / (m : ℝ)) * (m : ℝ) =
      (m : ℝ) * (Nat.choose j k : ℝ) - (2 : ℝ) ^ (j + 1) := by
    field_simp [ne_of_gt hm_pos]
  calc minAvgErrorProb p (n - j) 3 * p ^ k * (1 - p) ^ (j - k) *
        ((Nat.choose j k : ℝ) - (2 : ℝ) ^ (j + 1) / (m : ℝ)) * (m : ℝ)
      = minAvgErrorProb p (n - j) 3 * (p ^ k * (1 - p) ^ (j - k)) *
        ((m : ℝ) * (Nat.choose j k : ℝ) - (2 : ℝ) ^ (j + 1)) := by
          rw [mul_assoc (minAvgErrorProb p (n - j) 3 * p ^ k * (1 - p) ^ (j - k)), hmul_gap]
          ring
    _ ≤ minAvgErrorProb p (n - j) 3 * (p ^ k * (1 - p) ^ (j - k)) *
        ∑ y₁ : Fin j → Bool, ((3 * ((S y₁).card / 3) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hcount_lb hcoeff_nn
    _ ≤ _ := hsum_prefixes

/-! ### 3. Asymptotic Converse (Equation (6)) -/

/-- Helper: `log2 (2 * (n + 1) / c) / n → 0` as `n → ∞`. -/
lemma tendsto_log2_linear_div_n {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun n : ℕ => log2 (2 * ((n : ℝ) + 1) / c) / (n : ℝ))
      Filter.atTop (nhds 0) := by
  -- Use `log x ≤ x` applied to `x = √(2 * (n + 1) / c)`: `log(2(n+1)/c) = 2 log √(...) ≤ 2 √(...)`
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Filter.Tendsto (fun n : ℕ => -(1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) from by
      simpa using (tendsto_const_nhds (x := -(1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    (show Filter.Tendsto (fun n : ℕ => (2 * Real.sqrt (4 / c) / Real.log 2) / Real.sqrt (n : ℝ))
        Filter.atTop (nhds 0) from by
      refine tendsto_const_nhds.div_atTop ?_
      rw [Filter.tendsto_atTop_atTop]
      intro b
      refine ⟨Nat.ceil ((max b 0) ^ 2), fun n hn => ?_⟩
      have hle : (max b 0) ^ 2 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hn)
      exact le_trans (le_max_left b 0) (Real.le_sqrt_of_sq_le hle) ) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (max 1 (Nat.ceil c))] with n hn
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hnc : c ≤ (n : ℝ) := by
      have : Nat.ceil c ≤ n := le_trans (le_max_right _ _) hn
      exact le_trans (Nat.le_ceil c) (Nat.cast_le.mpr this)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have hge1 : 1 ≤ 2 * ((n : ℝ) + 1) / c := by
      rw [le_div_iff₀ hc]; linarith
    have hlog_nn : 0 ≤ log2 (2 * ((n : ℝ) + 1) / c) :=
      div_nonneg (Real.log_nonneg hge1) (le_of_lt log2_pos_denom)
    have hrhs_nn : 0 ≤ log2 (2 * ((n : ℝ) + 1) / c) / (n : ℝ) :=
        div_nonneg hlog_nn (le_of_lt hn_pos)
    have hlhs_np : -(1 : ℝ) / (n : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (by norm_num) (le_of_lt hn_pos)
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn_pos
    have harg_pos : 0 < 2 * ((n : ℝ) + 1) / c := by positivity
    have harg_le : 2 * ((n : ℝ) + 1) / c ≤ (4 / c) * (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hc)
    have hlog_le : Real.log (2 * ((n : ℝ) + 1) / c) ≤ 2 * Real.sqrt ((4 / c) * (n : ℝ)) := by
      have h1 : Real.log (2 * ((n : ℝ) + 1) / c) ≤ Real.log ((4 / c) * (n : ℝ)) :=
        Real.log_le_log harg_pos harg_le
      have h2 : Real.log ((4 / c) * (n : ℝ)) = 2 * Real.log (Real.sqrt ((4 / c) * (n : ℝ))) := by
        rw [Real.log_sqrt (by positivity)]; ring
      have h3 : Real.log (Real.sqrt ((4 / c) * (n : ℝ))) ≤ Real.sqrt ((4 / c) * (n : ℝ)) :=
        le_trans (Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by positivity))) (by linarith)
      linarith
    unfold log2
    rw [Real.sqrt_mul (by positivity)] at hlog_le
    have hstep : Real.log (2 * ((n : ℝ) + 1) / c) / Real.log 2 / (n : ℝ) ≤
        (2 * (Real.sqrt (4 / c) * Real.sqrt (n : ℝ))) / Real.log 2 / (n : ℝ) := by
      refine div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right hlog_le (le_of_lt log2_pos_denom)) (le_of_lt hn_pos)
    refine le_trans hstep (le_of_eq ?_)
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt (le_of_lt hn_pos)
    have hlog2ne : Real.log 2 ≠ 0 := ne_of_gt log2_pos_denom
    field_simp [ne_of_gt hsn_pos, ne_of_gt hn_pos, hlog2ne]
    nlinarith [hsq]

/-- Single-`t` asymptotic converse (Equation (6)): for every `t ∈ [R / C, 1]` and `ε > 0`,
eventually for all large `n`,
`-(log2 (minAvgErrorProb p n (msgCount n R))) / n ≤ (1 - t) * E₀ + t * S(R / t) + ε`. -/
lemma bsc_feedback_converse_at_t {p R t ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 < R) (_hRC : R < bscCapacity p)
    (ht0 : R / bscCapacity p ≤ t) (ht1 : t ≤ 1) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      -(log2 (minAvgErrorProb p n (msgCount n R))) / (n : ℝ) ≤
        (1 - t) * zeroRateExp p + t * spherePackingExp p (R / t) + ε := by
  have hCpos : 0 < bscCapacity p := bscCapacity_pos hp0 hp1
  have ht_pos : 0 < t := lt_of_lt_of_le (div_pos hR0 hCpos) ht0
  have hRt_pos : 0 < R / t := div_pos hR0 ht_pos
  have hRt_leC : R / t ≤ bscCapacity p := by
    rw [div_le_iff₀ ht_pos]; linarith [(div_le_iff₀ hCpos).mp ht0]
  have hy0 : 0 ≤ 1 - R / t := by linarith [bscCapacity_lt_one hp0 hp1]
  have hy1 : 1 - R / t ≤ 1 := by linarith
  set z := h2InvLeft (1 - R / t)
  have hz_mem := h2InvLeft_mem hy0 hy1
  -- Show `p ≤ z < 1/2`
  have hz_ge_p : p ≤ z := by
    by_contra hlt; push Not at hlt
    have hent := strictMonoOn_binEntropy hz_mem.1 ⟨le_of_lt hp0, le_of_lt hp1⟩ hlt
    rw [hz_mem.2] at hent
    unfold bscCapacity at hRt_leC
    linarith
  have hz_lt_half : z < 1 / 2 := by
    rcases eq_or_lt_of_le hz_mem.1.2 with hEq | hLt
    · have := hz_mem.2; rw [hEq, binEntropy_half] at this; linarith
    · exact hLt
  -- Pick `z' ∈ (z, 1/2)` so close to `z` that `t * klBernBits z' p ≤ t * klBernBits z p + ε / 4`
  have hcont_kl : ContinuousAt (fun x => klBernBits x p) z :=
    (continuousOn_klBernBits hp0 (by linarith)).continuousAt
      (Ioo_mem_nhds (lt_of_lt_of_le hp0 hz_ge_p) (by linarith))
  have hδ_kl : ∃ δ > 0, ∀ x, |x - z| < δ → |klBernBits x p - klBernBits z p| < ε / (4 * t) := by
    rw [Metric.continuousAt_iff] at hcont_kl
    obtain ⟨δ, hδ, h⟩ := hcont_kl (ε / (4 * t)) (by positivity)
    exact ⟨δ, hδ, fun x hx => by simpa [Real.dist_eq] using h (by simpa [Real.dist_eq] using hx)⟩
  obtain ⟨δ, hδ, hkl_close⟩ := hδ_kl
  let z' := z + min (δ / 2) ((1 / 2 - z) / 2)
  have hz'_gt : z < z' := by
    dsimp [z']
    linarith [lt_min (half_pos hδ) (half_pos (by linarith : 0 < 1 / 2 - z))]
  have hz'_lt : z' < 1 / 2 := by
    dsimp [z']; linarith [min_le_right (δ / 2) ((1 / 2 - z) / 2)]
  have hz'_pos : 0 < z' := lt_trans (lt_of_lt_of_le hp0 hz_ge_p) hz'_gt
  have hz'_dist : |z' - z| < δ := by
    have hpos : 0 < z' - z := by linarith
    rw [abs_of_pos hpos]
    dsimp [z']
    linarith [min_le_left (δ / 2) ((1 / 2 - z) / 2)]
  -- Strict entropy margin `gap = R + t * h₂(z') - t > 0`
  have hent_gt : binEntropy z < binEntropy z' :=
    strictMonoOn_binEntropy hz_mem.1 ⟨le_of_lt hz'_pos, le_of_lt hz'_lt⟩ hz'_gt
  rw [hz_mem.2] at hent_gt
  set gap := R + t * binEntropy z' - t
  have hgap_pos : 0 < gap := by
    dsimp [gap]
    have := mul_lt_mul_of_pos_left hent_gt ht_pos
    have hcancel : t * (1 - R / t) = t - R := by field_simp [ne_of_gt ht_pos]
    linarith
  -- Continuity of `binEntropy` and `klBernBits` at `z'`
  have hcont_h2_z' : ContinuousAt binEntropy z' :=
    continuousOn_binEntropy.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hcont_kl_z' : ContinuousAt (fun x => klBernBits x p) z' :=
    (continuousOn_klBernBits hp0 (by linarith)).continuousAt (Ioo_mem_nhds hz'_pos (by linarith))
  -- Define `j n = ⌊n * t⌋₊`, `k n = ⌊j n * z'⌋₊`
  let j : ℕ → ℕ := fun n => Nat.floor ((n : ℝ) * t)
  let k : ℕ → ℕ := fun n => Nat.floor ((j n : ℝ) * z')
  -- `j n / n → t` and `k n / j n → z'`
  have hj_div : Filter.Tendsto (fun n : ℕ => (j n : ℝ) / (n : ℝ)) Filter.atTop (nhds t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Filter.Tendsto (fun n : ℕ => t - 1 / (n : ℝ)) Filter.atTop (nhds t) from by
        simpa using (tendsto_const_nhds (x := t)).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop))
      tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
      have hlt := Nat.lt_floor_add_one ((n : ℝ) * t)
      have : t - 1 / (n : ℝ) = ((n : ℝ) * t - 1) / (n : ℝ) := by field_simp [ne_of_gt hn_pos]
      rw [this, div_le_div_iff_of_pos_right hn_pos]
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
      have hle := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (le_of_lt ht_pos))
      rw [div_le_iff₀ hn_pos]; linarith
  have hj_atTop : Filter.Tendsto (fun n : ℕ => (j n : ℝ)) Filter.atTop Filter.atTop := by
    have hmul := Filter.Tendsto.pos_mul_atTop ht_pos hj_div tendsto_natCast_atTop_atTop
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    exact div_mul_cancel₀ _ hn_ne
  have hk_div : Filter.Tendsto (fun n : ℕ => (k n : ℝ) / (j n : ℝ)) Filter.atTop (nhds z') := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Filter.Tendsto (fun n : ℕ => z' - 1 / (j n : ℝ)) Filter.atTop (nhds z') from by
        simpa using (tendsto_const_nhds (x := z')).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hj_atTop))
      tendsto_const_nhds ?_ ?_
    · filter_upwards [hj_atTop.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with n hn
      have hj_pos : (0 : ℝ) < j n := by linarith
      have hlt := Nat.lt_floor_add_one ((j n : ℝ) * z')
      have : z' - 1 / (j n : ℝ) = ((j n : ℝ) * z' - 1) / (j n : ℝ) := by
        field_simp [ne_of_gt hj_pos]
      rw [this, div_le_div_iff_of_pos_right hj_pos]; linarith
    · filter_upwards [hj_atTop.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with n hn
      have hj_pos : (0 : ℝ) < j n := by linarith
      have hle := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (j n)) (le_of_lt hz'_pos))
      rw [div_le_iff₀ hj_pos]; linarith
  -- Gather all eventual conditions on `n`
  have hev_n1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
  have hev_j_ge2 : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ≤ (j n : ℝ) :=
    hj_atTop.eventually (Filter.eventually_ge_atTop 2)
  have hev_k_pos : ∀ᶠ n : ℕ in Filter.atTop, (1 : ℝ) ≤ (k n : ℝ) := by
    have hk_atTop : Filter.Tendsto (fun n : ℕ => (k n : ℝ)) Filter.atTop Filter.atTop := by
      have hmul := Filter.Tendsto.pos_mul_atTop hz'_pos hk_div hj_atTop
      refine hmul.congr' ?_
      filter_upwards [hj_atTop.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with n hn
      exact div_mul_cancel₀ _ (by linarith)
    exact hk_atTop.eventually (Filter.eventually_ge_atTop 1)
  have hev_k_lt_j : ∀ᶠ n : ℕ in Filter.atTop, (k n : ℝ) / (j n : ℝ) < 1 / 2 :=
    hk_div.eventually (gt_mem_nhds hz'_lt)
  -- Eventual margin for `C(j, k) ≥ 2 * (2^(j+1) / m)`:
  -- Ratio `(2^(j+1)/m) / ((j+1)⁻¹ 2^(j h₂(k/j))) = 2 (j+1) 2^(j (1 - h₂(k/j)) - n R) → 0`
  have hev_exp_margin : ∀ᶠ n : ℕ in Filter.atTop,
      R + ((j n : ℝ) / (n : ℝ)) * binEntropy ((k n : ℝ) / (j n : ℝ)) -
          ((j n : ℝ) / (n : ℝ)) ≥ gap / 2 := by
    have htend : Filter.Tendsto (fun n : ℕ =>
        R + ((j n : ℝ) / (n : ℝ)) * binEntropy ((k n : ℝ) / (j n : ℝ)) - ((j n : ℝ) / (n : ℝ)))
        Filter.atTop (nhds gap) := by
      exact ((tendsto_const_nhds.add (hj_div.mul (hcont_h2_z'.tendsto.comp hk_div))).sub hj_div)
    exact htend.eventually (Ici_mem_nhds (by linarith : gap / 2 < gap))
  have hev_subexp_kill : ∀ᶠ n : ℕ in Filter.atTop,
      log2 (4 * ((n : ℝ) + 1)) / (n : ℝ) ≤ gap / 2 := by
    have h0 := tendsto_log2_linear_div_n (c := (1 / 2 : ℝ)) (by norm_num)
    have hrew : (fun n : ℕ => log2 (2 * ((n : ℝ) + 1) / (1 / 2)) / (n : ℝ)) =
        fun n : ℕ => log2 (4 * ((n : ℝ) + 1)) / (n : ℝ) := by
      ext n; congr 2; ring
    rw [hrew] at h0
    exact h0.eventually (Iic_mem_nhds (by linarith : (0 : ℝ) < gap / 2))
  -- Eventual exponent limit for `(1 - j/n) E₀ + (j/n) kl(k/j ‖ p)`
  have hev_main_exp : ∀ᶠ n : ℕ in Filter.atTop,
      (1 - (j n : ℝ) / (n : ℝ)) * zeroRateExp p +
        ((j n : ℝ) / (n : ℝ)) * klBernBits ((k n : ℝ) / (j n : ℝ)) p ≤
      (1 - t) * zeroRateExp p + t * klBernBits z' p + ε / 4 := by
    have htend : Filter.Tendsto (fun n : ℕ =>
        (1 - (j n : ℝ) / (n : ℝ)) * zeroRateExp p +
          ((j n : ℝ) / (n : ℝ)) * klBernBits ((k n : ℝ) / (j n : ℝ)) p)
        Filter.atTop (nhds ((1 - t) * zeroRateExp p + t * klBernBits z' p)) :=
      ((tendsto_const_nhds.sub hj_div).mul tendsto_const_nhds).add
        (hj_div.mul (hcont_kl_z'.tendsto.comp hk_div))
    exact htend.eventually (Iic_mem_nhds (by linarith :
      (1 - t) * zeroRateExp p + t * klBernBits z' p <
      (1 - t) * zeroRateExp p + t * klBernBits z' p + ε / 4))
  have hc_pos : 0 < threeMsgConst p := threeMsgConst_pos hp0 hp1
  have hev_prefactor : ∀ᶠ n : ℕ in Filter.atTop,
      log2 (2 * ((n : ℝ) + 1) / threeMsgConst p) / (n : ℝ) ≤ ε / 4 :=
    (tendsto_log2_linear_div_n hc_pos).eventually (Iic_mem_nhds (by linarith : (0 : ℝ) < ε / 4))
  -- Combine all eventual conditions
  filter_upwards [hev_n1, hev_j_ge2, hev_k_pos, hev_k_lt_j, hev_exp_margin,
    hev_subexp_kill, hev_main_exp, hev_prefactor] with
    n hn1 hj2 hk1 hkj_half hmargin hkill hmain hpref
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hj_le_n : j n ≤ n := by
    have hle : (j n : ℝ) ≤ (n : ℝ) * t :=
        Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (le_of_lt ht_pos))
    have hle' : (j n : ℝ) ≤ (n : ℝ) := le_trans hle (mul_le_of_le_one_right (Nat.cast_nonneg n) ht1)
    exact Nat.cast_le.mp hle'
  have hk_pos_nat : 0 < k n := by
    have : (0 : ℝ) < (k n : ℝ) := by linarith
    exact Nat.cast_pos.mp this
  have hj_pos : (0 : ℝ) < j n := by linarith
  have hk_lt_j : k n < j n := by
    have hlt : (k n : ℝ) < (j n : ℝ) := by
      have := (div_lt_iff₀ hj_pos).mp hkj_half
      linarith
    exact Nat.cast_lt.mp hlt
  have hm_ge1 : 1 ≤ msgCount n R := by
    unfold msgCount
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * R) := Real.rpow_pos_of_pos (by norm_num) _
    exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hpos |>.ne')
  have hm_ge_pow : (2 : ℝ) ^ ((n : ℝ) * R) ≤ (msgCount n R : ℝ) := Nat.le_ceil _
  have hm_pos : (0 : ℝ) < msgCount n R := Nat.cast_pos.2 (by omega)
  -- Show `(2 : ℝ) ^ (j n + 1) / msgCount n R ≤ (1 / 2) * Nat.choose (j n) (k n)`
  have hhalf_choose : (1 / 2 : ℝ) * (Nat.choose (j n) (k n) : ℝ) ≤
      (Nat.choose (j n) (k n) : ℝ) - (2 : ℝ) ^ (j n + 1) / (msgCount n R : ℝ) := by
    have hch := choose_ge_two_pow_entropy hk_pos_nat hk_lt_j
    -- Show `2 * (2^(j+1) / m) ≤ (j+1)⁻¹ * 2^(j * h₂(k/j))`, i.e., `4 * (j + 1) ≤ 2^(n * R + j * h₂
    -- - j)`
    have h4j_le : 4 * ((j n : ℝ) + 1) ≤ (2 : ℝ) ^ ((n : ℝ) * R + (j n : ℝ) *
        binEntropy ((k n : ℝ) / (j n : ℝ)) - (j n : ℝ)) := by
      have hj_le_r : (j n : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hj_le_n
      have h4j : 4 * ((j n : ℝ) + 1) ≤ 4 * ((n : ℝ) + 1) := by linarith
      have hlog_4j : log2 (4 * ((j n : ℝ) + 1)) ≤ (n : ℝ) * (gap / 2) := by
        have h1 : log2 (4 * ((j n : ℝ) + 1)) ≤ log2 (4 * ((n : ℝ) + 1)) :=
          log2_le_log2 (by positivity) h4j
        have h2 := (div_le_iff₀ hn_pos).mp hkill
        linarith
      have hexp_ge : (n : ℝ) * (gap / 2) ≤
          (n : ℝ) * R + (j n : ℝ) * binEntropy ((k n : ℝ) / (j n : ℝ)) - (j n : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hmargin (le_of_lt hn_pos)
        have hrew : (n : ℝ) * (R + (j n : ℝ) / (n : ℝ) * binEntropy ((k n : ℝ) /
            (j n : ℝ)) - (j n : ℝ) / (n : ℝ)) =
            (n : ℝ) * R + (j n : ℝ) * binEntropy ((k n : ℝ) / (j n : ℝ)) - (j n : ℝ) := by
          field_simp [ne_of_gt hn_pos]
        linarith
      have hlog_le : log2 (4 * ((j n : ℝ) + 1)) ≤
          (n : ℝ) * R + (j n : ℝ) * binEntropy ((k n : ℝ) / (j n : ℝ)) - (j n : ℝ) :=
        le_trans hlog_4j hexp_ge
      have h2pow_eq : (2 : ℝ) ^ log2 (4 * ((j n : ℝ) + 1)) = 4 * ((j n : ℝ) + 1) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        unfold log2
        rw [mul_div_cancel₀ _ (ne_of_gt log2_pos_denom), Real.exp_log (by positivity)]
      rw [← h2pow_eq]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_le
    have hdiv_le : 2 * ((2 : ℝ) ^ (j n + 1) / (msgCount n R : ℝ)) ≤
        (1 : ℝ) / ((j n : ℝ) + 1) * (2 : ℝ) ^ ((j n : ℝ) * binEntropy ((k n : ℝ) / (j n : ℝ))) := by
      have h1 : 2 * ((2 : ℝ) ^ (j n + 1) / (msgCount n R : ℝ)) ≤
          4 * (2 : ℝ) ^ ((j n : ℝ) - (n : ℝ) * R) := by
        have hm_inv : ((msgCount n R : ℝ))⁻¹ ≤ ((2 : ℝ) ^ ((n : ℝ) * R))⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) hm_ge_pow
        have hpow_j : (2 : ℝ) ^ (j n + 1) = 2 * (2 : ℝ) ^ (j n : ℝ) := by
          rw [pow_succ, mul_comm, Real.rpow_natCast]
        have hsub : (2 : ℝ) ^ ((j n : ℝ) - (n : ℝ) * R) =
            (2 : ℝ) ^ (j n : ℝ) * ((2 : ℝ) ^ ((n : ℝ) * R))⁻¹ := by
          rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv]
        rw [div_eq_mul_inv, hpow_j, hsub]
        have hnn : 0 ≤ 4 * (2 : ℝ) ^ (j n : ℝ) := by positivity
        calc 2 * (2 * (2 : ℝ) ^ (j n : ℝ) * (msgCount n R : ℝ)⁻¹)
            = 4 * (2 : ℝ) ^ (j n : ℝ) * (msgCount n R : ℝ)⁻¹ := by ring
          _ ≤ 4 * (2 : ℝ) ^ (j n : ℝ) * ((2 : ℝ) ^ ((n : ℝ) * R))⁻¹ :=
              mul_le_mul_of_nonneg_left hm_inv hnn
          _ = 4 * ((2 : ℝ) ^ (j n : ℝ) * ((2 : ℝ) ^ ((n : ℝ) * R))⁻¹) := by ring
      refine le_trans h1 ?_
      have hj1_pos : (0 : ℝ) < (j n : ℝ) + 1 := by positivity
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hj1_pos]
      have hprod : (2 : ℝ) ^ ((j n : ℝ) - (n : ℝ) * R) *
          (2 : ℝ) ^ ((n : ℝ) * R + (j n : ℝ) * binEntropy ((k n : ℝ) / (j n : ℝ)) - (j n : ℝ)) =
          (2 : ℝ) ^ ((j n : ℝ) * binEntropy ((k n : ℝ) / (j n : ℝ))) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      calc 4 * (2 : ℝ) ^ ((j n : ℝ) - (n : ℝ) * R) * ((j n : ℝ) + 1)
          = (2 : ℝ) ^ ((j n : ℝ) - (n : ℝ) * R) * (4 * ((j n : ℝ) + 1)) := by ring
        _ ≤ (2 : ℝ) ^ ((j n : ℝ) - (n : ℝ) * R) *
            (2 : ℝ) ^ ((n : ℝ) * R + (j n : ℝ) * binEntropy ((k n : ℝ) / (j n : ℝ)) - (j n : ℝ)) :=
            mul_le_mul_of_nonneg_left h4j_le (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
        _ = (2 : ℝ) ^ ((j n : ℝ) * binEntropy ((k n : ℝ) / (j n : ℝ))) := hprod
    linarith
  -- Apply Lemma 3 + Lemma 2 + binomial BSC lower bound
  have hpe_lb :
      (threeMsgConst p / (2 * ((n : ℝ) + 1))) *
        (2 : ℝ) ^ (-(((n - j n : ℕ) : ℝ) * zeroRateExp p +
          (j n : ℝ) * klBernBits ((k n : ℝ) / (j n : ℝ)) p)) ≤
      minAvgErrorProb p n (msgCount n R) := by
    refine le_minAvgErrorProb (by omega) fun enc dec => ?_
    have hlem3 := triplet_converse_bound
        (by omega : 0 < msgCount n R) (le_of_lt hk_lt_j) hj_le_n hp0 hp1 enc dec
    have hlem2 := three_msg_lower_bound hp0 hp1 (n - j n)
    have hch_bsc := choose_mul_bsc_ge hp0 (by linarith) hk_pos_nat hk_lt_j
    have hmax_ge : (1 / 2 : ℝ) * (Nat.choose (j n) (k n) : ℝ) ≤
        max 0 ((Nat.choose (j n) (k n) : ℝ) - (2 : ℝ) ^ (j n + 1) / (msgCount n R : ℝ)) :=
      le_trans hhalf_choose (le_max_right _ _)
    have h1mp : 0 ≤ 1 - p := by linarith
    have hpk_nn : 0 ≤ p ^ k n * (1 - p) ^ (j n - k n) :=
        mul_nonneg (pow_nonneg (le_of_lt hp0) _) (pow_nonneg h1mp _)
    have hstep1 :
        (threeMsgConst p * (2 : ℝ) ^ (-((n - j n : ℕ) : ℝ) * zeroRateExp p)) *
          ((1 / 2 : ℝ) * ((1 : ℝ) / ((j n : ℝ) + 1) *
            (2 : ℝ) ^ (-((j n : ℝ) * klBernBits ((k n : ℝ) / (j n : ℝ)) p)))) ≤
        minAvgErrorProb p (n - j n) 3 * p ^ k n * (1 - p) ^ (j n - k n) *
          max 0 ((Nat.choose (j n) (k n) : ℝ) - (2 : ℝ) ^ (j n + 1) / (msgCount n R : ℝ)) := by
      have hA : (threeMsgConst p * (2 : ℝ) ^ (-((n - j n : ℕ) : ℝ) * zeroRateExp p)) ≤
          minAvgErrorProb p (n - j n) 3 := hlem2
      have hB : (1 / 2 : ℝ) * ((1 : ℝ) / ((j n : ℝ) + 1) *
            (2 : ℝ) ^ (-((j n : ℝ) * klBernBits ((k n : ℝ) / (j n : ℝ)) p))) ≤
          p ^ k n * (1 - p) ^ (j n - k n) *
            max 0 ((Nat.choose (j n) (k n) : ℝ) - (2 : ℝ) ^ (j n + 1) / (msgCount n R : ℝ)) := by
        calc (1 / 2 : ℝ) * ((1 : ℝ) / ((j n : ℝ) + 1) *
              (2 : ℝ) ^ (-((j n : ℝ) * klBernBits ((k n : ℝ) / (j n : ℝ)) p)))
            ≤ (1 / 2 : ℝ) * ((Nat.choose (j n) (k n) : ℝ) * p ^ k n * (1 - p) ^ (j n - k n)) :=
              mul_le_mul_of_nonneg_left hch_bsc (by norm_num)
          _ = p ^ k n * (1 - p) ^ (j n - k n) * ((1 / 2 : ℝ) *
              (Nat.choose (j n) (k n) : ℝ)) := by ring
          _ ≤ p ^ k n * (1 - p) ^ (j n - k n) *
              max 0 ((Nat.choose (j n) (k n) : ℝ) - (2 : ℝ) ^ (j n + 1) / (msgCount n R : ℝ)) :=
              mul_le_mul_of_nonneg_left hmax_ge hpk_nn
      have hA_nn : 0 ≤ threeMsgConst p * (2 : ℝ) ^ (-((n - j n : ℕ) : ℝ) * zeroRateExp p) := by
        positivity
      have hB_nn : 0 ≤ (1 / 2 : ℝ) * ((1 : ℝ) / ((j n : ℝ) + 1) *
            (2 : ℝ) ^ (-((j n : ℝ) * klBernBits ((k n : ℝ) / (j n : ℝ)) p))) := by positivity
      calc (threeMsgConst p * (2 : ℝ) ^ (-((n - j n : ℕ) : ℝ) * zeroRateExp p)) *
            ((1 / 2 : ℝ) * ((1 : ℝ) / ((j n : ℝ) + 1) *
              (2 : ℝ) ^ (-((j n : ℝ) * klBernBits ((k n : ℝ) / (j n : ℝ)) p))))
          ≤ minAvgErrorProb p (n - j n) 3 *
            (p ^ k n * (1 - p) ^ (j n - k n) *
              max 0 ((Nat.choose (j n) (k n) : ℝ) - (2 : ℝ) ^ (j n + 1) / (msgCount n R : ℝ))) :=
            mul_le_mul hA hB hB_nn (minAvgErrorProb_nonneg (le_of_lt hp0) (by linarith))
        _ = _ := by ring
    have hj_le_nR : (j n : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      have : (j n : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hj_le_n; linarith
    have hfrac_le : threeMsgConst p / (2 * ((n : ℝ) + 1)) ≤ threeMsgConst p /
        (2 * ((j n : ℝ) + 1)) :=
      div_le_div_of_nonneg_left (le_of_lt hc_pos) (by positivity) (by linarith)
    have hpow_comb :
        (2 : ℝ) ^ (-((n - j n : ℕ) : ℝ) * zeroRateExp p) *
          (2 : ℝ) ^ (-((j n : ℝ) * klBernBits ((k n : ℝ) / (j n : ℝ)) p)) =
        (2 : ℝ) ^ (-(((n - j n : ℕ) : ℝ) * zeroRateExp p +
          (j n : ℝ) * klBernBits ((k n : ℝ) / (j n : ℝ)) p)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    have hstep0 :
        (threeMsgConst p / (2 * ((n : ℝ) + 1))) *
          (2 : ℝ) ^ (-(((n - j n : ℕ) : ℝ) * zeroRateExp p +
            (j n : ℝ) * klBernBits ((k n : ℝ) / (j n : ℝ)) p)) ≤
        (threeMsgConst p * (2 : ℝ) ^ (-((n - j n : ℕ) : ℝ) * zeroRateExp p)) *
          ((1 / 2 : ℝ) * ((1 : ℝ) / ((j n : ℝ) + 1) *
            (2 : ℝ) ^ (-((j n : ℝ) * klBernBits ((k n : ℝ) / (j n : ℝ)) p)))) := by
      calc (threeMsgConst p / (2 * ((n : ℝ) + 1))) *
            (2 : ℝ) ^ (-(((n - j n : ℕ) : ℝ) * zeroRateExp p +
              (j n : ℝ) * klBernBits ((k n : ℝ) / (j n : ℝ)) p))
          ≤ (threeMsgConst p / (2 * ((j n : ℝ) + 1))) *
            (2 : ℝ) ^ (-(((n - j n : ℕ) : ℝ) * zeroRateExp p +
              (j n : ℝ) * klBernBits ((k n : ℝ) / (j n : ℝ)) p)) :=
            mul_le_mul_of_nonneg_right hfrac_le (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
        _ = (threeMsgConst p / (2 * ((j n : ℝ) + 1))) *
            ((2 : ℝ) ^ (-((n - j n : ℕ) : ℝ) * zeroRateExp p) *
             (2 : ℝ) ^ (-((j n : ℝ) * klBernBits ((k n : ℝ) / (j n : ℝ)) p))) := by rw [← hpow_comb]
        _ = _ := by
            have hj1ne : (j n : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hj1ne]
    exact le_trans hstep0 (le_trans hstep1 hlem3)
  -- Take `-log2` and divide by `n`
  have hlb_pos : 0 < (threeMsgConst p / (2 * ((n : ℝ) + 1))) *
      (2 : ℝ) ^ (-(((n - j n : ℕ) : ℝ) * zeroRateExp p +
        (j n : ℝ) * klBernBits ((k n : ℝ) / (j n : ℝ)) p)) := by positivity
  have hlog_le := log2_le_log2 hlb_pos hpe_lb
  rw [log2_mul (by positivity) (by positivity), log2_two_rpow] at hlog_le
  have hlog_neg_pref : -log2 (threeMsgConst p / (2 * ((n : ℝ) + 1))) =
      log2 (2 * ((n : ℝ) + 1) / threeMsgConst p) := by
    rw [log2_div (ne_of_gt hc_pos) (by positivity), log2_div (by positivity) (ne_of_gt hc_pos)]
    ring
  have hdiv_n : -(log2 (minAvgErrorProb p n (msgCount n R))) / (n : ℝ) ≤
      log2 (2 * ((n : ℝ) + 1) / threeMsgConst p) / (n : ℝ) +
      (((n - j n : ℕ) : ℝ) * zeroRateExp p +
        (j n : ℝ) * klBernBits ((k n : ℝ) / (j n : ℝ)) p) / (n : ℝ) := by
    rw [← add_div, ← hlog_neg_pref]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hn_pos)
  have hsub_cast : (((n - j n : ℕ) : ℝ) * zeroRateExp p +
      (j n : ℝ) * klBernBits ((k n : ℝ) / (j n : ℝ)) p) / (n : ℝ) =
      (1 - (j n : ℝ) / (n : ℝ)) * zeroRateExp p +
        ((j n : ℝ) / (n : ℝ)) * klBernBits ((k n : ℝ) / (j n : ℝ)) p := by
    rw [Nat.cast_sub hj_le_n]
    field_simp [ne_of_gt hn_pos]
  rw [hsub_cast] at hdiv_n
  have hkl_z'_le : t * klBernBits z' p ≤ t * klBernBits z p + ε / 4 := by
    have h1 := hkl_close z' hz'_dist
    have h2 : klBernBits z' p - klBernBits z p < ε / (4 * t) := (abs_lt.mp h1).2
    have h3 := mul_lt_mul_of_pos_left h2 ht_pos
    have h4 : t * (ε / (4 * t)) = ε / 4 := by field_simp [ne_of_gt ht_pos]
    linarith
  have hS_eq : spherePackingExp p (R / t) = klBernBits z p := rfl
  rw [hS_eq]
  linarith

/-- **Full Asymptotic Converse (Equation (6)):** For every `0 < p < 1/2`,
`0 < R < C(p)`, and `ε > 0`, eventually
`-(log2 (minAvgErrorProb p n (msgCount n R))) / n ≤ tangentBound p R + ε`. -/
theorem bsc_feedback_converse {p R ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 < R) (hRC : R < bscCapacity p) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      -(log2 (minAvgErrorProb p n (msgCount n R))) / (n : ℝ) ≤ tangentBound p R + ε := by
  have hCpos : 0 < bscCapacity p := bscCapacity_pos hp0 hp1
  have hne : ({ val : ℝ | ∃ t ∈ Set.Icc (R / bscCapacity p) 1,
      val = (1 - t) * zeroRateExp p + t * spherePackingExp p (R / t) }).Nonempty :=
    ⟨(1 - 1) * zeroRateExp p + 1 * spherePackingExp p (R / 1),
      1, ⟨(div_le_one hCpos).2 (le_of_lt hRC), le_rfl⟩, rfl⟩
  have hlt : tangentBound p R < tangentBound p R + ε / 2 := by linarith
  obtain ⟨val, ⟨t, ht, rfl⟩, hval_lt⟩ := exists_lt_of_csInf_lt hne hlt
  filter_upwards [bsc_feedback_converse_at_t hp0 hp1 hR0 hRC ht.1 ht.2 (half_pos hε)] with n hn
  linarith

end InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport
