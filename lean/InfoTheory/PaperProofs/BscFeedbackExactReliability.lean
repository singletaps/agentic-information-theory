import InfoTheory.Problems.BscFeedbackReliabilityFunction
import InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport.Main

/-!
# Exact Fixed-Length Feedback Reliability Function of `BSC(p)`

This module establishes the exact fixed-length noiseless-feedback reliability function
`bscFeedbackReliability p R` directly on the frozen definitions in
`InfoTheory.Problems.BscFeedbackReliabilityFunction`.

For every crossover probability `0 < p < 1/2` and every positive rate
`0 < R < 1 - InfoTheory.binaryEntropy p`:

* `bscFeedbackReliability_eq_tangentBound` proves that `bscFeedbackReliability p R`
  equals the straight-line / sphere-packing lower envelope `tangentBound p R`.
* `bscFeedbackReliability_eq_piecewise` establishes the unique transition parameter
  `a_* > 3` (unique over all `a > 1`) with `B_func p a_* = zeroRateExp p`, showing that
  `bscFeedbackReliability p R` equals the straight line `E₀(p) - (a_* - 1) R` for
  `R ≤ RParam p a_*` and the sphere-packing exponent `S(R, p)` for `RParam p a_* < R < C(p)`.
* `bscFeedbackReliability_eq_dual` gives the equivalent dual supremum over `a ≥ 1`.
* `bscFeedbackMinError_tendsto` proves that the normalized finite-blocklength error exponent
  `-InfoTheory.log2 (bscFeedbackMinError p n ⌈2^(nR)⌉₊) / n` converges to `tangentBound p R`.
* `bscFeedbackMinError_n2_eq` proves the exact finite-blocklength optimum
  `bscFeedbackMinError (1 / 9) 2 3 = 43 / 243`, strictly below `(1 / 2) * 2 ^ (-2 * E₀(1/9)) = 2 / 9`.

Scope note: these theorems settle the exact closed-form value of `bscFeedbackReliability p R`
across the full positive-rate interior `0 < R < 1 - h(p)`. The separate single-tape Turing-machine
computability proxy `InfoTheory.Problems.BscFeedbackReliabilityFunction.Statement` is not proved here.
-/

namespace InfoTheory.PaperProofs.BscFeedbackExactReliability

open InfoTheory.Problems.BscFeedbackReliabilityFunction
open InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport

/-- Exact definitional coincidence between the frozen channel law `bscFeedbackProb` and the
support module's `bscProb`. -/
lemma bscFeedbackProb_eq_support (p : ℝ) (n M : ℕ)
    (enc : (i : Fin n) → Fin M → (Fin i.1 → Bool) → Bool)
    (m : Fin M) (y : Fin n → Bool) :
    bscFeedbackProb p n M enc m y = bscProb p enc m y := rfl

/-- Exact coincidence of average error probabilities for every positive message count `M > 0`. -/
lemma bscFeedbackAvgError_eq_support (p : ℝ) (n M : ℕ) (hM : 0 < M)
    (enc : (i : Fin n) → Fin M → (Fin i.1 → Bool) → Bool)
    (dec : (Fin n → Bool) → Fin M) :
    bscFeedbackAvgError p n M enc dec = avgErrorProb p enc dec := by
  have hne : M ≠ 0 := Nat.ne_of_gt hM
  simp [bscFeedbackAvgError, avgErrorProb, hne, bscFeedbackProb_eq_support]

/-- Exact coincidence of optimal minimum average error probabilities for all `p`, `n`, `M`. -/
theorem bscFeedbackMinError_eq_support (p : ℝ) (n M : ℕ) :
    bscFeedbackMinError p n M = minAvgErrorProb p n M := by
  by_cases hM : M = 0
  · subst hM
    have h1 : { e : ℝ | ∃ (enc : (i : Fin n) → Fin 0 → (Fin i.1 → Bool) → Bool)
        (dec : (Fin n → Bool) → Fin 0), e = bscFeedbackAvgError p n 0 enc dec } = ∅ := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      intro _ dec _
      exact Fin.elim0 (dec (fun _ => false))
    have h2 : { e : ℝ | ∃ (enc : FeedbackEncoder 0 n) (dec : Decoder 0 n),
        e = avgErrorProb p enc dec } = ∅ := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      intro _ dec _
      exact Fin.elim0 (dec (fun _ => false))
    rw [bscFeedbackMinError, minAvgErrorProb, h1, h2]
  · have hpos : 0 < M := Nat.pos_of_ne_zero hM
    unfold bscFeedbackMinError minAvgErrorProb
    congr 1
    ext e
    constructor
    · rintro ⟨enc, dec, rfl⟩
      exact ⟨enc, dec, bscFeedbackAvgError_eq_support p n M hpos enc dec⟩
    · rintro ⟨enc, dec, rfl⟩
      exact ⟨enc, dec, (bscFeedbackAvgError_eq_support p n M hpos enc dec).symm⟩

/-- On the open unit interval `(0, 1)`, `InfoTheory.binaryEntropy` coincides with `binEntropy`. -/
lemma binaryEntropy_eq_support {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    InfoTheory.binaryEntropy p = binEntropy p := by
  have hq : 0 < 1 - p := by linarith
  have hp_not_le : ¬ p ≤ 0 := not_le.mpr hp0
  have hq_not_le : ¬ (1 - p) ≤ 0 := not_le.mpr hq
  unfold InfoTheory.binaryEntropy InfoTheory.negPLogP binEntropy
  rw [ite_eq_right hp_not_le, ite_eq_right hq_not_le]
  change -p * log2 p + -(1 - p) * log2 (1 - p) = -(p * log2 p + (1 - p) * log2 (1 - p))
  ring

/-- Coincidence of Shannon capacity `1 - InfoTheory.binaryEntropy p` with `bscCapacity p`. -/
lemma capacity_eq_support {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    1 - InfoTheory.binaryEntropy p = bscCapacity p := by
  rw [binaryEntropy_eq_support hp0 hp1, bscCapacity]

/-- **Main Theorem (Exact Fixed-Length Feedback Reliability Function).**
For every `0 < p < 1/2` and `0 < R < 1 - InfoTheory.binaryEntropy p`, the frozen
operational reliability function `bscFeedbackReliability p R` equals the straight-line /
sphere-packing lower envelope `tangentBound p R`. -/
theorem bscFeedbackReliability_eq_tangentBound {p R : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 < R) (hRC : R < 1 - InfoTheory.binaryEntropy p) :
    bscFeedbackReliability p R = tangentBound p R := by
  have hRC' : R < bscCapacity p := by
    rwa [← capacity_eq_support hp0 (by linarith)]
  have hop := bsc_feedback_operational hp0 hp1 hR0 hRC'
  have hset :
      { E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
          bscFeedbackMinError p n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) ≤
            (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) } =
      { E : ℝ | ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
          minAvgErrorProb p n (msgCount n R) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) } := by
    ext E
    simp only [Set.mem_ofPred_eq, Filter.eventually_atTop, bscFeedbackMinError_eq_support, msgCount]
  unfold bscFeedbackReliability
  rw [hset]
  exact hop.csSup_eq

/-- **Exact Limit of Finite-Blocklength Exponents.**
For every `0 < p < 1/2` and `0 < R < 1 - InfoTheory.binaryEntropy p`, the normalized
finite-blocklength exponent converges to `bscFeedbackReliability p R = tangentBound p R`. -/
theorem bscFeedbackMinError_tendsto {p R : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 < R) (hRC : R < 1 - InfoTheory.binaryEntropy p) :
    Filter.Tendsto
      (fun n : ℕ =>
        -(InfoTheory.log2 (bscFeedbackMinError p n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))))) /
          (n : ℝ))
      Filter.atTop (nhds (bscFeedbackReliability p R)) := by
  have hRC' : R < bscCapacity p := by
    rwa [← capacity_eq_support hp0 (by linarith)]
  rw [bscFeedbackReliability_eq_tangentBound hp0 hp1 hR0 hRC]
  have h := exact_bsc_feedback_reliability hp0 hp1 hR0 hRC'
  simpa only [bscFeedbackMinError_eq_support, msgCount, InfoTheory.log2,
    InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport.log2] using h

/-- **Piecewise Straight-Line / Sphere-Packing Formula.**
For every `0 < p < 1/2`, there exists a unique `a_* > 1` (in fact `3 < a_*`) solving
`B_func p a_* = zeroRateExp p`, and for every `0 < R < 1 - InfoTheory.binaryEntropy p`,
`bscFeedbackReliability p R` equals the straight line `zeroRateExp p - (a_* - 1) * R` on
`(0, RParam p a_*]` and the sphere-packing exponent `spherePackingExp p R` on
`(RParam p a_*, 1 - InfoTheory.binaryEntropy p)`. -/
theorem bscFeedbackReliability_eq_piecewise {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    ∃! aStar : ℝ, 1 < aStar ∧ B_func p aStar = zeroRateExp p ∧
      3 < aStar ∧
      ∀ R : ℝ, 0 < R → R < 1 - InfoTheory.binaryEntropy p →
        bscFeedbackReliability p R =
          if R ≤ RParam p aStar then zeroRateExp p - (aStar - 1) * R
          else spherePackingExp p R := by
  obtain ⟨aStar, haStar3, haStarEq⟩ := exists_unique_aStar hp0 hp1
  obtain ⟨aStar', ⟨ha1', heq'⟩, huniq⟩ := existsUnique_aStar hp0 hp1
  have ha_eq : aStar = aStar' := huniq aStar ⟨by linarith, haStarEq⟩
  refine ⟨aStar, ⟨by linarith, haStarEq, haStar3, ?_⟩, ?_⟩
  · intro R hR0 hRC
    have hRC' : R < bscCapacity p := by
      rwa [← capacity_eq_support hp0 (by linarith)]
    rw [bscFeedbackReliability_eq_tangentBound hp0 hp1 hR0 hRC]
    exact tangentBound_eq_piecewise hp0 hp1 hR0 hRC' (by linarith) haStarEq
  · rintro b ⟨hb1, hbeq, _, _⟩
    have hb_eq : b = aStar' := huniq b ⟨hb1, hbeq⟩
    exact hb_eq.trans ha_eq.symm

/-- **Dual Supremum Characterization.**
For every `0 < p < 1/2` and `0 < R < 1 - InfoTheory.binaryEntropy p`,
`bscFeedbackReliability p R = sup_{a ≥ 1} (min(E₀(p), B(a)) - (a - 1) R)`. -/
theorem bscFeedbackReliability_eq_dual {p R : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 < R) (hRC : R < 1 - InfoTheory.binaryEntropy p) :
    bscFeedbackReliability p R =
      sSup { v : ℝ | ∃ a : ℝ, 1 ≤ a ∧
        v = min (zeroRateExp p) (B_func p a) - (a - 1) * R } := by
  have hRC' : R < bscCapacity p := by
    rwa [← capacity_eq_support hp0 (by linarith)]
  rw [bscFeedbackReliability_eq_tangentBound hp0 hp1 hR0 hRC]
  exact tangentBound_eq_dual hp0 hp1 hR0 hRC'

/-- **Exact Two-Use Three-Message Optimum.**
At `p = 1/9`, `n = 2`, `M = 3`, the exact minimum average error probability over all
causal feedback codes is `43 / 243`, strictly below `(1 / 2) * 2 ^ (-2 * E₀(1/9)) = 2 / 9`. -/
theorem bscFeedbackMinError_n2_eq :
    bscFeedbackMinError (1 / 9 : ℝ) 2 3 = 43 / 243 ∧
      bscFeedbackMinError (1 / 9 : ℝ) 2 3 <
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 : ℝ) * zeroRateExp (1 / 9 : ℝ)) := by
  rw [bscFeedbackMinError_eq_support, minAvgErrorProb_n2, burnashev_n2_rhs]
  norm_num

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let prefixes := #[
    `InfoTheory.PaperProofs.BscFeedbackExactReliability,
    `InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport
  ]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  for (name, info) in env.constants.toList do
    if prefixes.any (·.isPrefixOf name) && (info matches .thmInfo _) then
      let axioms ← Lean.collectAxioms name
      let extra := axioms.filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "The BSC feedback exact reliability axiom guard found no theorems."
  logInfo m!"BSC feedback exact reliability axiom guard passed for {checked} theorems."

end InfoTheory.PaperProofs.BscFeedbackExactReliability
