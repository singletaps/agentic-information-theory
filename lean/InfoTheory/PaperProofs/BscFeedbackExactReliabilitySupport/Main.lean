import InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport.Achievability
import InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport.Converse
import InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport.Counterexample
import InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport.Duality

/-!
# Fixed-length BSC reliability with noiseless feedback

`G4-BSC`, equations (1)–(2). The block length is fixed and the prior is uniform. The
decoder returns one message. Rates and exponents are measured in bits per channel use.

* `exact_bsc_feedback_reliability` proves convergence on $0<R<C(p)$.
* `exact_bsc_feedback_reliability_piecewise` gives a single transition for each $p$.
* `tangentBound_eq_dual` identifies the dual supremum.
* `bsc_feedback_liminf` restates the original question.
* `bsc_feedback_operational` gives the greatest exponent in an eventual probability bound.

For the zero-rate background see [Burnashev](https://arxiv.org/abs/2210.06751).
-/

namespace InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport

/-- **Main Theorem (Exact BSC Feedback Reliability Function, equation (1) of G4-BSC).**
For all `0 < p < 1/2` and `0 < R < C(p)`,
`-(log2 (minAvgErrorProb p n (msgCount n R))) / n → tangentBound p R` as `n → ∞`. -/
theorem exact_bsc_feedback_reliability {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 < R) (hRC : R < bscCapacity p) :
    Filter.Tendsto
      (fun n : ℕ => -(log2 (minAvgErrorProb p n (msgCount n R))) / (n : ℝ))
      Filter.atTop (nhds (tangentBound p R)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hup := bsc_feedback_converse hp0 hp1 hR0 hRC (half_pos hε)
  have hlo := bsc_feedback_achievability hp0 hp1 hR0 hRC (half_pos hε)
  have hboth := hup.and hlo
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hboth
  refine ⟨N, fun n hn => ?_⟩
  rcases hN n hn with ⟨h1, h2⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Piecewise Tangent-Line Characterization (Equation (2) of G4-BSC).**
There exists `a_* > 3` with `B(a_*) = E₀(p)` such that for every `0 < R < C(p)`,
the exact feedback reliability function equals `E₀(p) - (a_* - 1) R` for `R ≤ R(a_*)`
and `S(R, p)` for `R(a_*) < R < C(p)`. -/
theorem exact_bsc_feedback_reliability_piecewise {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    ∃ aStar : ℝ, 3 < aStar ∧ B_func p aStar = zeroRateExp p ∧
      ∀ R : ℝ, 0 < R → R < bscCapacity p →
        Filter.Tendsto
          (fun n : ℕ => -(log2 (minAvgErrorProb p n (msgCount n R))) / (n : ℝ))
          Filter.atTop
          (nhds (if R ≤ RParam p aStar then zeroRateExp p - (aStar - 1) * R
                 else spherePackingExp p R)) := by
  obtain ⟨aStar, haStar3, haStarEq⟩ := exists_unique_aStar hp0 hp1
  refine ⟨aStar, haStar3, haStarEq, fun R hR0 hRC => ?_⟩
  rw [← tangentBound_eq_piecewise hp0 hp1 hR0 hRC (by linarith) haStarEq]
  exact exact_bsc_feedback_reliability hp0 hp1 hR0 hRC

/-- Original lower-limit formulation for the message count $\lceil 2^{nR}\rceil$. -/
theorem bsc_feedback_liminf {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 < R) (hRC : R < bscCapacity p) :
    Filter.liminf
      (fun n : ℕ => -(log2 (minAvgErrorProb p n ⌈(2 : ℝ) ^ ((n : ℝ) * R)⌉₊)) / (n : ℝ))
      Filter.atTop =
    sInf {v : ℝ | ∃ t ∈ Set.Icc (R / bscCapacity p) 1,
      v = (1 - t) * zeroRateExp p + t * spherePackingExp p (R / t)} :=
  (exact_bsc_feedback_reliability hp0 hp1 hR0 hRC).liminf_eq

/-- The same value is the largest $E$ for which every slack $\varepsilon>0$ gives
an eventual bound $P_e^*(n)\le 2^{-n(E-\varepsilon)}$. -/
theorem bsc_feedback_operational {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 < R) (hRC : R < bscCapacity p) :
    IsGreatest {E : ℝ | ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      minAvgErrorProb p n (msgCount n R) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε))}
      (tangentBound p R) := by
  constructor
  · intro ε hε
    filter_upwards [Filter.eventually_ge_atTop 1, bsc_feedback_achievability hp0 hp1 hR0 hRC hε]
      with n hn hl
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [le_div_iff₀ hn'] at hl
    by_contra! h
    have hd := log2_lt_log2 (Real.rpow_pos_of_pos (by norm_num) _) h
    rw [log2_two_rpow] at hd
    linarith
  · intro E hE
    by_contra! h
    let ε := (E - tangentBound p R) / 3
    have hε : 0 < ε := by unfold ε; linarith
    have hevent := (hE ε hε).and (bsc_feedback_converse hp0 hp1 hR0 hRC hε)
    obtain ⟨n, hn, hl, hu⟩ := ((Filter.eventually_ge_atTop 1).and hevent).exists
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hm : 2 ≤ msgCount n R := by
      have hpow : (1 : ℝ) < 2 ^ ((n : ℝ) * R) := Real.one_lt_rpow (by norm_num) (by positivity)
      exact Nat.lt_ceil.mpr (by simpa using hpow)
    have hd := log2_le_log2 (minAvgErrorProb_pos hm hp0 hp1) hl
    rw [log2_two_rpow] at hd
    have hlow : E - ε ≤ -log2 (minAvgErrorProb p n (msgCount n R)) / n := by
      rw [le_div_iff₀ hn']
      linarith
    dsimp [ε] at hlow hu
    linarith

end InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport
