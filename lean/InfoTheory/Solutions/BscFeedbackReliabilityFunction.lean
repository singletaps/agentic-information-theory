import InfoTheory.Problems.BscFeedbackReliabilityFunction
import InfoTheory.Solutions.BscFeedbackReliabilityFunctionSupport.RationalApprox

/-!
# Solution to `bsc-feedback-reliability-function`

Proves `InfoTheory.Problems.BscFeedbackReliabilityFunction.Statement`: there exists a
deterministic single-tape binary `TuringMachine` that halts on every valid rational threshold
query `(pNum, pDen, rNum, rDen, tNum, tDen, prec)` for `BSC(p)` with noiseless causal feedback
and answers `bscFeedbackReliability p R ≶ tNum / tDen` within promise gap `1 / prec`.

Proof pipeline:
1. `InfoTheory.PaperProofs.BscFeedbackExactReliability`: exact closed-form characterization
   `bscFeedbackReliability p R = tangentBound p R = sup_{a ≥ 1} (min(E₀(p), B(p, a)) - (a - 1) R)`.
2. `RationalApprox`: truncates the dual supremum to `a ∈ [1, 1 + pDen * rDen]`, proves global
   1-Lipschitzness in `a`, and defines a pure-`ℕ` fixed-point evaluator `decideQueryNat` with
   certified error `≤ 1 / (2 * prec) < 1 / prec` together with `PR 7 decideQueryNat`.
3. `PrimrecToReg`: compiles every Kleene primitive recursive function `PR m f` to a composable
   register-machine block `RegBlock`, yielding a halting `RegProg K` (`7 ≤ K`).
4. `RegToTM`: compiles every `RegProg K` (`7 ≤ K`) to the frozen single-tape binary
   `TuringMachine` operating on `encodeQuery pNum pDen rNum rDen tNum tDen prec`.
-/

namespace InfoTheory.Solutions.BscFeedbackReliabilityFunction

open InfoTheory.Problems.BscFeedbackReliabilityFunction
open InfoTheory.Solutions.BscFeedbackReliabilityFunctionSupport

/-- Complete proof of the frozen single-tape Turing-machine computability statement for the
    fixed-length noiseless-feedback reliability function of `BSC(p)`. -/
theorem proof : InfoTheory.Problems.BscFeedbackReliabilityFunction.Statement := by
  obtain ⟨M, hM⟩ := pr7_to_turingMachine pr_decideQueryNat
  refine ⟨M, fun pNum pDen rNum rDen tNum tDen prec hpN hp2 hrN hrD htD hpr hRC => ?_⟩
  have hout := hM pNum pDen rNum rDen tNum tDen prec
  have hspec := decideQueryNat_spec (tNum := tNum) hpN hp2 hrN hrD htD hpr hRC
  change tmOutputs M (encodeQuery pNum pDen rNum rDen tNum tDen prec)
    (decide (decideQueryNat pNum pDen rNum rDen tNum tDen prec ≠ 0)) at hout
  refine ⟨⟨decide (decideQueryNat pNum pDen rNum rDen tNum tDen prec ≠ 0), hout⟩, ?_, ?_⟩
  · intro hle
    have h1 := hspec.1 hle
    simpa [h1] using hout
  · intro hge
    have h0 := hspec.2 hge
    simpa [h0] using hout

end InfoTheory.Solutions.BscFeedbackReliabilityFunction
