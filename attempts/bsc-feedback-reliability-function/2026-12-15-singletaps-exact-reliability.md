---
problem: bsc-feedback-reliability-function
date: 2026-12-15
attempter: singletaps
model: gemini-and-codex
type: full-solution-claim
status: unverified
---

## Summary

We provide a complete, machine-checked Lean 4 proof of the exact fixed-length noiseless-feedback
reliability function $E_f(p, R)$ of the binary symmetric channel $\mathrm{BSC}(p)$ for every
crossover probability $0 < p < 1/2$ and every positive rate $0 < R < C(p) = 1 - h_2(p)$,
proved directly against the frozen operational definitions in
`InfoTheory.Problems.BscFeedbackReliabilityFunction`:

$$
E_f(p, R)
= \lim_{n \to \infty} \frac{-\log_2 P_{e,f}^*\!\left(p, n, \lceil 2^{nR}\rceil\right)}{n}
= \inf_{R/C(p) \le t \le 1} \bigl((1-t) E_0(p) + t\, S(R/t, p)\bigr)
= \sup_{a \ge 1} \bigl(\min(E_0(p), B(a)) - (a-1)R\bigr).
$$

Here $E_0(p) = -\log_2\!\left(p^{1/3}(1-p)^{2/3} + p^{2/3}(1-p)^{1/3}\right)$ is the zero-rate
feedback exponent, $S(r, p) = D_2(h_2^{-1}(1-r) \Vert p)$ is the sphere-packing exponent (using
the left branch $h_2^{-1} : [0, 1] \to [0, 1/2]$), and
$B(a) = (\ln\cosh\kappa - a \ln\cosh(\kappa/a))/\ln 2$ with $\kappa = \frac{1}{2}\ln\frac{1-p}{p}$.
In particular, the Berlekamp–Zigangirov straight-line / sphere-packing upper bound is tight
throughout the entire low-rate regime $0 < R < R_{\mathrm{tan}}(p)$, with a single unique
tangency parameter $a_* > 3$ (unique over all $a > 1$) solving $B(a_*) = E_0(p)$, where
$E_f(p, R) = E_0(p) - (a_* - 1)R$ for $R \le R(a_*)$ and $E_f(p, R) = S(R, p)$ for
$R(a_*) < R < C(p)$.

In addition, we strengthen the finite-blocklength two-use three-message example at $p = 1/9$
(previously recorded on this problem page as an upper bound $\le 43/243 < 2/9$ on 2026-12-03)
to the exact optimum $P_{e,f}^*(1/9, 2, 3) = 43/243 < 54/243 = \frac{1}{2}\cdot 2^{-2 E_0(1/9)}$,
matching every causal feedback encoder and decoder.

## Scope and Relationship to the Frozen `Statement`

- **Settled in Lean 4:** The mathematical open problem posed in the catalog — exact
  determination of the frozen `bscFeedbackReliability p R` across the entire positive-rate
  interior $0 < R < 1 - h_2(p)$ for all $0 < p < 1/2$, together with exact convergence of the
  finite-blocklength exponent and exact piecewise/dual characterizations — is proved in
  `lean/InfoTheory/PaperProofs/BscFeedbackExactReliability.lean` (with supporting modules in
  `lean/InfoTheory/PaperProofs/BscFeedbackExactReliabilitySupport/`).
- **Not proved in this PR:** The frozen `InfoTheory.Problems.BscFeedbackReliabilityFunction.Statement`
  is a separate single-tape `TuringMachine` computability proxy for rational threshold queries.
  Although the exact closed-form formula proved here reduces $E_f(p, R)$ to an elementary smooth
  convex/concave 1D optimization problem, encoding an explicit halting single-tape `TuringMachine`
  is not formalized here. Accordingly, this PR leaves `lean/InfoTheory/Problems/` and
  `lean/STATEMENT_LOCK.json` untouched and places the proof under `lean/InfoTheory/PaperProofs/`.

## Main Formalized Theorems

All theorems below live in `InfoTheory.PaperProofs.BscFeedbackExactReliability` and operate
directly on the frozen definitions `bscFeedbackMinError`, `bscFeedbackReliability`, and
`InfoTheory.binaryEntropy` (with zero `sorry` and only the standard Lean axioms
`[propext, Classical.choice, Quot.sound]`):

1. **`bscFeedbackMinError_eq_support`**: exact equality between `bscFeedbackMinError p n M` and
   the support module's `minAvgErrorProb p n M` for all `p : ℝ` and `n M : ℕ`.
2. **`bscFeedbackReliability_eq_tangentBound`**: for all `0 < p < 1/2` and
   `0 < R < 1 - InfoTheory.binaryEntropy p`,
   `bscFeedbackReliability p R = tangentBound p R`.
3. **`bscFeedbackMinError_tendsto`**: exact limit existence and convergence
   `-(InfoTheory.log2 (bscFeedbackMinError p n ⌈2^(nR)⌉₊)) / n → bscFeedbackReliability p R`.
4. **`bscFeedbackReliability_eq_piecewise`**: existence and uniqueness (`∃!`) of `a_* > 1`
   (satisfying `3 < a_*` and `B_func p a_* = zeroRateExp p`) such that
   `bscFeedbackReliability p R = if R ≤ RParam p a_* then zeroRateExp p - (a_* - 1) * R else spherePackingExp p R`
   for all `0 < R < 1 - InfoTheory.binaryEntropy p`.
5. **`bscFeedbackReliability_eq_dual`**: dual supremum identity
   `bscFeedbackReliability p R = sSup { v | ∃ a ≥ 1, v = min (zeroRateExp p) (B_func p a) - (a - 1) * R }`.
6. **`bscFeedbackMinError_n2_eq`**: exact two-use three-message optimum
   `bscFeedbackMinError (1 / 9) 2 3 = 43 / 243` and strict inequality
   `bscFeedbackMinError (1 / 9) 2 3 < (1 / 2) * 2 ^ (-2 * zeroRateExp (1 / 9))`.

## Proof Architecture

The proof is organized across nine self-contained support modules under
`lean/InfoTheory/PaperProofs/BscFeedbackExactReliabilitySupport/`:

- **Converse (`ThreeMessage.lean`, `Converse.lean`):**
  1. For three messages with arbitrary initial scores, greedy isolation of a current leader
     minimizes the average error over all causal feedback encoders, yielding an explicit positive
     finite-length prefactor at exponent $E_0(p)$ (and exact DP evaluation for $n=2, M=3$).
  2. Combining the three-message finite-blocklength lower bound after an adaptive prefix of
     length $k$ with a volume/list-size reduction over the remaining $n-k$ uses yields the
     asymptotic straight-line / sphere-packing upper bound $E_f(p, R) \le \mathrm{tangentBound}(p, R)$.
- **Achievability (`HybridPotential.lean`, `Achievability.lean`):**
  1. The key technical ingredient is a **hybrid Bregman potential** over the ordered message
     scores $(x_{(1)} \ge x_{(2)} \ge \cdots \ge x_{(M)})$ that interpolates smoothly between
     a linear-tail exponential weight (controlling high-rate sphere-packing mass) and a
     three-message / order-statistic potential (controlling the leading contenders at slope
     $a_* - 1$ near the zero-rate regime).
  2. At every channel use, a causal adaptive bit assignment chosen by sorting current scores
     controls the one-step conditional expectation of the hybrid potential uniformly over both
     channel outcomes, yielding a finite-blocklength upper bound on $P_{e,f}^*(p, n, M)$ whose
     asymptotic exponent matches $\sup_{a \ge 1}(\min(E_0(p), B(a)) - (a-1)R) = \mathrm{tangentBound}(p, R)$
     at every positive rate $0 < R < C(p)$.
- **Analytics & Duality (`Analytics.lean`, `Duality.lean`):**
  Proves monotonicity and strict inversion of $h_2$, uniqueness of the tangency parameter
  $a_* > 3$ over all $a > 1$, continuity across the transition rate $R(a_*)$, and exact primal–dual
  equality between the straight-line lower envelope and the dual supremum over $a \ge 1$.

## Standalone Archive & Attribution

- Standalone Lean 4 repository (MIT License): [singletaps/bsc-feedback-reliability](https://github.com/singletaps/bsc-feedback-reliability) (`v1.0.1`)
- Archival snapshot (Zenodo): [10.5281/zenodo.25222511](https://doi.org/10.5281/zenodo.25222511)
- Human supervision, problem selection, verification, and submission by `singletaps`;
  mathematical proof discovery, Lean 4 formalization, and independent cross-audit were
  conducted collaboratively with AI reasoning assistants (Gemini and GPT/Codex).
- Note on prior work: the $n=2, M=3, p=1/9$ counterexample to Burnashev's uniform $1/2$ prefactor
  was previously recorded on this problem page (2026-12-03); our contribution on that point is
  strengthening the upper bound to the exact optimum $43/243$ over all causal codes, while the
  primary new result is the exact positive-rate reliability curve $E_f(p, R)$ for all $0 < R < C(p)$.
- Licensing: the Lean 4 code in this contribution is adapted from our MIT-licensed standalone
  repository and contributed under Apache-2.0 (MIT-compatible), and this write-up is contributed
  under CC-BY-4.0, in accordance with `LICENSING.md`.
