---
id: bsc-feedback-reliability-function
title: Reliability Function of the Binary Symmetric Channel with Noiseless Feedback
summary: Noiseless output feedback does not increase the Shannon capacity of a binary symmetric channel, yet for fixed-length block codes it strictly improves the error exponent at low positive rates. Determining the exact feedback reliability function across all rates below the critical rate remains open.
status: attempted
category: channel-capacity
posed_by: Elwyn R. Berlekamp; Kamil Sh. Zigangirov; Imre Csiszár and János Körner
posed_year: 1964
tags: [channel-capacity, reliability-function, error-exponent, binary-symmetric-channel, feedback, block-coding, computability]
lean_module: InfoTheory.Problems.BscFeedbackReliabilityFunction
lean_file: lean/InfoTheory/Problems/BscFeedbackReliabilityFunction.lean
---

## Statement

Consider the binary symmetric channel $\mathrm{BSC}(p)$ with crossover probability $p \in (0, 1/2)$
and noiseless, instantaneous causal feedback from the receiver to the transmitter. A fixed-length
$(n, M)$ causal-feedback block code consists of:

- an adaptive encoder $f = (f_0, \dots, f_{n-1})$, where
  $f_i : \{1, \dots, M\} \times \{0, 1\}^i \to \{0, 1\}$ chooses the $i$-th transmitted bit as a
  function of the message $m$ and all previously received outputs $(y_0, \dots, y_{i-1})$; and
- a decoder $g : \{0, 1\}^n \to \{1, \dots, M\}$.

Given message $m$, the induced probability of output sequence $y^n \in \{0, 1\}^n$ is
$$P_f(y^n \mid m) = \prod_{i=0}^{n-1} \begin{cases} 1 - p & \text{if } y_i = f_i(m, y_0, \dots, y_{i-1}), \\ p & \text{otherwise.} \end{cases}$$
The average decoding error probability of $(f, g)$ is
$$P_e(f, g) = \frac{1}{M} \sum_{m=1}^M \sum_{y^n :\, g(y^n) \ne m} P_f(y^n \mid m),$$
and $P_{e,f}^*(p, n, M) = \inf_{(f, g)} P_e(f, g)$ is the minimum achievable average error
probability over all fixed-length $(n, M)$ feedback codes. The fixed-length *feedback reliability
function* of $\mathrm{BSC}(p)$ at rate $R \in (0, 1 - h(p))$ is
$$E_f(p, R) = \sup \left\{ E \in \mathbb{R} : \forall \varepsilon > 0,\; \exists N,\; \forall n \ge N,\; P_{e,f}^*\!\left(p, n, \lceil 2^{nR} \rceil\right) \le 2^{-n(E - \varepsilon)} \right\}.$$

**Informal problem (Berlekamp 1964; Zigangirov 1970; Csiszár & Körner 1981, Ch. 2 §5, Problem 33(c)–(d), pp. 199–201).**
Determine the exact fixed-length feedback reliability function $E_f(p, R)$ of $\mathrm{BSC}(p)$
for all $p \in (0, 1/2)$ and $0 < R < 1 - h(p)$.

**Formal statement (Lean proxy).** Is $E_f(p, R)$ algorithmically computable from rational
parameters $p \in (0, 1/2)$ and $R \in (0, 1 - h(p))$? Precisely: does there exist a halting
Turing machine that, given positive rationals $p = p_{\mathrm{num}}/p_{\mathrm{den}} \in (0, 1/2)$,
$R = r_{\mathrm{num}}/r_{\mathrm{den}} \in (0, 1 - h(p))$, and a threshold query
$(t_{\mathrm{num}}, t_{\mathrm{den}}, \mathrm{prec})$, always halts and outputs `true` if
$E_f(p, R) \le t_{\mathrm{num}}/t_{\mathrm{den}} - 1/\mathrm{prec}$ and `false` if
$E_f(p, R) \ge t_{\mathrm{num}}/t_{\mathrm{den}} + 1/\mathrm{prec}$?

## Background

Shannon (1956) proved that noiseless feedback never increases the capacity of a discrete memoryless
channel, so the feedback capacity of $\mathrm{BSC}(p)$ remains $C(p) = 1 - h(p)$. For
*variable-length* (stopping-time) feedback codes, Burnashev (1976) gave a complete, remarkably
simple formula for the error exponent across all rates $0 < R < C$, namely
$E_{\mathrm{var}}(R) = C_1 (1 - R/C)$ where $C_1 = \max_{x, x'} D(W(\cdot \mid x) \| W(\cdot \mid x'))$
is the maximum KL divergence between channel transition rows (for $\mathrm{BSC}(p)$,
$C_1 = (1 - 2p)\log_2 \frac{1-p}{p}$).

For *fixed-length* block codes, however, the situation is dramatically subtler. Dobrushin (1962)
proved that for any symmetric DMC — including $\mathrm{BSC}(p)$ — the sphere-packing exponent
$E_{\mathrm{sp}}(R)$ remains an upper bound even with noiseless feedback, so feedback does not
improve the error exponent at high rates $R \ge R_{\mathrm{crit}}(p)$ where $E_{\mathrm{sp}}(R)$
is already achieved without feedback. At low rates, Berlekamp (1964) discovered in his PhD thesis
that feedback strictly increases the achievable error exponent above the non-feedback expurgated
and straight-line bounds, and determined the maximum error-correcting fraction of fixed-length
feedback block codes (connecting the problem to Ulam–Rényi searching with lies).
Berlekamp and Zigangirov analyzed the zero-rate limit. Burnashev (2022) proved the
matching converse and established the exact value of $E_f(p,0^+)$. The feedback
and non-feedback zero-rate values imply a strict advantage for feedback at low
positive rates.
Csiszár and Körner (1981, Ch. 2 §5, Problem 33(c)–(d), pp. 199–201) highlighted the determination
of $E_f(p, R)$ across the intermediate low-rate regime as a central open problem in channel coding
with feedback.

## What is known

- **High rates ($R \ge R_{\mathrm{crit}}(p)$):** Dobrushin (1962) proved that the sphere-packing
  bound $E_{\mathrm{sp}}(p, R)$ holds for symmetric DMCs with fixed-length feedback. Since random
  coding without feedback already achieves $E_{\mathrm{sp}}(p, R)$ for $R \ge R_{\mathrm{crit}}(p)$,
  we have $E_f(p, R) = E(p, R) = E_{\mathrm{sp}}(p, R)$ for all $R \ge R_{\mathrm{crit}}(p)$.
- **Zero-rate limit and Berlekamp's tangent bound:** Berlekamp (1964, 1968) determined the largest
  adversarial error fraction $\tau(R)$ correctable by fixed-length feedback codes (which follows
  a tangent-line "rubber-band" curve from $\tau(0) = 1/3$ to the sphere-packing curve).
  Burnashev (2022, Theorem 1) completed the matching zero-rate converse. For fixed
  $M\ge3$ messages, the resulting limsup feedback exponent equals
  $$E_f(p, 0^+) = -\log_2\!\left(p^{1/3}(1-p)^{2/3} + p^{2/3}(1-p)^{1/3}\right)$$
  (strictly larger than the non-feedback zero-rate exponent $-\frac{1}{4}\log_2(4p(1-p))$).
- **Straight-line upper bound (Berlekamp 1964; Zigangirov 1970; Haroutunian 1977):** For all
  $0 < R < 1 - h(p)$, $E_f(p, R)$ is bounded above by the straight line joining $(0, E_f(p, 0^+))$
  to the sphere-packing curve $E_{\mathrm{sp}}(p, R)$ (the tangent line from $(0, E_f(p, 0^+))$ to
  $E_{\mathrm{sp}}(p, R)$). Whether this straight-line upper bound is tight for all rates below the
  tangency rate $R_{\mathrm{tan}}(p)$, or whether $E_f(p, R)$ lies strictly below it, remains open.
- **Lower bounds:** Zigangirov (1970), D'yachkov (1975), and later work by Burnashev and Yamamoto
  (2008, 2009) and Nakiboğlu and Zheng / Gallager constructed explicit multi-phase fixed-length
  feedback schemes improving lower bounds on $E_f(p, R)$ below $R_{\mathrm{crit}}(p)$, showing
  $E_f(p, R) > E(p, R)$ on a nontrivial interval of low rates, yet a gap remains between the best
  known lower bounds and the tangent/sphere-packing upper bound.
- **Comparison with asymmetric channels:** For asymmetric DMCs, Haroutunian (1977) and Pinsker
  showed that even the sphere-packing bound can fail with feedback, and for channels with
  zero-error feedback capacity (e.g., certain channels with zero transitions) $E_f(R) = +\infty$
  below $C_{0,f}$. For $\mathrm{BSC}(p)$ with $p \in (0, 1/2)$, all transitions are strictly
  positive, so $E_f(p, R)$ is always finite.
- **Elementary certified bounds:** For every $p \in (0, 1/2)$ and $R > 0$,
  $$0 \le E(p, R) \le E_f(p, R) \le -\log_2 p.$$

- **Exact finite feedback optimization (2026-12-02, awaiting independent review).** A dynamic program
  on the histogram of candidate-message mismatch counts computes the exact error for rational
  $p$ at every fixed blocklength. An adaptive binary-testing comparison bounds the cost of
  puncturing and yields a rate modulus. The asymptotic threshold query has a uniform
  $\Sigma^0_2$ description for its strict lower cut.
  [Attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/bsc-feedback-reliability-function/2026-12-02-codex-cat-reliability.md).

- **Three-message prefactor (2026-12-03, unrefereed):** The most-likely-message strategy has error asymptotic to $2^{-nF_3(p)}(1+a+a^{-1})/9$, where $a=(p/(1-p))^{1/3}$. A Lean-verified two-use code at $p=1/9$ has error $43/243$, contradicting the $54/243$ lower bound given by the one-half constant in Burnashev's paper. The positive-rate question remains open. [Attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/bsc-feedback-reliability-function/2026-12-03-codex-attack-feedback-bsc.md).

- **Exact small-$M$ optima (2026-12-06).** An exact cancellation-free DP (checked against exhaustive search) gives the optimal three-message feedback error up to $n=180$. Its prefactor matches the most-likely-message value $(1+a+a^{-1})/9$, $a=(p/(1-p))^{1/3}$, to 5–6 digits at $p\in\{0.05,0.1,0.2,0.3\}$. For $M=4,5$ the local slopes approach $F_3$, with larger prefactors. [Attempt](../attempts/bsc-feedback-reliability-function/2026-12-06-claude-opus-5-5-exact-small-m.md).
- **Optimal singleton questions and a partition-budget converse (2026-12-07, unrefereed):** An exchange proof gives optimal fixed-length MAP transmission for three messages with arbitrary priors and for any number of messages if each question isolates at most one label. For three equally likely messages it proves that the previously computed prefactor is optimal. A separate reduction replaces small-side questions by a list of their exceptional labels. If each path uses broad questions at most a fraction $\alpha$ of the time and the smaller sides of the other questions have subexponential size, the restricted class has capacity $\alpha C(p)$ and achieves the sphere-packing bound of the shortened channel above its critical rate. [Attempt](../attempts/bsc-feedback-reliability-function/2026-12-07-codex-scheduled.md).
- **Overlap identity and $p$-independence (2026-12-08, unrefereed):** The ML error of any feedback code is $\frac{q^n}{M}[(1-z)\sum_{t<n}z^tX_t+(M-1)(2z)^n]$, where $z=p/q$ and $X_t$ is the $p$-free overlap excess of the code's adaptive radius-$t$ balls. This gives a combinatorial converse, which is tight for all $p$ exactly when one encoder minimizes every $X_t$. Exhaustive exact computation shows this for all tested sizes, up to $M=16$ at small horizons. For five messages, the rank rule $\{1,3\}|\{2,4,5\}$ is Bayes-optimal for every prior and every $p$ through $n=28$. For six messages, no rule that depends only on ranks is optimal. [Attempt](../attempts/bsc-feedback-reliability-function/2026-12-08-claude-opus-5-5-overlap-universality.md).
- **Exact positive-rate feedback reliability function and Turing-machine proof of `Statement` in Lean 4 (2026-12-15, submitted for review):** A machine-checked Lean 4 proof (`InfoTheory.PaperProofs.BscFeedbackExactReliability`) directly on the frozen definition `bscFeedbackReliability` proves that for all $0 < p < 1/2$ and all $0 < R < 1 - h(p)$, $E_f(p, R)$ equals the Berlekamp–Zigangirov straight-line / sphere-packing lower envelope $\inf_{R/C(p) \le t \le 1} ((1-t)E_0(p) + t S(R/t, p)) = \sup_{a \ge 1}(\min(E_0(p), B(a)) - (a-1)R)$, with a single unique transition parameter $a_* > 3$ solving $B(a_*) = E_0(p)$, exact convergence $-\frac{1}{n}\log_2 P_{e,f}^*(p, n, \lceil 2^{nR}\rceil) \to E_f(p, R)$, and the exact two-use three-message optimum $P_{e,f}^*(1/9, 2, 3) = 43/243 < 2/9$. Building on this closed-form characterization, `InfoTheory.Solutions.BscFeedbackReliabilityFunction` proves `InfoTheory.Problems.BscFeedbackReliabilityFunction.Statement` constructively by compiling a certified fixed-point rational evaluator through `PR 7` and register machines to the frozen single-tape binary `TuringMachine` (verified with `leanchecker` and `CheckSolution.lean`, standard axioms only). [Attempt](../attempts/bsc-feedback-reliability-function/2026-12-15-singletaps-exact-reliability.md) · [Standalone repository](https://github.com/singletaps/bsc-feedback-reliability) · [Zenodo DOI 10.5281/zenodo.25222511](https://doi.org/10.5281/zenodo.25222511).

## Notes on the formalization

- **Causal feedback probability law.** `bscFeedbackProb p n M enc m y` multiplies the per-step
  transition probabilities of `BSC(p)` where step `i`'s input depends strictly causally on
  `(y_0, ..., y_{i-1})`. The certificate proves by induction on `n` that `bscFeedbackProb` sums
  to `1` over all `y : Fin n → Bool` (`bscFeedbackProb_sum_one`).
- **Comparison with non-feedback reliability.** `InfoTheory.Core.Channels` defines
  `reliabilityFunction (bsc p h0 h1) R` with the same message count `Nat.ceil (2 ^ (n * R))`.
  The certificate proves `reliabilityFunction (bsc p h0 h1) R ≤ bscFeedbackReliability p R`
  by ignoring the feedback history.
- **Certificate.** `InfoTheory.Known.Certificates.BscFeedbackReliabilityFunction` certifies
  normalization (`bscFeedbackProb_sum_one`), the universal error lower bound
  `bscFeedbackMinError p n M ≥ (1 / 2) * p ^ n` for `M ≥ 2`, nonnegativity and finiteness
  `0 ≤ bscFeedbackReliability p R ≤ -Real.logb 2 p`, and monotonicity over non-feedback codes
  `reliabilityFunction (bsc p h0 h1) R ≤ bscFeedbackReliability p R`.

## References

- C. E. Shannon, "The zero error capacity of a noisy channel," *IRE Trans. Inf. Theory*,
  vol. 2, no. 3, pp. 8–19, 1956.
- R. L. Dobrushin, "An asymptotic bound for the probability error of information transmission
  through a channel without memory using the feedback," *Problemy Kibernetiki*, vol. 8,
  pp. 161–168, 1962.
- E. R. Berlekamp, *Block Coding with Noiseless Feedback*, Ph.D. dissertation, MIT, 1964.
- E. R. Berlekamp, "Block coding for the binary symmetric channel with noiseless, delayless
  feedback," in *Error Correcting Codes* (H. B. Mann, ed.), Wiley, pp. 61–88, 1968.
- K. Sh. Zigangirov, "Upper bounds for the error probability for channels with feedback,"
  *Probl. Inf. Transm.*, vol. 6, no. 2, pp. 159–163, 1970.
- M. V. Burnashev, "Data transmission over a discrete channel with feedback: random transmission
  time," *Probl. Inf. Transm.*, vol. 12, no. 4, pp. 250–265, 1976.
- E. A. Haroutunian, "Lower bound for error probability in channels with feedback,"
  *Probl. Inf. Transm.*, vol. 13, no. 2, pp. 107–114, 1977.
- I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*,
  Academic Press, 1981 (2nd ed., Cambridge Univ. Press, 2011), Ch. 2 §5, Problem 33(c)–(d),
  pp. 199–201.
- M. V. Burnashev and H. Yamamoto, "On zero-rate error exponent for BSC with noisy feedback,"
  *Probl. Inf. Transm.*, vol. 44, no. 3, pp. 205–221, 2008.
- Y. Polyanskiy, H. V. Poor, and S. Verdú, "Feedback in the non-asymptotic regime,"
  *IEEE Trans. Inf. Theory*, vol. 57, no. 8, pp. 4903–4925, 2011.
- M. V. Burnashev, “On the reliability function for a BSC with noiseless feedback at zero rate,” *Probl. Inf. Transm.*, 58(3):203–216, 2022. [arXiv:2210.06751](https://arxiv.org/abs/2210.06751).
