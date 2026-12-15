import InfoTheory.PaperProofs.BscFeedbackExactReliability
import InfoTheory.Solutions.BscFeedbackReliabilityFunctionSupport.PrimrecToReg

/-!
# Fixed-Point Primitive Recursive Approximation of `bscFeedbackReliability p R`

This module defines a pure `ℕ` fixed-point evaluator `decideQueryNat` of the dual formula
`E_f(p, R) = sup_{a ≥ 1} (min(E₀(p), B(p, a)) - (a - 1) R)` from
`InfoTheory.PaperProofs.BscFeedbackExactReliability`, proves that `decideQueryNat` is
primitive recursive (`PR 7`), and proves its exact approximation guarantee within
`1 / (2 * prec) < 1 / prec` for every valid rational query `(pNum, pDen, rNum, rDen, tNum, tDen, prec)`.
-/

namespace InfoTheory.Solutions.BscFeedbackReliabilityFunctionSupport

open InfoTheory.Problems.BscFeedbackReliabilityFunction
open InfoTheory.PaperProofs.BscFeedbackExactReliability
open InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport

/-! ### 1. Elementary Real / Fixed-Point Helpers -/

lemma natDiv_bounds (A B : ℕ) (hB : 0 < B) :
    ((A / B : ℕ) : ℝ) ≤ (A : ℝ) / (B : ℝ) ∧
    (A : ℝ) / (B : ℝ) - ((A / B : ℕ) : ℝ) ≤ 1 := by
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hdm : (A : ℝ) = (B : ℝ) * ((A / B : ℕ) : ℝ) + ((A % B : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod A B).symm
  have hmod_lt : ((A % B : ℕ) : ℝ) < (B : ℝ) := Nat.cast_lt.mpr (Nat.mod_lt A hB)
  have hmod_nn : (0 : ℝ) ≤ ((A % B : ℕ) : ℝ) := Nat.cast_nonneg _
  constructor
  · rw [le_div_iff₀ hBpos]; linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hBpos]; linarith

lemma natDiv_abs_sub_le (A B : ℕ) (hB : 0 < B) :
    |((A / B : ℕ) : ℝ) - (A : ℝ) / (B : ℝ)| ≤ 1 := by
  obtain ⟨h1, h2⟩ := natDiv_bounds A B hB
  rw [abs_le]; constructor <;> linarith

lemma natSub_div_approx (A B D : ℕ) (hD : 0 < D) {exact err : ℝ}
    (hex : 0 ≤ exact) (h : |((A : ℝ) - (B : ℝ)) / (D : ℝ) - exact| ≤ err) :
    |((A - B : ℕ) : ℝ) / (D : ℝ) - exact| ≤ err := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  by_cases hle : B ≤ A
  · rwa [Nat.cast_sub hle]
  · have hsub0 : A - B = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_le hle)
    have hneg : ((A : ℝ) - (B : ℝ)) / (D : ℝ) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ (le_of_lt hDpos)
      have : (A : ℝ) < (B : ℝ) := Nat.cast_lt.mpr (Nat.lt_of_not_ge hle)
      linarith
    rw [hsub0, Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_of_nonneg hex]
    rw [abs_le] at h
    linarith

lemma abs_min_sub_min_le (x₁ y₁ x₂ y₂ : ℝ) :
    |min x₁ y₁ - min x₂ y₂| ≤ max |x₁ - x₂| |y₁ - y₂| := by
  rw [abs_le]
  have hx := abs_le.mp (le_max_left |x₁ - x₂| |y₁ - y₂|)
  have hy := abs_le.mp (le_max_right |x₁ - x₂| |y₁ - y₂|)
  constructor
  · have h1 : min x₂ y₂ - max |x₁ - x₂| |y₁ - y₂| ≤ x₁ := le_trans (sub_le_sub_right (min_le_left _ _) _) (by linarith)
    have h2 : min x₂ y₂ - max |x₁ - x₂| |y₁ - y₂| ≤ y₁ := le_trans (sub_le_sub_right (min_le_right _ _) _) (by linarith)
    linarith [le_min h1 h2]
  · have h1 : min x₁ y₁ - max |x₁ - x₂| |y₁ - y₂| ≤ x₂ := le_trans (sub_le_sub_right (min_le_left _ _) _) (by linarith)
    have h2 : min x₁ y₁ - max |x₁ - x₂| |y₁ - y₂| ≤ y₂ := le_trans (sub_le_sub_right (min_le_right _ _) _) (by linarith)
    linarith [le_min h1 h2]

lemma nat_lt_four_pow (n : ℕ) : n < 4 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
    rw [pow_succ]
    omega

/-! ### 2. Analytical Bounds for `ln`, `exp(-u)`, and `logCosh` -/

/-- Exact Taylor bound for `ln((1 + t) / (1 - t))` on `t ∈ [0, 1/3]` via MVT. -/
lemma log_one_add_div_one_sub_bounds (N : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 3) :
    0 ≤ Real.log ((1 + z) / (1 - z)) -
        2 * ∑ m ∈ Finset.range N, z ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ) ∧
    Real.log ((1 + z) / (1 - z)) -
        2 * ∑ m ∈ Finset.range N, z ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ) ≤
      1 / (9 : ℝ) ^ N := by
  let f : ℝ → ℝ := fun t =>
    Real.log ((1 + t) / (1 - t)) -
      2 * ∑ m ∈ Finset.range N, t ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ)
  have hf0 : f 0 = 0 := by
    simp [f]
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 3),
      HasDerivAt f (2 * t ^ (2 * N) / (1 - t ^ 2)) t := by
    intro t ht
    have h1pt : 0 < 1 + t := by linarith [ht.1]
    have h1mt : 0 < 1 - t := by linarith [ht.2]
    have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have hlog1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
      have h := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log (ne_of_gt h1pt)
      simpa [one_div] using h
    have hlog2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - t)) t := by
      have h := ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).log (ne_of_gt h1mt)
      convert h using 1; ring
    have hlog_eq : (fun x : ℝ => Real.log ((1 + x) / (1 - x))) =ᶠ[nhds t]
        (fun x : ℝ => Real.log (1 + x) - Real.log (1 - x)) := by
      filter_upwards [Ioo_mem_nhds (by linarith [ht.1] : -1 < t) (by linarith [ht.2] : t < 1)] with x hx
      rw [Real.log_div (by linarith [hx.1]) (by linarith [hx.2])]
    have hlog : HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 - x))) (2 / (1 - t ^ 2)) t := by
      have h := (hlog1.sub hlog2).congr_of_eventuallyEq hlog_eq
      convert h using 1
      field_simp [ne_of_gt h1pt, ne_of_gt h1mt, h1mt2]
      ring
    have hsum : HasDerivAt
        (fun x : ℝ => ∑ m ∈ Finset.range N, x ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ))
        (∑ m ∈ Finset.range N, t ^ (2 * m)) t := by
      have hterm : ∀ m ∈ Finset.range N,
          HasDerivAt (fun x : ℝ => x ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ)) (t ^ (2 * m)) t := by
        intro m _
        have hpos : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h := (hasDerivAt_pow (2 * m + 1) t).div_const ((2 * m + 1 : ℕ) : ℝ)
        convert h using 1
        simp only [Nat.add_sub_cancel]
        field_simp [hpos]
      exact HasDerivAt.fun_sum hterm
    have hgeom : (∑ m ∈ Finset.range N, t ^ (2 * m)) * (1 - t ^ 2) = 1 - t ^ (2 * N) := by
      have h1 : ∀ m, t ^ (2 * m) = (t ^ 2) ^ m := fun m => by rw [← pow_mul]
      simp_rw [h1]
      have h2 := mul_geom_sum (t ^ 2) N
      have h3 : (∑ m ∈ Finset.range N, (t ^ 2) ^ m) * (1 - t ^ 2) =
          -((t ^ 2 - 1) * ∑ m ∈ Finset.range N, (t ^ 2) ^ m) := by ring
      rw [h3, h2, ← pow_mul]; ring
    have hsum2 := hsum.const_mul 2
    convert hlog.sub hsum2 using 1
    field_simp [h1mt2]
    linarith [hgeom]
  rcases eq_or_lt_of_le hz0 with rfl | hzpos
  · simp
  · have hcont : ContinuousOn f (Set.Icc 0 z) := fun t ht =>
      (hderiv t ⟨ht.1, le_trans ht.2 hz1⟩).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo 0 z, HasDerivAt f (2 * t ^ (2 * N) / (1 - t ^ 2)) t := fun t ht =>
      hderiv t ⟨le_of_lt ht.1, le_trans (le_of_lt ht.2) hz1⟩
    obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope f _ hzpos hcont hdiff
    have hfc : f z = (2 * c ^ (2 * N) / (1 - c ^ 2)) * z := by
      rw [hf0, sub_zero, sub_zero] at hceq
      exact ((eq_div_iff (ne_of_gt hzpos)).mp hceq).symm
    have hc0 : 0 ≤ c := le_of_lt hc.1
    have hc1 : c ≤ 1 / 3 := le_trans (le_of_lt hc.2) hz1
    have hden_ge : (8 : ℝ) / 9 ≤ 1 - c ^ 2 := by nlinarith
    have hden_pos : 0 < 1 - c ^ 2 := by linarith
    have hpow_le : c ^ (2 * N) ≤ (1 / 9 : ℝ) ^ N := by
      have h1 : c ^ (2 * N) = (c ^ 2) ^ N := by rw [← pow_mul]
      rw [h1]
      exact pow_le_pow_left₀ (sq_nonneg c) (by nlinarith) N
    rw [show Real.log ((1 + z) / (1 - z)) -
        2 * ∑ m ∈ Finset.range N, z ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ) = f z from rfl, hfc]
    constructor
    · positivity
    · have hfrac : 2 * c ^ (2 * N) / (1 - c ^ 2) ≤ (9 / 4 : ℝ) * (1 / 9 : ℝ) ^ N := by
        rw [div_le_iff₀ hden_pos]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 9) N]
      have hpow9 : (1 / 9 : ℝ) ^ N = 1 / (9 : ℝ) ^ N := by rw [one_div, inv_pow, one_div]
      rw [← hpow9]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 9) N]

/-- Elementary lower bound `2 / 3 ≤ Real.log 2` directly from `log_one_add_div_one_sub_bounds` at `N = 1`. -/
lemma two_thirds_le_log_two : (2 : ℝ) / 3 ≤ Real.log 2 := by
  have h := (log_one_add_div_one_sub_bounds 1 (z := 1 / 3) (by norm_num) le_rfl).1
  have hfrac : ((1 : ℝ) + 1 / 3) / (1 - 1 / 3) = 2 := by norm_num
  rw [hfrac] at h
  simp only [Finset.sum_range_one, mul_zero, zero_add, pow_one, Nat.cast_one, div_one] at h
  linarith

/-- Alternating Taylor partial sum of `exp(-x)`. -/
noncomputable def expNegPartial (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k, (-x) ^ j / (Nat.factorial j : ℝ)

lemma expNegPartial_even_odd_bounds :
    ∀ k : ℕ, ∀ x : ℝ, 0 ≤ x →
      (Even k → expNegPartial k x ≤ Real.exp (-x)) ∧
      (Odd k → Real.exp (-x) ≤ expNegPartial k x) := by
  intro k
  induction k with
  | zero =>
    intro x _
    refine ⟨fun _ => by simp [expNegPartial, le_of_lt (Real.exp_pos _)],
      fun h => absurd h (by decide)⟩
  | succ k ih =>
    have hderiv : ∀ x : ℝ,
        HasDerivAt (fun t => Real.exp (-t) - expNegPartial (k + 1) t)
          (-(Real.exp (-x) - expNegPartial k x)) x := by
      intro x
      have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
        simpa using (hasDerivAt_id x).neg.exp
      have hsum : HasDerivAt (fun t => expNegPartial (k + 1) t) (-expNegPartial k x) x := by
        have hrew : (fun t => expNegPartial (k + 1) t) =
            fun t => 1 + ∑ j ∈ Finset.range k, (-t) ^ (j + 1) / (Nat.factorial (j + 1) : ℝ) := by
          ext t
          unfold expNegPartial
          rw [Finset.sum_range_succ']
          simp [add_comm]
        rw [hrew]
        have hterm : ∀ j ∈ Finset.range k,
            HasDerivAt (fun t : ℝ => (-t) ^ (j + 1) / (Nat.factorial (j + 1) : ℝ))
              (-((-x) ^ j / (Nat.factorial j : ℝ))) x := by
          intro j _
          have hpow : HasDerivAt (fun t : ℝ => (-t) ^ (j + 1))
              (((j + 1 : ℕ) : ℝ) * (-x) ^ j * (-1)) x := by
            simpa using ((hasDerivAt_id' x).fun_neg).fun_pow (j + 1)
          have hdiv := hpow.div_const (Nat.factorial (j + 1) : ℝ)
          convert hdiv using 1
          have hfac : (Nat.factorial (j + 1) : ℝ) = ((j + 1 : ℕ) : ℝ) * (Nat.factorial j : ℝ) := by
            exact_mod_cast Nat.factorial_succ j
          have hne1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hne2 : (Nat.factorial j : ℝ) ≠ 0 := by positivity
          rw [hfac]
          field_simp [hne1, hne2]
        have htot := (hasDerivAt_const x (1 : ℝ)).add (HasDerivAt.fun_sum hterm)
        convert htot using 1
        simp [expNegPartial, Finset.sum_neg_distrib]
      convert hexp.sub hsum using 1; ring
    have h0 : Real.exp (-(0 : ℝ)) - expNegPartial (k + 1) 0 = 0 := by
      unfold expNegPartial
      rw [Finset.sum_range_succ']
      simp
    intro x hx
    constructor
    · intro hev
      have hodd : Odd k := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hev)
      have hmono : MonotoneOn (fun t => Real.exp (-t) - expNegPartial (k + 1) t) (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
          (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
          (fun t ht => ?_)
        rw [(hderiv t).deriv]
        have hle := (ih t (le_of_lt (by simpa [interior_Ici] using ht))).2 hodd
        linarith
      have := hmono (Set.mem_Ici.mpr le_rfl) hx hx
      linarith
    · intro hodd
      have hev : Even k := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
      have hanti : AntitoneOn (fun t => Real.exp (-t) - expNegPartial (k + 1) t) (Set.Ici 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
          (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
          (fun t ht => ?_)
        rw [(hderiv t).deriv]
        have hle := (ih t (le_of_lt (by simpa [interior_Ici] using ht))).1 hev
        linarith
      have := hanti (Set.mem_Ici.mpr le_rfl) hx hx
      linarith

lemma expNeg_paired_bounds (N : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    0 ≤ Real.exp (-u) -
        ∑ m ∈ Finset.range N, u ^ (2 * m) * ((2 * m + 1 : ℝ) - u) / (Nat.factorial (2 * m + 1) : ℝ) ∧
    Real.exp (-u) -
        ∑ m ∈ Finset.range N, u ^ (2 * m) * ((2 * m + 1 : ℝ) - u) / (Nat.factorial (2 * m + 1) : ℝ) ≤
      1 / (4 : ℝ) ^ N := by
  have hpair : ∑ m ∈ Finset.range N,
      u ^ (2 * m) * ((2 * m + 1 : ℝ) - u) / (Nat.factorial (2 * m + 1) : ℝ) =
      expNegPartial (2 * N) u := by
    induction N with
    | zero => simp [expNegPartial]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      unfold expNegPartial
      have h2 : 2 * (N + 1) = (2 * N + 1) + 1 := by omega
      rw [h2, Finset.sum_range_succ, Finset.sum_range_succ]
      have hev : (-u) ^ (2 * N) = u ^ (2 * N) := by
        rw [neg_pow, (even_two_mul N).neg_one_pow, one_mul]
      have hodd : (-u) ^ (2 * N + 1) = -(u ^ (2 * N) * u) := by
        rw [pow_succ, hev]; ring
      have hfac : (Nat.factorial (2 * N + 1) : ℝ) = ((2 * N + 1 : ℕ) : ℝ) * (Nat.factorial (2 * N) : ℝ) := by
        exact_mod_cast Nat.factorial_succ (2 * N)
      have hne1 : ((2 * N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : (Nat.factorial (2 * N) : ℝ) ≠ 0 := by positivity
      rw [hev, hodd, hfac]
      push_cast
      field_simp [hne1, hne2]
      ring
  rw [hpair]
  have hlo := (expNegPartial_even_odd_bounds (2 * N) u hu0).1 (even_two_mul N)
  have hhi := (expNegPartial_even_odd_bounds (2 * N + 1) u hu0).2 ⟨N, rfl⟩
  have hstep : expNegPartial (2 * N + 1) u =
      expNegPartial (2 * N) u + u ^ (2 * N) / (Nat.factorial (2 * N) : ℝ) := by
    unfold expNegPartial
    rw [Finset.sum_range_succ, neg_pow, (even_two_mul N).neg_one_pow, one_mul]
  constructor
  · linarith
  · have hfac1 : (1 : ℝ) ≤ (Nat.factorial (2 * N) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (2 * N)
    have hdiv : u ^ (2 * N) / (Nat.factorial (2 * N) : ℝ) ≤ u ^ (2 * N) :=
      div_le_self (pow_nonneg hu0 _) hfac1
    have hpow : u ^ (2 * N) ≤ 1 / (4 : ℝ) ^ N := by
      have h1 : u ^ (2 * N) = (u ^ 2) ^ N := by rw [← pow_mul]
      have h2 : (1 / 4 : ℝ) ^ N = 1 / (4 : ℝ) ^ N := by rw [one_div, inv_pow, one_div]
      rw [h1, ← h2]
      exact pow_le_pow_left₀ (sq_nonneg u) (by nlinarith) N
    linarith

/-- `logCosh v = v + ln(1 + exp(-2v)) - ln 2`. -/
lemma logCosh_eq_add_log_one_add_exp (v : ℝ) :
    logCosh v = v + Real.log (1 + Real.exp (-(2 * v))) - Real.log 2 := by
  unfold logCosh
  have hpos1 : 0 < Real.exp v := Real.exp_pos v
  have hpos2 : 0 < 1 + Real.exp (-(2 * v)) := by positivity
  have hcosh : Real.cosh v = Real.exp v * (1 + Real.exp (-(2 * v))) / 2 := by
    rw [Real.cosh_eq, mul_add, mul_one, ← Real.exp_add]
    congr 2; congr 1; ring
  rw [hcosh, Real.log_div (ne_of_gt (mul_pos hpos1 hpos2)) (by norm_num),
      Real.log_mul (ne_of_gt hpos1) (ne_of_gt hpos2), Real.log_exp]

lemma logCosh_nonneg (v : ℝ) : 0 ≤ logCosh v :=
  Real.log_nonneg (Real.one_le_cosh v)

lemma logCosh_le_self {v : ℝ} (hv : 0 ≤ v) : logCosh v ≤ v := by
  unfold logCosh
  rw [Real.log_le_iff_le_exp (Real.cosh_pos v), Real.cosh_eq]
  have : Real.exp (-v) ≤ Real.exp v := Real.exp_le_exp.mpr (by linarith)
  linarith

lemma abs_log_one_add_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.log (1 + x) - Real.log (1 + y)| ≤ |x - y| := by
  have haux : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      0 ≤ Real.log (1 + b) - Real.log (1 + a) ∧ Real.log (1 + b) - Real.log (1 + a) ≤ b - a := by
    intro a b ha hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hcont : ContinuousOn (fun t : ℝ => Real.log (1 + t)) (Set.Icc a b) := fun t ht =>
        (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log
          (by linarith [ht.1] : 1 + t ≠ 0)).continuousAt.continuousWithinAt
      have hdiff : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + t)) t := by
        intro t ht
        have h := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log
          (by linarith [ht.1] : 1 + t ≠ 0)
        simpa [one_div] using h
      obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope _ _ hlt hcont hdiff
      have hval : Real.log (1 + b) - Real.log (1 + a) = (1 / (1 + c)) * (b - a) := by
        exact ((eq_div_iff (by linarith)).mp hceq).symm
      rw [hval]
      have hc0 : 0 < 1 + c := by linarith [hc.1]
      have hfrac1 : 1 / (1 + c) ≤ 1 := by rw [div_le_one hc0]; linarith [hc.1]
      constructor
      · positivity
      · nlinarith
  rcases le_total x y with hxy | hyx
  · obtain ⟨h1, h2⟩ := haux hx hxy
    rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg h1, abs_of_nonneg (by linarith)]
    exact h2
  · obtain ⟨h1, h2⟩ := haux hy hyx
    rw [abs_of_nonneg h1, abs_of_nonneg (by linarith)]
    exact h2

lemma abs_logCosh_sub_le (x y : ℝ) : |logCosh x - logCosh y| ≤ |x - y| := by
  have haux : ∀ {a b : ℝ}, a ≤ b → |logCosh b - logCosh a| ≤ b - a := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hderiv : ∀ t : ℝ, HasDerivAt logCosh (Real.tanh t) t := by
        intro t
        have h := (Real.hasDerivAt_cosh t).log (ne_of_gt (Real.cosh_pos t))
        change HasDerivAt (fun u => Real.log (Real.cosh u)) (Real.tanh t) t
        convert h using 1
        rw [Real.tanh_eq_sinh_div_cosh]
      obtain ⟨c, _, hceq⟩ := exists_hasDerivAt_eq_slope logCosh Real.tanh hlt
        (fun t _ => (hderiv t).continuousAt.continuousWithinAt) (fun t _ => hderiv t)
      have hval : logCosh b - logCosh a = Real.tanh c * (b - a) :=
        ((eq_div_iff (by linarith)).mp hceq).symm
      have htanh : |Real.tanh c| ≤ 1 := by
        rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos c),
          div_le_one (Real.cosh_pos c), abs_le, Real.sinh_eq, Real.cosh_eq]
        constructor <;> linarith [Real.exp_pos c, Real.exp_pos (-c)]
      have hba : 0 < b - a := by linarith
      rw [hval, abs_mul, abs_of_pos hba]
      nlinarith
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm (logCosh x) (logCosh y), abs_sub_comm x y, abs_of_nonneg (by linarith : 0 ≤ y - x)]
    exact haux hxy
  · rw [abs_of_nonneg (by linarith : 0 ≤ x - y)]
    exact haux hyx

/-! ### 3. Pure `ℕ` Fixed-Point Definitions and `PR` Proofs -/

/-- Fixed-point approximation of `D * ln(A / B)` for `0 < B ≤ A ≤ 2 * B`. -/
def lnRatFP (A B D N : ℕ) : ℕ :=
  ∑ m ∈ Finset.range N, (2 * D * (A - B) ^ (2 * m + 1)) / ((2 * m + 1) * (A + B) ^ (2 * m + 1))

def ln2FP (D N : ℕ) : ℕ := lnRatFP 2 1 D N

/-- Fixed-point approximation of `D * ln(A / B)` for general `0 < B ≤ A`. -/
def lnPosFP (A B D N : ℕ) : ℕ :=
  let k := floorLog2Div A B
  k * ln2FP D N + lnRatFP A (B * 2 ^ k) D N

/-- Fixed-point approximation of `D * exp(-W / S)` for `2 * W ≤ S`. -/
def expNegSmallFP (W S D N : ℕ) : ℕ :=
  ∑ m ∈ Finset.range N,
    (D * W ^ (2 * m) * ((2 * m + 1) * S - W)) / (Nat.factorial (2 * m + 1) * S ^ (2 * m + 1))

/-- Fixed-point approximation of `D * exp(-W / D)` for arbitrary `W : ℕ`. -/
def expNegFP (W D N : ℕ) : ℕ :=
  let s := 2 * (W / D + 1)
  fpPow (expNegSmallFP W (D * s) D N) D s

/-- Fixed-point approximation of `D * logCosh(V / D)`. -/
def logCoshFP (V D N : ℕ) : ℕ :=
  (V + lnRatFP (D + expNegFP (2 * V) D N) D D N) - ln2FP D N

/-- Fixed-point approximation of `D * kappa(pNum / pDen)`. -/
def kappaFP (pNum pDen D N : ℕ) : ℕ :=
  lnPosFP (pDen - pNum) pNum D N / 2

def E0_numer_fp (pNum pDen D N : ℕ) : ℕ :=
  let kap := kappaFP pNum pDen D N
  logCoshFP kap D N - logCoshFP (kap / 3) D N

def E0_fp (pNum pDen D N : ℕ) : ℕ :=
  (D * E0_numer_fp pNum pDen D N) / ln2FP D N

def B_numer_fp (pNum pDen D N Q j : ℕ) : ℕ :=
  let kap := kappaFP pNum pDen D N
  let lc_kap := logCoshFP kap D N
  let va := (Q * kap) / (Q + j)
  let lc_va := logCoshFP va D N
  lc_kap - ((Q + j) * lc_va) / Q

def B_fp (pNum pDen D N Q j : ℕ) : ℕ :=
  (D * B_numer_fp pNum pDen D N Q j) / ln2FP D N

def phi_fp (pNum pDen rNum rDen D N Q j : ℕ) : ℕ :=
  Min.min (E0_fp pNum pDen D N) (B_fp pNum pDen D N Q j) -
    (D * j * rNum) / (Q * rDen)

/-- Final pure-`ℕ` decision procedure for `bscFeedbackReliability p R ≶ tNum / tDen`. -/
def decideQueryNat (pNum pDen rNum rDen tNum tDen prec : ℕ) : ℕ :=
  let Amax := 1 + pDen * rDen
  let Q := 4 * prec
  let N := 400 * prec * pDen * Amax
  let D := (N + 1) * N
  let Ehat := maxUpTo (fun j => phi_fp pNum pDen rNum rDen D N Q j) (Q * (pDen * rDen))
  if Ehat * tDen ≤ tNum * D then 1 else 0

lemma pr_lnRatFP4 : PR 4 (fun v => lnRatFP (v 0) (v 1) (v 2) (v 3)) := by
  have hterm : PR 5 (fun w =>
      (2 * w 3 * (w 1 - w 2) ^ (2 * w 0 + 1)) /
        ((2 * w 0 + 1) * (w 1 + w 2) ^ (2 * w 0 + 1))) := by
    have h2m1 : PR 5 (fun w => 2 * w 0 + 1) :=
      PR.add (PR.mul (PR.const 5 2) (PR.proj 5 0)) (PR.const 5 1)
    have hnum : PR 5 (fun w => 2 * w 3 * (w 1 - w 2) ^ (2 * w 0 + 1)) :=
      PR.mul (PR.mul (PR.const 5 2) (PR.proj 5 3))
        (PR.pow (PR.sub (PR.proj 5 1) (PR.proj 5 2)) h2m1)
    have hden : PR 5 (fun w => (2 * w 0 + 1) * (w 1 + w 2) ^ (2 * w 0 + 1)) :=
      PR.mul h2m1 (PR.pow (PR.add (PR.proj 5 1) (PR.proj 5 2)) h2m1)
    exact PR.div hnum hden
  exact PR.sumRange (PR.proj 4 3) (hterm.of_eq fun w => by simp [Fin.succ])

lemma pr_lnRatFP {m : ℕ} {A B D N : (Fin m → ℕ) → ℕ}
    (hA : PR m A) (hB : PR m B) (hD : PR m D) (hN : PR m N) :
    PR m (fun v => lnRatFP (A v) (B v) (D v) (N v)) :=
  PR.comp4 pr_lnRatFP4 hA hB hD hN

lemma pr_ln2FP {m : ℕ} {D N : (Fin m → ℕ) → ℕ} (hD : PR m D) (hN : PR m N) :
    PR m (fun v => ln2FP (D v) (N v)) :=
  pr_lnRatFP (PR.const m 2) (PR.const m 1) hD hN

lemma pr_lnPosFP {m : ℕ} {A B D N : (Fin m → ℕ) → ℕ}
    (hA : PR m A) (hB : PR m B) (hD : PR m D) (hN : PR m N) :
    PR m (fun v => lnPosFP (A v) (B v) (D v) (N v)) := by
  have hk : PR m (fun v => floorLog2Div (A v) (B v)) := PR.floorLog2Div hA hB
  exact PR.add
    (PR.mul hk (pr_ln2FP hD hN))
    (pr_lnRatFP hA (PR.mul hB (PR.pow (PR.const m 2) hk)) hD hN)

lemma pr_expNegSmallFP4 : PR 4 (fun v => expNegSmallFP (v 0) (v 1) (v 2) (v 3)) := by
  have hterm : PR 5 (fun w =>
      (w 3 * w 1 ^ (2 * w 0) * ((2 * w 0 + 1) * w 2 - w 1)) /
        (Nat.factorial (2 * w 0 + 1) * w 2 ^ (2 * w 0 + 1))) := by
    have h2m : PR 5 (fun w => 2 * w 0) := PR.mul (PR.const 5 2) (PR.proj 5 0)
    have h2m1 : PR 5 (fun w => 2 * w 0 + 1) := PR.add h2m (PR.const 5 1)
    have hnum : PR 5 (fun w => w 3 * w 1 ^ (2 * w 0) * ((2 * w 0 + 1) * w 2 - w 1)) :=
      PR.mul (PR.mul (PR.proj 5 3) (PR.pow (PR.proj 5 1) h2m))
        (PR.sub (PR.mul h2m1 (PR.proj 5 2)) (PR.proj 5 1))
    have hden : PR 5 (fun w => Nat.factorial (2 * w 0 + 1) * w 2 ^ (2 * w 0 + 1)) :=
      PR.mul (PR.factorial h2m1) (PR.pow (PR.proj 5 2) h2m1)
    exact PR.div hnum hden
  exact PR.sumRange (PR.proj 4 3) (hterm.of_eq fun w => by simp [Fin.succ])

lemma pr_expNegSmallFP {m : ℕ} {W S D N : (Fin m → ℕ) → ℕ}
    (hW : PR m W) (hS : PR m S) (hD : PR m D) (hN : PR m N) :
    PR m (fun v => expNegSmallFP (W v) (S v) (D v) (N v)) :=
  PR.comp4 pr_expNegSmallFP4 hW hS hD hN

lemma pr_expNegFP {m : ℕ} {W D N : (Fin m → ℕ) → ℕ}
    (hW : PR m W) (hD : PR m D) (hN : PR m N) :
    PR m (fun v => expNegFP (W v) (D v) (N v)) := by
  have hs : PR m (fun v => 2 * (W v / D v + 1)) :=
    PR.mul (PR.const m 2) (PR.add (PR.div hW hD) (PR.const m 1))
  exact PR.fpPow (pr_expNegSmallFP hW (PR.mul hD hs) hD hN) hD hs

lemma pr_logCoshFP {m : ℕ} {V D N : (Fin m → ℕ) → ℕ}
    (hV : PR m V) (hD : PR m D) (hN : PR m N) :
    PR m (fun v => logCoshFP (V v) (D v) (N v)) :=
  PR.sub
    (PR.add hV (pr_lnRatFP (PR.add hD (pr_expNegFP (PR.mul (PR.const m 2) hV) hD hN)) hD hD hN))
    (pr_ln2FP hD hN)

lemma pr_kappaFP {m : ℕ} {pNum pDen D N : (Fin m → ℕ) → ℕ}
    (hpN : PR m pNum) (hpD : PR m pDen) (hD : PR m D) (hN : PR m N) :
    PR m (fun v => kappaFP (pNum v) (pDen v) (D v) (N v)) :=
  PR.div (pr_lnPosFP (PR.sub hpD hpN) hpN hD hN) (PR.const m 2)

lemma pr_E0_fp {m : ℕ} {pNum pDen D N : (Fin m → ℕ) → ℕ}
    (hpN : PR m pNum) (hpD : PR m pDen) (hD : PR m D) (hN : PR m N) :
    PR m (fun v => E0_fp (pNum v) (pDen v) (D v) (N v)) := by
  have hkap := pr_kappaFP hpN hpD hD hN
  have hnum := PR.sub (pr_logCoshFP hkap hD hN) (pr_logCoshFP (PR.div hkap (PR.const m 3)) hD hN)
  exact PR.div (PR.mul hD hnum) (pr_ln2FP hD hN)

lemma pr_B_fp {m : ℕ} {pNum pDen D N Q j : (Fin m → ℕ) → ℕ}
    (hpN : PR m pNum) (hpD : PR m pDen) (hD : PR m D) (hN : PR m N) (hQ : PR m Q) (hj : PR m j) :
    PR m (fun v => B_fp (pNum v) (pDen v) (D v) (N v) (Q v) (j v)) := by
  have hkap := pr_kappaFP hpN hpD hD hN
  have hQpj := PR.add hQ hj
  have hva := PR.div (PR.mul hQ hkap) hQpj
  have hnum := PR.sub (pr_logCoshFP hkap hD hN) (PR.div (PR.mul hQpj (pr_logCoshFP hva hD hN)) hQ)
  exact PR.div (PR.mul hD hnum) (pr_ln2FP hD hN)

lemma pr_phi_fp {m : ℕ} {pNum pDen rNum rDen D N Q j : (Fin m → ℕ) → ℕ}
    (hpN : PR m pNum) (hpD : PR m pDen) (hrN : PR m rNum) (hrD : PR m rDen)
    (hD : PR m D) (hN : PR m N) (hQ : PR m Q) (hj : PR m j) :
    PR m (fun v => phi_fp (pNum v) (pDen v) (rNum v) (rDen v) (D v) (N v) (Q v) (j v)) :=
  PR.sub
    (PR.min (pr_E0_fp hpN hpD hD hN) (pr_B_fp hpN hpD hD hN hQ hj))
    (PR.div (PR.mul (PR.mul hD hj) hrN) (PR.mul hQ hrD))

theorem pr_decideQueryNat :
    PR 7 (fun v => decideQueryNat (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  let hpN : PR 7 (fun v => v 0) := PR.proj 7 0
  let hpD : PR 7 (fun v => v 1) := PR.proj 7 1
  let hrN : PR 7 (fun v => v 2) := PR.proj 7 2
  let hrD : PR 7 (fun v => v 3) := PR.proj 7 3
  let htN : PR 7 (fun v => v 4) := PR.proj 7 4
  let htD : PR 7 (fun v => v 5) := PR.proj 7 5
  let hpr : PR 7 (fun v => v 6) := PR.proj 7 6
  let hAmax : PR 7 (fun v => 1 + v 1 * v 3) := PR.add (PR.const 7 1) (PR.mul hpD hrD)
  let hQ : PR 7 (fun v => 4 * v 6) := PR.mul (PR.const 7 4) hpr
  let hN : PR 7 (fun v => 400 * v 6 * v 1 * (1 + v 1 * v 3)) :=
    PR.mul (PR.mul (PR.mul (PR.const 7 400) hpr) hpD) hAmax
  let hD : PR 7 (fun v => (400 * v 6 * v 1 * (1 + v 1 * v 3) + 1) *
      (400 * v 6 * v 1 * (1 + v 1 * v 3))) :=
    PR.mul (PR.add hN (PR.const 7 1)) hN
  let hM : PR 7 (fun v => 4 * v 6 * (v 1 * v 3)) := PR.mul hQ (PR.mul hpD hrD)
  have hterm : PR 8 (fun w =>
      phi_fp (w 1) (w 2) (w 3) (w 4)
        ((400 * w 7 * w 2 * (1 + w 2 * w 4) + 1) * (400 * w 7 * w 2 * (1 + w 2 * w 4)))
        (400 * w 7 * w 2 * (1 + w 2 * w 4))
        (4 * w 7) (w 0)) := by
    let wpN := PR.proj 8 1
    let wpD := PR.proj 8 2
    let wrN := PR.proj 8 3
    let wrD := PR.proj 8 4
    let wpr := PR.proj 8 7
    let wAmax := PR.add (PR.const 8 1) (PR.mul wpD wrD)
    let wQ := PR.mul (PR.const 8 4) wpr
    let wN := PR.mul (PR.mul (PR.mul (PR.const 8 400) wpr) wpD) wAmax
    let wD := PR.mul (PR.add wN (PR.const 8 1)) wN
    exact pr_phi_fp wpN wpD wrN wrD wD wN wQ (PR.proj 8 0)
  have hEhat : PR 7 (fun v =>
      maxUpTo (fun j => phi_fp (v 0) (v 1) (v 2) (v 3)
        ((400 * v 6 * v 1 * (1 + v 1 * v 3) + 1) * (400 * v 6 * v 1 * (1 + v 1 * v 3)))
        (400 * v 6 * v 1 * (1 + v 1 * v 3))
        (4 * v 6) j) (4 * v 6 * (v 1 * v 3))) :=
    PR.maxRange hM (hterm.of_eq fun w => by simp [Fin.succ])
  exact PR.leInd (PR.mul hEhat htD) (PR.mul htN hD)

/-! ### 4. Fixed-Point Error Bounds -/

lemma lnRatFP_bounds {A B D N : ℕ} (hB : 0 < B) (hBA : B ≤ A) (hA2B : A ≤ 2 * B) (hD : 0 < D) :
    (lnRatFP A B D N : ℝ) / (D : ℝ) ≤ Real.log ((A : ℝ) / (B : ℝ)) ∧
    Real.log ((A : ℝ) / (B : ℝ)) - (lnRatFP A B D N : ℝ) / (D : ℝ) ≤
      (N : ℝ) / (D : ℝ) + 1 / (9 : ℝ) ^ N := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hBA' : (B : ℝ) ≤ (A : ℝ) := Nat.cast_le.mpr hBA
  have hA2B' : (A : ℝ) ≤ 2 * (B : ℝ) := by exact_mod_cast hA2B
  set z : ℝ := ((A : ℝ) - (B : ℝ)) / ((A : ℝ) + (B : ℝ))
  have hApB : 0 < (A : ℝ) + (B : ℝ) := by linarith
  have hz0 : 0 ≤ z := div_nonneg (by linarith) (le_of_lt hApB)
  have hz1 : z ≤ 1 / 3 := by
    rw [div_le_div_iff₀ hApB (by norm_num : (0 : ℝ) < 3)]; linarith
  have hab : (1 + z) / (1 - z) = (A : ℝ) / (B : ℝ) := by
    dsimp [z]
    field_simp [ne_of_gt hApB, ne_of_gt hBpos]
    ring
  have hser := log_one_add_div_one_sub_bounds N hz0 hz1
  rw [hab] at hser
  have hterm : ∀ m : ℕ,
      let num : ℕ := 2 * D * (A - B) ^ (2 * m + 1)
      let den : ℕ := (2 * m + 1) * (A + B) ^ (2 * m + 1)
      ((num / den : ℕ) : ℝ) / (D : ℝ) ≤ 2 * (z ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ)) ∧
      2 * (z ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ)) - ((num / den : ℕ) : ℝ) / (D : ℝ) ≤
        1 / (D : ℝ) := by
    intro m
    dsimp only
    have hden_pos : 0 < (2 * m + 1) * (A + B) ^ (2 * m + 1) := by positivity
    obtain ⟨h1, h2⟩ := natDiv_bounds (2 * D * (A - B) ^ (2 * m + 1))
      ((2 * m + 1) * (A + B) ^ (2 * m + 1)) hden_pos
    have hratio : ((2 * D * (A - B) ^ (2 * m + 1) : ℕ) : ℝ) /
        (((2 * m + 1) * (A + B) ^ (2 * m + 1) : ℕ) : ℝ) / (D : ℝ) =
        2 * (z ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ)) := by
      push_cast [Nat.cast_sub hBA]
      dsimp [z]
      rw [div_pow]
      have hne1 : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : ((A : ℝ) + (B : ℝ)) ^ (2 * m + 1) ≠ 0 := by positivity
      field_simp [ne_of_gt hDpos, hne1, hne2]
    constructor
    · rw [← hratio]
      exact div_le_div_of_nonneg_right h1 (le_of_lt hDpos)
    · rw [← hratio, ← sub_div]
      exact div_le_div_of_nonneg_right h2 (le_of_lt hDpos)
  have hsum_le : (lnRatFP A B D N : ℝ) / (D : ℝ) ≤
      2 * ∑ m ∈ Finset.range N, z ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ) := by
    unfold lnRatFP
    rw [Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_le_sum fun m _ => (hterm m).1
  have hsum_diff :
      2 * ∑ m ∈ Finset.range N, z ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ) -
        (lnRatFP A B D N : ℝ) / (D : ℝ) ≤ (N : ℝ) / (D : ℝ) := by
    unfold lnRatFP
    rw [Nat.cast_sum, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc ∑ m ∈ Finset.range N,
          (2 * (z ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ)) -
            (((2 * D * (A - B) ^ (2 * m + 1)) / ((2 * m + 1) * (A + B) ^ (2 * m + 1)) : ℕ) : ℝ) / (D : ℝ))
        ≤ ∑ _m ∈ Finset.range N, (1 : ℝ) / (D : ℝ) :=
          Finset.sum_le_sum fun m _ => (hterm m).2
      _ = (N : ℝ) / (D : ℝ) := by simp [div_eq_mul_inv]
  constructor <;> linarith [hser.1, hser.2]

lemma lnPosFP_bounds {A B D N : ℕ} (hB : 0 < B) (hBA : B ≤ A) (hD : 0 < D) :
    (lnPosFP A B D N : ℝ) / (D : ℝ) ≤ Real.log ((A : ℝ) / (B : ℝ)) ∧
    Real.log ((A : ℝ) / (B : ℝ)) - (lnPosFP A B D N : ℝ) / (D : ℝ) ≤
      ((floorLog2Div A B + 1 : ℕ) : ℝ) * ((N : ℝ) / (D : ℝ) + 1 / (9 : ℝ) ^ N) := by
  set k := floorLog2Div A B
  obtain ⟨hk1, hk2⟩ := floorLog2Div_spec hB hBA
  have hBk_pos : 0 < B * 2 ^ k := Nat.mul_pos hB (pow_pos (by decide) k)
  have hA2Bk : A ≤ 2 * (B * 2 ^ k) := by
    have hpow : B * 2 ^ (k + 1) = 2 * (B * 2 ^ k) := by rw [pow_succ]; ring
    linarith [hk2]
  have hln2 := lnRatFP_bounds (A := 2) (B := 1) (N := N) (by decide) (by decide) (by decide) hD
  have hrem := lnRatFP_bounds (N := N) hBk_pos hk1 hA2Bk hD
  have hlog_split : Real.log ((A : ℝ) / (B : ℝ)) =
      (k : ℝ) * Real.log 2 + Real.log ((A : ℝ) / ((B * 2 ^ k : ℕ) : ℝ)) := by
    have hApos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hB hBA)
    have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    push_cast
    rw [Real.log_div (ne_of_gt hApos) (ne_of_gt hBpos),
        Real.log_div (ne_of_gt hApos) (ne_of_gt (mul_pos hBpos h2k)),
        Real.log_mul (ne_of_gt hBpos) (ne_of_gt h2k), Real.log_pow]
    ring
  have hval : (lnPosFP A B D N : ℝ) / (D : ℝ) =
      (k : ℝ) * ((ln2FP D N : ℝ) / (D : ℝ)) + (lnRatFP A (B * 2 ^ k) D N : ℝ) / (D : ℝ) := by
    unfold lnPosFP ln2FP
    push_cast
    rw [add_div, mul_div_assoc]
  have hln2' : (ln2FP D N : ℝ) / (D : ℝ) ≤ Real.log 2 ∧
      Real.log 2 - (ln2FP D N : ℝ) / (D : ℝ) ≤ (N : ℝ) / (D : ℝ) + 1 / (9 : ℝ) ^ N := by
    simpa [ln2FP] using hln2
  rw [hval, hlog_split]
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  rw [Nat.cast_add, Nat.cast_one]
  constructor
  · nlinarith [hln2'.1, hrem.1]
  · nlinarith [hln2'.2, hrem.2]

lemma expNegSmallFP_bounds {W S D N : ℕ} (hS : 0 < S) (hWS : 2 * W ≤ S) (hD : 0 < D) :
    (expNegSmallFP W S D N : ℝ) / (D : ℝ) ≤ Real.exp (-(W : ℝ) / (S : ℝ)) ∧
    Real.exp (-(W : ℝ) / (S : ℝ)) - (expNegSmallFP W S D N : ℝ) / (D : ℝ) ≤
      (N : ℝ) / (D : ℝ) + 1 / (4 : ℝ) ^ N := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  set u : ℝ := (W : ℝ) / (S : ℝ)
  have hu0 : 0 ≤ u := div_nonneg (Nat.cast_nonneg W) (le_of_lt hSpos)
  have hu1 : u ≤ 1 / 2 := by
    dsimp [u]; rw [div_le_div_iff₀ hSpos (by norm_num : (0 : ℝ) < 2)]
    have : 2 * (W : ℝ) ≤ (S : ℝ) := by exact_mod_cast hWS
    linarith
  have hser := expNeg_paired_bounds N hu0 hu1
  have hterm : ∀ m : ℕ,
      let num : ℕ := D * W ^ (2 * m) * ((2 * m + 1) * S - W)
      let den : ℕ := Nat.factorial (2 * m + 1) * S ^ (2 * m + 1)
      ((num / den : ℕ) : ℝ) / (D : ℝ) ≤
        u ^ (2 * m) * ((2 * m + 1 : ℝ) - u) / (Nat.factorial (2 * m + 1) : ℝ) ∧
      u ^ (2 * m) * ((2 * m + 1 : ℝ) - u) / (Nat.factorial (2 * m + 1) : ℝ) -
        ((num / den : ℕ) : ℝ) / (D : ℝ) ≤ 1 / (D : ℝ) := by
    intro m
    dsimp only
    have hden_pos : 0 < Nat.factorial (2 * m + 1) * S ^ (2 * m + 1) :=
      Nat.mul_pos (Nat.factorial_pos _) (pow_pos hS _)
    have hWle : W ≤ (2 * m + 1) * S := by
      have : 1 * S ≤ (2 * m + 1) * S := Nat.mul_le_mul_right S (by omega)
      omega
    obtain ⟨h1, h2⟩ := natDiv_bounds (D * W ^ (2 * m) * ((2 * m + 1) * S - W))
      (Nat.factorial (2 * m + 1) * S ^ (2 * m + 1)) hden_pos
    have hratio : ((D * W ^ (2 * m) * ((2 * m + 1) * S - W) : ℕ) : ℝ) /
        ((Nat.factorial (2 * m + 1) * S ^ (2 * m + 1) : ℕ) : ℝ) / (D : ℝ) =
        u ^ (2 * m) * ((2 * m + 1 : ℝ) - u) / (Nat.factorial (2 * m + 1) : ℝ) := by
      push_cast [Nat.cast_sub hWle]
      dsimp [u]
      rw [div_pow, pow_succ]
      have hne1 : (Nat.factorial (2 * m + 1) : ℝ) ≠ 0 := by positivity
      have hne2 : (S : ℝ) ^ (2 * m) ≠ 0 := by positivity
      field_simp [ne_of_gt hDpos, ne_of_gt hSpos, hne1, hne2]
    constructor
    · rw [← hratio]
      exact div_le_div_of_nonneg_right h1 (le_of_lt hDpos)
    · rw [← hratio, ← sub_div]
      exact div_le_div_of_nonneg_right h2 (le_of_lt hDpos)
  have hsum_le : (expNegSmallFP W S D N : ℝ) / (D : ℝ) ≤
      ∑ m ∈ Finset.range N, u ^ (2 * m) * ((2 * m + 1 : ℝ) - u) / (Nat.factorial (2 * m + 1) : ℝ) := by
    unfold expNegSmallFP
    rw [Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_le_sum fun m _ => (hterm m).1
  have hsum_diff :
      (∑ m ∈ Finset.range N, u ^ (2 * m) * ((2 * m + 1 : ℝ) - u) / (Nat.factorial (2 * m + 1) : ℝ)) -
        (expNegSmallFP W S D N : ℝ) / (D : ℝ) ≤ (N : ℝ) / (D : ℝ) := by
    unfold expNegSmallFP
    rw [Nat.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    calc ∑ m ∈ Finset.range N,
          (u ^ (2 * m) * ((2 * m + 1 : ℝ) - u) / (Nat.factorial (2 * m + 1) : ℝ) -
            (((D * W ^ (2 * m) * ((2 * m + 1) * S - W)) /
              (Nat.factorial (2 * m + 1) * S ^ (2 * m + 1)) : ℕ) : ℝ) / (D : ℝ))
        ≤ ∑ _m ∈ Finset.range N, (1 : ℝ) / (D : ℝ) :=
          Finset.sum_le_sum fun m _ => (hterm m).2
      _ = (N : ℝ) / (D : ℝ) := by simp [div_eq_mul_inv]
  have hneg : -(W : ℝ) / (S : ℝ) = -u := by dsimp [u]; ring
  rw [hneg]
  constructor <;> linarith [hser.1, hser.2]

lemma expNegSmallFP_le_D {W S D N : ℕ} (hS : 0 < S) (hWS : 2 * W ≤ S) (hD : 0 < D) :
    expNegSmallFP W S D N ≤ D := by
  have h := (expNegSmallFP_bounds (N := N) hS hWS hD).1
  have hle1 : Real.exp (-(W : ℝ) / (S : ℝ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg W)) (Nat.cast_nonneg S)
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hreal : (expNegSmallFP W S D N : ℝ) ≤ (D : ℝ) := by
    have := le_trans h hle1
    rwa [div_le_one hDpos] at this
  exact Nat.cast_le.mp hreal

lemma fpPow_le_D {x D : ℕ} (hx : x ≤ D) (hD : 0 < D) : ∀ s : ℕ, fpPow x D s ≤ D
  | 0 => le_rfl
  | s + 1 => by
    have ih := fpPow_le_D hx hD s
    change (fpPow x D s * x) / D ≤ D
    rw [Nat.div_le_iff_le_mul_add_pred hD]
    have hmul : fpPow x D s * x ≤ D * D := Nat.mul_le_mul ih hx
    omega

lemma fpPow_approx {x D : ℕ} (hx : x ≤ D) (hD : 0 < D) {r ε : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hε : |(x : ℝ) / (D : ℝ) - r| ≤ ε) :
    ∀ s : ℕ, |(fpPow x D s : ℝ) / (D : ℝ) - r ^ s| ≤ (s : ℝ) * (ε + 1 / (D : ℝ))
  | 0 => by
    have hDne : (D : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hD)
    simp [fpPow, div_self hDne]
  | s + 1 => by
    have ih := fpPow_approx hx hD hr0 hr1 hε s
    have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    have hyk_le : (fpPow x D s : ℝ) / (D : ℝ) ≤ 1 := by
      rw [div_le_one hDpos]; exact Nat.cast_le.mpr (fpPow_le_D hx hD s)
    have hyk_nn : 0 ≤ (fpPow x D s : ℝ) / (D : ℝ) := by positivity
    have hdiv := natDiv_abs_sub_le (fpPow x D s * x) D hD
    have hdiv' : |(fpPow x D (s + 1) : ℝ) / (D : ℝ) -
        ((fpPow x D s : ℝ) / (D : ℝ)) * ((x : ℝ) / (D : ℝ))| ≤ 1 / (D : ℝ) := by
      have h1 : (((fpPow x D s * x : ℕ) : ℝ) / (D : ℝ)) / (D : ℝ) =
          ((fpPow x D s : ℝ) / (D : ℝ)) * ((x : ℝ) / (D : ℝ)) := by
        push_cast; ring
      rw [← h1, show fpPow x D (s + 1) = (fpPow x D s * x) / D from rfl,
          ← sub_div, abs_div, abs_of_pos hDpos]
      exact div_le_div_of_nonneg_right hdiv (le_of_lt hDpos)
    have hprod : |((fpPow x D s : ℝ) / (D : ℝ)) * ((x : ℝ) / (D : ℝ)) - r ^ (s + 1)| ≤
        ε + (s : ℝ) * (ε + 1 / (D : ℝ)) := by
      have hsplit : ((fpPow x D s : ℝ) / (D : ℝ)) * ((x : ℝ) / (D : ℝ)) - r ^ (s + 1) =
          ((fpPow x D s : ℝ) / (D : ℝ)) * ((x : ℝ) / (D : ℝ) - r) +
            ((fpPow x D s : ℝ) / (D : ℝ) - r ^ s) * r := by
        rw [pow_succ]; ring
      rw [hsplit]
      calc |((fpPow x D s : ℝ) / (D : ℝ)) * ((x : ℝ) / (D : ℝ) - r) +
              ((fpPow x D s : ℝ) / (D : ℝ) - r ^ s) * r|
          ≤ |((fpPow x D s : ℝ) / (D : ℝ)) * ((x : ℝ) / (D : ℝ) - r)| +
              |((fpPow x D s : ℝ) / (D : ℝ) - r ^ s) * r| := abs_add_le _ _
        _ = ((fpPow x D s : ℝ) / (D : ℝ)) * |(x : ℝ) / (D : ℝ) - r| +
              |(fpPow x D s : ℝ) / (D : ℝ) - r ^ s| * r := by
            rw [abs_mul, abs_mul, abs_of_nonneg hyk_nn, abs_of_nonneg hr0]
        _ ≤ 1 * ε + ((s : ℝ) * (ε + 1 / (D : ℝ))) * 1 := by
            have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) hε
            have h1 := mul_le_mul hyk_le hε (abs_nonneg _) zero_le_one
            have h2 := mul_le_mul ih hr1 hr0 (mul_nonneg (Nat.cast_nonneg s) (add_nonneg hε0 (by positivity)))
            linarith
        _ = ε + (s : ℝ) * (ε + 1 / (D : ℝ)) := by ring
    have htri := abs_sub_le ((fpPow x D (s + 1) : ℝ) / (D : ℝ))
      (((fpPow x D s : ℝ) / (D : ℝ)) * ((x : ℝ) / (D : ℝ))) (r ^ (s + 1))
    push_cast
    linarith

lemma expNegFP_le_D (W : ℕ) {D N : ℕ} (hD : 0 < D) : expNegFP W D N ≤ D := by
  unfold expNegFP
  set s := 2 * (W / D + 1)
  have hspos : 0 < s := Nat.mul_pos (by decide) (Nat.succ_pos _)
  have hSpos : 0 < D * s := Nat.mul_pos hD hspos
  have hWS : 2 * W ≤ D * s := by
    have h1 : W < D * (W / D + 1) := by
      have := Nat.div_add_mod W D
      have := Nat.mod_lt W hD
      nlinarith
    dsimp [s]; nlinarith
  exact fpPow_le_D (expNegSmallFP_le_D hSpos hWS hD) hD s

lemma expNegFP_approx (W : ℕ) {D N : ℕ} (hD : 0 < D) :
    |(expNegFP W D N : ℝ) / (D : ℝ) - Real.exp (-(W : ℝ) / (D : ℝ))| ≤
      ((2 * (W / D + 1) : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) / (D : ℝ) + 1 / (4 : ℝ) ^ N) := by
  unfold expNegFP
  set s := 2 * (W / D + 1)
  have hspos : 0 < s := Nat.mul_pos (by decide) (Nat.succ_pos _)
  have hSpos : 0 < D * s := Nat.mul_pos hD hspos
  have hWS : 2 * W ≤ D * s := by
    have h1 : W < D * (W / D + 1) := by
      have := Nat.div_add_mod W D
      have := Nat.mod_lt W hD
      nlinarith
    dsimp [s]; nlinarith
  have hsmall := expNegSmallFP_bounds (N := N) hSpos hWS hD
  have habs : |(expNegSmallFP W (D * s) D N : ℝ) / (D : ℝ) -
      Real.exp (-(W : ℝ) / ((D * s : ℕ) : ℝ))| ≤ (N : ℝ) / (D : ℝ) + 1 / (4 : ℝ) ^ N := by
    rw [abs_le]; constructor <;> linarith [hsmall.1, hsmall.2]
  have hr0 : 0 ≤ Real.exp (-(W : ℝ) / ((D * s : ℕ) : ℝ)) := le_of_lt (Real.exp_pos _)
  have hr1 : Real.exp (-(W : ℝ) / ((D * s : ℕ) : ℝ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg W)) (Nat.cast_nonneg _)
  have hpow := fpPow_approx (expNegSmallFP_le_D hSpos hWS hD) hD hr0 hr1 habs s
  have hrexp : (Real.exp (-(W : ℝ) / ((D * s : ℕ) : ℝ))) ^ s = Real.exp (-(W : ℝ) / (D : ℝ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    have hsne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hspos)
    have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD)
    field_simp [hsne, hDne]
  rw [hrexp] at hpow
  refine le_trans hpow ?_
  have heq : (N : ℝ) / (D : ℝ) + 1 / (4 : ℝ) ^ N + 1 / (D : ℝ) =
      ((N + 1 : ℕ) : ℝ) / (D : ℝ) + 1 / (4 : ℝ) ^ N := by
    push_cast; ring
  rw [heq]

lemma logCoshFP_approx (V : ℕ) {D N : ℕ} (hD : 0 < D) :
    |(logCoshFP V D N : ℝ) / (D : ℝ) - logCosh ((V : ℝ) / (D : ℝ))| ≤
      ((2 * (2 * V / D + 1) + 2 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) / (D : ℝ) + 1 / (4 : ℝ) ^ N) := by
  set δ : ℝ := ((N + 1 : ℕ) : ℝ) / (D : ℝ) + 1 / (4 : ℝ) ^ N
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hpow94 : (1 : ℝ) / (9 : ℝ) ^ N ≤ 1 / (4 : ℝ) ^ N := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) N
  have hND : (N : ℝ) / (D : ℝ) + 1 / (9 : ℝ) ^ N ≤ δ := by
    dsimp [δ]; push_cast
    have : (0 : ℝ) ≤ 1 / (D : ℝ) := by positivity
    linarith [show ((N : ℝ) + 1) / (D : ℝ) = (N : ℝ) / (D : ℝ) + 1 / (D : ℝ) by ring]
  -- Error of `expNegFP (2 * V) D N`
  have hexp := expNegFP_approx (2 * V) (N := N) hD
  have hexp_le := expNegFP_le_D (2 * V) (N := N) hD
  set ehat := expNegFP (2 * V) D N
  -- Error of `lnRatFP (D + ehat) D D N`
  have hln := lnRatFP_bounds (A := D + ehat) (B := D) (N := N) hD (Nat.le_add_right D ehat)
    (by omega) hD
  have hln_abs : |(lnRatFP (D + ehat) D D N : ℝ) / (D : ℝ) -
      Real.log (1 + (ehat : ℝ) / (D : ℝ))| ≤ δ := by
    have hfrac : ((D + ehat : ℕ) : ℝ) / (D : ℝ) = 1 + (ehat : ℝ) / (D : ℝ) := by
      push_cast; rw [add_div, div_self (ne_of_gt hDpos)]
    rw [hfrac] at hln
    rw [abs_le]; constructor <;> linarith [hln.1, hln.2]
  -- Lipschitz of `ln(1 + ·)`
  have hlip : |Real.log (1 + (ehat : ℝ) / (D : ℝ)) -
      Real.log (1 + Real.exp (-(2 * ((V : ℝ) / (D : ℝ)))))| ≤
      ((2 * (2 * V / D + 1) : ℕ) : ℝ) * δ := by
    have harg : -(2 * ((V : ℝ) / (D : ℝ))) = -((2 * V : ℕ) : ℝ) / (D : ℝ) := by
      push_cast; ring
    rw [harg]
    have h1 := abs_log_one_add_sub_le (x := (ehat : ℝ) / (D : ℝ))
      (y := Real.exp (-((2 * V : ℕ) : ℝ) / (D : ℝ))) (by positivity) (le_of_lt (Real.exp_pos _))
    exact le_trans h1 (by simpa [ehat, δ] using hexp)
  -- Error of `ln2FP D N`
  have hln2 := lnRatFP_bounds (A := 2) (B := 1) (N := N) (by decide) (by decide) (by decide) hD
  have hln2_abs : |(ln2FP D N : ℝ) / (D : ℝ) - Real.log 2| ≤ δ := by
    unfold ln2FP
    simp only [Nat.cast_ofNat, Nat.cast_one, div_one] at hln2
    rw [abs_le]; constructor <;> linarith [hln2.1, hln2.2]
  -- Combine via `natSub_div_approx`
  unfold logCoshFP
  refine natSub_div_approx (V + lnRatFP (D + ehat) D D N) (ln2FP D N) D hD
    (logCosh_nonneg _) ?_
  rw [logCosh_eq_add_log_one_add_exp]
  have hsplit : (((V + lnRatFP (D + ehat) D D N : ℕ) : ℝ) - (ln2FP D N : ℝ)) / (D : ℝ) -
      ((V : ℝ) / (D : ℝ) + Real.log (1 + Real.exp (-(2 * ((V : ℝ) / (D : ℝ))))) - Real.log 2) =
      ((lnRatFP (D + ehat) D D N : ℝ) / (D : ℝ) - Real.log (1 + (ehat : ℝ) / (D : ℝ))) +
      (Real.log (1 + (ehat : ℝ) / (D : ℝ)) - Real.log (1 + Real.exp (-(2 * ((V : ℝ) / (D : ℝ)))))) -
      ((ln2FP D N : ℝ) / (D : ℝ) - Real.log 2) := by
    push_cast; ring
  rw [hsplit]
  have htri1 := abs_sub_le
    (((lnRatFP (D + ehat) D D N : ℝ) / (D : ℝ) - Real.log (1 + (ehat : ℝ) / (D : ℝ))) +
      (Real.log (1 + (ehat : ℝ) / (D : ℝ)) - Real.log (1 + Real.exp (-(2 * ((V : ℝ) / (D : ℝ)))))))
    0 ((ln2FP D N : ℝ) / (D : ℝ) - Real.log 2)
  have htri2 := abs_add_le
    ((lnRatFP (D + ehat) D D N : ℝ) / (D : ℝ) - Real.log (1 + (ehat : ℝ) / (D : ℝ)))
    (Real.log (1 + (ehat : ℝ) / (D : ℝ)) - Real.log (1 + Real.exp (-(2 * ((V : ℝ) / (D : ℝ))))))
  have hcast : ((2 * (2 * V / D + 1) + 2 : ℕ) : ℝ) * δ =
      ((2 * (2 * V / D + 1) : ℕ) : ℝ) * δ + δ + δ := by push_cast; ring
  rw [hcast]
  calc |((lnRatFP (D + ehat) D D N : ℝ) / (D : ℝ) - Real.log (1 + (ehat : ℝ) / (D : ℝ))) +
          (Real.log (1 + (ehat : ℝ) / (D : ℝ)) - Real.log (1 + Real.exp (-(2 * ((V : ℝ) / (D : ℝ)))))) -
          ((ln2FP D N : ℝ) / (D : ℝ) - Real.log 2)|
      ≤ |((lnRatFP (D + ehat) D D N : ℝ) / (D : ℝ) - Real.log (1 + (ehat : ℝ) / (D : ℝ))) +
          (Real.log (1 + (ehat : ℝ) / (D : ℝ)) - Real.log (1 + Real.exp (-(2 * ((V : ℝ) / (D : ℝ))))))| +
        |(ln2FP D N : ℝ) / (D : ℝ) - Real.log 2| := abs_sub _ _
    _ ≤ |(lnRatFP (D + ehat) D D N : ℝ) / (D : ℝ) - Real.log (1 + (ehat : ℝ) / (D : ℝ))| +
        |Real.log (1 + (ehat : ℝ) / (D : ℝ)) - Real.log (1 + Real.exp (-(2 * ((V : ℝ) / (D : ℝ)))))| +
        |(ln2FP D N : ℝ) / (D : ℝ) - Real.log 2| := by linarith [htri2]
    _ ≤ δ + ((2 * (2 * V / D + 1) : ℕ) : ℝ) * δ + δ := by linarith [hln_abs, hlip, hln2_abs]
    _ = ((2 * (2 * V / D + 1) : ℕ) : ℝ) * δ + δ + δ := by ring

/-! ### 5. Truncation, 1-Lipschitzness, and Full Decision Correctness -/

lemma kappa_lt_half_pDen {pNum pDen : ℕ} (hpN : 0 < pNum) (hp2 : 2 * pNum < pDen) :
    kappa ((pNum : ℝ) / (pDen : ℝ)) < (pDen : ℝ) / 2 := by
  unfold kappa
  have hpDpos : (0 : ℝ) < (pDen : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpNpos : (0 : ℝ) < (pNum : ℝ) := Nat.cast_pos.mpr hpN
  have h1p : (1 - (pNum : ℝ) / (pDen : ℝ)) / ((pNum : ℝ) / (pDen : ℝ)) =
      ((pDen : ℝ) - (pNum : ℝ)) / (pNum : ℝ) := by
    field_simp [ne_of_gt hpDpos, ne_of_gt hpNpos]
  rw [h1p]
  have hpos : 0 < ((pDen : ℝ) - (pNum : ℝ)) / (pNum : ℝ) := by
    apply div_pos _ hpNpos
    have : (pNum : ℝ) < (pDen : ℝ) := Nat.cast_lt.mpr (by omega)
    linarith
  have hle1 : Real.log (((pDen : ℝ) - (pNum : ℝ)) / (pNum : ℝ)) ≤
      ((pDen : ℝ) - (pNum : ℝ)) / (pNum : ℝ) - 1 := Real.log_le_sub_one_of_pos hpos
  have hle2 : ((pDen : ℝ) - (pNum : ℝ)) / (pNum : ℝ) ≤ (pDen : ℝ) := by
    rw [div_le_iff₀ hpNpos]
    have h1 : (1 : ℝ) ≤ (pNum : ℝ) := by exact_mod_cast hpN
    nlinarith
  linarith

lemma zeroRateExp_lt_pDen {pNum pDen : ℕ} (hpN : 0 < pNum) (hp2 : 2 * pNum < pDen) :
    zeroRateExp ((pNum : ℝ) / (pDen : ℝ)) < (pDen : ℝ) := by
  have hpDpos : (0 : ℝ) < (pDen : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp0 : 0 < (pNum : ℝ) / (pDen : ℝ) := div_pos (Nat.cast_pos.mpr hpN) hpDpos
  have hp1 : (pNum : ℝ) / (pDen : ℝ) < 1 / 2 := by
    rw [div_lt_div_iff₀ hpDpos (by norm_num : (0 : ℝ) < 2)]
    have : (2 : ℝ) * (pNum : ℝ) < (pDen : ℝ) := by exact_mod_cast hp2
    linarith
  rw [zeroRateExp_eq_logCosh hp0 hp1]
  have hkap_pos : 0 < kappa ((pNum : ℝ) / (pDen : ℝ)) := kappa_pos hp0 hp1
  have hkap_lt := kappa_lt_half_pDen hpN hp2
  have hlc_le : logCosh (kappa ((pNum : ℝ) / (pDen : ℝ))) ≤ kappa ((pNum : ℝ) / (pDen : ℝ)) :=
    logCosh_le_self (le_of_lt hkap_pos)
  have hlc3 : 0 ≤ logCosh (kappa ((pNum : ℝ) / (pDen : ℝ)) / 3) := logCosh_nonneg _
  have hln2 : (1 : ℝ) / 2 < Real.log 2 := lt_of_lt_of_le (by norm_num) two_thirds_le_log_two
  rw [div_lt_iff₀ log2_pos_denom]
  nlinarith

lemma zeroRateExp_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) : 0 ≤ zeroRateExp p := by
  obtain ⟨aStar, ha3, haEq⟩ := exists_unique_aStar hp0 hp1
  rw [← haEq, ← B_func_one p]
  exact le_of_lt (strictMonoOn_B_func hp0 hp1 (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr (by linarith)) (by linarith))

lemma B_func_nonneg {p a : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (ha : 1 ≤ a) :
    0 ≤ B_func p a := by
  rw [← B_func_one p]
  exact (strictMonoOn_B_func hp0 hp1).monotoneOn (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr ha) ha

/-- Global 1-Lipschitzness of `Φ(p, R, a) = min(E₀(p), B(p, a)) - (a - 1) * R` on `[1, ∞)`. -/
lemma dualObj_lipschitz {p R a₁ a₂ : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 < R) (hRC : R < bscCapacity p) (ha₁ : 1 ≤ a₁) (ha₂ : a₁ ≤ a₂) :
    |(min (zeroRateExp p) (B_func p a₂) - (a₂ - 1) * R) -
     (min (zeroRateExp p) (B_func p a₁) - (a₁ - 1) * R)| ≤ a₂ - a₁ := by
  have hBdiff : 0 ≤ B_func p a₂ - B_func p a₁ ∧ B_func p a₂ - B_func p a₁ ≤ a₂ - a₁ := by
    rcases eq_or_lt_of_le ha₂ with rfl | hlt
    · simp
    · have hcont : ContinuousOn (B_func p) (Set.Icc a₁ a₂) := fun x hx =>
        (hasDerivAt_B_func hp0 hp1 (by linarith [hx.1])).continuousAt.continuousWithinAt
      have hdiff : ∀ x ∈ Set.Ioo a₁ a₂, HasDerivAt (B_func p) (RParam p x) x := fun x hx =>
        hasDerivAt_B_func hp0 hp1 (by linarith [hx.1])
      obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (B_func p) (RParam p) hlt hcont hdiff
      have hval : B_func p a₂ - B_func p a₁ = RParam p c * (a₂ - a₁) :=
        ((eq_div_iff (by linarith)).mp hceq).symm
      have hc1 : 1 ≤ c := le_trans ha₁ (le_of_lt hc.1)
      have hRc0 : 0 < RParam p c := RParam_pos hp0 hp1 hc1
      have hRc1 : RParam p c ≤ 1 := by
        have hleC : RParam p c ≤ bscCapacity p := by
          rw [← RParam_one hp0 hp1]
          exact (strictAntiOn_RParam hp0 hp1).antitoneOn (Set.mem_Ici.mpr le_rfl)
            (Set.mem_Ici.mpr hc1) hc1
        linarith [bscCapacity_lt_one hp0 hp1]
      rw [hval]
      constructor <;> nlinarith
  have hmin_ge : min (zeroRateExp p) (B_func p a₁) ≤ min (zeroRateExp p) (B_func p a₂) :=
    min_le_min le_rfl (by linarith [hBdiff.1])
  have hmin_le : min (zeroRateExp p) (B_func p a₂) - min (zeroRateExp p) (B_func p a₁) ≤ a₂ - a₁ := by
    have h1 := abs_min_sub_min_le (zeroRateExp p) (B_func p a₂) (zeroRateExp p) (B_func p a₁)
    rw [sub_self, abs_zero, abs_of_nonneg hBdiff.1, max_eq_right hBdiff.1] at h1
    exact le_trans (le_trans (le_abs_self _) h1) hBdiff.2
  have hRlt1 : R < 1 := lt_trans hRC (bscCapacity_lt_one hp0 hp1)
  have hRterm0 : 0 ≤ (a₂ - a₁) * R := by nlinarith
  have hRterm1 : (a₂ - a₁) * R ≤ a₂ - a₁ := by nlinarith
  rw [abs_le]
  constructor <;> linarith

/-- Helper for division approximation `|(D * A_hat) / B_hat / D - A / B|`. -/
lemma fpDiv_approx {Ahat Bhat D : ℕ} (hD : 0 < D) {A B εA εB M : ℝ}
    (hA0 : 0 ≤ A) (hAM : A ≤ M) (hB_ge : (1 : ℝ) / 2 ≤ B)
    (hAerr : |(Ahat : ℝ) / (D : ℝ) - A| ≤ εA)
    (hBerr : |(Bhat : ℝ) / (D : ℝ) - B| ≤ εB)
    (hBhat_ge : (1 : ℝ) / 2 ≤ (Bhat : ℝ) / (D : ℝ)) :
    |(((D * Ahat) / Bhat : ℕ) : ℝ) / (D : ℝ) - A / B| ≤
      1 / (D : ℝ) + 2 * εA + 4 * M * εB := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hBhat_pos_r : (0 : ℝ) < (Bhat : ℝ) / (D : ℝ) := by linarith
  have hBhat_pos : 0 < Bhat := by
    have : (0 : ℝ) < (Bhat : ℝ) := by
      have := mul_pos hBhat_pos_r hDpos
      rwa [div_mul_cancel₀ _ (ne_of_gt hDpos)] at this
    exact Nat.cast_pos.mp this
  have hdiv := natDiv_abs_sub_le (D * Ahat) Bhat hBhat_pos
  have hstep1 : |(((D * Ahat) / Bhat : ℕ) : ℝ) / (D : ℝ) -
      ((Ahat : ℝ) / (D : ℝ)) / ((Bhat : ℝ) / (D : ℝ))| ≤ 1 / (D : ℝ) := by
    have heq : ((D * Ahat : ℕ) : ℝ) / (Bhat : ℝ) / (D : ℝ) =
        ((Ahat : ℝ) / (D : ℝ)) / ((Bhat : ℝ) / (D : ℝ)) := by
      push_cast
      have hBne : (Bhat : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hBhat_pos)
      field_simp [ne_of_gt hDpos, hBne]
    rw [← heq, ← sub_div, abs_div, abs_of_pos hDpos]
    exact div_le_div_of_nonneg_right hdiv (le_of_lt hDpos)
  set x := (Ahat : ℝ) / (D : ℝ)
  set y := (Bhat : ℝ) / (D : ℝ)
  have hstep2 : |x / y - A / B| ≤ 2 * εA + 4 * M * εB := by
    have hBpos : 0 < B := by linarith
    have hsplit : x / y - A / B = (x - A) / y + A * (B - y) / (y * B) := by
      field_simp [ne_of_gt hBhat_pos_r, ne_of_gt hBpos]
      ring
    rw [hsplit]
    have h1 : |(x - A) / y| ≤ 2 * εA := by
      rw [abs_div, abs_of_pos hBhat_pos_r, div_le_iff₀ hBhat_pos_r]
      have : 0 ≤ εA := le_trans (abs_nonneg _) hAerr
      nlinarith
    have h2 : |A * (B - y) / (y * B)| ≤ 4 * M * εB := by
      rw [abs_div, abs_mul, abs_of_nonneg hA0, abs_of_pos (mul_pos hBhat_pos_r hBpos),
          div_le_iff₀ (mul_pos hBhat_pos_r hBpos)]
      have hBy : |B - y| ≤ εB := by rw [abs_sub_comm]; exact hBerr
      have hεB : 0 ≤ εB := le_trans (abs_nonneg _) hBerr
      have hM0 : 0 ≤ M := le_trans hA0 hAM
      have hyB : (1 : ℝ) / 4 ≤ y * B := by nlinarith
      have hm1 : A * |B - y| ≤ M * εB := mul_le_mul hAM hBy (abs_nonneg _) hM0
      have hm2 : (M * εB) * ((1 : ℝ) / 4) ≤ (M * εB) * (y * B) :=
        mul_le_mul_of_nonneg_left hyB (mul_nonneg hM0 hεB)
      linarith
    exact le_trans (abs_add_le _ _) (by linarith)
  exact le_trans (abs_sub_le _ (x / y) _) (by linarith)

private lemma ln2FP_err_and_bounds {D N : ℕ} (hD : 0 < D)
    (hδ_small : ((N + 1 : ℕ) : ℝ) / (D : ℝ) + 1 / (4 : ℝ) ^ N ≤ 1 / 100) :
    let δ : ℝ := ((N + 1 : ℕ) : ℝ) / (D : ℝ) + 1 / (4 : ℝ) ^ N
    |(ln2FP D N : ℝ) / (D : ℝ) - Real.log 2| ≤ δ ∧
      (1 : ℝ) / 2 ≤ Real.log 2 ∧
      (1 : ℝ) / 2 ≤ (ln2FP D N : ℝ) / (D : ℝ) := by
  intro δ
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hpow94 : (1 : ℝ) / (9 : ℝ) ^ N ≤ 1 / (4 : ℝ) ^ N :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) (by norm_num) N)
  have hND9_le : (N : ℝ) / (D : ℝ) + 1 / (9 : ℝ) ^ N ≤ δ := by
    dsimp [δ]; push_cast
    have : (0 : ℝ) ≤ 1 / (D : ℝ) := by positivity
    linarith [show ((N : ℝ) + 1) / (D : ℝ) = (N : ℝ) / (D : ℝ) + 1 / (D : ℝ) by ring]
  have hln2_b := lnRatFP_bounds (A := 2) (B := 1) (N := N) (by decide) (by decide) (by decide) hD
  have hln2_err : |(ln2FP D N : ℝ) / (D : ℝ) - Real.log 2| ≤ δ := by
    unfold ln2FP; simp only [Nat.cast_ofNat, Nat.cast_one, div_one] at hln2_b
    rw [abs_le]; constructor <;> linarith [hln2_b.1, hln2_b.2]
  have hln2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := le_trans (by norm_num) two_thirds_le_log_two
  have hln2hat_ge : (1 : ℝ) / 2 ≤ (ln2FP D N : ℝ) / (D : ℝ) := by
    have := (abs_le.mp hln2_err).1
    linarith [two_thirds_le_log_two]
  exact ⟨hln2_err, hln2_ge, hln2hat_ge⟩

private lemma kappaFP_approx {pNum pDen D N : ℕ}
    (hpN : 0 < pNum) (hp2 : 2 * pNum < pDen) (hD : 0 < D) :
    let p := (pNum : ℝ) / (pDen : ℝ)
    let δ : ℝ := ((N + 1 : ℕ) : ℝ) / (D : ℝ) + 1 / (4 : ℝ) ^ N
    let kap := kappaFP pNum pDen D N
    |(kap : ℝ) / (D : ℝ) - kappa p| ≤ (pDen : ℝ) * δ ∧
      (∀ V : ℕ, V ≤ kap →
        |(logCoshFP V D N : ℝ) / (D : ℝ) - logCosh ((V : ℝ) / (D : ℝ))| ≤
          6 * (pDen : ℝ) * δ) ∧
      |(logCoshFP kap D N : ℝ) / (D : ℝ) - logCosh (kappa p)| ≤ 7 * (pDen : ℝ) * δ := by
  intro p δ kap
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hpDpos : (0 : ℝ) < (pDen : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpDen_ge2 : (2 : ℝ) ≤ (pDen : ℝ) := by exact_mod_cast (by omega : 2 ≤ pDen)
  have hδ_nn : 0 ≤ δ := by dsimp [δ]; positivity
  have hinvD_le : 1 / (D : ℝ) ≤ δ := by
    dsimp [δ]; push_cast
    have : (0 : ℝ) ≤ (N : ℝ) / (D : ℝ) := by positivity
    have : (0 : ℝ) ≤ 1 / (4 : ℝ) ^ N := by positivity
    linarith [show ((N : ℝ) + 1) / (D : ℝ) = (N : ℝ) / (D : ℝ) + 1 / (D : ℝ) by ring]
  have hδ_le_half_pDen : δ ≤ ((pDen : ℝ) / 2) * δ := by nlinarith
  have hpow94 : (1 : ℝ) / (9 : ℝ) ^ N ≤ 1 / (4 : ℝ) ^ N :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) (by norm_num) N)
  have hND9_le : (N : ℝ) / (D : ℝ) + 1 / (9 : ℝ) ^ N ≤ δ := by
    dsimp [δ]; push_cast
    have : (0 : ℝ) ≤ 1 / (D : ℝ) := by positivity
    linarith [show ((N : ℝ) + 1) / (D : ℝ) = (N : ℝ) / (D : ℝ) + 1 / (D : ℝ) by ring]
  have hln_kap := lnPosFP_bounds (A := pDen - pNum) (B := pNum) (N := N) hpN (by omega) hD
  have h1mp : ((pDen - pNum : ℕ) : ℝ) / (pNum : ℝ) = (1 - p) / p := by
    dsimp [p]
    rw [Nat.cast_sub (by omega : pNum ≤ pDen)]
    field_simp [ne_of_gt hpDpos, ne_of_gt (Nat.cast_pos.mpr hpN)]
  rw [h1mp] at hln_kap
  have hk_lt : floorLog2Div (pDen - pNum) pNum + 1 ≤ pDen := by
    have hspec := (floorLog2Div_spec (A := pDen - pNum) (B := pNum) hpN (by omega)).1
    set k := floorLog2Div (pDen - pNum) pNum
    have h1 : k < 2 ^ k := Nat.lt_two_pow_self
    have h2 : 2 ^ k ≤ pNum * 2 ^ k := Nat.le_mul_of_pos_left _ hpN
    omega
  have hkap_err : |(kap : ℝ) / (D : ℝ) - kappa p| ≤ (pDen : ℝ) * δ := by
    have hdiv := natDiv_abs_sub_le (lnPosFP (pDen - pNum) pNum D N) 2 (by decide)
    have hdiv' : |(kap : ℝ) / (D : ℝ) - ((lnPosFP (pDen - pNum) pNum D N : ℝ) / (D : ℝ)) / 2| ≤
        1 / (D : ℝ) := by
      have heq : (lnPosFP (pDen - pNum) pNum D N : ℝ) / 2 / (D : ℝ) =
          ((lnPosFP (pDen - pNum) pNum D N : ℝ) / (D : ℝ)) / 2 := by ring
      rw [← heq, show kap = lnPosFP (pDen - pNum) pNum D N / 2 from rfl,
          ← sub_div, abs_div, abs_of_pos hDpos]
      exact div_le_div_of_nonneg_right (by simpa using hdiv) (le_of_lt hDpos)
    have h2 : |((lnPosFP (pDen - pNum) pNum D N : ℝ) / (D : ℝ)) / 2 - kappa p| ≤
        ((pDen : ℝ) / 2) * δ := by
      unfold kappa
      have hk_r : ((floorLog2Div (pDen - pNum) pNum + 1 : ℕ) : ℝ) ≤ (pDen : ℝ) :=
        Nat.cast_le.mpr hk_lt
      have hprod_le : ((floorLog2Div (pDen - pNum) pNum + 1 : ℕ) : ℝ) *
          ((N : ℝ) / (D : ℝ) + 1 / (9 : ℝ) ^ N) ≤ (pDen : ℝ) * δ :=
        mul_le_mul hk_r hND9_le (by positivity) (by positivity)
      rw [abs_le]
      constructor <;> linarith [hln_kap.1, hln_kap.2]
    have htri := abs_sub_le ((kap : ℝ) / (D : ℝ))
      (((lnPosFP (pDen - pNum) pNum D N : ℝ) / (D : ℝ)) / 2) (kappa p)
    linarith
  have hkap_le_half : (kap : ℝ) / (D : ℝ) ≤ (pDen : ℝ) / 2 := by
    have hdiv1 := (natDiv_bounds (lnPosFP (pDen - pNum) pNum D N) 2 (by decide)).1
    push_cast at hdiv1
    have hkap_le : (kap : ℝ) / (D : ℝ) ≤ ((lnPosFP (pDen - pNum) pNum D N : ℝ) / (D : ℝ)) / 2 := by
      have h1 : (kap : ℝ) ≤ (lnPosFP (pDen - pNum) pNum D N : ℝ) / 2 := hdiv1
      have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hDpos)
      linarith [show (lnPosFP (pDen - pNum) pNum D N : ℝ) / 2 / (D : ℝ) =
        ((lnPosFP (pDen - pNum) pNum D N : ℝ) / (D : ℝ)) / 2 by ring]
    have hkap_lt : (1 / 2 : ℝ) * Real.log ((1 - p) / p) < (pDen : ℝ) / 2 := by
      simpa [kappa, p] using kappa_lt_half_pDen hpN hp2
    linarith [hln_kap.1]
  have hlc_bound : ∀ V : ℕ, V ≤ kap →
      |(logCoshFP V D N : ℝ) / (D : ℝ) - logCosh ((V : ℝ) / (D : ℝ))| ≤ 6 * (pDen : ℝ) * δ := by
    intro V hV
    have h1 := logCoshFP_approx V (N := N) hD
    have h2VD : 2 * V / D ≤ pDen := by
      have hreal : ((2 * V / D : ℕ) : ℝ) ≤ (pDen : ℝ) := by
        calc ((2 * V / D : ℕ) : ℝ) ≤ ((2 * V : ℕ) : ℝ) / (D : ℝ) := (natDiv_bounds _ _ hD).1
          _ = 2 * ((V : ℝ) / (D : ℝ)) := by push_cast; ring
          _ ≤ 2 * ((kap : ℝ) / (D : ℝ)) := by gcongr
          _ ≤ (pDen : ℝ) := by linarith
      exact Nat.cast_le.mp hreal
    have hc : ((2 * (2 * V / D + 1) + 2 : ℕ) : ℝ) ≤ 6 * (pDen : ℝ) := by
      have : 2 * (2 * V / D + 1) + 2 ≤ 6 * pDen := by omega
      exact_mod_cast this
    exact le_trans h1 (mul_le_mul_of_nonneg_right hc hδ_nn)
  have hlc_kap : |(logCoshFP kap D N : ℝ) / (D : ℝ) - logCosh (kappa p)| ≤ 7 * (pDen : ℝ) * δ := by
    have h1 := hlc_bound kap le_rfl
    have h2 := le_trans (abs_logCosh_sub_le ((kap : ℝ) / (D : ℝ)) (kappa p)) hkap_err
    exact le_trans (abs_sub_le _ (logCosh ((kap : ℝ) / (D : ℝ))) _) (by linarith)
  exact ⟨hkap_err, hlc_bound, hlc_kap⟩

private lemma E0_fp_approx {pNum pDen D N : ℕ}
    (hpN : 0 < pNum) (hp2 : 2 * pNum < pDen) (hD : 0 < D)
    (hδ_small : ((N + 1 : ℕ) : ℝ) / (D : ℝ) + 1 / (4 : ℝ) ^ N ≤ 1 / 100) :
    let p := (pNum : ℝ) / (pDen : ℝ)
    let δ : ℝ := ((N + 1 : ℕ) : ℝ) / (D : ℝ) + 1 / (4 : ℝ) ^ N
    |(E0_fp pNum pDen D N : ℝ) / (D : ℝ) - zeroRateExp p| ≤ 35 * (pDen : ℝ) * δ := by
  intro p δ
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hpDpos : (0 : ℝ) < (pDen : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp0 : 0 < p := div_pos (Nat.cast_pos.mpr hpN) hpDpos
  have hp1 : p < 1 / 2 := by
    dsimp [p]; rw [div_lt_div_iff₀ hpDpos (by norm_num : (0 : ℝ) < 2)]
    have : (2 : ℝ) * (pNum : ℝ) < (pDen : ℝ) := by exact_mod_cast hp2
    linarith
  have hpDen_ge2 : (2 : ℝ) ≤ (pDen : ℝ) := by exact_mod_cast (by omega : 2 ≤ pDen)
  have hδ_nn : 0 ≤ δ := by dsimp [δ]; positivity
  have hinvD_le : 1 / (D : ℝ) ≤ δ := by
    dsimp [δ]; push_cast
    have : (0 : ℝ) ≤ (N : ℝ) / (D : ℝ) := by positivity
    have : (0 : ℝ) ≤ 1 / (4 : ℝ) ^ N := by positivity
    linarith [show ((N : ℝ) + 1) / (D : ℝ) = (N : ℝ) / (D : ℝ) + 1 / (D : ℝ) by ring]
  have hδ_le_half_pDen : δ ≤ ((pDen : ℝ) / 2) * δ := by nlinarith
  have hpδ_nn : 0 ≤ (pDen : ℝ) * δ := mul_nonneg (le_of_lt hpDpos) hδ_nn
  have h1D_le_pδ : 1 / (D : ℝ) ≤ (pDen : ℝ) * δ := by linarith
  obtain ⟨hln2_err, hln2_ge, hln2hat_ge⟩ := ln2FP_err_and_bounds hD hδ_small
  obtain ⟨hkap_err, hlc_bound, hlc_kap⟩ := kappaFP_approx hpN hp2 hD
  set kap := kappaFP pNum pDen D N
  have hE0_num_nn : 0 ≤ logCosh (kappa p) - logCosh (kappa p / 3) := by
    have h0 := zeroRateExp_nonneg hp0 hp1
    rw [zeroRateExp_eq_logCosh hp0 hp1] at h0
    exact (div_nonneg_iff.mp h0).resolve_right (fun h => by linarith [log2_pos_denom]) |>.1
  have hE0_num : |(E0_numer_fp pNum pDen D N : ℝ) / (D : ℝ) -
      (logCosh (kappa p) - logCosh (kappa p / 3))| ≤ 15 * (pDen : ℝ) * δ := by
    unfold E0_numer_fp
    refine natSub_div_approx _ _ D hD hE0_num_nn ?_
    have h1 := hlc_bound (kap / 3) (Nat.div_le_self kap 3)
    have hdiv3 := natDiv_abs_sub_le kap 3 (by decide)
    have harg3 : |((kap / 3 : ℕ) : ℝ) / (D : ℝ) - kappa p / 3| ≤ (pDen : ℝ) * δ := by
      have h3a : |((kap / 3 : ℕ) : ℝ) / (D : ℝ) - ((kap : ℝ) / (D : ℝ)) / 3| ≤ 1 / (D : ℝ) := by
        have heq : ((kap : ℝ) / 3) / (D : ℝ) = ((kap : ℝ) / (D : ℝ)) / 3 := by ring
        rw [← heq, ← sub_div, abs_div, abs_of_pos hDpos]
        exact div_le_div_of_nonneg_right (by simpa using hdiv3) (le_of_lt hDpos)
      have h3b : |((kap : ℝ) / (D : ℝ)) / 3 - kappa p / 3| ≤ (pDen : ℝ) * δ / 3 := by
        rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        exact div_le_div_of_nonneg_right hkap_err (by norm_num)
      have htri := abs_sub_le (((kap / 3 : ℕ) : ℝ) / (D : ℝ)) (((kap : ℝ) / (D : ℝ)) / 3) (kappa p / 3)
      linarith only [htri, h3a, h3b, hinvD_le, hδ_le_half_pDen, hpδ_nn]
    have hlc3 : |(logCoshFP (kap / 3) D N : ℝ) / (D : ℝ) - logCosh (kappa p / 3)| ≤
        7 * (pDen : ℝ) * δ := by
      have h2 := le_trans (abs_logCosh_sub_le (((kap / 3 : ℕ) : ℝ) / (D : ℝ)) (kappa p / 3)) harg3
      exact le_trans (abs_sub_le _ (logCosh (((kap / 3 : ℕ) : ℝ) / (D : ℝ))) _) (by linarith)
    rw [sub_div]
    have hsp : (logCoshFP kap D N : ℝ) / (D : ℝ) - (logCoshFP (kap / 3) D N : ℝ) / (D : ℝ) -
        (logCosh (kappa p) - logCosh (kappa p / 3)) =
        ((logCoshFP kap D N : ℝ) / (D : ℝ) - logCosh (kappa p)) -
        ((logCoshFP (kap / 3) D N : ℝ) / (D : ℝ) - logCosh (kappa p / 3)) := by ring
    rw [hsp]
    exact le_trans (abs_sub _ _) (by linarith [hlc_kap, hlc3])
  have hE0_num_le : logCosh (kappa p) - logCosh (kappa p / 3) ≤ (pDen : ℝ) := by
    have := kappa_lt_half_pDen hpN hp2
    have := logCosh_le_self (le_of_lt (kappa_pos hp0 hp1))
    have := logCosh_nonneg (kappa p / 3)
    linarith
  rw [zeroRateExp_eq_logCosh hp0 hp1]
  unfold E0_fp
  have h := fpDiv_approx hD hE0_num_nn hE0_num_le hln2_ge hE0_num hln2_err hln2hat_ge
  linarith only [h, h1D_le_pδ]

private lemma B_fp_approx {pNum pDen rDen D N Q j : ℕ}
    (hpN : 0 < pNum) (hp2 : 2 * pNum < pDen) (hD : 0 < D) (hQ : 0 < Q)
    (hj : j ≤ Q * (pDen * rDen))
    (hδ_small : ((N + 1 : ℕ) : ℝ) / (D : ℝ) + 1 / (4 : ℝ) ^ N ≤ 1 / 100) :
    let p := (pNum : ℝ) / (pDen : ℝ)
    let a := ((Q + j : ℕ) : ℝ) / (Q : ℝ)
    let Amax : ℕ := 1 + pDen * rDen
    let δ : ℝ := ((N + 1 : ℕ) : ℝ) / (D : ℝ) + 1 / (4 : ℝ) ^ N
    |(B_fp pNum pDen D N Q j : ℝ) / (D : ℝ) - B_func p a| ≤
      37 * (Amax : ℝ) * (pDen : ℝ) * δ := by
  intro p a Amax δ
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hpDpos : (0 : ℝ) < (pDen : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp0 : 0 < p := div_pos (Nat.cast_pos.mpr hpN) hpDpos
  have hp1 : p < 1 / 2 := by
    dsimp [p]; rw [div_lt_div_iff₀ hpDpos (by norm_num : (0 : ℝ) < 2)]
    have : (2 : ℝ) * (pNum : ℝ) < (pDen : ℝ) := by exact_mod_cast hp2
    linarith
  have ha1 : 1 ≤ a := by
    dsimp [a]; rw [one_le_div hQpos]; exact_mod_cast Nat.le_add_right Q j
  have ha_le : a ≤ (Amax : ℝ) := by
    dsimp [a, Amax]
    rw [div_le_iff₀ hQpos]
    have : Q + j ≤ (1 + pDen * rDen) * Q := by nlinarith
    exact_mod_cast this
  have hAmax_ge1 : (1 : ℝ) ≤ (Amax : ℝ) := by dsimp [Amax]; exact_mod_cast Nat.le_add_right 1 _
  have hpDen_ge2 : (2 : ℝ) ≤ (pDen : ℝ) := by exact_mod_cast (by omega : 2 ≤ pDen)
  have hδ_nn : 0 ≤ δ := by dsimp [δ]; positivity
  have hinvD_le : 1 / (D : ℝ) ≤ δ := by
    dsimp [δ]; push_cast
    have : (0 : ℝ) ≤ (N : ℝ) / (D : ℝ) := by positivity
    have : (0 : ℝ) ≤ 1 / (4 : ℝ) ^ N := by positivity
    linarith [show ((N : ℝ) + 1) / (D : ℝ) = (N : ℝ) / (D : ℝ) + 1 / (D : ℝ) by ring]
  have hδ_le_half_pDen : δ ≤ ((pDen : ℝ) / 2) * δ := by nlinarith
  have hpδ_nn : 0 ≤ (pDen : ℝ) * δ := mul_nonneg (le_of_lt hpDpos) hδ_nn
  have h1D_le_pδ : 1 / (D : ℝ) ≤ (pDen : ℝ) * δ := by linarith
  have hpδ_le_Apδ : (pDen : ℝ) * δ ≤ (Amax : ℝ) * (pDen : ℝ) * δ := by
    have := mul_le_mul_of_nonneg_right hAmax_ge1 hpδ_nn
    linarith
  have h1D_le_Apδ : 1 / (D : ℝ) ≤ (Amax : ℝ) * (pDen : ℝ) * δ := le_trans h1D_le_pδ hpδ_le_Apδ
  have ha_pδ_le : a * ((pDen : ℝ) * δ) ≤ (Amax : ℝ) * (pDen : ℝ) * δ := by
    have := mul_le_mul_of_nonneg_right ha_le hpδ_nn
    linarith
  obtain ⟨hln2_err, hln2_ge, hln2hat_ge⟩ := ln2FP_err_and_bounds hD hδ_small
  obtain ⟨hkap_err, hlc_bound, hlc_kap⟩ := kappaFP_approx hpN hp2 hD
  set kap := kappaFP pNum pDen D N
  have hB_num_nn : 0 ≤ logCosh (kappa p) - a * logCosh (kappa p / a) := by
    have h0 := B_func_nonneg hp0 hp1 ha1
    unfold B_func at h0
    exact (div_nonneg_iff.mp h0).resolve_right (fun h => by linarith [log2_pos_denom]) |>.1
  have hB_num_le : logCosh (kappa p) - a * logCosh (kappa p / a) ≤ (pDen : ℝ) := by
    have := kappa_lt_half_pDen hpN hp2
    have := logCosh_le_self (le_of_lt (kappa_pos hp0 hp1))
    have : 0 ≤ a * logCosh (kappa p / a) := mul_nonneg (by linarith) (logCosh_nonneg _)
    linarith
  have hB_num : |(B_numer_fp pNum pDen D N Q j : ℝ) / (D : ℝ) -
      (logCosh (kappa p) - a * logCosh (kappa p / a))| ≤
      16 * (Amax : ℝ) * (pDen : ℝ) * δ := by
    unfold B_numer_fp
    refine natSub_div_approx _ _ D hD hB_num_nn ?_
    set va := (Q * kap) / (Q + j)
    have hva_le : va ≤ kap :=
      Nat.div_le_of_le_mul (Nat.mul_le_mul_right kap (Nat.le_add_right Q j))
    have hlc_va1 := hlc_bound va hva_le
    have hdiv_va := natDiv_abs_sub_le (Q * kap) (Q + j) (by omega)
    have hva_arg : |(va : ℝ) / (D : ℝ) - kappa p / a| ≤ 1 / (D : ℝ) + (pDen : ℝ) * δ / a := by
      have h1 : |(va : ℝ) / (D : ℝ) - ((kap : ℝ) / (D : ℝ)) / a| ≤ 1 / (D : ℝ) := by
        have heq : ((Q * kap : ℕ) : ℝ) / ((Q + j : ℕ) : ℝ) / (D : ℝ) =
            ((kap : ℝ) / (D : ℝ)) / a := by
          dsimp [a]; push_cast
          have hQj : ((Q : ℝ) + (j : ℝ)) ≠ 0 := by positivity
          field_simp [ne_of_gt hDpos, ne_of_gt hQpos, hQj]
        rw [← heq, show va = (Q * kap) / (Q + j) from rfl, ← sub_div, abs_div, abs_of_pos hDpos]
        exact div_le_div_of_nonneg_right hdiv_va (le_of_lt hDpos)
      have h2 : |((kap : ℝ) / (D : ℝ)) / a - kappa p / a| ≤ (pDen : ℝ) * δ / a := by
        rw [← sub_div, abs_div, abs_of_pos (by linarith : 0 < a)]
        exact div_le_div_of_nonneg_right hkap_err (by linarith)
      exact le_trans (abs_sub_le _ (((kap : ℝ) / (D : ℝ)) / a) _) (by linarith)
    have hlc_va2 : |(logCoshFP va D N : ℝ) / (D : ℝ) - logCosh (kappa p / a)| ≤
        6 * (pDen : ℝ) * δ + 1 / (D : ℝ) + (pDen : ℝ) * δ / a := by
      have h2 := le_trans (abs_logCosh_sub_le ((va : ℝ) / (D : ℝ)) (kappa p / a)) hva_arg
      exact le_trans (abs_sub_le _ (logCosh ((va : ℝ) / (D : ℝ))) _) (by linarith)
    have hdiv_mul := natDiv_abs_sub_le ((Q + j) * logCoshFP va D N) Q hQ
    have hmul_step1 : |((((Q + j) * logCoshFP va D N) / Q : ℕ) : ℝ) / (D : ℝ) -
        a * ((logCoshFP va D N : ℝ) / (D : ℝ))| ≤ 1 / (D : ℝ) := by
      have heq : (((Q + j) * logCoshFP va D N : ℕ) : ℝ) / (Q : ℝ) / (D : ℝ) =
          a * ((logCoshFP va D N : ℝ) / (D : ℝ)) := by
        dsimp [a]; push_cast; ring
      rw [← heq, ← sub_div, abs_div, abs_of_pos hDpos]
      exact div_le_div_of_nonneg_right hdiv_mul (le_of_lt hDpos)
    have hmul_step2 : |a * ((logCoshFP va D N : ℝ) / (D : ℝ)) - a * logCosh (kappa p / a)| ≤
        8 * (Amax : ℝ) * (pDen : ℝ) * δ := by
      rw [← mul_sub, abs_mul, abs_of_pos (by linarith : 0 < a)]
      have hcancel : a * ((pDen : ℝ) * δ / a) = (pDen : ℝ) * δ :=
        mul_div_cancel₀ _ (by linarith)
      calc a * |(logCoshFP va D N : ℝ) / (D : ℝ) - logCosh (kappa p / a)|
          ≤ a * (6 * (pDen : ℝ) * δ + 1 / (D : ℝ) + (pDen : ℝ) * δ / a) :=
            mul_le_mul_of_nonneg_left hlc_va2 (by linarith)
        _ = 6 * a * (pDen : ℝ) * δ + a * (1 / (D : ℝ)) + (pDen : ℝ) * δ := by
            linarith [hcancel]
        _ ≤ 6 * (Amax : ℝ) * (pDen : ℝ) * δ + (Amax : ℝ) * ((pDen : ℝ) * δ) +
            (Amax : ℝ) * (pDen : ℝ) * δ := by
            have ha1D : a * (1 / (D : ℝ)) ≤ a * ((pDen : ℝ) * δ) :=
              mul_le_mul_of_nonneg_left h1D_le_pδ (by linarith)
            linarith [ha_pδ_le, hpδ_le_Apδ]
        _ = 8 * (Amax : ℝ) * (pDen : ℝ) * δ := by ring
    have hmul_tot : |((((Q + j) * logCoshFP va D N) / Q : ℕ) : ℝ) / (D : ℝ) -
        a * logCosh (kappa p / a)| ≤ 1 / (D : ℝ) + 8 * (Amax : ℝ) * (pDen : ℝ) * δ :=
      le_trans (abs_sub_le _ (a * ((logCoshFP va D N : ℝ) / (D : ℝ))) _)
        (add_le_add hmul_step1 hmul_step2)
    rw [sub_div]
    have hsp : (logCoshFP kap D N : ℝ) / (D : ℝ) -
        ((((Q + j) * logCoshFP va D N) / Q : ℕ) : ℝ) / (D : ℝ) -
        (logCosh (kappa p) - a * logCosh (kappa p / a)) =
        ((logCoshFP kap D N : ℝ) / (D : ℝ) - logCosh (kappa p)) -
        (((((Q + j) * logCoshFP va D N) / Q : ℕ) : ℝ) / (D : ℝ) - a * logCosh (kappa p / a)) := by
      ring
    rw [hsp]
    have htri := abs_sub ((logCoshFP kap D N : ℝ) / (D : ℝ) - logCosh (kappa p))
      (((((Q + j) * logCoshFP va D N) / Q : ℕ) : ℝ) / (D : ℝ) - a * logCosh (kappa p / a))
    linarith only [htri, hlc_kap, hmul_tot, h1D_le_Apδ, hpδ_le_Apδ]
  unfold B_fp B_func
  have h := fpDiv_approx hD hB_num_nn hB_num_le hln2_ge hB_num hln2_err hln2hat_ge
  linarith only [h, h1D_le_Apδ, hpδ_le_Apδ]

/-- Pointwise fixed-point accuracy of `phi_fp` at grid point `a_j = (Q + j) / Q`. -/
lemma phi_fp_approx {pNum pDen rNum rDen D N Q j : ℕ}
    (hpN : 0 < pNum) (hp2 : 2 * pNum < pDen) (hrN : 0 < rNum) (hrD : 0 < rDen)
    (hD : 0 < D) (hQ : 0 < Q) (hj : j ≤ Q * (pDen * rDen))
    (hδ_small : ((N + 1 : ℕ) : ℝ) / (D : ℝ) + 1 / (4 : ℝ) ^ N ≤ 1 / 100) :
    let p := (pNum : ℝ) / (pDen : ℝ)
    let R := (rNum : ℝ) / (rDen : ℝ)
    let a := ((Q + j : ℕ) : ℝ) / (Q : ℝ)
    let Amax : ℕ := 1 + pDen * rDen
    let δ : ℝ := ((N + 1 : ℕ) : ℝ) / (D : ℝ) + 1 / (4 : ℝ) ^ N
    |(phi_fp pNum pDen rNum rDen D N Q j : ℝ) / (D : ℝ) -
      max 0 (min (zeroRateExp p) (B_func p a) - (a - 1) * R)| ≤
      46 * (Amax : ℝ) * (pDen : ℝ) * δ := by
  intro p R a Amax δ
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hpDpos : (0 : ℝ) < (pDen : ℝ) := Nat.cast_pos.mpr (by omega)
  have hAmax_ge1 : (1 : ℝ) ≤ (Amax : ℝ) := by dsimp [Amax]; exact_mod_cast Nat.le_add_right 1 _
  have hpDen_ge2 : (2 : ℝ) ≤ (pDen : ℝ) := by exact_mod_cast (by omega : 2 ≤ pDen)
  have hδ_nn : 0 ≤ δ := by dsimp [δ]; positivity
  have hinvD_le : 1 / (D : ℝ) ≤ δ := by
    dsimp [δ]; push_cast
    have : (0 : ℝ) ≤ (N : ℝ) / (D : ℝ) := by positivity
    have : (0 : ℝ) ≤ 1 / (4 : ℝ) ^ N := by positivity
    linarith [show ((N : ℝ) + 1) / (D : ℝ) = (N : ℝ) / (D : ℝ) + 1 / (D : ℝ) by ring]
  have hpδ_nn : 0 ≤ (pDen : ℝ) * δ := mul_nonneg (le_of_lt hpDpos) hδ_nn
  have h1D_le_pδ : 1 / (D : ℝ) ≤ (pDen : ℝ) * δ := by nlinarith
  have hpδ_le_Apδ : (pDen : ℝ) * δ ≤ (Amax : ℝ) * (pDen : ℝ) * δ := by
    have := mul_le_mul_of_nonneg_right hAmax_ge1 hpδ_nn
    linarith
  have h1D_le_Apδ : 1 / (D : ℝ) ≤ (Amax : ℝ) * (pDen : ℝ) * δ := le_trans h1D_le_pδ hpδ_le_Apδ
  set e0 := E0_fp pNum pDen D N
  set bf := B_fp pNum pDen D N Q j
  have hE0_err : |(e0 : ℝ) / (D : ℝ) - zeroRateExp p| ≤ 35 * (pDen : ℝ) * δ :=
    E0_fp_approx hpN hp2 hD hδ_small
  have hB_err : |(bf : ℝ) / (D : ℝ) - B_func p a| ≤ 37 * (Amax : ℝ) * (pDen : ℝ) * δ :=
    B_fp_approx hpN hp2 hD hQ hj hδ_small
  have hmin_err : |((Min.min e0 bf : ℕ) : ℝ) / (D : ℝ) -
      min (zeroRateExp p) (B_func p a)| ≤ 37 * (Amax : ℝ) * (pDen : ℝ) * δ := by
    have hmin_cast : ((Min.min e0 bf : ℕ) : ℝ) / (D : ℝ) =
        min ((e0 : ℝ) / (D : ℝ)) ((bf : ℝ) / (D : ℝ)) := by
      by_cases hle : e0 ≤ bf
      · have hleR : (e0 : ℝ) / (D : ℝ) ≤ (bf : ℝ) / (D : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (le_of_lt hDpos)
        rw [min_eq_left hle, min_eq_left hleR]
      · have hge : bf ≤ e0 := Nat.le_of_not_le hle
        have hgeR : (bf : ℝ) / (D : ℝ) ≤ (e0 : ℝ) / (D : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr hge) (le_of_lt hDpos)
        rw [min_eq_right hge, min_eq_right hgeR]
    rw [hmin_cast]
    have h := abs_min_sub_min_le ((e0 : ℝ) / (D : ℝ)) ((bf : ℝ) / (D : ℝ))
      (zeroRateExp p) (B_func p a)
    refine le_trans h (max_le ?_ hB_err)
    linarith only [hE0_err, hpδ_le_Apδ, hpδ_nn]
  have hR_err : |(((D * j * rNum) / (Q * rDen) : ℕ) : ℝ) / (D : ℝ) - (a - 1) * R| ≤ 1 / (D : ℝ) := by
    have hdiv := natDiv_abs_sub_le (D * j * rNum) (Q * rDen) (Nat.mul_pos hQ hrD)
    have heq : ((D * j * rNum : ℕ) : ℝ) / ((Q * rDen : ℕ) : ℝ) / (D : ℝ) = (a - 1) * R := by
      dsimp [a, R]; push_cast
      have hrDpos : (0 : ℝ) < (rDen : ℝ) := Nat.cast_pos.mpr hrD
      field_simp [ne_of_gt hDpos, ne_of_gt hQpos, ne_of_gt hrDpos]
      ring
    rw [← heq, ← sub_div, abs_div, abs_of_pos hDpos]
    exact div_le_div_of_nonneg_right hdiv (le_of_lt hDpos)
  unfold phi_fp
  change |(((Min.min e0 bf - (D * j * rNum) / (Q * rDen) : ℕ) : ℝ)) / (D : ℝ) -
      max 0 (min (zeroRateExp p) (B_func p a) - (a - 1) * R)| ≤
      46 * (Amax : ℝ) * (pDen : ℝ) * δ
  have hraw : |(((Min.min e0 bf : ℕ) : ℝ) - (((D * j * rNum) / (Q * rDen) : ℕ) : ℝ)) / (D : ℝ) -
      (min (zeroRateExp p) (B_func p a) - (a - 1) * R)| ≤
      38 * (Amax : ℝ) * (pDen : ℝ) * δ := by
    rw [sub_div]
    have hsp : ((Min.min e0 bf : ℕ) : ℝ) / (D : ℝ) -
        (((D * j * rNum) / (Q * rDen) : ℕ) : ℝ) / (D : ℝ) -
        (min (zeroRateExp p) (B_func p a) - (a - 1) * R) =
        (((Min.min e0 bf : ℕ) : ℝ) / (D : ℝ) - min (zeroRateExp p) (B_func p a)) -
        ((((D * j * rNum) / (Q * rDen) : ℕ) : ℝ) / (D : ℝ) - (a - 1) * R) := by ring
    rw [hsp]
    have htri := abs_sub
      (((Min.min e0 bf : ℕ) : ℝ) / (D : ℝ) - min (zeroRateExp p) (B_func p a))
      ((((D * j * rNum) / (Q * rDen) : ℕ) : ℝ) / (D : ℝ) - (a - 1) * R)
    linarith only [htri, hmin_err, hR_err, h1D_le_Apδ]
  set exact := min (zeroRateExp p) (B_func p a) - (a - 1) * R
  by_cases hex0 : 0 ≤ exact
  · rw [max_eq_right hex0]
    exact le_trans (natSub_div_approx _ _ D hD hex0 hraw) (by linarith only [hpδ_le_Apδ, hpδ_nn])
  · rw [max_eq_left (le_of_not_ge hex0)]
    have h_lt : exact < 0 := lt_of_not_ge hex0
    have h_diff_le : (((Min.min e0 bf : ℕ) : ℝ) -
        (((D * j * rNum) / (Q * rDen) : ℕ) : ℝ)) / (D : ℝ) ≤ 38 * (Amax : ℝ) * (pDen : ℝ) * δ := by
      linarith only [(abs_le.mp hraw).2, h_lt]
    rw [sub_zero, abs_of_nonneg (by positivity)]
    by_cases hle : (D * j * rNum) / (Q * rDen) ≤ Min.min e0 bf
    · rw [Nat.cast_sub hle]
      linarith only [h_diff_le, hpδ_le_Apδ, hpδ_nn]
    · have h0 : Min.min e0 bf - (D * j * rNum) / (Q * rDen) = 0 :=
        Nat.sub_eq_zero_of_le (Nat.le_of_not_le hle)
      rw [h0, Nat.cast_zero, zero_div]
      linarith only [hpδ_le_Apδ, hpδ_nn]

/-- **Main Accuracy Theorem**: `decideQueryNat` answers every valid promise query correctly. -/
theorem decideQueryNat_spec {pNum pDen rNum rDen tNum tDen prec : ℕ}
    (hpN : 0 < pNum) (hp2 : 2 * pNum < pDen)
    (hrN : 0 < rNum) (hrD : 0 < rDen) (htD : 0 < tDen) (hpr : 0 < prec)
    (hRC : (rNum : ℝ) / (rDen : ℝ) < 1 - binaryEntropy ((pNum : ℝ) / (pDen : ℝ))) :
    let p := (pNum : ℝ) / (pDen : ℝ)
    let R := (rNum : ℝ) / (rDen : ℝ)
    let E := bscFeedbackReliability p R
    (E ≤ (tNum : ℝ) / (tDen : ℝ) - (1 : ℝ) / (prec : ℝ) →
      decideQueryNat pNum pDen rNum rDen tNum tDen prec = 1) ∧
    ((tNum : ℝ) / (tDen : ℝ) + (1 : ℝ) / (prec : ℝ) ≤ E →
      decideQueryNat pNum pDen rNum rDen tNum tDen prec = 0) := by
  intro p R E
  have hpDpos : (0 : ℝ) < (pDen : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrDpos : (0 : ℝ) < (rDen : ℝ) := Nat.cast_pos.mpr hrD
  have htDpos : (0 : ℝ) < (tDen : ℝ) := Nat.cast_pos.mpr htD
  have hprpos : (0 : ℝ) < (prec : ℝ) := Nat.cast_pos.mpr hpr
  have hp0 : 0 < p := div_pos (Nat.cast_pos.mpr hpN) hpDpos
  have hp1 : p < 1 / 2 := by
    dsimp [p]; rw [div_lt_div_iff₀ hpDpos (by norm_num : (0 : ℝ) < 2)]
    have : (2 : ℝ) * (pNum : ℝ) < (pDen : ℝ) := by exact_mod_cast hp2
    linarith
  have hR0 : 0 < R := div_pos (Nat.cast_pos.mpr hrN) hrDpos
  have hRC' : R < bscCapacity p := by rwa [← capacity_eq_support hp0 (by linarith)]
  have hE_eq : E = tangentBound p R := bscFeedbackReliability_eq_tangentBound hp0 hp1 hR0 hRC
  set Amax : ℕ := 1 + pDen * rDen
  set Q : ℕ := 4 * prec
  set N : ℕ := 400 * prec * pDen * Amax
  set D : ℕ := (N + 1) * N
  set M : ℕ := Q * (pDen * rDen)
  set Ehat : ℕ := maxUpTo (fun j => phi_fp pNum pDen rNum rDen D N Q j) M
  have hQpos : 0 < Q := by omega
  have hAmax_pos : 0 < Amax := by omega
  have hpD_pos_n : 0 < pDen := by omega
  have hNpos : 0 < N := by
    dsimp [N]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hpr) hpD_pos_n) hAmax_pos
  have hDpos_n : 0 < D := Nat.mul_pos (Nat.succ_pos N) hNpos
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hDpos_n
  -- Upper bound on `δ`
  set δ : ℝ := ((N + 1 : ℕ) : ℝ) / (D : ℝ) + 1 / (4 : ℝ) ^ N
  have hδ_le : δ ≤ 2 / (N : ℝ) := by
    have h1 : ((N + 1 : ℕ) : ℝ) / (D : ℝ) = 1 / (N : ℝ) := by
      dsimp [D]; push_cast
      have hNne : (N : ℝ) ≠ 0 := by positivity
      have hN1ne : ((N : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hNne, hN1ne]
    have h2 : 1 / (4 : ℝ) ^ N ≤ 1 / (N : ℝ) :=
      one_div_le_one_div_of_le (Nat.cast_pos.mpr hNpos)
        (le_of_lt (by exact_mod_cast nat_lt_four_pow N))
    dsimp [δ]
    linarith [show (1 : ℝ) / (N : ℝ) + 1 / (N : ℝ) = 2 / (N : ℝ) by ring]
  have hN_ge400 : (400 : ℝ) ≤ (N : ℝ) := by
    have h1 : 400 ≤ N := by
      have hmul_pos : 1 ≤ prec * pDen * Amax :=
        Nat.mul_pos (Nat.mul_pos hpr hpD_pos_n) hAmax_pos
      have hNeq : N = 400 * (prec * pDen * Amax) := by dsimp [N]; ring
      nlinarith
    exact_mod_cast h1
  have hδ_small : δ ≤ 1 / 100 := by
    have h1 : 2 / (N : ℝ) ≤ 2 / 400 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN_ge400
    linarith
  have herr_quarter : 46 * (Amax : ℝ) * (pDen : ℝ) * δ ≤ 1 / (4 * (prec : ℝ)) := by
    have hNcast : (N : ℝ) = 400 * (prec : ℝ) * (pDen : ℝ) * (Amax : ℝ) := by
      dsimp [N]; push_cast; ring
    have hmul : 46 * (Amax : ℝ) * (pDen : ℝ) * δ ≤
        46 * (Amax : ℝ) * (pDen : ℝ) * (2 / (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hδ_le (by positivity)
    have hsimp : 46 * (Amax : ℝ) * (pDen : ℝ) * (2 / (N : ℝ)) = 92 / (400 * (prec : ℝ)) := by
      rw [hNcast]
      have hne1 : (pDen : ℝ) ≠ 0 := by positivity
      have hne2 : (Amax : ℝ) ≠ 0 := by positivity
      field_simp [ne_of_gt hprpos, hne1, hne2]
      ring
    rw [hsimp] at hmul
    have : 92 / (400 * (prec : ℝ)) ≤ 100 / (400 * (prec : ℝ)) :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have : 100 / (400 * (prec : ℝ)) = 1 / (4 * (prec : ℝ)) := by
      field_simp [ne_of_gt hprpos]; ring
    linarith
  -- Dual attainment and truncation to `[1, Amax]`
  obtain ⟨aOpt, haOpt1, haOptEq⟩ := exists_dual_attaining_tangentBound hp0 hp1 hR0 hRC'
  have hdual_le : ∀ a : ℝ, 1 ≤ a →
      min (zeroRateExp p) (B_func p a) - (a - 1) * R ≤ tangentBound p R := by
    intro a ha
    rw [tangentBound_eq_dual hp0 hp1 hR0 hRC']
    refine le_csSup ?_ ⟨a, ha, rfl⟩
    refine ⟨zeroRateExp p, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    have h1 : min (zeroRateExp p) (B_func p b) ≤ zeroRateExp p := min_le_left _ _
    have h2 : 0 ≤ (b - 1) * R := mul_nonneg (by linarith) (le_of_lt hR0)
    linarith
  have hE_nn : 0 ≤ tangentBound p R := by
    have h1 := hdual_le 1 le_rfl
    rw [B_func_one, min_eq_right (zeroRateExp_nonneg hp0 hp1)] at h1
    linarith
  have haOpt_le : aOpt ≤ (Amax : ℝ) := by
    by_contra hgt; push Not at hgt
    have hE0_lt : zeroRateExp p < (pDen : ℝ) := zeroRateExp_lt_pDen hpN hp2
    have hmin_lt : min (zeroRateExp p) (B_func p aOpt) < (pDen : ℝ) :=
      lt_of_le_of_lt (min_le_left _ _) hE0_lt
    have hrN_ge1 : (1 : ℝ) ≤ (rNum : ℝ) := by exact_mod_cast hrN
    have hRmul : (pDen : ℝ) < (aOpt - 1) * R := by
      have ha_sub : (pDen : ℝ) * (rDen : ℝ) < aOpt - 1 := by
        dsimp [Amax] at hgt; push_cast at hgt; linarith
      have h1 : (pDen : ℝ) * (rDen : ℝ) * R < (aOpt - 1) * R :=
        mul_lt_mul_of_pos_right ha_sub hR0
      have h2 : (pDen : ℝ) * (rDen : ℝ) * R = (pDen : ℝ) * (rNum : ℝ) := by
        dsimp [R]; field_simp [ne_of_gt hrDpos]
      nlinarith
    linarith
  -- Core approximation bound: `|(Ehat : ℝ) / D - E| ≤ 1 / (2 * prec)`
  have happrox : |(Ehat : ℝ) / (D : ℝ) - E| ≤ 1 / (2 * (prec : ℝ)) := by
    rw [hE_eq, abs_le]
    constructor
    · -- Lower bound: pick grid index `j0 = ⌊(aOpt - 1) * Q⌋ ≤ M`
      let j0 : ℕ := Nat.floor ((aOpt - 1) * (Q : ℝ))
      have hj0_le : j0 ≤ M := by
        apply Nat.floor_le_of_le
        have hMcast : (M : ℝ) = (Q : ℝ) * ((pDen : ℝ) * (rDen : ℝ)) := by
          dsimp [M]; push_cast; ring
        rw [hMcast]
        dsimp [Amax] at haOpt_le; push_cast at haOpt_le
        nlinarith [show (0 : ℝ) < (Q : ℝ) from Nat.cast_pos.mpr hQpos]
      set aj0 : ℝ := ((Q + j0 : ℕ) : ℝ) / (Q : ℝ)
      have haj0_ge1 : 1 ≤ aj0 := by
        dsimp [aj0]; rw [one_le_div (Nat.cast_pos.mpr hQpos)]
        exact_mod_cast Nat.le_add_right Q j0
      have haj0_le : aj0 ≤ aOpt := by
        dsimp [aj0]; rw [div_le_iff₀ (Nat.cast_pos.mpr hQpos)]
        have hfl : (j0 : ℝ) ≤ (aOpt - 1) * (Q : ℝ) :=
          Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg Q))
        push_cast; linarith
      have hdist : aOpt - aj0 ≤ 1 / (4 * (prec : ℝ)) := by
        have hlt : (aOpt - 1) * (Q : ℝ) < (j0 : ℝ) + 1 := Nat.lt_floor_add_one _
        have hQcast : (Q : ℝ) = 4 * (prec : ℝ) := by dsimp [Q]; push_cast; ring
        have hQpos_r : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQpos
        rw [← hQcast, le_div_iff₀ hQpos_r]
        dsimp [aj0]
        have : (aOpt - ((Q + j0 : ℕ) : ℝ) / (Q : ℝ)) * (Q : ℝ) = aOpt * (Q : ℝ) - ((Q : ℝ) + (j0 : ℝ)) := by
          push_cast; field_simp [ne_of_gt hQpos_r]
        linarith
      have hlip := dualObj_lipschitz hp0 hp1 hR0 hRC' haj0_ge1 haj0_le
      have hphi_j0 := phi_fp_approx (j := j0) hpN hp2 hrN hrD hDpos_n hQpos hj0_le hδ_small
      have hle_max : (phi_fp pNum pDen rNum rDen D N Q j0 : ℝ) / (D : ℝ) ≤ (Ehat : ℝ) / (D : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_maxUpTo _ hj0_le)) (le_of_lt hDpos)
      have h1 := (abs_le.mp hlip).2
      have h2 := (abs_le.mp hphi_j0).1
      have h3 : min (zeroRateExp p) (B_func p aj0) - (aj0 - 1) * R ≤
          max 0 (min (zeroRateExp p) (B_func p aj0) - (aj0 - 1) * R) := le_max_right _ _
      have hhalf : 1 / (4 * (prec : ℝ)) + 1 / (4 * (prec : ℝ)) = 1 / (2 * (prec : ℝ)) := by
        field_simp [ne_of_gt hprpos]; ring
      linarith
    · -- Upper bound: witness `j* ≤ M` achieving `Ehat`
      obtain ⟨jStar, hjStar_le, hjStar_eq⟩ :=
        exists_maxUpTo_eq (fun j => phi_fp pNum pDen rNum rDen D N Q j) M
      have hphi_j := phi_fp_approx (j := jStar) hpN hp2 hrN hrD hDpos_n hQpos hjStar_le hδ_small
      set aj : ℝ := ((Q + jStar : ℕ) : ℝ) / (Q : ℝ)
      have haj1 : 1 ≤ aj := by
        dsimp [aj]; rw [one_le_div (Nat.cast_pos.mpr hQpos)]
        exact_mod_cast Nat.le_add_right Q jStar
      have hmax_le : max 0 (min (zeroRateExp p) (B_func p aj) - (aj - 1) * R) ≤ tangentBound p R :=
        max_le hE_nn (hdual_le aj haj1)
      have h2 := (abs_le.mp hphi_j).2
      have hhalf : 1 / (4 * (prec : ℝ)) ≤ 1 / (2 * (prec : ℝ)) := by
        refine one_div_le_one_div_of_le (by positivity) (by linarith)
      rw [show Ehat = phi_fp pNum pDen rNum rDen D N Q jStar from hjStar_eq]
      linarith
  have hstrict : (1 : ℝ) / (2 * (prec : ℝ)) < 1 / (prec : ℝ) := by
    refine one_div_lt_one_div_of_lt hprpos (by linarith)
  constructor
  · intro hle
    have hlt : (Ehat : ℝ) / (D : ℝ) < (tNum : ℝ) / (tDen : ℝ) := by
      linarith [(abs_le.mp happrox).2]
    have hmul : (Ehat : ℝ) * (tDen : ℝ) < (tNum : ℝ) * (D : ℝ) :=
      (div_lt_div_iff₀ hDpos htDpos).mp hlt
    have hnat : Ehat * tDen ≤ tNum * D := Nat.le_of_lt (by exact_mod_cast hmul)
    change (if Ehat * tDen ≤ tNum * D then 1 else 0) = 1
    simp only [hnat, ↓reduceIte]
  · intro hge
    have hgt : (tNum : ℝ) / (tDen : ℝ) < (Ehat : ℝ) / (D : ℝ) := by
      linarith [(abs_le.mp happrox).1]
    have hmul : (tNum : ℝ) * (D : ℝ) < (Ehat : ℝ) * (tDen : ℝ) :=
      (div_lt_div_iff₀ htDpos hDpos).mp hgt
    have hnot : ¬ Ehat * tDen ≤ tNum * D := by
      have : tNum * D < Ehat * tDen := by exact_mod_cast hmul
      omega
    change (if Ehat * tDen ≤ tNum * D then 1 else 0) = 0
    simp only [hnot, ↓reduceIte]

end InfoTheory.Solutions.BscFeedbackReliabilityFunctionSupport
