import InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Analytic Properties of `h₂`, `D₂`, `S(r)`, `B(a)`, Tangent Equivalence, and Binomial Lower Bounds

This module proves:
1. Monotonicity, continuity, and inversion of binary entropy `binEntropy` on `[0, 1/2]`.
2. Monotonicity and continuity of `klBernBits z p` for `z ∈ [p, 1/2]`.
3. Exact Equation (13) Legendre identities for `B_func p a`, `RParam p a`, and
   `spherePackingExp p (RParam p a)`.
4. Existence of a root $a_*>3$, strict monotonicity of `B_func`, the piecewise formula
   and attainment by a dual parameter. See `Duality` for the uniqueness and supremum statements.
5. Elementary max-term binomial lower bounds (requiring no Stirling approximation):
   `C(j, k) ≥ (j + 1)⁻¹ * 2^(j h₂(k/j))` and
   `C(j, k) p^k (1-p)^(j-k) ≥ (j + 1)⁻¹ * 2^(-j D₂(k/j ‖ p))`.
-/

namespace InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport

/-! ### 1. Binary Entropy `binEntropy` and Its Left Inverse `h2InvLeft` -/

lemma binEntropy_zero : binEntropy 0 = 0 := by
  simp [binEntropy]

lemma binEntropy_one : binEntropy 1 = 0 := by
  simp [binEntropy]

lemma binEntropy_half : binEntropy (1 / 2) = 1 := by
  unfold binEntropy log2
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1, Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt log2_pos_denom
  field_simp [hlog2]
  ring

lemma log2_inv (x : ℝ) : log2 x⁻¹ = -log2 x := by
  unfold log2; rw [Real.log_inv, neg_div]

lemma hasDerivAt_binEntropy {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt binEntropy (log2 ((1 - x) / x)) x := by
  have hxne : x ≠ 0 := ne_of_gt hx0
  have h1x : 0 < 1 - x := by linarith
  have h1xne : 1 - x ≠ 0 := ne_of_gt h1x
  have h1 : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
    (hasDerivAt_id x).fun_mul (Real.hasDerivAt_log hxne)
  have hsub : HasDerivAt (fun t : ℝ => (1 : ℝ) - t) (-1) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
    simpa using h
  have hlog1 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((1 - x)⁻¹ * (-1)) x :=
    (Real.hasDerivAt_log h1xne).comp x hsub
  have h2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t))
      ((-1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (-1))) x :=
    hsub.fun_mul hlog1
  have hsum := ((h1.fun_add h2).fun_neg).div_const (Real.log 2)
  have hfun : (fun t : ℝ => -(t * Real.log t + (1 - t) * Real.log (1 -
      t)) / Real.log 2) = binEntropy := by
    ext t; unfold binEntropy log2; ring
  rw [hfun] at hsum
  convert hsum using 1
  unfold log2
  rw [Real.log_div h1xne hxne]
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt log2_pos_denom
  field_simp [hxne, h1xne, hlog2]
  ring

lemma continuousOn_mul_log_nonneg : ContinuousOn (fun x : ℝ => x * Real.log x) (Set.Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hxpos
  · rw [ContinuousWithinAt, zero_mul, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨min 1 ((ε / 2) ^ 2), by positivity, fun t ht hdist => ?_⟩
    rw [Real.dist_eq, sub_zero] at hdist ⊢
    rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | htpos
    · simpa using hε
    · have ht_lt1 : t < min 1 ((ε / 2) ^ 2) := by rwa [abs_of_pos htpos] at hdist
      have ht1 : t ≤ 1 := le_of_lt (lt_of_lt_of_le ht_lt1 (min_le_left _ _))
      have ht2 : t < (ε / 2) ^ 2 := lt_of_lt_of_le ht_lt1 (min_le_right _ _)
      have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 htpos
      have hlog_neg : Real.log t ≤ 0 := Real.log_nonpos (le_of_lt htpos) ht1
      have hlog_bound : -Real.log t ≤ 2 / Real.sqrt t := by
        have h1 : Real.log ((Real.sqrt t)⁻¹) ≤ (Real.sqrt t)⁻¹ :=
          le_trans (Real.log_le_sub_one_of_pos (inv_pos.2 hst)) (by linarith)
        have h2 : Real.log t = -2 * Real.log ((Real.sqrt t)⁻¹) := by
          rw [Real.log_inv, Real.log_sqrt (le_of_lt htpos)]; ring
        rw [div_eq_mul_inv]; linarith
      have habs : |t * Real.log t| = t * (-Real.log t) := by
        rw [abs_mul, abs_of_pos htpos, abs_of_nonpos hlog_neg]
      have hst_lt : Real.sqrt t < ε / 2 := by
        rw [Real.sqrt_lt' (by positivity)]; exact ht2
      rw [habs]
      calc t * (-Real.log t) ≤ t * (2 / Real.sqrt t) :=
          mul_le_mul_of_nonneg_left hlog_bound (le_of_lt htpos)
        _ = 2 * Real.sqrt t := by
            have := Real.mul_self_sqrt (le_of_lt htpos)
            field_simp [ne_of_gt hst]; linarith
        _ < ε := by linarith
  · exact (continuousAt_id.mul (Real.continuousAt_log (ne_of_gt hxpos))).continuousWithinAt

lemma continuousOn_binEntropy : ContinuousOn binEntropy (Set.Icc (0 : ℝ) 1) := by
  have hfun : binEntropy = fun x => -(x * Real.log x + (1 -
      x) * Real.log (1 - x)) / Real.log 2 := by
    ext x; unfold binEntropy log2; ring
  rw [hfun]
  have hc1 : ContinuousOn (fun x : ℝ => x * Real.log x) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_mul_log_nonneg.mono (fun x hx => hx.1)
  have hc2 : ContinuousOn (fun x : ℝ => (1 - x) * Real.log (1 - x)) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_mul_log_nonneg.comp (continuousOn_const.sub continuousOn_id) (fun x hx => by
      show (0 : ℝ) ≤ 1 - x; linarith [hx.2])
  exact ((hc1.add hc2).neg).div_const (Real.log 2)

lemma strictMonoOn_binEntropy : StrictMonoOn binEntropy (Set.Icc (0 : ℝ) (1 / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2))
    (continuousOn_binEntropy.mono (fun x hx => ⟨hx.1, by linarith [hx.2]⟩)) ?_
  intro x hx
  rw [interior_Icc] at hx
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := by linarith [hx.2]
  rw [(hasDerivAt_binEntropy hx0 hx1).deriv]
  unfold log2
  refine div_pos (Real.log_pos ?_) log2_pos_denom
  rw [one_lt_div hx0]
  linarith [hx.2]

lemma binEntropy_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) : 0 ≤ binEntropy x := by
  rw [← binEntropy_zero]
  exact strictMonoOn_binEntropy.monotoneOn ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0

lemma binEntropy_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) : binEntropy x ≤ 1 := by
  rw [← binEntropy_half]
  exact strictMonoOn_binEntropy.monotoneOn ⟨hx0, hx1⟩ ⟨by norm_num, le_rfl⟩ hx1

lemma bscCapacity_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) : 0 < bscCapacity p := by
  unfold bscCapacity
  have hlt : binEntropy p < binEntropy (1 / 2) :=
    strictMonoOn_binEntropy ⟨le_of_lt hp0, le_of_lt hp1⟩ ⟨by norm_num, le_rfl⟩ hp1
  rw [binEntropy_half] at hlt
  linarith

lemma bscCapacity_lt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) : bscCapacity p < 1 := by
  unfold bscCapacity
  have hgt : binEntropy 0 < binEntropy p :=
    strictMonoOn_binEntropy ⟨le_rfl, by norm_num⟩ ⟨le_of_lt hp0, le_of_lt hp1⟩ hp0
  rw [binEntropy_zero] at hgt
  linarith

lemma exists_unique_binEntropy_eq {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∃! z ∈ Set.Icc (0 : ℝ) (1 / 2), binEntropy z = y := by
  have himg : y ∈ Set.Icc (binEntropy 0) (binEntropy (1 / 2)) := by
    rw [binEntropy_zero, binEntropy_half]; exact ⟨hy0, hy1⟩
  obtain ⟨z, hz, hzeq⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (continuousOn_binEntropy.mono (fun x hx => ⟨hx.1, by linarith [hx.2]⟩)) himg
  refine ⟨z, ⟨hz, hzeq⟩, ?_⟩
  intro z' ⟨hz', hz'eq⟩
  exact strictMonoOn_binEntropy.injOn hz' hz (hz'eq.trans hzeq.symm)

lemma h2InvLeft_eq_of_eq {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) :
    h2InvLeft (binEntropy z) = z := by
  unfold h2InvLeft
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨z, ⟨hz0, hz1⟩, le_rfl⟩ ?_
    rintro w ⟨hw, hle⟩
    by_contra hgt; push Not at hgt
    have hlt := strictMonoOn_binEntropy ⟨hz0, hz1⟩ hw hgt
    linarith
  · refine le_csSup ⟨1 / 2, fun w hw => hw.1.2⟩ ⟨⟨hz0, hz1⟩, le_rfl⟩

lemma h2InvLeft_mem {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    h2InvLeft y ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ binEntropy (h2InvLeft y) = y := by
  obtain ⟨z, ⟨hz, hzeq⟩, _⟩ := exists_unique_binEntropy_eq hy0 hy1
  have hinv := h2InvLeft_eq_of_eq hz.1 hz.2
  rw [hzeq] at hinv
  rw [hinv]
  exact ⟨hz, hzeq⟩

/-! ### 2. Binary KL Divergence `klBernBits` -/

lemma klBernBits_self {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : klBernBits p p = 0 := by
  unfold klBernBits
  rw [div_self (ne_of_gt hp0), div_self (ne_of_gt (by linarith : 0 < 1 - p))]
  simp

lemma continuousOn_klBernBits {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ContinuousOn (fun z => klBernBits z p) (Set.Ioo 0 1) := by
  have h1p : 0 < 1 - p := by linarith
  have hrew : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      klBernBits z p = (z * Real.log (z / p) + (1 - z) * Real.log ((1 -
          z) / (1 - p))) / Real.log 2 := by
    intro z _; unfold klBernBits log2; ring
  refine ContinuousOn.congr ?_ hrew
  refine ContinuousOn.div_const ?_ (Real.log 2)
  refine ContinuousOn.add ?_ ?_
  · refine continuousOn_id.mul ?_
    refine ContinuousOn.log (continuousOn_id.div_const p) ?_
    intro z hz; exact ne_of_gt (div_pos hz.1 hp0)
  · refine (continuousOn_const.sub continuousOn_id).mul ?_
    refine ContinuousOn.log ((continuousOn_const.sub continuousOn_id).div_const (1 - p)) ?_
    intro z hz; exact ne_of_gt (div_pos (by linarith [hz.2]) h1p)

lemma hasDerivAt_klBernBits {p z : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hz0 : 0 < z) (hz1 : z < 1) :
    HasDerivAt (fun t => klBernBits t p) (log2 (z * (1 - p) / ((1 - z) * p))) z := by
  have h1p : 0 < 1 - p := by linarith
  have h1z : 0 < 1 - z := by linarith
  have hrew : (fun t => klBernBits t p) =
      fun t => (-binEntropy t) - (t * log2 p + (1 - t) * log2 (1 - p)) := by
    ext t
    by_cases ht0 : t = 0
    · subst ht0; simp [klBernBits, binEntropy, log2_inv]
    · by_cases ht1 : t = 1
      · subst ht1; simp [klBernBits, binEntropy, log2_inv]
      · unfold klBernBits binEntropy
        rw [log2_div ht0 (ne_of_gt hp0), log2_div (sub_ne_zero.2 (Ne.symm ht1)) (ne_of_gt h1p)]
        ring
  rw [hrew]
  have h1 := (hasDerivAt_binEntropy hz0 hz1).fun_neg
  have h2 : HasDerivAt (fun t : ℝ => t * log2 p + (1 - t) * log2 (1 - p))
      (log2 p - log2 (1 - p)) z := by
    have ha : HasDerivAt (fun t : ℝ => t * log2 p) (1 * log2 p) z :=
      (hasDerivAt_id z).mul_const (log2 p)
    have hsub : HasDerivAt (fun t : ℝ => (1 : ℝ) - t) (-1) z := by
      have h := (hasDerivAt_const z (1 : ℝ)).fun_sub (hasDerivAt_id z)
      simpa using h
    have hb : HasDerivAt (fun t : ℝ => (1 - t) * log2 (1 - p)) ((-1) * log2 (1 - p)) z :=
      hsub.mul_const (log2 (1 - p))
    convert ha.fun_add hb using 1; ring
  convert h1.fun_sub h2 using 1
  rw [log2_div (ne_of_gt h1z) (ne_of_gt hz0)]
  rw [log2_div (ne_of_gt (mul_pos hz0 h1p)) (ne_of_gt (mul_pos h1z hp0)),
      log2_mul (ne_of_gt hz0) (ne_of_gt h1p), log2_mul (ne_of_gt h1z) (ne_of_gt hp0)]
  ring

lemma strictMonoOn_klBernBits {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    StrictMonoOn (fun z => klBernBits z p) (Set.Icc p (1 / 2)) := by
  have hp1' : p < 1 := by linarith
  have hsub : Set.Icc p (1 / 2) ⊆ Set.Ioo 0 1 :=
      fun z hz => ⟨lt_of_lt_of_le hp0 hz.1, by linarith [hz.2]⟩
  refine strictMonoOn_of_deriv_pos (convex_Icc p (1 / 2))
    ((continuousOn_klBernBits hp0 hp1').mono hsub) ?_
  intro z hz
  rw [interior_Icc] at hz
  have hz0 : 0 < z := lt_trans hp0 hz.1
  have hz1 : z < 1 := by linarith [hz.2]
  rw [(hasDerivAt_klBernBits hp0 hp1' hz0 hz1).deriv]
  unfold log2
  refine div_pos (Real.log_pos ?_) log2_pos_denom
  have hden : 0 < (1 - z) * p := mul_pos (by linarith) hp0
  rw [one_lt_div hden]
  nlinarith [hz.1]

/-! ### 3. Parameterization `z(a)`, `R(a)`, `B(a)`, Equation (13), and Tangent Equivalence -/

/-- Parametric crossover `z(a) = (1 + exp(2 κ / a))⁻¹`. -/
noncomputable def zParam (p a : ℝ) : ℝ := (1 + Real.exp (2 * kappa p / a))⁻¹

/-- Parametric rate `R(a) = 1 - h₂(z(a))`. -/
noncomputable def RParam (p a : ℝ) : ℝ := 1 - binEntropy (zParam p a)

lemma zParam_bounds {p a : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (ha : 1 ≤ a) :
    p ≤ zParam p a ∧ zParam p a < 1 / 2 := by
  have hκ : 0 < kappa p := kappa_pos hp0 hp1
  have ha0 : 0 < a := by linarith
  have hexp_gt1 : 1 < Real.exp (2 * kappa p / a) := Real.one_lt_exp_iff.2 (by positivity)
  have hexp_le : Real.exp (2 * kappa p / a) ≤ (1 - p) / p := by
    have hle : 2 * kappa p / a ≤ 2 * kappa p := by
      exact div_le_self (by positivity) ha
    calc Real.exp (2 * kappa p / a) ≤ Real.exp (2 * kappa p) := Real.exp_le_exp.2 hle
      _ = (1 - p) / p := by
          unfold kappa
          have : 2 * (1 / 2 * Real.log ((1 - p) / p)) = Real.log ((1 - p) / p) := by ring
          rw [this, Real.exp_log (div_pos (by linarith) hp0)]
  unfold zParam
  constructor
  · have hpos : 0 < 1 + Real.exp (2 * kappa p / a) := by linarith
    have hsum : 1 + Real.exp (2 * kappa p / a) ≤ 1 / p := by
      have : 1 + (1 - p) / p = 1 / p := by field_simp [ne_of_gt hp0]; ring
      linarith
    calc p = (1 / p)⁻¹ := by field_simp [ne_of_gt hp0]
      _ ≤ (1 + Real.exp (2 * kappa p / a))⁻¹ := inv_anti₀ hpos hsum
  · rw [inv_lt_comm₀ (by linarith) (by norm_num)]
    linarith

lemma zParam_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) : zParam p 1 = p := by
  unfold zParam kappa
  have h : 2 * (1 / 2 * Real.log ((1 - p) / p)) / 1 = Real.log ((1 - p) / p) := by ring
  rw [h, Real.exp_log (div_pos (by linarith) hp0)]
  field_simp [ne_of_gt hp0]
  ring

lemma RParam_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) : RParam p 1 = bscCapacity p := by
  unfold RParam bscCapacity
  rw [zParam_one hp0 hp1]

lemma RParam_eq_tanh {p a : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (ha : 0 < a) :
    let v := kappa p / a
    RParam p a = (v * Real.tanh v - logCosh v) / Real.log 2 := by
  intro v
  have hκ : 0 < kappa p := kappa_pos hp0 hp1
  have hv : 0 < v := div_pos hκ ha
  have hz_eq : zParam p a = Real.exp (-v) / (2 * Real.cosh v) := by
    unfold zParam
    rw [Real.cosh_eq]
    have h2v : 2 * kappa p / a = 2 * v := by ring
    rw [h2v]
    have hpos : 0 < Real.exp (-v) := Real.exp_pos _
    have h1 : Real.exp (-v) * (1 + Real.exp (2 * v)) = Real.exp (-v) + Real.exp v := by
      rw [mul_add, mul_one, ← Real.exp_add]
      congr 2; ring
    have hden : 1 + Real.exp (2 * v) ≠ 0 := by positivity
    have hden2 : 2 * ((Real.exp v + Real.exp (-v)) / 2) ≠ 0 := by
      have := Real.cosh_pos v; rw [Real.cosh_eq] at this; linarith
    rw [eq_div_iff hden2, inv_mul_eq_div, div_eq_iff hden]
    nlinarith [h1]
  have h1mz_eq : 1 - zParam p a = Real.exp v / (2 * Real.cosh v) := by
    rw [hz_eq]
    have hch : Real.cosh v ≠ 0 := ne_of_gt (Real.cosh_pos v)
    rw [Real.cosh_eq] at *
    field_simp [hch]
    ring
  have hz_pos : 0 < zParam p a := by
    rw [hz_eq]; exact div_pos (Real.exp_pos _) (by linarith [Real.cosh_pos v])
  have h1mz_pos : 0 < 1 - zParam p a := by
    rw [h1mz_eq]; exact div_pos (Real.exp_pos _) (by linarith [Real.cosh_pos v])
  have h2ch : 0 < 2 * Real.cosh v := by linarith [Real.cosh_pos v]
  have hlogz : Real.log (zParam p a) = -v - Real.log 2 - logCosh v := by
    rw [hz_eq, Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt h2ch),
        Real.log_exp, Real.log_mul (by norm_num) (ne_of_gt (Real.cosh_pos v))]
    unfold logCosh; ring
  have hlog1z : Real.log (1 - zParam p a) = v - Real.log 2 - logCosh v := by
    rw [h1mz_eq, Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt h2ch),
        Real.log_exp, Real.log_mul (by norm_num) (ne_of_gt (Real.cosh_pos v))]
    unfold logCosh; ring
  have hdiff : 1 - 2 * zParam p a = Real.tanh v := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, hz_eq]
    have hch : Real.cosh v ≠ 0 := ne_of_gt (Real.cosh_pos v)
    have hch2 : 2 * Real.cosh v = Real.exp v + Real.exp (-v) := by rw [Real.cosh_eq]; ring
    field_simp [hch]
    linarith [hch2]
  unfold RParam binEntropy log2
  rw [hlogz, hlog1z]
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt log2_pos_denom
  have hstep : 1 - -(zParam p a * ((-v - Real.log 2 - logCosh v) / Real.log 2) +
      (1 - zParam p a) * ((v - Real.log 2 - logCosh v) / Real.log 2)) =
      ((1 - 2 * zParam p a) * v - logCosh v) / Real.log 2 := by
    field_simp [hlog2]; ring
  rw [hstep, hdiff]; ring

/-- Equation (13a): `B'(a) = R(a)`. -/
lemma hasDerivAt_B_func {p a : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (ha : 0 < a) :
    HasDerivAt (B_func p) (RParam p a) a := by
  rw [RParam_eq_tanh hp0 hp1 ha]
  have hane : a ≠ 0 := ne_of_gt ha
  have hdiv : HasDerivAt (fun t : ℝ => kappa p / t) (-(kappa p) / a ^ 2) a := by
    have h := (hasDerivAt_inv hane).const_mul (kappa p)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by ring) |>.congr_deriv
        (by ring)
  have hcosh : HasDerivAt (fun t : ℝ => Real.cosh (kappa p / t))
      (Real.sinh (kappa p / a) * (-(kappa p) / a ^ 2)) a :=
    (Real.hasDerivAt_cosh (kappa p / a)).comp a hdiv
  have hlog : HasDerivAt (fun t : ℝ => logCosh (kappa p / t))
      ((Real.sinh (kappa p / a) * (-(kappa p) / a ^ 2)) / Real.cosh (kappa p / a)) a := by
    unfold logCosh
    exact hcosh.log (ne_of_gt (Real.cosh_pos (kappa p / a)))
  have hmul : HasDerivAt (fun t : ℝ => t * logCosh (kappa p / t))
      (1 * logCosh (kappa p / a) +
        a * ((Real.sinh (kappa p / a) * (-(kappa p) / a ^ 2)) / Real.cosh (kappa p / a))) a :=
    (hasDerivAt_id' a).fun_mul hlog
  have hB : HasDerivAt (fun t : ℝ => (logCosh (kappa p) - t * logCosh (kappa p / t)) / Real.log 2)
      ((0 - (1 * logCosh (kappa p / a) +
        a * ((Real.sinh (kappa p / a) * (-(kappa p) / a ^ 2)) / Real.cosh (kappa p / a)))) /
        Real.log 2) a :=
    ((hasDerivAt_const a (logCosh (kappa p))).fun_sub hmul).div_const (Real.log 2)
  refine hB.congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  have hch : Real.cosh (kappa p / a) ≠ 0 := ne_of_gt (Real.cosh_pos _)
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt log2_pos_denom
  field_simp [hane, hch, hlog2]
  ring

/-- Equation (13b): `S(R(a)) = B(a) - (a - 1) * R(a)` for all `a ≥ 1`. -/
lemma spherePackingExp_RParam {p a : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (ha : 1 ≤ a) :
    spherePackingExp p (RParam p a) = B_func p a - (a - 1) * RParam p a := by
  have ha0 : 0 < a := by linarith
  have hzb := zParam_bounds hp0 hp1 ha
  have hz_mem : 0 ≤ zParam p a ∧ zParam p a ≤ 1 / 2 :=
      ⟨le_of_lt (lt_of_lt_of_le hp0 hzb.1), le_of_lt hzb.2⟩
  unfold spherePackingExp
  have hinv : h2InvLeft (1 - RParam p a) = zParam p a := by
    unfold RParam
    rw [sub_sub_cancel]
    exact h2InvLeft_eq_of_eq hz_mem.1 hz_mem.2
  rw [hinv]
  set v := kappa p / a
  have hz_eq : zParam p a = Real.exp (-v) / (2 * Real.cosh v) := by
    unfold zParam
    rw [Real.cosh_eq]
    have h2v : 2 * kappa p / a = 2 * v := by ring
    rw [h2v]
    have h1 : Real.exp (-v) * (1 + Real.exp (2 * v)) = Real.exp (-v) + Real.exp v := by
      rw [mul_add, mul_one, ← Real.exp_add]; congr 2; ring
    have hden : 1 + Real.exp (2 * v) ≠ 0 := by positivity
    have hden2 : 2 * ((Real.exp v + Real.exp (-v)) / 2) ≠ 0 := by
      have := Real.cosh_pos v; rw [Real.cosh_eq] at this; linarith
    rw [eq_div_iff hden2, inv_mul_eq_div, div_eq_iff hden]
    nlinarith [h1]
  have h1mz_eq : 1 - zParam p a = Real.exp v / (2 * Real.cosh v) := by
    rw [hz_eq]; have hch : Real.cosh v ≠ 0 := ne_of_gt (Real.cosh_pos v)
    rw [Real.cosh_eq] at *; field_simp [hch]; ring
  have hp_eq : p = Real.exp (-kappa p) / (2 * Real.cosh (kappa p)) := by
    have h1 := zParam_one hp0 hp1
    have h2 : zParam p 1 = Real.exp (-kappa p) / (2 * Real.cosh (kappa p)) := by
      unfold zParam; rw [Real.cosh_eq]
      have h1' : Real.exp (-kappa p) * (1 + Real.exp (2 * kappa p / 1)) =
          Real.exp (-kappa p) + Real.exp (kappa p) := by
        rw [mul_add, mul_one, ← Real.exp_add]; congr 2; ring
      have hden : 1 + Real.exp (2 * kappa p / 1) ≠ 0 := by positivity
      have hden2 : 2 * ((Real.exp (kappa p) + Real.exp (-kappa p)) / 2) ≠ 0 := by
        have := Real.cosh_pos (kappa p); rw [Real.cosh_eq] at this; linarith
      rw [eq_div_iff hden2, inv_mul_eq_div, div_eq_iff hden]
      nlinarith [h1']
    linarith
  have h1mp_eq : 1 - p = Real.exp (kappa p) / (2 * Real.cosh (kappa p)) := by
    conv_lhs => rw [hp_eq]
    have hch : Real.cosh (kappa p) ≠ 0 := ne_of_gt (Real.cosh_pos _)
    have hch2 : 2 * Real.cosh (kappa p) = Real.exp (kappa p) + Real.exp (-kappa p) := by
      rw [Real.cosh_eq]; ring
    field_simp [hch]
    linarith [hch2]
  have hdiff : 1 - 2 * zParam p a = Real.tanh v := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, hz_eq]
    have hch : Real.cosh v ≠ 0 := ne_of_gt (Real.cosh_pos v)
    have hch2 : 2 * Real.cosh v = Real.exp v + Real.exp (-v) := by rw [Real.cosh_eq]; ring
    field_simp [hch]; linarith [hch2]
  have h2chv : 0 < 2 * Real.cosh v := by linarith [Real.cosh_pos v]
  have h2chk : 0 < 2 * Real.cosh (kappa p) := by linarith [Real.cosh_pos (kappa p)]
  have hlogz : Real.log (zParam p a) = -v - Real.log 2 - logCosh v := by
    rw [hz_eq, Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt h2chv),
        Real.log_exp, Real.log_mul (by norm_num) (ne_of_gt (Real.cosh_pos v))]
    unfold logCosh; ring
  have hlog1z : Real.log (1 - zParam p a) = v - Real.log 2 - logCosh v := by
    rw [h1mz_eq, Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt h2chv),
        Real.log_exp, Real.log_mul (by norm_num) (ne_of_gt (Real.cosh_pos v))]
    unfold logCosh; ring
  have hlogp : Real.log p = -kappa p - Real.log 2 - logCosh (kappa p) := by
    conv_lhs => rw [hp_eq]
    rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt h2chk),
        Real.log_exp, Real.log_mul (by norm_num) (ne_of_gt (Real.cosh_pos _))]
    unfold logCosh; ring
  have hlog1p : Real.log (1 - p) = kappa p - Real.log 2 - logCosh (kappa p) := by
    conv_lhs => rw [h1mp_eq]
    rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt h2chk),
        Real.log_exp, Real.log_mul (by norm_num) (ne_of_gt (Real.cosh_pos _))]
    unfold logCosh; ring
  have hzpos : 0 < zParam p a := lt_of_lt_of_le hp0 hzb.1
  have h1mzpos : 0 < 1 - zParam p a := by linarith [hzb.2]
  have h1mppos : 0 < 1 - p := by linarith
  unfold klBernBits
  rw [log2_div (ne_of_gt hzpos) (ne_of_gt hp0), log2_div (ne_of_gt h1mzpos) (ne_of_gt h1mppos)]
  unfold log2
  rw [hlogz, hlog1z, hlogp, hlog1p, RParam_eq_tanh hp0 hp1 ha0]
  unfold B_func
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt log2_pos_denom
  have hka : a * v = kappa p := mul_div_cancel₀ (kappa p) (ne_of_gt ha0)
  have hlhs : zParam p a * ((-v - Real.log 2 - logCosh v) / Real.log 2 -
      (-kappa p - Real.log 2 - logCosh (kappa p)) / Real.log 2) +
      (1 - zParam p a) * ((v - Real.log 2 - logCosh v) / Real.log 2 -
      (kappa p - Real.log 2 - logCosh (kappa p)) / Real.log 2) =
      (logCosh (kappa p) - logCosh v - (kappa p - v) * (1 - 2 * zParam p a)) / Real.log 2 := by
    field_simp [hlog2]; ring
  rw [hlhs, hdiff]
  field_simp [hlog2]
  nlinarith [hka]

lemma RParam_pos {p a : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (ha : 1 ≤ a) :
    0 < RParam p a := by
  unfold RParam
  have hzb := zParam_bounds hp0 hp1 ha
  have hlt : binEntropy (zParam p a) < binEntropy (1 / 2) :=
    strictMonoOn_binEntropy ⟨le_of_lt (lt_of_lt_of_le hp0 hzb.1), le_of_lt hzb.2⟩
      ⟨by norm_num, le_rfl⟩ hzb.2
  rw [binEntropy_half] at hlt
  linarith

lemma strictAntiOn_RParam {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    StrictAntiOn (RParam p) (Set.Ici 1) := by
  intro a ha b hb hab
  unfold RParam
  have hzb_a := zParam_bounds hp0 hp1 ha
  have hzb_b := zParam_bounds hp0 hp1 hb
  have hκ : 0 < kappa p := kappa_pos hp0 hp1
  have hz_lt : zParam p a < zParam p b := by
    unfold zParam
    have ha0 : 0 < a := by linarith [Set.mem_Ici.mp ha]
    have hdiv : 2 * kappa p / b < 2 * kappa p / a :=
      div_lt_div_of_pos_left (by positivity) ha0 hab
    have hexp : Real.exp (2 * kappa p / b) < Real.exp (2 * kappa p / a) :=
      Real.exp_lt_exp.2 hdiv
    exact inv_strictAnti₀ (by positivity) (by linarith)
  have hent : binEntropy (zParam p a) < binEntropy (zParam p b) :=
    strictMonoOn_binEntropy
      ⟨le_of_lt (lt_of_lt_of_le hp0 hzb_a.1), le_of_lt hzb_a.2⟩
      ⟨le_of_lt (lt_of_lt_of_le hp0 hzb_b.1), le_of_lt hzb_b.2⟩ hz_lt
  linarith

lemma continuousOn_RParam {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    ContinuousOn (RParam p) (Set.Ici 1) := by
  unfold RParam
  have hcont_z : ContinuousOn (zParam p) (Set.Ici 1) := by
    unfold zParam
    refine ContinuousOn.inv₀ ?_ (fun a _ => ne_of_gt (add_pos zero_lt_one (Real.exp_pos _)))
    refine continuousOn_const.add (Real.continuous_exp.comp_continuousOn ?_)
    exact continuousOn_const.div continuousOn_id (fun a ha => by linarith [Set.mem_Ici.mp ha])
  refine continuousOn_const.sub (continuousOn_binEntropy.comp hcont_z fun a ha => ?_)
  have hzb := zParam_bounds hp0 hp1 ha
  exact ⟨le_of_lt (lt_of_lt_of_le hp0 hzb.1), le_trans (le_of_lt hzb.2) (by norm_num)⟩

lemma tendsto_RParam_atTop {p : ℝ} :
    Filter.Tendsto (RParam p) Filter.atTop (nhds 0) := by
  unfold RParam zParam
  have h0 : Filter.Tendsto (fun a : ℝ => 2 * kappa p / a) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have h1 : Filter.Tendsto (fun a : ℝ => (1 + Real.exp (2 * kappa p / a))⁻¹)
      Filter.atTop (nhds (1 / 2)) := by
    have hadd : Filter.Tendsto (fun a : ℝ => (1 : ℝ) + Real.exp (2 * kappa p / a))
        Filter.atTop (nhds (1 + Real.exp 0)) :=
      tendsto_const_nhds.add (Real.continuous_exp.continuousAt.tendsto.comp h0)
    have hinv := hadd.inv₀ (by norm_num [Real.exp_zero])
    have heq : (1 + Real.exp 0)⁻¹ = (1 / 2 : ℝ) := by norm_num [Real.exp_zero]
    rw [heq] at hinv
    exact hinv
  have hcont_half : ContinuousAt binEntropy (1 / 2) :=
    continuousOn_binEntropy.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
  have h2 : Filter.Tendsto (fun a : ℝ => binEntropy (1 + Real.exp (2 * kappa p / a))⁻¹)
      Filter.atTop (nhds (binEntropy (1 / 2))) := hcont_half.tendsto.comp h1
  have h3 := (tendsto_const_nhds (x := (1 : ℝ))).sub h2
  have heq0 : (1 : ℝ) - binEntropy (1 / 2) = 0 := by rw [binEntropy_half]; ring
  rw [heq0] at h3
  exact h3

/-- Existence. See `existsUnique_RParam_eq` in `Duality` for uniqueness. -/
lemma exists_unique_RParam_eq {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 < R) (hRC : R < bscCapacity p) :
    ∃ a : ℝ, 1 < a ∧ RParam p a = R := by
  have htend := tendsto_RParam_atTop (p := p)
  have hev : ∀ᶠ a in Filter.atTop, RParam p a < R :=
    htend.eventually (gt_mem_nhds hR0)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  let B := max M 2
  have hB1 : 1 ≤ B := le_trans (by norm_num) (le_max_right M 2)
  have hRB : RParam p B < R := hM B (le_max_left M 2)
  have hR1 : R < RParam p 1 := by rw [RParam_one hp0 hp1]; exact hRC
  have hcont : ContinuousOn (fun a => -RParam p a) (Set.Icc 1 B) :=
    ((continuousOn_RParam hp0 hp1).mono (fun (x : ℝ) (hx : x ∈ Set.Icc 1 B) => hx.1)).neg
  have hmem : -R ∈ Set.Icc (-RParam p 1) (-RParam p B) := ⟨by linarith, by linarith⟩
  obtain ⟨a, ha, haeq⟩ := intermediate_value_Icc hB1 hcont hmem
  have haeq' : RParam p a = R := by linarith
  have ha_gt1 : 1 < a := by
    rcases eq_or_lt_of_le ha.1 with rfl | hlt
    · linarith
    · exact hlt
  exact ⟨a, ha_gt1, haeq'⟩

lemma strictMonoOn_B_func {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    StrictMonoOn (B_func p) (Set.Ici 1) := by
  have hcont : ContinuousOn (B_func p) (Set.Ici 1) := by
    intro a ha
    exact (hasDerivAt_B_func hp0 hp1
        (by linarith [Set.mem_Ici.mp ha])).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) hcont ?_
  intro a ha
  rw [interior_Ici] at ha
  rw [(hasDerivAt_B_func hp0 hp1 (by linarith [Set.mem_Ioi.mp ha])).deriv]
  exact RParam_pos hp0 hp1 (le_of_lt ha)

lemma B_func_one (p : ℝ) : B_func p 1 = 0 := by
  unfold B_func; simp

lemma tendsto_B_func_atTop {p : ℝ} :
    Filter.Tendsto (B_func p) Filter.atTop (nhds (logCosh (kappa p) / Real.log 2)) := by
  -- Use `0 ≤ log(cosh v) ≤ v^2 / 2` so `a * log(cosh(κ / a)) → 0`
  have hbound : ∀ v : ℝ, 0 ≤ logCosh v ∧ logCosh v ≤ v ^ 2 / 2 := by
    intro v
    unfold logCosh
    constructor
    · exact Real.log_nonneg (Real.one_le_cosh v)
    · rw [Real.log_le_iff_le_exp (Real.cosh_pos v)]
      -- Differentiate the product of the Gaussian factor and the hyperbolic cosine.
      have hdiff : ∀ x : ℝ, 0 ≤ x → Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
        intro x hx
        -- Consider `φ(t) = exp(-t^2/2) * cosh t`, check `φ'(t) = exp(-t^2/2) * (sinh t - t cosh t)
        -- ≤ 0` for `t ≥ 0`
        have hst : ∀ t : ℝ, 0 ≤ t → Real.sinh t ≤ t * Real.cosh t := by
          intro t ht
          have h0 : (fun u => u * Real.cosh u - Real.sinh u) 0 = 0 := by simp
          have hmono : MonotoneOn (fun u => u * Real.cosh u - Real.sinh u) (Set.Ici 0) := by
            refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
            · exact (continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh
                  |>.continuousOn
            · intro u _; exact ((hasDerivAt_id' u).fun_mul (Real.hasDerivAt_cosh u)).fun_sub
                (Real.hasDerivAt_sinh u) |>.differentiableAt.differentiableWithinAt
            · intro u hu
              have hd := ((hasDerivAt_id' u).fun_mul (Real.hasDerivAt_cosh u)).fun_sub
                  (Real.hasDerivAt_sinh u)
              rw [hd.deriv]
              have hu0 : 0 ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
              have hs0 : 0 ≤ Real.sinh u := by
                rw [Real.sinh_eq]; linarith [Real.exp_le_exp.2 (show -u ≤ u by linarith)]
              nlinarith
          have hge := hmono (Set.mem_Ici.mpr le_rfl) ht ht
          linarith
        have hphi : AntitoneOn (fun u => Real.exp (-(u ^ 2 / 2)) * Real.cosh u) (Set.Ici 0) := by
          refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
          · exact (Real.continuous_exp.comp (continuous_pow 2 |>.div_const 2 |>.neg)).mul
              Real.continuous_cosh |>.continuousOn
          · intro u _
            have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) (-u) u := by
              have := ((hasDerivAt_pow 2 u).div_const 2).fun_neg
              exact this.congr_deriv (by ring)
            exact (h1.exp).fun_mul (Real.hasDerivAt_cosh u)
              |>.differentiableAt.differentiableWithinAt
          · intro u hu
            have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) (-u) u := by
              have := ((hasDerivAt_pow 2 u).div_const 2).fun_neg
              exact this.congr_deriv (by ring)
            have hd := (h1.exp).fun_mul (Real.hasDerivAt_cosh u)
            rw [hd.deriv]
            have hu0 : 0 ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
            have hle := hst u hu0
            have hexp : 0 ≤ Real.exp (-(u ^ 2 / 2)) := le_of_lt (Real.exp_pos _)
            nlinarith
        have hle := hphi (Set.mem_Ici.mpr le_rfl) hx hx
        simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, neg_zero,
            Real.exp_zero, Real.cosh_zero, mul_one] at hle
        have hprod : Real.exp (-(x ^ 2 / 2)) * Real.exp (x ^ 2 / 2) = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        have hepos : 0 < Real.exp (x ^ 2 / 2) := Real.exp_pos _
        nlinarith [mul_le_mul_of_nonneg_right hle (le_of_lt hepos)]
      rcases le_total 0 v with hv | hv
      · exact hdiff v hv
      · have := hdiff (-v) (by linarith)
        simpa [Real.cosh_neg] using this
  have hmul0 : Filter.Tendsto (fun a : ℝ => a * logCosh (kappa p / a)) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Filter.Tendsto (fun a : ℝ => (kappa p) ^ 2 / 2 / a) Filter.atTop (nhds 0) from
        tendsto_const_nhds.div_atTop Filter.tendsto_id) ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with a ha
      exact mul_nonneg (le_of_lt ha) (hbound _).1
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with a ha
      have h2 := (hbound (kappa p / a)).2
      calc a * logCosh (kappa p / a) ≤ a * ((kappa p / a) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left h2 (le_of_lt ha)
        _ = (kappa p) ^ 2 / 2 / a := by field_simp [ne_of_gt ha]
  unfold B_func
  have hsub := (tendsto_const_nhds (x := logCosh (kappa p))).sub hmul0
  have hdiv := hsub.div_const (Real.log 2)
  simpa using hdiv

/-- Existence with $a>3$. See `existsUnique_aStar` in `Duality` for uniqueness. -/
lemma exists_unique_aStar {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    ∃ aStar : ℝ, 3 < aStar ∧ B_func p aStar = zeroRateExp p := by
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
  have hlg3 : 0 < logCosh (kappa p / 3) := Real.log_pos hch_gt
  have hB3_lt : B_func p 3 < zeroRateExp p := by
    rw [zeroRateExp_eq_logCosh hp0 hp1]
    unfold B_func
    refine div_lt_div_of_pos_right ?_ log2_pos_denom
    linarith
  have hlim_gt : zeroRateExp p < logCosh (kappa p) / Real.log 2 := by
    rw [zeroRateExp_eq_logCosh hp0 hp1]
    refine div_lt_div_of_pos_right ?_ log2_pos_denom
    linarith
  have hev : ∀ᶠ a in Filter.atTop, zeroRateExp p < B_func p a :=
    (tendsto_B_func_atTop (p := p)).eventually (lt_mem_nhds hlim_gt)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  let U := max M 4
  have h3U : (3 : ℝ) ≤ U := le_trans (by norm_num) (le_max_right M 4)
  have hBU : zeroRateExp p < B_func p U := hM U (le_max_left M 4)
  have hcont : ContinuousOn (B_func p) (Set.Icc 3 U) := fun a ha =>
    (hasDerivAt_B_func hp0 hp1 (by linarith [ha.1])).continuousAt.continuousWithinAt
  obtain ⟨aStar, haStar, heq⟩ := intermediate_value_Icc h3U hcont ⟨le_of_lt hB3_lt, le_of_lt hBU⟩
  have hgt3 : 3 < aStar := by
    rcases eq_or_lt_of_le haStar.1 with rfl | hlt
    · linarith
    · exact hlt
  exact ⟨aStar, hgt3, heq⟩

/-- Concavity inequality for `B(a)`: for `1 ≤ a, b`, `B(b) ≤ B(a) + R(a) * (b - a)`. -/
lemma B_func_le_tangent {p a b : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    B_func p b ≤ B_func p a + RParam p a * (b - a) := by
  -- Use MVT on `B_func p` and `strictAntiOn_RParam`
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hcont : ContinuousOn (B_func p) (Set.Icc a b) := fun x hx =>
      (hasDerivAt_B_func hp0 hp1 (by linarith [hx.1])).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo a b, HasDerivAt (B_func p) (RParam p x) x := fun x hx =>
      hasDerivAt_B_func hp0 hp1 (by linarith [hx.1])
    obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (B_func p) (RParam p) hab hcont hdiff
    have hRc : RParam p c ≤ RParam p a :=
      le_of_lt (strictAntiOn_RParam hp0 hp1 ha (le_of_lt (lt_of_le_of_lt ha hc.1)) hc.1)
    have hba_pos : 0 < b - a := by linarith
    have hmul := (eq_div_iff (ne_of_gt hba_pos)).mp hceq
    nlinarith
  · simp
  · have hcont : ContinuousOn (B_func p) (Set.Icc b a) := fun x hx =>
      (hasDerivAt_B_func hp0 hp1 (by linarith [hx.1])).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo b a, HasDerivAt (B_func p) (RParam p x) x := fun x hx =>
      hasDerivAt_B_func hp0 hp1 (by linarith [hx.1])
    obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (B_func p) (RParam p) hba hcont hdiff
    have hRc : RParam p a ≤ RParam p c :=
      le_of_lt (strictAntiOn_RParam hp0 hp1 (le_of_lt (lt_of_le_of_lt hb hc.1)) ha hc.2)
    have hab_pos : 0 < a - b := by linarith
    have hmul := (eq_div_iff (ne_of_gt hab_pos)).mp hceq
    nlinarith

/-- Key inequality connecting primal tangent expression and dual expression:
for every `t ∈ [R / C, 1]` and every `a ≥ 1`,
`min (E₀, B(a)) - (a - 1) * R ≤ (1 - t) * E₀ + t * S(R / t)`. -/
lemma dual_le_primal {p R t a : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 < R) (_hRC : R < bscCapacity p)
    (ht0 : R / bscCapacity p ≤ t) (ht1 : t ≤ 1) (ha : 1 ≤ a) :
    min (zeroRateExp p) (B_func p a) - (a - 1) * R ≤
      (1 - t) * zeroRateExp p + t * spherePackingExp p (R / t) := by
  have hCpos : 0 < bscCapacity p := bscCapacity_pos hp0 hp1
  have htpos : 0 < t := lt_of_lt_of_le (div_pos hR0 hCpos) ht0
  have hRt_pos : 0 < R / t := div_pos hR0 htpos
  have hRt_leC : R / t ≤ bscCapacity p := by
    rw [div_le_iff₀ htpos]
    have := (div_le_iff₀ hCpos).mp ht0
    linarith
  -- Show `B(a) - (a - 1) * (R / t) ≤ S(R / t)`.
  have hS_ge : B_func p a - (a - 1) * (R / t) ≤ spherePackingExp p (R / t) := by
    rcases eq_or_lt_of_le hRt_leC with hEq | hLt
    · -- `R / t = C = R(1)`
      rw [hEq]
      have hS1 : spherePackingExp p (bscCapacity p) = 0 := by
        rw [← RParam_one hp0 hp1, spherePackingExp_RParam hp0 hp1 le_rfl, B_func_one]
        ring
      rw [hS1, ← RParam_one hp0 hp1]
      have hconc := B_func_le_tangent hp0 hp1 le_rfl ha
      rw [B_func_one] at hconc
      linarith
    · -- `0 < R / t < C`: pick `b > 1` with `R(b) = R / t`
      obtain ⟨b, hb1, hbEq⟩ := exists_unique_RParam_eq hp0 hp1 hRt_pos hLt
      rw [← hbEq, spherePackingExp_RParam hp0 hp1 (le_of_lt hb1)]
      have hconc := B_func_le_tangent hp0 hp1 (le_of_lt hb1) ha
      linarith
  have hmin1 : min (zeroRateExp p) (B_func p a) ≤ zeroRateExp p := min_le_left _ _
  have hmin2 : min (zeroRateExp p) (B_func p a) ≤ B_func p a := min_le_right _ _
  have h1mt : 0 ≤ 1 - t := by linarith
  have hcomb : min (zeroRateExp p) (B_func p a) ≤ (1 - t) * zeroRateExp p + t * B_func p a := by
    nlinarith
  have hmul : t * (B_func p a - (a - 1) * (R / t)) ≤ t * spherePackingExp p (R / t) :=
    mul_le_mul_of_nonneg_left hS_ge (le_of_lt htpos)
  have hcancel : t * ((a - 1) * (R / t)) = (a - 1) * R := by
    field_simp [ne_of_gt htpos]
  nlinarith [hcomb, hmul, hcancel]

/-- **Equation (2) Exact Equivalence:** For every `0 < p < 1/2`, `0 < R < C(p)`,
and the unique `a_* > 3` with `B(a_*) = E₀`, the primal infimum `tangentBound p R`
equals the piecewise formula. The supremum equality is in `tangentBound_eq_dual`. -/
theorem tangentBound_eq_piecewise {p R aStar : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 < R) (hRC : R < bscCapacity p)
    (haStar1 : 1 < aStar) (haStarEq : B_func p aStar = zeroRateExp p) :
    tangentBound p R =
      if R ≤ RParam p aStar then zeroRateExp p - (aStar - 1) * R
      else spherePackingExp p R := by
  have hCpos : 0 < bscCapacity p := bscCapacity_pos hp0 hp1
  have hRstar_pos : 0 < RParam p aStar := RParam_pos hp0 hp1 (le_of_lt haStar1)
  have hRstar_ltC : RParam p aStar < bscCapacity p := by
    rw [← RParam_one hp0 hp1]
    exact strictAntiOn_RParam hp0 hp1 (Set.mem_Ici.mpr le_rfl) (le_of_lt haStar1) haStar1
  have hbdd : BddBelow { val : ℝ | ∃ t ∈ Set.Icc (R / bscCapacity p) 1,
      val = (1 - t) * zeroRateExp p + t * spherePackingExp p (R / t) } := by
    refine ⟨min (zeroRateExp p) (B_func p 1) - (1 - 1) * R, ?_⟩
    rintro val ⟨t, ht, rfl⟩
    exact dual_le_primal hp0 hp1 hR0 hRC ht.1 ht.2 le_rfl
  split_ifs with hle
  · -- Case 1: `R ≤ R_*` -> achieved by `t = R / R_*` and `a = a_*`
    refine le_antisymm ?_ ?_
    · let t0 := R / RParam p aStar
      have ht0_mem : t0 ∈ Set.Icc (R / bscCapacity p) 1 := by
        constructor
        · exact div_le_div_of_nonneg_left (le_of_lt hR0) hRstar_pos (le_of_lt hRstar_ltC)
        · exact (div_le_one hRstar_pos).2 hle
      have hRt0 : R / t0 = RParam p aStar := by
        dsimp [t0]; field_simp [ne_of_gt hR0, ne_of_gt hRstar_pos]
      have hval : (1 - t0) * zeroRateExp p + t0 * spherePackingExp p (R / t0) =
          zeroRateExp p - (aStar - 1) * R := by
        rw [hRt0, spherePackingExp_RParam hp0 hp1 (le_of_lt haStar1), haStarEq]
        dsimp [t0]
        field_simp [ne_of_gt hRstar_pos]
        ring
      rw [← hval]
      exact csInf_le hbdd ⟨t0, ht0_mem, rfl⟩
    · refine le_csInf ⟨(1 - 1) * zeroRateExp p + 1 * spherePackingExp p (R / 1),
        ⟨1, ⟨(div_le_one hCpos).2 (le_of_lt hRC), le_rfl⟩, rfl⟩⟩ ?_
      rintro val ⟨t, ht, rfl⟩
      have h := dual_le_primal hp0 hp1 hR0 hRC ht.1 ht.2 (le_of_lt haStar1)
      rw [haStarEq, min_self] at h
      exact h
  · -- Case 2: `R_* < R < C` -> achieved by `t = 1` and `a_R ∈ (1, a_*]` with `R(a_R) = R`
    push Not at hle
    obtain ⟨aR, haR1, haREq⟩ := exists_unique_RParam_eq hp0 hp1 hR0 hRC
    have haR_le : aR ≤ aStar := by
      by_contra hgt; push Not at hgt
      have hlt := strictAntiOn_RParam hp0 hp1 (le_of_lt haStar1) (le_of_lt haR1) hgt
      linarith
    have hBaR_le : B_func p aR ≤ zeroRateExp p := by
      rw [← haStarEq]
      exact (strictMonoOn_B_func hp0 hp1).monotoneOn (le_of_lt haR1) (le_of_lt haStar1) haR_le
    refine le_antisymm ?_ ?_
    · have h1mem : (1 : ℝ) ∈ Set.Icc (R / bscCapacity p) 1 :=
        ⟨(div_le_one hCpos).2 (le_of_lt hRC), le_rfl⟩
      have hval : (1 - (1 : ℝ)) * zeroRateExp p + 1 * spherePackingExp p (R / 1) =
          spherePackingExp p R := by simp
      rw [← hval]
      exact csInf_le hbdd ⟨1, h1mem, rfl⟩
    · refine le_csInf ⟨(1 - 1) * zeroRateExp p + 1 * spherePackingExp p (R / 1),
        ⟨1, ⟨(div_le_one hCpos).2 (le_of_lt hRC), le_rfl⟩, rfl⟩⟩ ?_
      rintro val ⟨t, ht, rfl⟩
      have h := dual_le_primal hp0 hp1 hR0 hRC ht.1 ht.2 (le_of_lt haR1)
      rw [min_eq_right hBaR_le] at h
      have hsr : B_func p aR - (aR - 1) * R = spherePackingExp p R := by
        rw [← haREq, spherePackingExp_RParam hp0 hp1 (le_of_lt haR1)]
      rw [hsr] at h
      exact h

lemma exists_dual_attaining_tangentBound {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 < R) (hRC : R < bscCapacity p) :
    ∃ a : ℝ, 1 ≤ a ∧ min (zeroRateExp p) (B_func p a) - (a - 1) * R = tangentBound p R := by
  obtain ⟨aStar, haStar3, haStarEq⟩ := exists_unique_aStar hp0 hp1
  have haStar1 : 1 < aStar := by linarith
  rw [tangentBound_eq_piecewise hp0 hp1 hR0 hRC haStar1 haStarEq]
  split_ifs with hle
  · refine ⟨aStar, le_of_lt haStar1, ?_⟩
    rw [haStarEq, min_self]
  · push Not at hle
    obtain ⟨aR, haR1, haREq⟩ := exists_unique_RParam_eq hp0 hp1 hR0 hRC
    have haR_le : aR ≤ aStar := by
      by_contra hgt; push Not at hgt
      have hlt := strictAntiOn_RParam hp0 hp1 (le_of_lt haStar1) (le_of_lt haR1) hgt
      linarith
    have hBaR_le : B_func p aR ≤ zeroRateExp p := by
      rw [← haStarEq]
      exact (strictMonoOn_B_func hp0 hp1).monotoneOn (le_of_lt haR1) (le_of_lt haStar1) haR_le
    refine ⟨aR, le_of_lt haR1, ?_⟩
    rw [min_eq_right hBaR_le, ← haREq, spherePackingExp_RParam hp0 hp1 (le_of_lt haR1)]

/-! ### 4. Elementary Max-Term Binomial Lower Bounds (Zero Stirling Needed) -/

/-- The mode of `Bin(j, k/j)` is attained at `r = k`: for all `r ≤ j`,
`C(j, r) * (k/j)^r * (1 - k/j)^(j - r) ≤ C(j, k) * (k/j)^k * (1 - k/j)^(j - k)`. -/
lemma binom_term_le_mode {j k : ℕ} (hk0 : 0 < k) (hkj : k < j) :
    let q : ℝ := (k : ℝ) / (j : ℝ)
    ∀ r : ℕ, r ≤ j →
      (Nat.choose j r : ℝ) * q ^ r * (1 - q) ^ (j - r) ≤
        (Nat.choose j k : ℝ) * q ^ k * (1 - q) ^ (j - k) := by
  intro q
  have hjpos : (0 : ℝ) < j := Nat.cast_pos.2 (lt_trans hk0 hkj)
  have hqpos : 0 < q := div_pos (Nat.cast_pos.2 hk0) hjpos
  have h1mq : 0 < 1 - q := by
    have : (k : ℝ) < j := Nat.cast_lt.2 hkj
    dsimp [q]; rw [sub_pos, div_lt_one hjpos]; exact this
  -- Step ratios: for `r < k`, `term r ≤ term (r + 1)`; for `k ≤ r < j`, `term (r + 1) ≤ term r`
  let term : ℕ → ℝ := fun r => (Nat.choose j r : ℝ) * q ^ r * (1 - q) ^ (j - r)
  have hratio : ∀ r : ℕ, r < j →
      ((r + 1 : ℕ) : ℝ) * (1 - q) * term (r + 1) =
        ((j - r : ℕ) : ℝ) * q * term r := by
    intro r hr
    dsimp [term]
    have hch : ((r + 1 : ℕ) : ℝ) * (Nat.choose j (r + 1) : ℝ) =
        ((j - r : ℕ) : ℝ) * (Nat.choose j r : ℝ) := by
      have hnat : (r + 1) * Nat.choose j (r + 1) = (j - r) * Nat.choose j r := by
        have h := Nat.add_one_mul_choose_eq j r
        -- `Nat.choose j r * (j - r) = Nat.choose j (r + 1) * (r + 1)`
        have h2 : Nat.choose j (r + 1) * (r + 1) = Nat.choose j r * (j - r) := by
          have := Nat.choose_succ_right_eq j r
          linarith
        linarith
      exact_mod_cast hnat
    have hpow1 : q ^ (r + 1) = q * q ^ r := by rw [pow_succ, mul_comm]
    have hpow2 : (1 - q) ^ (j - r) = (1 - q) * (1 - q) ^ (j - (r + 1)) := by
      have hsub : j - r = (j - (r + 1)) + 1 := by omega
      rw [hsub, pow_succ, mul_comm]
    rw [hpow1, hpow2]
    calc ((r + 1 : ℕ) : ℝ) * (1 - q) * ((Nat.choose j (r + 1) : ℝ) * (q *
        q ^ r) * (1 - q) ^ (j - (r + 1)))
        = (((r + 1 : ℕ) : ℝ) * (Nat.choose j (r + 1) : ℝ)) * q * q ^ r *
            ((1 - q) * (1 - q) ^ (j - (r + 1))) := by ring
      _ = (((j - r : ℕ) : ℝ) * (Nat.choose j r : ℝ)) * q * q ^ r * ((1 -
          q) * (1 - q) ^ (j - (r + 1))) := by rw [hch]
      _ = ((j - r : ℕ) : ℝ) * q * ((Nat.choose j r : ℝ) * q ^ r * ((1 -
          q) * (1 - q) ^ (j - (r + 1)))) := by ring
  have hup : ∀ r : ℕ, r < k → term r ≤ term (r + 1) := by
    intro r hr
    have hrj : r < j := lt_trans hr hkj
    have heq := hratio r hrj
    have hcoeff : ((r + 1 : ℕ) : ℝ) * (1 - q) ≤ ((j - r : ℕ) : ℝ) * q := by
      dsimp [q]
      have h1 : (1 : ℝ) - (k : ℝ) / j = ((j - k : ℕ) : ℝ) / j := by
        rw [Nat.cast_sub (le_of_lt hkj)]; field_simp [ne_of_gt hjpos]
      rw [h1, ← mul_div_assoc, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hjpos)
      have hnat : (r + 1) * (j - k) ≤ (j - r) * k := by
        -- The difference of the two sides over the integers is j * (k - r - 1) + k.
        zify [le_of_lt hkj, le_of_lt hrj]
        have hrk : (r : ℤ) + 1 ≤ k := by omega
        have hjk : (k : ℤ) ≤ j := by omega
        nlinarith
      have hcast : (((r + 1) * (j - k) : ℕ) : ℝ) ≤ (((j - r) * k : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      simpa only [Nat.cast_mul] using hcast
    have hpos : 0 < ((r + 1 : ℕ) : ℝ) * (1 - q) := mul_pos (Nat.cast_pos.2 (Nat.succ_pos r)) h1mq
    have hnn : 0 ≤ term r := by dsimp [term]; positivity
    nlinarith
  have hdn : ∀ r : ℕ, k ≤ r → r < j → term (r + 1) ≤ term r := by
    intro r hkr hrj
    have heq := hratio r hrj
    have hcoeff : ((j - r : ℕ) : ℝ) * q ≤ ((r + 1 : ℕ) : ℝ) * (1 - q) := by
      dsimp [q]
      have h1 : (1 : ℝ) - (k : ℝ) / j = ((j - k : ℕ) : ℝ) / j := by
        rw [Nat.cast_sub (le_of_lt hkj)]; field_simp [ne_of_gt hjpos]
      rw [h1, ← mul_div_assoc, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hjpos)
      have hnat : (j - r) * k ≤ (r + 1) * (j - k) := by
        zify [le_of_lt hkj, le_of_lt hrj]
        have hkr' : (k : ℤ) ≤ r := by omega
        have hjr' : (r : ℤ) ≤ j := by omega
        nlinarith
      have hcast : (((j - r) * k : ℕ) : ℝ) ≤ (((r + 1) * (j - k) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      simpa only [Nat.cast_mul] using hcast
    have hpos : 0 < ((r + 1 : ℕ) : ℝ) * (1 - q) := mul_pos (Nat.cast_pos.2 (Nat.succ_pos r)) h1mq
    have hnn : 0 ≤ term r := by dsimp [term]; positivity
    nlinarith
  -- Induction on distance from `k`
  have hclimb : ∀ d r : ℕ, r + d ≤ k → term r ≤ term (r + d) := by
    intro d
    induction d with
    | zero => intro r _; simp
    | succ d ih =>
      intro r hr
      exact le_trans (ih r (by omega)) (hup (r + d) (by omega))
  have hdesc : ∀ d : ℕ, k + d ≤ j → term (k + d) ≤ term k := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      exact le_trans (hdn (k + d) (by omega) (by omega)) (ih (by omega))
  intro r hrj
  rcases le_total r k with hrk | hkr
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hrk
    simpa [← hd] using hclimb d r (by omega)
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkr
    simpa [← hd] using hdesc d (by omega)

/-- Elementary lower bound: `C(j, k) * (k/j)^k * (1 - k/j)^(j - k) ≥ 1 / (j + 1)`. -/
lemma choose_mul_mode_ge {j k : ℕ} (hk0 : 0 < k) (hkj : k < j) :
    let q : ℝ := (k : ℝ) / (j : ℝ)
    (1 : ℝ) / ((j : ℝ) + 1) ≤ (Nat.choose j k : ℝ) * q ^ k * (1 - q) ^ (j - k) := by
  intro q
  have hsum : ∑ r ∈ Finset.range (j + 1),
      (Nat.choose j r : ℝ) * q ^ r * (1 - q) ^ (j - r) = 1 := by
    have h := add_pow q (1 - q) j
    rw [add_sub_cancel, one_pow] at h
    conv_rhs => rw [h]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  have hle : ∑ r ∈ Finset.range (j + 1),
      (Nat.choose j r : ℝ) * q ^ r * (1 - q) ^ (j - r) ≤
      ((j + 1 : ℕ) : ℝ) * ((Nat.choose j k : ℝ) * q ^ k * (1 - q) ^ (j - k)) := by
    calc ∑ r ∈ Finset.range (j + 1), (Nat.choose j r : ℝ) * q ^ r * (1 - q) ^ (j - r)
        ≤ ∑ _r ∈ Finset.range (j + 1), ((Nat.choose j k : ℝ) * q ^ k * (1 - q) ^ (j - k)) := by
          refine Finset.sum_le_sum fun r hr => ?_
          exact binom_term_le_mode hk0 hkj r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
      _ = ((j + 1 : ℕ) : ℝ) * ((Nat.choose j k : ℝ) * q ^ k * (1 - q) ^ (j - k)) := by
          simp
  rw [hsum] at hle
  have hjp : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  rw [div_le_iff₀' hjp]
  simpa [Nat.cast_succ] using hle

/-- Elementary binomial entropy lower bound:
`C(j, k) ≥ (j + 1)⁻¹ * 2^(j * binEntropy (k / j))`. -/
lemma choose_ge_two_pow_entropy {j k : ℕ} (hk0 : 0 < k) (hkj : k < j) :
    (1 : ℝ) / ((j : ℝ) + 1) * (2 : ℝ) ^ ((j : ℝ) * binEntropy ((k : ℝ) / (j : ℝ))) ≤
      (Nat.choose j k : ℝ) := by
  set q : ℝ := (k : ℝ) / (j : ℝ)
  have hjpos : (0 : ℝ) < j := Nat.cast_pos.2 (lt_trans hk0 hkj)
  have hqpos : 0 < q := div_pos (Nat.cast_pos.2 hk0) hjpos
  have h1mq : 0 < 1 - q := by
    have : (k : ℝ) < j := Nat.cast_lt.2 hkj
    dsimp [q]; rw [sub_pos, div_lt_one hjpos]; exact this
  have hmode := choose_mul_mode_ge hk0 hkj
  have hpow_eq : q ^ k * (1 - q) ^ (j - k) = (2 : ℝ) ^ (-((j : ℝ) * binEntropy q)) := by
    have hlog_lhs : Real.log (q ^ k * (1 - q) ^ (j - k)) =
        -((j : ℝ) * binEntropy q) * Real.log 2 := by
      rw [Real.log_mul (ne_of_gt (pow_pos hqpos k)) (ne_of_gt (pow_pos h1mq (j - k))),
          Real.log_pow, Real.log_pow, Nat.cast_sub (le_of_lt hkj)]
      unfold binEntropy log2
      have hlog2 : Real.log 2 ≠ 0 := ne_of_gt log2_pos_denom
      have hkj1 : (j : ℝ) * q = (k : ℝ) := mul_div_cancel₀ _ (ne_of_gt hjpos)
      have hkj2 : (j : ℝ) * (1 - q) = (j : ℝ) - (k : ℝ) := by nlinarith
      field_simp [hlog2]
      rw [← hkj1]; ring
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        mul_comm (Real.log 2), ← hlog_lhs,
        Real.exp_log (mul_pos (pow_pos hqpos k) (pow_pos h1mq (j - k)))]
  have hpos_pow : 0 < q ^ k * (1 - q) ^ (j - k) := mul_pos (pow_pos hqpos k) (pow_pos h1mq (j - k))
  have hinv : (2 : ℝ) ^ ((j : ℝ) * binEntropy q) * (q ^ k * (1 - q) ^ (j - k)) = 1 := by
    rw [hpow_eq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
  have hmul : (1 : ℝ) / ((j : ℝ) + 1) * (2 : ℝ) ^ ((j : ℝ) * binEntropy q) *
      (q ^ k * (1 - q) ^ (j - k)) ≤
      (Nat.choose j k : ℝ) * (q ^ k * (1 - q) ^ (j - k)) := by
    rw [mul_assoc, hinv, mul_one]
    simpa [mul_assoc] using hmode
  exact le_of_mul_le_mul_right hmul hpos_pow

/-- Elementary BSC tail probability lower bound:
`C(j, k) * p^k * (1 - p)^(j - k) ≥ (j + 1)⁻¹ * 2^(-j * D₂(k/j ‖ p))`. -/
lemma choose_mul_bsc_ge {j k : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hk0 : 0 < k) (hkj : k < j) :
    (1 : ℝ) / ((j : ℝ) + 1) * (2 : ℝ) ^ (-((j : ℝ) * klBernBits ((k : ℝ) / (j : ℝ)) p)) ≤
      (Nat.choose j k : ℝ) * p ^ k * (1 - p) ^ (j - k) := by
  set q : ℝ := (k : ℝ) / (j : ℝ)
  have hjpos : (0 : ℝ) < j := Nat.cast_pos.2 (lt_trans hk0 hkj)
  have hqpos : 0 < q := div_pos (Nat.cast_pos.2 hk0) hjpos
  have h1mq : 0 < 1 - q := by
    have : (k : ℝ) < j := Nat.cast_lt.2 hkj
    dsimp [q]; rw [sub_pos, div_lt_one hjpos]; exact this
  have h1mp : 0 < 1 - p := by linarith
  have hratio_eq : (2 : ℝ) ^ (-((j : ℝ) * klBernBits q p)) =
      (2 : ℝ) ^ ((j : ℝ) * binEntropy q) * (p ^ k * (1 - p) ^ (j - k)) := by
    have hlog_eq : -((j : ℝ) * klBernBits q p) * Real.log 2 =
        ((j : ℝ) * binEntropy q) * Real.log 2 + Real.log (p ^ k * (1 - p) ^ (j - k)) := by
      rw [Real.log_mul (ne_of_gt (pow_pos hp0 k)) (ne_of_gt (pow_pos h1mp (j - k))),
          Real.log_pow, Real.log_pow, Nat.cast_sub (le_of_lt hkj)]
      unfold klBernBits binEntropy
      rw [log2_div (ne_of_gt hqpos) (ne_of_gt hp0), log2_div (ne_of_gt h1mq) (ne_of_gt h1mp)]
      unfold log2
      have hlog2 : Real.log 2 ≠ 0 := ne_of_gt log2_pos_denom
      have hkj1 : (j : ℝ) * q = (k : ℝ) := mul_div_cancel₀ _ (ne_of_gt hjpos)
      have hkj2 : (j : ℝ) * (1 - q) = (j : ℝ) - (k : ℝ) := by nlinarith
      field_simp [hlog2]
      rw [← hkj1]; ring
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        mul_comm (Real.log 2), mul_comm (Real.log 2), hlog_eq, Real.exp_add,
        Real.exp_log (mul_pos (pow_pos hp0 k) (pow_pos h1mp (j - k)))]
  rw [hratio_eq]
  have hch := choose_ge_two_pow_entropy hk0 hkj
  have hnn : 0 ≤ p ^ k * (1 - p) ^ (j - k) := mul_nonneg (pow_nonneg (le_of_lt hp0) k)
    (pow_nonneg (le_of_lt h1mp) (j - k))
  calc (1 : ℝ) / ((j : ℝ) + 1) * ((2 : ℝ) ^ ((j : ℝ) * binEntropy q) * (p ^ k * (1 - p) ^ (j - k)))
      = (1 / ((j : ℝ) + 1) * (2 : ℝ) ^ ((j : ℝ) * binEntropy q)) * (p ^
          k * (1 - p) ^ (j - k)) := by ring
    _ ≤ (Nat.choose j k : ℝ) * (p ^ k * (1 - p) ^ (j - k)) := mul_le_mul_of_nonneg_right hch hnn
    _ = (Nat.choose j k : ℝ) * p ^ k * (1 - p) ^ (j - k) := by ring

end InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport
