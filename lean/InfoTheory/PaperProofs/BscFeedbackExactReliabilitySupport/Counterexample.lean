import InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport.ThreeMessage

/-!
# Two channel uses and three equiprobable messages

Section 11 of `G4-BSC` tests the finite-length prefactor in
[Burnashev, equation (11)](https://arxiv.org/pdf/2210.06751#page=3).
The example also appears in
Mergen's research notes, linked in the project README.
It concerns the prefactor for all block lengths. The asymptotic exponent is unaffected.
-/

namespace InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport

/-- The optimal error of a three-message code is attained by greedy isolation and ML. -/
theorem minAvgErrorProb_three_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (n : ℕ) :
    minAvgErrorProb p n 3 =
      1 - ((1 - p) ^ n / 3) * optVal (p / (1 - p)) n (fun _ => 0) := by
  have hq : 0 < 1 - p := by linarith
  have hr : p / (1 - p) < 1 := (div_lt_one hq).2 (by linarith)
  apply le_antisymm
  · let enc := greedyEnc n (fun _ => 0)
    have h := minAvgErrorProb_le hp0.le (by linarith) enc (mlDecoder (by decide) enc)
    rw [avgErrorProb_three_eq hp0 hp1, leafMaxSum_greedyEnc] at h
    exact h
  · refine le_minAvgErrorProb (by decide) fun enc dec => ?_
    refine le_trans ?_ (avgErrorProb_mlDecoder_le (by decide) hp0 hp1 enc dec)
    rw [avgErrorProb_three_eq hp0 hp1]
    exact sub_le_sub_left
      (mul_le_mul_of_nonneg_left
        (three_msg_greedy_optimal (div_pos hp0 hq) hr n (fun _ => 0) enc) (by positivity)) _

/-- Exact optimum, including the lower bound against every causal code. -/
theorem minAvgErrorProb_n2 : minAvgErrorProb (1 / 9 : ℝ) 2 3 = 43 / 243 := by
  rw [minAvgErrorProb_three_eq (by norm_num) (by norm_num)]
  have hopt : optVal ((1 / 9 : ℝ) / (1 - 1 / 9)) 2 (fun _ => 0) = 25 / 8 := by
    have hr : ((1 / 9 : ℝ) / (1 - 1 / 9)) = 1 / 8 := by norm_num
    rw [hr]
    have hd0 : minIdx3 (fun _ : Fin 3 => 0) = 0 := by decide
    have hdF : stepCount (fun _ : Fin 3 => 0) (isoBit 0) false =
        fun i : Fin 3 => if i = 0 then 1 else 0 := by
      ext i; rcases fin3_cases i with rfl | rfl | rfl <;> decide
    have hdT : stepCount (fun _ : Fin 3 => 0) (isoBit 0) true =
        fun i : Fin 3 => if i = 0 then 0 else 1 := by
      ext i; rcases fin3_cases i with rfl | rfl | rfl <;> decide
    have hmF : minIdx3 (fun i : Fin 3 => if i = 0 then 1 else 0) = 1 := by decide
    have hmT : minIdx3 (fun i : Fin 3 => if i = 0 then 0 else 1) = 0 := by decide
    simp only [optVal, hd0, hdF, hdT, hmF, hmT, stepCount, isoBit, max3]
    norm_num
  rw [hopt]
  norm_num

/-- Evaluate the proposed lower bound exactly. -/
theorem burnashev_n2_rhs :
    (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 : ℝ) * zeroRateExp (1 / 9 : ℝ)) = 2 / 9 := by
  have hpow : (2 : ℝ) ^ (-zeroRateExp (1 / 9 : ℝ)) = 2 / 3 := by
    unfold zeroRateExp
    have hsum : (1 / 9 : ℝ) ^ ((1 : ℝ) / 3) * (1 - 1 / 9 : ℝ) ^ ((2 : ℝ) / 3) +
        (1 / 9 : ℝ) ^ ((2 : ℝ) / 3) * (1 - 1 / 9 : ℝ) ^ ((1 : ℝ) / 3) = 2 / 3 := by
      have h89 : (1 - 1 / 9 : ℝ) = 8 * (1 / 9 : ℝ) := by norm_num
      rw [h89, Real.mul_rpow (by norm_num) (by norm_num),
          Real.mul_rpow (by norm_num) (by norm_num)]
      have h8_13 : (8 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
        have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
        rw [this, ← Real.rpow_mul (by norm_num)]; norm_num
      have h8_23 : (8 : ℝ) ^ ((2 : ℝ) / 3) = 4 := by
        have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
        rw [this, ← Real.rpow_mul (by norm_num)]; norm_num
      have h9_1 : (1 / 9 : ℝ) ^ ((1 : ℝ) / 3) * (1 / 9 : ℝ) ^ ((2 : ℝ) / 3) = 1 / 9 := by
        rw [← Real.rpow_add (by norm_num)]; norm_num
      rw [h8_13, h8_23]
      nlinarith [h9_1]
    rw [hsum, neg_neg]
    unfold log2
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog2ne : Real.log 2 ≠ 0 := ne_of_gt log2_pos_denom
    have hcancel : Real.log 2 * (Real.log (2 / 3 : ℝ) / Real.log 2) = Real.log (2 / 3 : ℝ) := by
      field_simp [hlog2ne]
    rw [hcancel, Real.exp_log (by norm_num)]
  have hpow2 : (2 : ℝ) ^ (-(2 : ℝ) * zeroRateExp (1 / 9 : ℝ)) = 4 / 9 := by
    have : -(2 : ℝ) * zeroRateExp (1 / 9 : ℝ) = (-zeroRateExp (1 / 9 : ℝ)) * (2 : ℝ) := by ring
    rw [this, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), hpow]
    norm_num
  rw [hpow2]
  norm_num

/-- Failure of the proposed finite-length bound when $p=1/9$, $n=2$ and $m=3$. -/
theorem burnashev_n2_counterexample :
    minAvgErrorProb (1 / 9 : ℝ) 2 3 ≤ 43 / 243 ∧
      (43 / 243 : ℝ) < (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 : ℝ) * zeroRateExp (1 / 9 : ℝ)) := by
  rw [minAvgErrorProb_n2, burnashev_n2_rhs]
  norm_num

end InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport
