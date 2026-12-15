import InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport.Analytics
import Mathlib.Algebra.Order.Rearrangement

/-!
# Entropy + Quadratic Hybrid Regularized Potential (Lemmas 4 & 5 of `G4-BSC`)

This module formalizes the core achievability engine of `G4-BSC`:
* Simplex `Δ_m`, hybrid regularizer `J(π) = λ⁻¹ ∑ π_i ln π_i + (A/2) ∑ π_i²`,
  and Fenchel conjugate `K(u) = max_{π ∈ Δ_m} (π · u - J(π))`.
* Interiority (`maximizer_pos`), 1D KKT stationarity (`maximizer_kkt`), exact
  Bregman divergence expansion (`bregman_conjK_eq`), and `(1/A)`-smoothness
  (`conjK_smooth`).
* Order-statistic potential `F(y) = (1/3) y_{[1]} + (2/3) y_{[2]}` and infimal
  convolution `V(x) = min_y (F(y) + K(x - y))`.
* **Lemma 4 (`hybridPot_zero_le`, `sum_exp_tail_le_hybridPot`)**: `V(0) ≤ λ⁻¹ ln m`
  and `∑_{i=2}^m exp(κ x_{[i]}) ≤ exp(κ (V(x) + A/2))` (zero `m`-factor loss).
* **Lemma 5 (`hybridPot_step_exp_avg`)**: For any `x ∈ ℝ^m` and `0 < η < 1/3`,
  there exists `s : Fin m → Bool` such that
  `(exp(κ V(x + s)) + exp(κ V(x - s))) / 2 ≤ exp(κ V(x) + κ ε) * max (cosh(κ/3)) ((cosh λ)^a)`,
  where `ε = 2 / (A η) + K_λ η` is completely independent of `m`.
-/

namespace InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport

/-! ### 1. Probability Simplex, Regularizer `J`, and Conjugate `K` -/

/-- The probability simplex `Δ_m = { π : Fin m → ℝ | π ≥ 0, ∑ π = 1 }`. -/
def simplex (m : ℕ) : Set (Fin m → ℝ) :=
  { π | (∀ i, 0 ≤ π i) ∧ ∑ i : Fin m, π i = 1 }

lemma simplex_nonempty {m : ℕ} (hm : 0 < m) : (simplex m).Nonempty := by
  refine ⟨fun _ => 1 / (m : ℝ), ?_, ?_⟩
  · intro _; positivity
  · simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)]

lemma continuous_finset_sum_local {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s' ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma continuousOn_finset_sum_local {α ι : Type*} [TopologicalSpace α]
    {S : Set α} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s' ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isCompact_simplex (m : ℕ) : IsCompact (simplex m) := by
  have hsub : simplex m ⊆ Set.pi Set.univ (fun _ : Fin m => Set.Icc (0 : ℝ) 1) := by
    intro π hπ i _
    refine ⟨hπ.1 i, ?_⟩
    calc π i ≤ ∑ j : Fin m, π j := Finset.single_le_sum (fun j _ => hπ.1 j) (Finset.mem_univ i)
      _ = 1 := hπ.2
  have hclosed : IsClosed (simplex m) := by
    have h1 : IsClosed { π : Fin m → ℝ | ∀ i, 0 ≤ π i } := by
      have : { π : Fin m → ℝ | ∀ i, 0 ≤ π i } = ⋂ i : Fin m, { π : Fin m → ℝ | 0 ≤ π i } := by
        ext π; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed { π : Fin m → ℝ | ∑ i : Fin m, π i = 1 } :=
      isClosed_eq (continuous_finset_sum_local Finset.univ _
          fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

/-- Hybrid entropy + quadratic regularizer `J(π) = λ⁻¹ ∑ π_i ln π_i + (A/2) ∑ π_i²`. -/
noncomputable def regJ {m : ℕ} (lam A : ℝ) (π : Fin m → ℝ) : ℝ :=
  lam⁻¹ * (∑ i : Fin m, π i * Real.log (π i)) + (A / 2) * (∑ i : Fin m, (π i) ^ 2)

/-- Objective inside the Fenchel conjugate `K(u)`. -/
noncomputable def conjObj {m : ℕ} (lam A : ℝ) (u π : Fin m → ℝ) : ℝ :=
  (∑ i : Fin m, π i * u i) - regJ lam A π

/-- Fenchel conjugate `K(u) = sup_{π ∈ Δ_m} (π · u - J(π))`. -/
noncomputable def conjK {m : ℕ} (lam A : ℝ) (u : Fin m → ℝ) : ℝ :=
  sSup (conjObj lam A u '' simplex m)

lemma continuousOn_conjObj {m : ℕ} (lam A : ℝ) (u : Fin m → ℝ) :
    ContinuousOn (conjObj lam A u) (simplex m) := by
  unfold conjObj regJ
  have hlin : ContinuousOn (fun π : Fin m → ℝ => ∑ i : Fin m, π i * u i) (simplex m) :=
    (continuous_finset_sum_local Finset.univ _ fun i _ =>
        (continuous_apply i).mul continuous_const).continuousOn
  have hent : ContinuousOn (fun π : Fin m → ℝ => ∑ i : Fin m, π i * Real.log (π i)) (simplex m) :=
    continuousOn_finset_sum_local Finset.univ _ fun i _ =>
      continuousOn_mul_log_nonneg.comp (continuous_apply i).continuousOn (fun π hπ => hπ.1 i)
  have hsq : ContinuousOn (fun π : Fin m → ℝ => ∑ i : Fin m, (π i) ^ 2) (simplex m) :=
    (continuous_finset_sum_local Finset.univ _ fun i _ => (continuous_apply i).pow 2).continuousOn
  exact hlin.sub ((continuousOn_const.mul hent).add (continuousOn_const.mul hsq))

/-- Existence of a maximizer `π* ∈ Δ_m` achieving `conjK lam A u`. -/
lemma exists_maximizer_conjK {m : ℕ} (hm : 0 < m) (lam A : ℝ) (u : Fin m → ℝ) :
    ∃ π ∈ simplex m, conjObj lam A u π = conjK lam A u ∧
      ∀ ν ∈ simplex m, conjObj lam A u ν ≤ conjObj lam A u π := by
  obtain ⟨π, hπ_mem, hπ_max⟩ :=
    (isCompact_simplex m).exists_isMaxOn (simplex_nonempty hm) (continuousOn_conjObj lam A u)
  have hmax_all : ∀ ν ∈ simplex m, conjObj lam A u ν ≤ conjObj lam A u π :=
    fun ν hν => hπ_max hν
  have heq : conjObj lam A u π = conjK lam A u := by
    unfold conjK
    refine le_antisymm ?_ ?_
    · refine le_csSup ?_ ⟨π, hπ_mem, rfl⟩
      refine ⟨conjObj lam A u π, ?_⟩
      rintro y ⟨ν, hν, rfl⟩
      exact hmax_all ν hν
    · refine csSup_le ⟨conjObj lam A u π, π, hπ_mem, rfl⟩ ?_
      rintro y ⟨ν, hν, rfl⟩
      exact hmax_all ν hν
  exact ⟨π, hπ_mem, heq, hmax_all⟩

lemma conjObj_le_conjK {m : ℕ} (hm : 0 < m) (lam A : ℝ) (u : Fin m → ℝ)
    {ν : Fin m → ℝ} (hν : ν ∈ simplex m) :
    conjObj lam A u ν ≤ conjK lam A u := by
  obtain ⟨π, _, hπ_eq, hπ_max⟩ := exists_maximizer_conjK hm lam A u
  rw [← hπ_eq]
  exact hπ_max ν hν

/-- Shift invariance of `conjK`: `K(u + c 1) = K(u) + c`. -/
lemma conjK_add_const {m : ℕ} (hm : 0 < m) (lam A c : ℝ) (u : Fin m → ℝ) :
    conjK lam A (fun i => u i + c) = conjK lam A u + c := by
  have hobj : ∀ π ∈ simplex m, conjObj lam A (fun i => u i + c) π = conjObj lam A u π + c := by
    intro π hπ
    unfold conjObj
    have hsum : (∑ i : Fin m, π i * (u i + c)) = (∑ i : Fin m, π i * u i) + c := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hπ.2, one_mul]
    rw [hsum]; ring
  obtain ⟨π1, hπ1, heq1, hmax1⟩ := exists_maximizer_conjK hm lam A (fun i => u i + c)
  obtain ⟨π2, hπ2, heq2, hmax2⟩ := exists_maximizer_conjK hm lam A u
  refine le_antisymm ?_ ?_
  · rw [← heq1, hobj π1 hπ1, ← heq2]; linarith [hmax2 π1 hπ1]
  · rw [← heq2, ← heq1]; linarith [hmax1 π2 hπ2, hobj π2 hπ2]

/-- Lipschitz continuity of `conjK` in `ℓ₁`: `|K(u') - K(u)| ≤ ∑ |u'_i - u_i|`. -/
lemma conjK_sub_le_l1 {m : ℕ} (hm : 0 < m) (lam A : ℝ) (u u' : Fin m → ℝ) :
    conjK lam A u' - conjK lam A u ≤ ∑ i : Fin m, |u' i - u i| := by
  obtain ⟨π', hπ', heq', _⟩ := exists_maximizer_conjK hm lam A u'
  have hle := conjObj_le_conjK hm lam A u hπ'
  have hdiff : conjObj lam A u' π' - conjObj lam A u π' = ∑ i : Fin m, π' i * (u' i - u i) := by
    unfold conjObj
    rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hπ'_le1 : ∀ i, π' i ≤ 1 := fun i => by
    calc π' i ≤ ∑ j : Fin m, π' j := Finset.single_le_sum (fun j _ => hπ'.1 j) (Finset.mem_univ i)
      _ = 1 := hπ'.2
  calc conjK lam A u' - conjK lam A u
      ≤ conjObj lam A u' π' - conjObj lam A u π' := by linarith
    _ = ∑ i : Fin m, π' i * (u' i - u i) := hdiff
    _ ≤ ∑ i : Fin m, |u' i - u i| := by
        refine Finset.sum_le_sum fun i _ => ?_
        calc π' i * (u' i - u i) ≤ π' i * |u' i - u i| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (hπ'.1 i)
          _ ≤ 1 * |u' i - u i| := mul_le_mul_of_nonneg_right (hπ'_le1 i) (abs_nonneg _)
          _ = |u' i - u i| := one_mul _

lemma continuous_conjK {m : ℕ} (hm : 0 < m) (lam A : ℝ) : Continuous (conjK (m := m) lam A) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  refine ⟨ε / (m : ℝ), by positivity, fun u' hu' => ?_⟩
  rw [Real.dist_eq]
  have hdist_i : ∀ i : Fin m, |u' i - u i| < ε / (m : ℝ) := fun i => by
    have hle := dist_le_pi_dist u' u i
    rw [Real.dist_eq] at hle
    exact lt_of_le_of_lt hle hu'
  have hsum_lt : ∑ i : Fin m, |u' i - u i| < ε := by
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
      (fun i _ => hdist_i i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    rwa [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm))] at hlt
  have h1 := conjK_sub_le_l1 hm lam A u u'
  have h2 := conjK_sub_le_l1 hm lam A u' u
  have hsymm : ∑ i : Fin m, |u i - u' i| = ∑ i : Fin m, |u' i - u i| :=
    Finset.sum_congr rfl fun i _ => abs_sub_comm (u i) (u' i)
  rw [abs_lt]
  constructor <;> linarith

/-! ### 2. Interiority, 1D KKT, Bregman Expansion, and `(1/A)`-Smoothness -/

/-- Helper: perturb two distinct coordinates `i ≠ j` of `π` by `+t` and `-t`. -/
def perturb2 {m : ℕ} (π : Fin m → ℝ) (i j : Fin m) (t : ℝ) : Fin m → ℝ :=
  Function.update (Function.update π i (π i + t)) j (π j - t)

lemma perturb2_mem_simplex {m : ℕ} {π : Fin m → ℝ} (hπ : π ∈ simplex m)
    {i j : Fin m} (hij : i ≠ j) {t : ℝ} (ht1 : -π i ≤ t) (ht2 : t ≤ π j) :
    perturb2 π i j t ∈ simplex m := by
  constructor
  · intro k
    unfold perturb2
    by_cases hkj : k = j
    · subst hkj; simp; linarith
    · rw [Function.update_of_ne hkj]
      by_cases hki : k = i
      · subst hki; simp; linarith
      · rw [Function.update_of_ne hki]; exact hπ.1 k
  · unfold perturb2
    have hsum_diff : (∑ k : Fin m, Function.update (Function.update π i (π i + t)) j (π j - t) k) -
        (∑ k : Fin m, π k) = 0 := by
      rw [← Finset.sum_sub_distrib]
      have hzero : ∀ k ∈ (Finset.univ : Finset (Fin m)), k ∉ ({i, j} : Finset (Fin m)) →
          Function.update (Function.update π i (π i + t)) j (π j - t) k - π k = 0 := by
        intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [Function.update_of_ne hk.2, Function.update_of_ne hk.1]
      rw [← Finset.sum_subset (Finset.subset_univ {i, j}) hzero, Finset.sum_pair hij]
      simp [Function.update_of_ne hij]
    linarith [hsum_diff, hπ.2]

/-- Difference of `conjObj` under a 2-coordinate perturbation `perturb2 π i j t`
depends ONLY on coordinates `i` and `j`. -/
lemma conjObj_perturb2_sub {m : ℕ} (lam A : ℝ) (u π : Fin m → ℝ)
    {i j : Fin m} (hij : i ≠ j) (t : ℝ) :
    conjObj lam A u (perturb2 π i j t) - conjObj lam A u π =
      t * (u i - u j)
      - lam⁻¹ * (((π i + t) * Real.log (π i + t) - π i * Real.log (π i)) +
                 ((π j - t) * Real.log (π j - t) - π j * Real.log (π j)))
      - (A / 2) * (2 * t ^ 2 + 2 * t * (π i - π j)) := by
  have hsum_diff : ∀ (f : Fin m → ℝ → ℝ),
      (∑ k : Fin m, f k (perturb2 π i j t k)) - (∑ k : Fin m, f k (π k)) =
      (f i (π i + t) - f i (π i)) + (f j (π j - t) - f j (π j)) := by
    intro f
    rw [← Finset.sum_sub_distrib]
    have hzero : ∀ k ∈ (Finset.univ : Finset (Fin m)), k ∉ ({i, j} : Finset (Fin m)) →
        f k (perturb2 π i j t k) - f k (π k) = 0 := by
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [perturb2, Function.update_of_ne hk.2, Function.update_of_ne hk.1]
    rw [← Finset.sum_subset (Finset.subset_univ {i, j}) hzero]
    rw [Finset.sum_pair hij]
    simp [perturb2, Function.update_of_ne hij]
  unfold conjObj regJ
  have h1 := hsum_diff (fun k x => x * u k)
  have h2 := hsum_diff (fun k x => x * Real.log x)
  have h3 := hsum_diff (fun _ x => x ^ 2)
  have h1' : (π i + t) * u i - π i * u i + ((π j - t) * u j - π j * u j) = t * (u i - u j) := by
    ring
  have h3' : (π i + t) ^ 2 - (π i) ^ 2 + ((π j - t) ^ 2 - (π j) ^ 2) = 2 *
      t ^ 2 + 2 * t * (π i - π j) := by ring
  have h2m := congrArg (fun x => lam⁻¹ * x) h2
  have h3m := congrArg (fun x => (A / 2) * x) (h3.trans h3')
  linarith [h1, h1', h2m, h3m]

/-- **Interiority:** Every maximizer `π*` of `conjK lam A u` has strictly positive coordinates. -/
lemma maximizer_pos {m : ℕ} {lam A : ℝ} (hlam : 0 < lam) (hA : 0 < A)
    {u π : Fin m → ℝ} (hπ : π ∈ simplex m)
    (hmax : ∀ ν ∈ simplex m, conjObj lam A u ν ≤ conjObj lam A u π) :
    ∀ i : Fin m, 0 < π i := by
  intro i
  by_contra hle; push Not at hle
  have hpi0 : π i = 0 := le_antisymm hle (hπ.1 i)
  -- Since `∑ π = 1`, some coordinate `j` has `π j > 0`
  have hex_j : ∃ j : Fin m, 0 < π j := by
    by_contra hall; push Not at hall
    have hsum0 : ∑ k : Fin m, π k ≤ 0 := Finset.sum_nonpos fun k _ => hall k
    linarith [hπ.2]
  obtain ⟨j, hpj⟩ := hex_j
  have hij : i ≠ j := fun h => by subst h; linarith
  -- Choose `h ∈ (0, π j)` small enough that `-lam⁻¹ * log h` dominates everything
  let C : ℝ := u j - u i - lam⁻¹ * Real.log (π j) + A * π j
  let h : ℝ := min (π j / 2) (Real.exp (-(lam * (max C 0 + 1))))
  have hh_pos : 0 < h := lt_min (half_pos hpj) (Real.exp_pos _)
  have hh_le_pj : h ≤ π j := le_trans (min_le_left _ _) (by linarith)
  have hmem : perturb2 π i j h ∈ simplex m :=
    perturb2_mem_simplex hπ hij (by linarith) hh_le_pj
  have hdiff := conjObj_perturb2_sub lam A u π hij h
  have hle0 : conjObj lam A u (perturb2 π i j h) - conjObj lam A u π ≤ 0 :=
    sub_nonpos.2 (hmax _ hmem)
  -- Bound `(π j - h) log (π j - h) - π j log (π j) ≤ -h log (π j)` via monotonicity of `log`
  have hpjh_pos : 0 < π j - h := by
    linarith [min_le_left (π j / 2) (Real.exp (-(lam * (max C 0 + 1))))]
  have hlog_mono : Real.log (π j - h) ≤ Real.log (π j) := Real.log_le_log hpjh_pos (by linarith)
  have hj_ent : (π j - h) * Real.log (π j - h) - π j * Real.log (π j) ≤ -h * Real.log (π j) := by
    have := mul_le_mul_of_nonneg_left hlog_mono (le_of_lt hpjh_pos)
    linarith
  have hlog_h : Real.log h ≤ -(lam * (max C 0 + 1)) := by
    calc Real.log h ≤ Real.log (Real.exp (-(lam * (max C 0 + 1)))) :=
          Real.log_le_log hh_pos (min_le_right _ _)
      _ = -(lam * (max C 0 + 1)) := Real.log_exp _
  have hinv_lam : 0 < lam⁻¹ := inv_pos.2 hlam
  have h1 : lam⁻¹ * (h * Real.log h) ≤ -(h * (max C 0 + 1)) := by
    have := mul_le_mul_of_nonneg_left hlog_h (le_of_lt (mul_pos hinv_lam hh_pos))
    have hcancel : lam⁻¹ * h * -(lam * (max C 0 + 1)) = -(h * (max C 0 + 1)) := by
      field_simp [ne_of_gt hlam]
    linarith
  have hquad : (A / 2) * (2 * h ^ 2 + 2 * h * (0 - π j)) ≤ h * (A * π j) := by
    nlinarith [mul_le_mul_of_nonneg_left hh_le_pj (le_of_lt hh_pos)]
  have hge_C : C ≤ max C 0 := le_max_left C 0
  rw [hpi0, zero_add, zero_mul, sub_zero] at hdiff
  have hent_bound : lam⁻¹ * (h * Real.log h + ((π j - h) * Real.log (π j -
      h) - π j * Real.log (π j))) ≤
      -(h * (max C 0 + 1)) - h * (lam⁻¹ * Real.log (π j)) := by
    have := mul_le_mul_of_nonneg_left hj_ent (le_of_lt hinv_lam)
    linarith
  -- Now `hdiff` gives `conjObj (perturb2) - conjObj π ≥ h * (max C 0 + 1 - C) ≥ h > 0`,
  have hC_def : C = u j - u i - lam⁻¹ * Real.log (π j) + A * π j := rfl
  nlinarith

/-- **1D KKT Stationarity:** At any maximizer `π*`, `u_i - λ⁻¹ (ln π*_i + 1) - A π*_i`
takes a common value across all coordinates `i : Fin m`. -/
lemma maximizer_kkt {m : ℕ} {lam A : ℝ} (hlam : 0 < lam) (hA : 0 < A)
    {u π : Fin m → ℝ} (hπ : π ∈ simplex m)
    (hmax : ∀ ν ∈ simplex m, conjObj lam A u ν ≤ conjObj lam A u π) :
    ∀ i j : Fin m,
      u i - lam⁻¹ * (Real.log (π i) + 1) - A * π i =
      u j - lam⁻¹ * (Real.log (π j) + 1) - A * π j := by
  intro i j
  by_cases hij : i = j
  · subst hij; rfl
  have hpi : 0 < π i := maximizer_pos hlam hA hπ hmax i
  have hpj : 0 < π j := maximizer_pos hlam hA hπ hmax j
  let φ : ℝ → ℝ := fun t =>
    t * (u i - u j)
    - lam⁻¹ * (((π i + t) * Real.log (π i + t) - π i * Real.log (π i)) +
               ((π j - t) * Real.log (π j - t) - π j * Real.log (π j)))
    - (A / 2) * (2 * t ^ 2 + 2 * t * (π i - π j))
  have hloc : IsLocalMax φ 0 := by
    rw [IsLocalMax, IsMaxFilter, Filter.Eventually, Metric.mem_nhds_iff]
    refine ⟨min (π i) (π j), lt_min hpi hpj, fun t ht => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at ht
    have ht1 : -π i ≤ t := by linarith [min_le_left (π i) (π j)]
    have ht2 : t ≤ π j := by linarith [min_le_right (π i) (π j)]
    have hmem := perturb2_mem_simplex hπ hij ht1 ht2
    have hle : conjObj lam A u (perturb2 π i j t) - conjObj lam A u π ≤ 0 :=
      sub_nonpos.2 (hmax _ hmem)
    have hphi0 : φ 0 = 0 := by simp [φ]
    change φ t ≤ φ 0
    rw [hphi0, show φ t = conjObj lam A u (perturb2 π i j t) - conjObj lam A u π from
      (conjObj_perturb2_sub lam A u π hij t).symm]
    exact hle
  -- Compute `HasDerivAt φ d 0`
  have hd_add : HasDerivAt (fun t : ℝ => π i + t) 1 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (π i)).fun_add (hasDerivAt_id' 0)
  have hd_sub : HasDerivAt (fun t : ℝ => π j - t) (-1) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (π j)).fun_sub (hasDerivAt_id' 0)
  have hd_ent_i : HasDerivAt (fun t : ℝ => (π i + t) * Real.log (π i + t) - π i * Real.log (π i))
      (1 * Real.log (π i) + π i * ((π i)⁻¹ * 1)) 0 := by
    have hlog := (Real.hasDerivAt_log (by simpa using ne_of_gt hpi)).comp 0 hd_add
    have hmul := hd_add.fun_mul hlog
    simpa using hmul.sub_const (π i * Real.log (π i))
  have hd_ent_j : HasDerivAt (fun t : ℝ => (π j - t) * Real.log (π j - t) - π j * Real.log (π j))
      ((-1) * Real.log (π j) + π j * ((π j)⁻¹ * (-1))) 0 := by
    have hlog := (Real.hasDerivAt_log (by simpa using ne_of_gt hpj)).comp 0 hd_sub
    have hmul := hd_sub.fun_mul hlog
    simpa using hmul.sub_const (π j * Real.log (π j))
  have hd_lin : HasDerivAt (fun t : ℝ => t * (u i - u j)) (u i - u j) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (u i - u j)
  have hd_quad : HasDerivAt (fun t : ℝ => (A / 2) * (2 * t ^ 2 + 2 * t * (π i - π j)))
      (A * (π i - π j)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => 2 * t ^ 2) (2 * (2 * (0 : ℝ) ^ 1)) 0 :=
      (hasDerivAt_pow 2 (0 : ℝ)).const_mul 2
    have h2 : HasDerivAt (fun t : ℝ => 2 * t * (π i - π j)) (2 * (π i - π j)) 0 := by
      have := ((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const (π i - π j)
      exact this.congr_deriv (by ring)
    exact (h1.fun_add h2).const_mul (A / 2) |>.congr_deriv (by ring)
  have hd_phi : HasDerivAt φ
      ((u i - u j) - lam⁻¹ * ((Real.log (π i) + 1) -
          (Real.log (π j) + 1)) - A * (π i - π j)) 0 := by
    have hsum := hd_ent_i.fun_add hd_ent_j
    have hterm := (hd_lin.fun_sub (hsum.const_mul lam⁻¹)).fun_sub hd_quad
    refine hterm.congr_deriv ?_
    have hi1 : π i * ((π i)⁻¹ * 1) = 1 := by field_simp [ne_of_gt hpi]
    have hj1 : π j * ((π j)⁻¹ * (-1)) = -1 := by field_simp [ne_of_gt hpj]
    rw [hi1, hj1]; ring
  have hzero := hloc.hasDerivAt_eq_zero hd_phi
  linarith

/-- Scalar Bregman KL divergence `d(v, w) = v ln(v / w) - v + w`. -/
noncomputable def klScalar (v w : ℝ) : ℝ := v * Real.log (v / w) - v + w

lemma klScalar_nonneg {v w : ℝ} (hv : 0 ≤ v) (hw : 0 < w) : 0 ≤ klScalar v w := by
  unfold klScalar
  rcases eq_or_lt_of_le hv with rfl | hvpos
  · simp [le_of_lt hw]
  · have h := Real.log_le_sub_one_of_pos (div_pos hw hvpos)
    have hlog : Real.log (w / v) = -Real.log (v / w) := by
      rw [← Real.log_inv, inv_div]
    rw [hlog] at h
    have hmul := mul_le_mul_of_nonneg_left h (le_of_lt hvpos)
    have hcancel : v * (w / v - 1) = w - v := by field_simp [ne_of_gt hvpos]
    linarith

/-- Scalar entropic Fenchel bound: for `lam > 0, v ≥ 0, w > 0`,
`v * r - lam⁻¹ * d(v, w) ≤ (w / lam) * (exp (lam * r) - 1)`. -/
lemma fenchel_klScalar {lam r v w : ℝ} (hlam : 0 < lam) (hv : 0 ≤ v) (hw : 0 < w) :
    v * r - lam⁻¹ * klScalar v w ≤ (w / lam) * (Real.exp (lam * r) - 1) := by
  unfold klScalar
  rcases eq_or_lt_of_le hv with rfl | hvpos
  · simp only [zero_mul, zero_div, Real.log_zero, sub_zero, zero_add]
    have hexp : 0 < Real.exp (lam * r) := Real.exp_pos _
    have : w / lam * (Real.exp (lam * r) - 1) + lam⁻¹ * w = (w / lam) * Real.exp (lam * r) := by
      rw [div_eq_mul_inv]; ring
    have hpos : 0 < (w / lam) * Real.exp (lam * r) := by positivity
    linarith
  · have harg : 0 < w * Real.exp (lam * r) / v := by positivity
    have h := Real.log_le_sub_one_of_pos harg
    rw [Real.log_div (ne_of_gt (mul_pos hw (Real.exp_pos _))) (ne_of_gt hvpos),
        Real.log_mul (ne_of_gt hw) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at h
    have hmul := mul_le_mul_of_nonneg_left h (le_of_lt (div_pos hvpos hlam))
    have hlog_div : Real.log (v / w) = Real.log v - Real.log w :=
      Real.log_div (ne_of_gt hvpos) (ne_of_gt hw)
    rw [hlog_div]
    have hcancel : v / lam * (w * Real.exp (lam * r) / v - 1) =
        (w / lam) * Real.exp (lam * r) - v / lam := by
      field_simp [ne_of_gt hvpos, ne_of_gt hlam]
    have hlhs : v / lam * (Real.log w + lam * r - Real.log v) =
        v * r - lam⁻¹ * (v * (Real.log v - Real.log w)) := by
      field_simp [ne_of_gt hlam]; ring
    rw [hcancel, hlhs] at hmul
    have hrhs_eq : (w / lam) * (Real.exp (lam * r) - 1) =
        (w / lam) * Real.exp (lam * r) - lam⁻¹ * w := by
      rw [div_eq_mul_inv]; ring
    rw [hrhs_eq]
    have hvlam : lam⁻¹ * v = v / lam := by rw [div_eq_mul_inv, mul_comm]
    linarith

/-- Exact Bregman expansion of `conjObj lam A (u + v) ν - conjK lam A u`. -/
lemma bregman_conjObj_eq {m : ℕ} (hm : 0 < m) {lam A : ℝ} (hlam : 0 < lam) (hA : 0 < A)
    {u π : Fin m → ℝ} (hπ : π ∈ simplex m)
    (hmax : ∀ ν ∈ simplex m, conjObj lam A u ν ≤ conjObj lam A u π)
    {ν : Fin m → ℝ} (hν : ν ∈ simplex m) (v : Fin m → ℝ) :
    conjObj lam A (fun i => u i + v i) ν - conjObj lam A u π =
      (∑ i : Fin m, ν i * v i)
      - lam⁻¹ * (∑ i : Fin m, klScalar (ν i) (π i))
      - (A / 2) * (∑ i : Fin m, (ν i - π i) ^ 2) := by
  have hpi_pos : ∀ i, 0 < π i := maximizer_pos hlam hA hπ hmax
  have hkkt := maximizer_kkt hlam hA hπ hmax
  let i0 : Fin m := ⟨0, hm⟩
  let c : ℝ := u i0 - lam⁻¹ * (Real.log (π i0) + 1) - A * π i0
  have hu_eq : ∀ i : Fin m, u i = c + lam⁻¹ * (Real.log (π i) + 1) + A * π i := fun i => by
    have := hkkt i i0; dsimp [c]; linarith
  -- Sum `(ν i - π i) * u i` using `∑ (ν i - π i) = 0`
  have hdiff_u : (∑ i : Fin m, ν i * u i) - (∑ i : Fin m, π i * u i) =
      lam⁻¹ * (∑ i : Fin m, (ν i - π i) * (Real.log (π i) + 1)) +
      A * (∑ i : Fin m, (ν i - π i) * π i) := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin m, ν i * u i - π i * u i =
        c * (ν i - π i) + lam⁻¹ * ((ν i - π i) * (Real.log (π i) + 1)) +
        A * ((ν i - π i) * π i) := fun i => by rw [hu_eq i]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hzero : ∑ i : Fin m, (ν i - π i) = 0 := by
      rw [Finset.sum_sub_distrib, hν.2, hπ.2, sub_self]
    rw [hzero, mul_zero, zero_add]
  have hterm_ent : ∀ i : Fin m,
      (ν i * Real.log (ν i) - π i * Real.log (π i)) - (ν i - π i) * (Real.log (π i) + 1) =
      klScalar (ν i) (π i) := by
    intro i
    unfold klScalar
    rcases eq_or_lt_of_le (hν.1 i) with h0 | hpos
    · rw [← h0]; simp; ring
    · rw [Real.log_div (ne_of_gt hpos) (ne_of_gt (hpi_pos i))]; ring
  have hsum_ent : (∑ i : Fin m, ν i * Real.log (ν i)) - (∑ i : Fin m, π i * Real.log (π i)) -
      (∑ i : Fin m, (ν i - π i) * (Real.log (π i) + 1)) = ∑ i : Fin m, klScalar (ν i) (π i) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => hterm_ent i
  have hsum_sq : (∑ i : Fin m, (ν i) ^ 2) - (∑ i : Fin m, (π i) ^ 2) -
      2 * (∑ i : Fin m, (ν i - π i) * π i) = ∑ i : Fin m, (ν i - π i) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsplit_v : ∑ i : Fin m, ν i * (u i + v i) = (∑ i : Fin m, ν i *
      u i) + ∑ i : Fin m, ν i * v i := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  have h2 := congrArg (fun x => lam⁻¹ * x) hsum_ent
  have h3 := congrArg (fun x => (A / 2) * x) hsum_sq
  unfold conjObj regJ
  rw [hsplit_v]
  linarith [hdiff_u, h2, h3]

/-- **`(1/A)`-Smoothness of `conjK`**: for every maximizer `π` of `K(u)` and every `v`,
`K(u + v) - K(u) ≤ π · v + (1 / (2 A)) ∑ v_i²`. -/
lemma conjK_smooth {m : ℕ} (hm : 0 < m) {lam A : ℝ} (hlam : 0 < lam) (hA : 0 < A)
    {u π : Fin m → ℝ} (hπ : π ∈ simplex m)
    (heq : conjObj lam A u π = conjK lam A u)
    (hmax : ∀ ν ∈ simplex m, conjObj lam A u ν ≤ conjObj lam A u π)
    (v : Fin m → ℝ) :
    conjK lam A (fun i => u i + v i) - conjK lam A u ≤
      (∑ i : Fin m, π i * v i) + (1 / (2 * A)) * ∑ i : Fin m, (v i) ^ 2 := by
  obtain ⟨ν, hν, hν_eq, _⟩ := exists_maximizer_conjK hm lam A (fun i => u i + v i)
  rw [← hν_eq, ← heq, bregman_conjObj_eq hm hlam hA hπ hmax hν v]
  have hpi_pos : ∀ i, 0 < π i := maximizer_pos hlam hA hπ hmax
  have hkl_nn : 0 ≤ lam⁻¹ * ∑ i : Fin m, klScalar (ν i) (π i) :=
    mul_nonneg (le_of_lt (inv_pos.2 hlam))
      (Finset.sum_nonneg fun i _ => klScalar_nonneg (hν.1 i) (hpi_pos i))
  have hquad : (∑ i : Fin m, ν i * v i) - (A / 2) * (∑ i : Fin m, (ν i - π i) ^ 2) ≤
      (∑ i : Fin m, π i * v i) + (1 / (2 * A)) * ∑ i : Fin m, (v i) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hsq : 0 ≤ (A * (ν i - π i) - v i) ^ 2 / (2 * A) := by positivity
    have hid : (π i * v i + 1 / (2 * A) * (v i) ^ 2) - (ν i * v i - A / 2 * (ν i - π i) ^ 2) =
        (A * (ν i - π i) - v i) ^ 2 / (2 * A) := by
      field_simp [ne_of_gt hA]; ring
    linarith
  linarith

/-- **Step 2 of Lemma 5 (Equation (10)):** Split Bregman upper bound into heavy
coordinates `H` (quadratic completion) and light coordinates `B = Hᶜ` (exact log-MGF). -/
lemma conjK_step_split {m : ℕ} (hm : 0 < m) {lam A : ℝ} (hlam : 0 < lam) (hA : 0 < A)
    {u π : Fin m → ℝ} (hπ : π ∈ simplex m)
    (heq : conjObj lam A u π = conjK lam A u)
    (hmax : ∀ ν ∈ simplex m, conjObj lam A u ν ≤ conjObj lam A u π)
    (H : Finset (Fin m)) (s : Fin m → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (b : ℝ) (hb : b = 1 ∨ b = -1) :
    let B := Hᶜ
    let D := ∑ i ∈ H, π i * s i
    let T := ∑ i ∈ B, π i
    let z := ∑ i ∈ B, π i * s i
    conjK lam A (fun i => u i + b * s i) - conjK lam A u ≤
      b * D + (if T = 0 then 0 else
        (T / lam) * Real.log (Real.cosh lam + b * (z / T) * Real.sinh lam)) +
      (2 * (H.card : ℝ)) / A := by
  intro B D T z
  have hpi_pos : ∀ i, 0 < π i := maximizer_pos hlam hA hπ hmax
  -- Helper: for any `h ∈ [-1, 1]`, we get the decoupled bound
  have hbound_h : ∀ h : ℝ, -1 ≤ h → h ≤ 1 →
      conjK lam A (fun i => u i + b * s i) - conjK lam A u ≤
        b * D + T * h +
        lam⁻¹ * (Real.exp (-lam * h) * (∑ i ∈ B, π i * Real.exp (lam * (b * s i))) - T) +
        (2 * (H.card : ℝ)) / A := by
    intro h hh1 hh2
    obtain ⟨ν, hν, hν_eq, _⟩ := exists_maximizer_conjK hm lam A (fun i => u i + b * s i)
    rw [← hν_eq, ← heq, bregman_conjObj_eq hm hlam hA hπ hmax hν (fun i => b * s i)]
    let r : Fin m → ℝ := fun i => b * s i - h
    have hsplit_lin : ∑ i : Fin m, ν i * (b * s i) = h + ∑ i : Fin m, ν i * r i := by
      have : ∑ i : Fin m, ν i * (b * s i) = (∑ i : Fin m, ν i * h) + ∑ i : Fin m, ν i * r i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by dsimp [r]; ring
      rw [this, ← Finset.sum_mul, hν.2, one_mul]
    rw [hsplit_lin]
    -- Split sums into `H` and `B = Hᶜ`
    have hpart : ∀ f : Fin m → ℝ, (∑ i : Fin m, f i) = (∑ i ∈ H, f i) + ∑ i ∈ B, f i := fun f =>
      (Finset.sum_add_sum_compl H f).symm
    rw [hpart (fun i => ν i * r i), hpart (fun i => klScalar (ν i) (π i)),
        hpart (fun i => (ν i - π i) ^ 2)]
    -- Drop nonneg KL on `H` and nonneg quadratic on `B`
    have hklH : 0 ≤ lam⁻¹ * ∑ i ∈ H, klScalar (ν i) (π i) :=
      mul_nonneg (le_of_lt (inv_pos.2 hlam))
        (Finset.sum_nonneg fun i _ => klScalar_nonneg (hν.1 i) (hpi_pos i))
    have hsqB : 0 ≤ (A / 2) * ∑ i ∈ B, (ν i - π i) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _)
    -- Bound on `H` via completing square with `(r i)^2 ≤ 4`
    have hH_bound : (∑ i ∈ H, ν i * r i) - (A / 2) * (∑ i ∈ H, (ν i - π i) ^ 2) ≤
        (∑ i ∈ H, π i * r i) + (2 * (H.card : ℝ)) / A := by
      have hcard_eq : (2 * (H.card : ℝ)) / A = ∑ _i ∈ H, (2 / A) := by
        simp [mul_div_assoc, mul_comm]
      rw [hcard_eq, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hr2 : (r i) ^ 2 ≤ 4 := by
        dsimp [r]
        have hbs : b * s i = 1 ∨ b * s i = -1 := by
          rcases hb with rfl | rfl <;> rcases hs i with hsi | hsi <;> simp [hsi]
        rcases hbs with h1 | h1 <;> rw [h1] <;> nlinarith
      have hcomp : ν i * r i - A / 2 * (ν i - π i) ^ 2 ≤ π i * r i + (r i) ^ 2 / (2 * A) := by
        have hsq : 0 ≤ (A * (ν i - π i) - r i) ^ 2 / (2 * A) := by positivity
        have hid : (π i * r i + (r i) ^ 2 / (2 * A)) - (ν i * r i - A / 2 * (ν i - π i) ^ 2) =
            (A * (ν i - π i) - r i) ^ 2 / (2 * A) := by
          field_simp [ne_of_gt hA]; ring
        linarith
      have h2A : (r i) ^ 2 / (2 * A) ≤ 2 / A := by
        rw [div_le_div_iff₀ (by positivity) hA]; nlinarith
      linarith
    -- Bound on `B` via `fenchel_klScalar`
    have hB_bound : (∑ i ∈ B, ν i * r i) - lam⁻¹ * (∑ i ∈ B, klScalar (ν i) (π i)) ≤
        lam⁻¹ * (Real.exp (-lam * h) * (∑ i ∈ B, π i * Real.exp (lam * (b * s i))) - T) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hsum_le : ∑ i ∈ B, (ν i * r i - lam⁻¹ * klScalar (ν i) (π i)) ≤
          ∑ i ∈ B, (π i / lam) * (Real.exp (lam * r i) - 1) :=
        Finset.sum_le_sum fun i _ => fenchel_klScalar hlam (hν.1 i) (hpi_pos i)
      refine le_trans hsum_le (le_of_eq ?_)
      have hexp_split : ∀ i ∈ B,
          (π i / lam) * (Real.exp (lam * r i) - 1) =
          lam⁻¹ * (Real.exp (-lam * h) * (π i * Real.exp (lam * (b * s i))) - π i) := by
        intro i _
        have harg : Real.exp (lam * r i) = Real.exp (-lam * h) * Real.exp (lam * (b * s i)) := by
          rw [← Real.exp_add]; congr 1; dsimp [r]; ring
        rw [harg, div_eq_mul_inv]; ring
      rw [Finset.sum_congr rfl hexp_split, ← Finset.mul_sum, Finset.sum_sub_distrib,
          ← Finset.mul_sum]
    -- Simplify `h + ∑_{i ∈ H} π i * r i = b * D + T * h`
    have hH_simp : h + ∑ i ∈ H, π i * r i = b * D + T * h := by
      have hsum_H : ∑ i ∈ H, π i = 1 - T := by
        have htot := Finset.sum_add_sum_compl H π
        rw [hπ.2] at htot; linarith
      have hexp : ∑ i ∈ H, π i * r i = b * D - (∑ i ∈ H, π i) * h := by
        dsimp [r, D]
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hexp, hsum_H]; ring
    linarith [hH_bound, hB_bound, hH_simp, hklH, hsqB]
  -- Choose `h`
  by_cases hT0 : T = 0
  · rw [ite_eq_left hT0, add_zero]
    have h0 := hbound_h 0 (by norm_num) (by norm_num)
    -- If `T = 0`, `B` is empty because every `π i > 0`
    have hB_empty : B = ∅ := by
      by_contra hne
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hne
      have hpos : 0 < T := lt_of_lt_of_le (hpi_pos i)
        (Finset.single_le_sum (fun j _ => le_of_lt (hpi_pos j)) hi)
      linarith
    simp [hT0, hB_empty] at h0
    linarith [h0]
  · rw [ite_eq_right hT0]
    have hTpos : 0 < T :=
        lt_of_le_of_ne (Finset.sum_nonneg fun i _ => le_of_lt (hpi_pos i)) (Ne.symm hT0)
    -- Identity: `∑_{i ∈ B} π i * exp(lam * b * s i) = T * (cosh lam + b * (z / T) * sinh lam)`
    have hmgf_eq : ∑ i ∈ B, π i * Real.exp (lam * (b * s i)) =
        T * (Real.cosh lam + b * (z / T) * Real.sinh lam) := by
      have hexp_pm : ∀ i ∈ B, Real.exp (lam * (b * s i)) = Real.cosh lam +
          b * s i * Real.sinh lam := by
        intro i _
        have hbs : b * s i = 1 ∨ b * s i = -1 := by
          rcases hb with rfl | rfl <;> rcases hs i with hsi | hsi <;> simp [hsi]
        rcases hbs with h1 | h1
        · rw [h1, mul_one, one_mul, Real.cosh_eq, Real.sinh_eq]; ring
        · rw [h1, mul_neg_one, neg_one_mul, Real.cosh_eq, Real.sinh_eq]; ring
      rw [Finset.sum_congr rfl fun i hi => by rw [hexp_pm i hi]]
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      have hz_eq : ∑ i ∈ B, π i * (b * s i * Real.sinh lam) = b * z * Real.sinh lam := by
        dsimp [z]
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hz_eq]
      field_simp [ne_of_gt hTpos]
      ring
    -- Show `e^(-lam) ≤ MGF / T ≤ e^lam`, so `h ∈ [-1, 1]`
    have hmgf_lb : T * Real.exp (-lam) ≤ ∑ i ∈ B, π i * Real.exp (lam * (b * s i)) := by
      dsimp [T]; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 ?_) (le_of_lt (hpi_pos i))
      rcases hb with rfl | rfl <;> rcases hs i with hsi | hsi <;> rw [hsi] <;> linarith
    have hmgf_ub : ∑ i ∈ B, π i * Real.exp (lam * (b * s i)) ≤ T * Real.exp lam := by
      dsimp [T]; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 ?_) (le_of_lt (hpi_pos i))
      rcases hb with rfl | rfl <;> rcases hs i with hsi | hsi <;> rw [hsi] <;> linarith
    have harg_pos : 0 < Real.cosh lam + b * (z / T) * Real.sinh lam := by
      have : 0 < T * (Real.cosh lam + b * (z / T) * Real.sinh lam) := by
        rw [← hmgf_eq]; exact lt_of_lt_of_le (mul_pos hTpos (Real.exp_pos _)) hmgf_lb
      exact pos_of_mul_pos_right this (le_of_lt hTpos)
    let h := lam⁻¹ * Real.log (Real.cosh lam + b * (z / T) * Real.sinh lam)
    have hh1 : -1 ≤ h := by
      have h1 : Real.exp (-lam) ≤ Real.cosh lam + b * (z / T) * Real.sinh lam := by
        rw [hmgf_eq] at hmgf_lb; exact le_of_mul_le_mul_left hmgf_lb hTpos
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rw [Real.log_exp] at h2
      dsimp [h]
      have := mul_le_mul_of_nonneg_left h2 (le_of_lt (inv_pos.2 hlam))
      rw [mul_neg, inv_mul_cancel₀ (ne_of_gt hlam)] at this
      exact this
    have hh2 : h ≤ 1 := by
      have h1 : Real.cosh lam + b * (z / T) * Real.sinh lam ≤ Real.exp lam := by
        rw [hmgf_eq] at hmgf_ub; exact le_of_mul_le_mul_left hmgf_ub hTpos
      have h2 := Real.log_le_log harg_pos h1
      rw [Real.log_exp] at h2
      dsimp [h]
      have := mul_le_mul_of_nonneg_left h2 (le_of_lt (inv_pos.2 hlam))
      rw [inv_mul_cancel₀ (ne_of_gt hlam)] at this
      exact this
    have hkill : Real.exp (-lam * h) * (∑ i ∈ B, π i * Real.exp (lam * (b * s i))) - T = 0 := by
      rw [hmgf_eq]
      have hexp_h : Real.exp (-lam * h) = (Real.cosh lam + b * (z / T) * Real.sinh lam)⁻¹ := by
        have harg : -lam * h = -Real.log (Real.cosh lam + b * (z / T) * Real.sinh lam) := by
          dsimp [h]; field_simp [ne_of_gt hlam]
        rw [harg, Real.exp_neg, Real.exp_log harg_pos]
      rw [hexp_h, mul_comm T, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt harg_pos), one_mul, sub_self]
    have hmain := hbound_h h hh1 hh2
    rw [hkill, mul_zero, add_zero] at hmain
    have hTh : T * h = (T / lam) * Real.log (Real.cosh lam + b * (z / T) * Real.sinh lam) := by
      dsimp [h]; rw [div_eq_mul_inv]; ring
    rwa [hTh] at hmain

/-! ### 3. Order-Statistic Potential `F(y)` and Infimal Convolution `V(x)` -/

/-- Non-convex order-statistic potential `F(y) = (1/3) y_{[1]} + (2/3) y_{[2]}`. -/
noncomputable def orderPot {m : ℕ} (hm : 2 ≤ m) (y : Fin m → ℝ) : ℝ :=
  (1 / 3) * sortedDesc y ⟨0, by omega⟩ + (2 / 3) * sortedDesc y ⟨1, by omega⟩

/-- Hybrid smoothed potential `V(x) = inf_y (F(y) + K(x - y))`. -/
noncomputable def hybridPot {m : ℕ} (hm : 2 ≤ m) (lam A : ℝ) (x : Fin m → ℝ) : ℝ :=
  sInf (Set.range fun y : Fin m → ℝ => orderPot hm y + conjK lam A (fun i => x i - y i))

lemma antitone_le_of_perm_le {m : ℕ} {a b : Fin m → ℝ}
    (ha : Antitone a) (hb : Antitone b) (π : Equiv.Perm (Fin m))
    (hle : ∀ j, a j ≤ b (π j)) :
    ∀ k : Fin m, a k ≤ b k := by
  intro k
  let S : Finset (Fin m) := Finset.univ.filter fun j => j.1 ≤ k.1
  have hcardS : S.card = k.1 + 1 := by
    let e : Fin (k.1 + 1) ↪ Fin m :=
      ⟨fun i => ⟨i.1, by omega⟩, fun i j h => Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)⟩
    have hS : S = Finset.univ.map e := by
      ext j
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
      constructor
      · intro hjk; exact ⟨⟨j.1, by omega⟩, rfl⟩
      · rintro ⟨i, rfl⟩; exact Nat.lt_succ_iff.mp i.2
    rw [hS, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hex : ∃ j ∈ S, k.1 ≤ (π j).1 := by
    by_contra hall; push Not at hall
    let T : Finset (Fin m) := Finset.univ.filter fun i => i.1 < k.1
    have hsub : S.image π ⊆ T := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall j hj⟩
    have hcardT : T.card = k.1 := by
      let e : Fin k.1 ↪ Fin m :=
        ⟨fun i => ⟨i.1, by omega⟩, fun i j h => Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)⟩
      have hT : T = Finset.univ.map e := by
        ext j
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
        constructor
        · intro hjk; exact ⟨⟨j.1, hjk⟩, rfl⟩
        · rintro ⟨i, rfl⟩; exact i.2
      rw [hT, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hle_card := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective S π.injective, hcardS, hcardT] at hle_card
    omega
  obtain ⟨j, hjS, hkj⟩ := hex
  have hjk : j ≤ k := (Finset.mem_filter.mp hjS).2
  calc a k ≤ a j := ha hjk
    _ ≤ b (π j) := hle j
    _ ≤ b k := hb hkj

lemma sortedDesc_mono {m : ℕ} {y z : Fin m → ℝ} (hyz : ∀ i, y i ≤ z i) (k : Fin m) :
    sortedDesc y k ≤ sortedDesc z k := by
  refine antitone_le_of_perm_le (sortedDesc_antitone y) (sortedDesc_antitone z)
    ((descPerm y).trans (descPerm z).symm) (fun j => ?_) k
  simpa [sortedDesc] using hyz (descPerm y j)

lemma sortedDesc_add_const {m : ℕ} (y : Fin m → ℝ) (c : ℝ) (k : Fin m) :
    sortedDesc (fun i => y i + c) k = sortedDesc y k + c := by
  have hanti_add : Antitone (fun j : Fin m => sortedDesc y j + c) :=
    fun _ _ hab => by linarith [sortedDesc_antitone y hab]
  refine le_antisymm ?_ ?_
  · refine antitone_le_of_perm_le (sortedDesc_antitone (fun i => y i + c)) hanti_add
      ((descPerm (fun i => y i + c)).trans (descPerm y).symm) (fun j => ?_) k
    simp [sortedDesc]
  · refine antitone_le_of_perm_le hanti_add (sortedDesc_antitone (fun i => y i + c))
      ((descPerm y).trans (descPerm (fun i => y i + c)).symm) (fun j => ?_) k
    simp [sortedDesc]

lemma continuous_sortedDesc {m : ℕ} (k : Fin m) :
    Continuous (fun y : Fin m → ℝ => sortedDesc y k) := by
  rw [Metric.continuous_iff]
  intro y ε hε
  refine ⟨ε, hε, fun z hz => ?_⟩
  rw [Real.dist_eq]
  -- Each order statistic changes by at most the distance in the sup norm.
  let δ := dist z y
  have hδ : δ < ε := hz
  have h1' : sortedDesc z k ≤ sortedDesc y k + δ := by
    rw [← sortedDesc_add_const]
    refine sortedDesc_mono (fun i => ?_) k
    have hle := dist_le_pi_dist z y i
    rw [Real.dist_eq] at hle
    linarith [(abs_le.mp hle).2]
  have h2' : sortedDesc y k ≤ sortedDesc z k + δ := by
    rw [← sortedDesc_add_const]
    refine sortedDesc_mono (fun i => ?_) k
    have hle := dist_le_pi_dist z y i
    rw [Real.dist_eq] at hle
    linarith [(abs_le.mp hle).1]
  rw [abs_lt]; constructor <;> linarith

lemma continuous_orderPot {m : ℕ} (hm : 2 ≤ m) : Continuous (orderPot hm) := by
  unfold orderPot
  exact (continuous_const.mul (continuous_sortedDesc ⟨0, by omega⟩)).add
    (continuous_const.mul (continuous_sortedDesc ⟨1, by omega⟩))

lemma orderPot_add_const {m : ℕ} (hm : 2 ≤ m) (y : Fin m → ℝ) (c : ℝ) :
    orderPot hm (fun i => y i + c) = orderPot hm y + c := by
  unfold orderPot
  rw [sortedDesc_add_const, sortedDesc_add_const]
  ring

/-- Lower bound on `conjK` when `u ≤ 0` and some coordinate is `0`. -/
lemma conjK_ge_neg_half_A {m : ℕ} (hm : 0 < m) (lam A : ℝ) {u : Fin m → ℝ}
    {i₀ : Fin m} (hi₀ : u i₀ = 0) :
    -(A / 2) ≤ conjK lam A u := by
  let e : Fin m → ℝ := fun i => if i = i₀ then 1 else 0
  have he_mem : e ∈ simplex m := by
    constructor
    · intro i; dsimp [e]; split_ifs <;> norm_num
    · simp [e]
  have he_val : conjObj lam A u e = -(A / 2) := by
    unfold conjObj regJ
    have h1 : ∑ i : Fin m, e i * u i = 0 := by
      simp [e, hi₀]
    have h2 : ∑ i : Fin m, e i * Real.log (e i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      dsimp [e]; split_ifs <;> simp
    have h3 : ∑ i : Fin m, (e i) ^ 2 = 1 := by
      have : ∀ i : Fin m, (e i) ^ 2 = if i = i₀ then (1 : ℝ) else 0 := fun i => by
        dsimp [e]; split_ifs <;> norm_num
      simp [this]
    rw [h1, h2, h3]; ring
  rw [← he_val]
  exact conjObj_le_conjK hm lam A u he_mem

/-- Existence of a global minimizer `y` attaining `hybridPot hm lam A x`. -/
lemma exists_minimizer_hybridPot {m : ℕ} (hm : 2 ≤ m) {lam A : ℝ} (_hlam : 0 < lam) (_hA : 0 < A)
    (x : Fin m → ℝ) :
    ∃ y : Fin m → ℝ,
      orderPot hm y + conjK lam A (fun i => x i - y i) = hybridPot hm lam A x ∧
      ∀ z : Fin m → ℝ, orderPot hm y + conjK lam A (fun i => x i - y i) ≤
        orderPot hm z + conjK lam A (fun i => x i - z i) := by
  have hm0 : 0 < m := by omega
  let obj : (Fin m → ℝ) → ℝ := fun y => orderPot hm y + conjK lam A (fun i => x i - y i)
  have hshift : ∀ y : Fin m → ℝ, ∀ c : ℝ, obj (fun i => y i + c) = obj y := by
    intro y c
    dsimp [obj]
    rw [orderPot_add_const hm y c]
    have hsub : (fun i => x i - (y i + c)) = (fun i => (x i - y i) + (-c)) := by ext i; ring
    rw [hsub, conjK_add_const hm0 lam A (-c)]
    ring
  -- Any `z` can be shifted to `z'` with `∀ i, x i ≤ z' i` and `∃ i₀, z' i₀ = x i₀`
  have hnorm : ∀ z : Fin m → ℝ, ∃ z' : Fin m → ℝ,
      obj z' = obj z ∧ (∀ i, x i ≤ z' i) ∧ (∃ i₀, z' i₀ = x i₀) := by
    intro z
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ (fun i => z i - x i) hne
    let c := -(z i₀ - x i₀)
    refine ⟨fun i => z i + c, hshift z c, fun i => ?_, i₀, ?_⟩
    · have := hi₀_min i (Finset.mem_univ i); dsimp [c]; linarith
    · dsimp [c]; ring
  -- Define compact box `Box = { y | ∀ i, x i ≤ y i ∧ y i ≤ M }` where `M` exceeds any better
  -- normalized point
  let xmin := sortedDesc x ⟨m - 1, by omega⟩
  have hxmin_le : ∀ i, xmin ≤ x i := fun i => by
    let k := (descPerm x).symm i
    have hk : k ≤ ⟨m - 1, by omega⟩ := by
      show k.1 ≤ m - 1; omega
    simpa [xmin, sortedDesc, k] using sortedDesc_antitone x hk
  let M : ℝ := max (sortedDesc x ⟨0, by omega⟩) (3 * (obj x + A / 2 - (2 / 3) * xmin))
  let Box : Set (Fin m → ℝ) := Set.pi Set.univ fun i => Set.Icc (x i) M
  have hBox_compact : IsCompact Box := isCompact_univ_pi fun _ => isCompact_Icc
  have hx_mem : x ∈ Box :=
      fun i _ => ⟨le_rfl, le_trans (sortedDesc_zero_ge hm0 x i) (le_max_left _ _)⟩
  have hcont : Continuous obj :=
    (continuous_orderPot hm).add ((continuous_conjK hm0 lam A).comp
      (continuous_pi fun i => continuous_const.sub (continuous_apply i)))
  obtain ⟨y, hy_mem, hy_min⟩ := hBox_compact.exists_isMinOn ⟨x, hx_mem⟩ hcont.continuousOn
  have hmin_all : ∀ z : Fin m → ℝ, obj y ≤ obj z := by
    intro z
    obtain ⟨z', hz'_eq, hz'_ge, i₀, hi₀⟩ := hnorm z
    rw [← hz'_eq]
    by_cases hz'_box : z' ∈ Box
    · exact hy_min hz'_box
    · -- If `z' ∉ Box`, some coordinate `j` has `z' j > M`, so `obj z' ≥ obj x ≥ obj y`
      have hex_j : ∃ j : Fin m, M < z' j := by
        by_contra hall; push Not at hall
        exact hz'_box fun i _ => ⟨hz'_ge i, hall i⟩
      obtain ⟨j, hj⟩ := hex_j
      have hK_ge : -(A / 2) ≤ conjK lam A (fun i => x i - z' i) :=
        conjK_ge_neg_half_A hm0 lam A (i₀ := i₀) (by linarith)
      have hz0 : M < sortedDesc z' ⟨0, by omega⟩ := lt_of_lt_of_le hj (sortedDesc_zero_ge hm0 z' j)
      have hz1 : xmin ≤ sortedDesc z' ⟨1, by omega⟩ := by
        calc xmin = sortedDesc (fun _ => xmin) ⟨1, by omega⟩ := by
              have : (fun _ : Fin m => xmin) = fun _ => (0 : ℝ) + xmin := by ext _; ring
              rw [this, sortedDesc_add_const]; simp [sortedDesc]
          _ ≤ sortedDesc z' ⟨1, by omega⟩ :=
              sortedDesc_mono (fun i => le_trans (hxmin_le i) (hz'_ge i)) _
      have hF_gt : obj x + A / 2 < orderPot hm z' := by
        unfold orderPot
        have hM_ge : 3 * (obj x + A / 2 - (2 / 3) * xmin) ≤ M := le_max_right _ _
        linarith
      have hy_le_x : obj y ≤ obj x := hy_min hx_mem
      dsimp [obj] at hF_gt ⊢
      linarith
  have heq : obj y = hybridPot hm lam A x := by
    unfold hybridPot
    refine le_antisymm ?_ ?_
    · refine le_csInf ⟨obj y, y, rfl⟩ ?_
      rintro v ⟨z, rfl⟩; exact hmin_all z
    · refine csInf_le ⟨obj y, ?_⟩ ⟨y, rfl⟩
      rintro v ⟨z, rfl⟩; exact hmin_all z
  exact ⟨y, heq, hmin_all⟩

lemma hybridPot_le {m : ℕ} (hm : 2 ≤ m) {lam A : ℝ} (hlam : 0 < lam) (hA : 0 < A)
    (x y : Fin m → ℝ) :
    hybridPot hm lam A x ≤ orderPot hm y + conjK lam A (fun i => x i - y i) := by
  obtain ⟨y0, heq, hmin⟩ := exists_minimizer_hybridPot hm hlam hA x
  rw [← heq]
  exact hmin y

/-! ### 4. Lemma 4: Initial Potential & Full Error-Sum Control (Equation (8)) -/

/-- **Lemma 4a:** `V(0) ≤ λ⁻¹ ln m`. -/
lemma hybridPot_zero_le {m : ℕ} (hm : 2 ≤ m) {lam A : ℝ} (hlam : 0 < lam) (hA : 0 < A) :
    hybridPot hm lam A (fun _ => 0) ≤ lam⁻¹ * Real.log (m : ℝ) := by
  have hm0 : 0 < m := by omega
  have hle := hybridPot_le hm hlam hA (fun _ => 0) (fun _ => 0)
  have hF0 : orderPot hm (fun _ => 0) = 0 := by
    unfold orderPot sortedDesc; simp
  rw [hF0, zero_add] at hle
  refine le_trans hle ?_
  obtain ⟨π, hπ, hπ_eq, _⟩ := exists_maximizer_conjK hm0 lam A (fun _ => (0 : ℝ) - 0)
  rw [← hπ_eq]
  unfold conjObj regJ
  have hlin0 : (∑ i : Fin m, π i * ((0 : ℝ) - 0)) = 0 := by simp
  have hsq_nn : 0 ≤ (A / 2) * ∑ i : Fin m, (π i) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  -- Entropy bound `-∑ π_i ln π_i ≤ ln m` via `klScalar (π i) (1 / m) ≥ 0`
  have hent_le : -(∑ i : Fin m, π i * Real.log (π i)) ≤ Real.log (m : ℝ) := by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm0
    have hkl : 0 ≤ ∑ i : Fin m, klScalar (π i) (1 / (m : ℝ)) :=
      Finset.sum_nonneg fun i _ => klScalar_nonneg (hπ.1 i) (by positivity)
    have hexp : ∑ i : Fin m, klScalar (π i) (1 / (m : ℝ)) =
        (∑ i : Fin m, π i * Real.log (π i)) + Real.log (m : ℝ) := by
      have hterm : ∀ i : Fin m,
          klScalar (π i) (1 / (m : ℝ)) = π i * Real.log (π i) + π i *
              Real.log (m : ℝ) - π i + 1 / (m : ℝ) := by
        intro i
        unfold klScalar
        rcases eq_or_lt_of_le (hπ.1 i) with h0 | hpos
        · rw [← h0]; simp
        · rw [Real.log_div (ne_of_gt hpos) (by positivity),
              Real.log_div one_ne_zero (ne_of_gt hm_pos), Real.log_one]; ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.sum_mul, hπ.2]
      have h1m : ∑ _i : Fin m, (1 / (m : ℝ)) = 1 := by
        simp [ne_of_gt hm_pos]
      rw [h1m]; ring
    linarith
  rw [hlin0, zero_sub]
  have hmul := mul_le_mul_of_nonneg_left hent_le (le_of_lt (inv_pos.2 hlam))
  linarith

/-- **Lemma 4b (Equation (8)):** For `a = κ / λ ≥ 1`, `V(x) + A/2` controls the
FULL sum of all `m - 1` non-maximum error-candidate likelihoods without losing a factor of `m`:
`∑_{k > 0} exp(κ * x_{[k]}) ≤ exp(κ * (V(x) + A / 2))`. -/
lemma sum_exp_tail_le_hybridPot {m : ℕ} (hm : 2 ≤ m) {lam κ A : ℝ}
    (hlam : 0 < lam) (hA : 0 < A) (ha : lam ≤ κ) (x : Fin m → ℝ) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin m => 0 < k.val),
      Real.exp (κ * sortedDesc x k) ≤
      Real.exp (κ * (hybridPot hm lam A x + A / 2)) := by
  have hm0 : 0 < m := by omega
  have hκ : 0 < κ := lt_of_lt_of_le hlam ha
  -- First prove `∑_{k > 0} exp(lam * x_{[k]}) ≤ exp(lam * (V(x) + A / 2))`
  have hlam_bound : ∑ k ∈ Finset.univ.filter (fun k : Fin m => 0 < k.val),
      Real.exp (lam * sortedDesc x k) ≤
      Real.exp (lam * (hybridPot hm lam A x + A / 2)) := by
    obtain ⟨y, hy_eq, _⟩ := exists_minimizer_hybridPot hm hlam hA x
    rw [← hy_eq]
    let j : Fin m := descPerm y ⟨0, by omega⟩
    let S : Finset (Fin m) := Finset.univ.erase j
    have hS_ne : S.Nonempty := by
      have hcard : S.card = m - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      exact Finset.card_pos.mp (by omega)
    let Z : ℝ := ∑ i ∈ S, Real.exp (lam * x i)
    have hZ_pos : 0 < Z := Finset.sum_pos (fun i _ => Real.exp_pos _) hS_ne
    -- Test Gibbs distribution `π*` supported on `S = univ \ {j}`
    let πs : Fin m → ℝ := fun i => if i ∈ S then Real.exp (lam * x i) / Z else 0
    have hπs_mem : πs ∈ simplex m := by
      constructor
      · intro i; dsimp [πs]; split_ifs
        · exact div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hZ_pos)
        · exact le_rfl
      · dsimp [πs]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            ← Finset.sum_div, div_self (ne_of_gt hZ_pos)]
    have hK_ge := conjObj_le_conjK hm0 lam A (fun i => x i - y i) hπs_mem
    -- On `i ∈ S` (`i ≠ j`), `y i ≤ sortedDesc y 1 ≤ orderPot hm y`
    have hy_le_F : ∀ i ∈ S, y i ≤ orderPot hm y := by
      intro i hi
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      let r := (descPerm y).symm i
      have hr0 : r ≠ ⟨0, by omega⟩ := fun h => hij (by
        have := congrArg (descPerm y) h; simpa [r, j] using this)
      have hr1 : (⟨1, by omega⟩ : Fin m) ≤ r := by
        show 1 ≤ r.1
        have : r.1 ≠ 0 := fun h => hr0 (Fin.ext h)
        omega
      have hy_le1 : y i ≤ sortedDesc y ⟨1, by omega⟩ := by
        simpa [sortedDesc, r] using sortedDesc_antitone y hr1
      have h1_le0 : sortedDesc y ⟨1, by omega⟩ ≤ sortedDesc y ⟨0, by omega⟩ :=
        sortedDesc_antitone y (by show (0 : ℕ) ≤ 1; omega)
      unfold orderPot; linarith
    have hdot_y : ∑ i : Fin m, πs i * y i ≤ orderPot hm y := by
      calc ∑ i : Fin m, πs i * y i
          ≤ ∑ i : Fin m, πs i * orderPot hm y := by
            refine Finset.sum_le_sum fun i _ => ?_
            dsimp [πs]
            split_ifs with hi
            · exact mul_le_mul_of_nonneg_left (hy_le_F i hi)
                (div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hZ_pos))
            · simp
        _ = orderPot hm y := by rw [← Finset.sum_mul, hπs_mem.2, one_mul]
    have hsq_le1 : ∑ i : Fin m, (πs i) ^ 2 ≤ 1 := by
      calc ∑ i : Fin m, (πs i) ^ 2 ≤ ∑ i : Fin m, πs i := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hle1 : πs i ≤ 1 := by
              calc πs i ≤ ∑ k : Fin m, πs k :=
                  Finset.single_le_sum (fun k _ => hπs_mem.1 k) (Finset.mem_univ i)
                _ = 1 := hπs_mem.2
            nlinarith [hπs_mem.1 i]
        _ = 1 := hπs_mem.2
    -- Compute `∑ πs i * x i - lam⁻¹ * ∑ πs i * log (πs i) = lam⁻¹ * log Z`
    have hgibbs : (∑ i : Fin m, πs i * x i) - lam⁻¹ * (∑ i : Fin m, πs i * Real.log (πs i)) =
        lam⁻¹ * Real.log Z := by
      have hent : ∑ i : Fin m, πs i * Real.log (πs i) =
          lam * (∑ i : Fin m, πs i * x i) - Real.log Z := by
        have hterm : ∀ i : Fin m,
            πs i * Real.log (πs i) = lam * (πs i * x i) - πs i * Real.log Z := by
          intro i
          dsimp [πs]
          split_ifs with hi
          · rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt hZ_pos), Real.log_exp]; ring
          · simp
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.sum_mul, hπs_mem.2, one_mul]
      rw [hent]
      field_simp [ne_of_gt hlam]
      ring
    have hV_ge : lam⁻¹ * Real.log Z - A / 2 ≤ orderPot hm y + conjK lam A (fun i => x i - y i) := by
      have hobj_split : conjObj lam A (fun i => x i - y i) πs =
          ((∑ i : Fin m, πs i * x i) - lam⁻¹ * (∑ i : Fin m, πs i * Real.log (πs i))) -
          (∑ i : Fin m, πs i * y i) - (A / 2) * (∑ i : Fin m, (πs i) ^ 2) := by
        unfold conjObj regJ
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        ring
      rw [hobj_split, hgibbs] at hK_ge
      nlinarith [hdot_y, hsq_le1]
    -- Compare `Z = ∑_{i ≠ j} exp(lam * x i)` against `∑_{k > 0} exp(lam * sortedDesc x k)`
    have hZ_ge_tail : ∑ k ∈ Finset.univ.filter (fun k : Fin m => 0 < k.val),
        Real.exp (lam * sortedDesc x k) ≤ Z := by
      have htot_eq : ∑ i : Fin m, Real.exp (lam * x i) =
          Real.exp (lam * sortedDesc x ⟨0, by omega⟩) +
          ∑ k ∈ Finset.univ.filter (fun k :
              Fin m => 0 < k.val), Real.exp (lam * sortedDesc x k) := by
        rw [← Equiv.sum_comp (descPerm x)]
        change ∑ k : Fin m, Real.exp (lam * sortedDesc x k) = _
        have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin m))
          (fun k => Real.exp (lam * sortedDesc x k)) (Finset.mem_univ ⟨0, by omega⟩)
        rw [← hsplit]
        congr 1
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext k
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
        rw [ne_eq, Fin.ext_iff]
        change k.1 ≠ 0 ↔ 0 < k.1
        omega
      have hZ_eq : Real.exp (lam * x j) + Z = ∑ i : Fin m, Real.exp (lam * x i) :=
        Finset.add_sum_erase Finset.univ (fun i => Real.exp (lam * x i)) (Finset.mem_univ j)
      have hxj_le : Real.exp (lam * x j) ≤ Real.exp (lam * sortedDesc x ⟨0, by omega⟩) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (sortedDesc_zero_ge hm0 x j) (le_of_lt hlam))
      linarith
    have hlogZ_le : Real.log Z ≤ lam * (orderPot hm y +
        conjK lam A (fun i => x i - y i) + A / 2) := by
      have := mul_le_mul_of_nonneg_left hV_ge (le_of_lt hlam)
      rw [mul_sub, mul_inv_cancel_left₀ (ne_of_gt hlam)] at this
      linarith
    calc ∑ k ∈ Finset.univ.filter (fun k : Fin m => 0 < k.val), Real.exp (lam * sortedDesc x k)
        ≤ Z := hZ_ge_tail
      _ = Real.exp (Real.log Z) := (Real.exp_log hZ_pos).symm
      _ ≤ Real.exp (lam * (orderPot hm y + conjK lam A (fun i => x i - y i) + A / 2)) :=
          Real.exp_le_exp.2 hlogZ_le
  -- Raise `hlam_bound` to power `a = κ / lam ≥ 1` using `∑ u_k^a ≤ (∑ u_k)^a`.
  let a := κ / lam
  have ha1 : 1 ≤ a := (one_le_div hlam).2 ha
  let Tset := Finset.univ.filter (fun k : Fin m => 0 < k.val)
  have hTset_ne : Tset.Nonempty := ⟨⟨1, by omega⟩, by simp [Tset]⟩
  let S_lam := ∑ k ∈ Tset, Real.exp (lam * sortedDesc x k)
  have hS_pos : 0 < S_lam := Finset.sum_pos (fun _ _ => Real.exp_pos _) hTset_ne
  have hpow_sum : ∑ k ∈ Tset, Real.exp (κ * sortedDesc x k) ≤ S_lam ^ a := by
    have hterm : ∀ k ∈ Tset, Real.exp (κ * sortedDesc x k) ≤ (Real.exp (lam *
        sortedDesc x k) / S_lam) * S_lam ^ a := by
      intro k hk
      have hu_pos : 0 < Real.exp (lam * sortedDesc x k) := Real.exp_pos _
      have hu_le : Real.exp (lam * sortedDesc x k) ≤ S_lam :=
        Finset.single_le_sum (fun j _ => (Real.exp_pos (lam * sortedDesc x j)).le) hk
      have hrat_le1 : Real.exp (lam * sortedDesc x k) / S_lam ≤ 1 := (div_le_one hS_pos).2 hu_le
      have hrat_pos : 0 < Real.exp (lam * sortedDesc x k) / S_lam := div_pos hu_pos hS_pos
      have hrpow_le : (Real.exp (lam * sortedDesc x k) / S_lam) ^ a ≤
          Real.exp (lam * sortedDesc x k) / S_lam :=
        Real.rpow_le_self_of_le_one (le_of_lt hrat_pos) hrat_le1 ha1
      have hmul := mul_le_mul_of_nonneg_right hrpow_le (le_of_lt (Real.rpow_pos_of_pos hS_pos a))
      rw [Real.div_rpow (le_of_lt hu_pos) (le_of_lt hS_pos),
          div_mul_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos hS_pos a))] at hmul
      have hexp_a : Real.exp (lam * sortedDesc x k) ^ a = Real.exp (κ * sortedDesc x k) := by
        rw [← Real.exp_mul]
        congr 1; dsimp [a]; field_simp [ne_of_gt hlam]
      rwa [hexp_a] at hmul
    calc ∑ k ∈ Tset, Real.exp (κ * sortedDesc x k)
        ≤ ∑ k ∈ Tset, (Real.exp (lam * sortedDesc x k) / S_lam) * S_lam ^ a :=
            Finset.sum_le_sum hterm
      _ = (∑ k ∈ Tset, Real.exp (lam * sortedDesc x k) / S_lam) * S_lam ^ a :=
          (Finset.sum_mul _ _ _).symm
      _ = S_lam ^ a := by rw [← Finset.sum_div, div_self (ne_of_gt hS_pos), one_mul]
  calc ∑ k ∈ Tset, Real.exp (κ * sortedDesc x k)
      ≤ S_lam ^ a := hpow_sum
    _ ≤ (Real.exp (lam * (hybridPot hm lam A x + A / 2))) ^ a :=
        Real.rpow_le_rpow (le_of_lt hS_pos) hlam_bound (by linarith)
    _ = Real.exp (κ * (hybridPot hm lam A x + A / 2)) := by
        rw [← Real.exp_mul]; congr 1; dsimp [a]; field_simp [ne_of_gt hlam]

/-! ### 5. Contact Condition & Lemma 5 (Single-Step Exponential Average, Equation (9)) -/

/-- Directional upper bound on `orderPot` when perturbing a single coordinate `i` by `+h` or `-h`.
-/
lemma orderPot_update_le_top2 {m : ℕ} (hm : 2 ≤ m) (y : Fin m → ℝ) (i : Fin m)
    {h : ℝ} (hh : 0 ≤ h) :
    (sortedDesc y ⟨0, by omega⟩ = sortedDesc y ⟨1, by omega⟩ →
      orderPot hm (Function.update y i (y i + h)) ≤ orderPot hm y + (1 / 3) * h) ∧
    (sortedDesc y ⟨1, by omega⟩ < sortedDesc y ⟨0, by omega⟩ →
      h ≤ sortedDesc y ⟨0, by omega⟩ - sortedDesc y ⟨1, by omega⟩ →
      (i = descPerm y ⟨0, by omega⟩ →
        orderPot hm (Function.update y i (y i + h)) ≤ orderPot hm y + (1 / 3) * h ∧
        orderPot hm (Function.update y i (y i - h)) ≤ orderPot hm y - (1 / 3) * h) ∧
      (i ≠ descPerm y ⟨0, by omega⟩ →
        orderPot hm (Function.update y i (y i + h)) ≤ orderPot hm y + (2 / 3) * h)) := by
  have hm0 : 0 < m := by omega
  let y_add := Function.update y i (y i + h)
  -- Helper: `sortedDesc y_add 0 ≤ sortedDesc y 0 + h` always
  have hadd0 : sortedDesc y_add ⟨0, by omega⟩ ≤ sortedDesc y ⟨0, by omega⟩ + h := by
    rw [← sortedDesc_add_const]
    refine sortedDesc_mono (fun k => ?_) _
    dsimp [y_add]; by_cases hk : k = i
    · subst hk; simp
    · rw [Function.update_of_ne hk]; linarith
  -- Updating one entry leaves at most one entry above the previous maximum.
  have hadd1_le0 : sortedDesc y_add ⟨1, by omega⟩ ≤ sortedDesc y ⟨0, by omega⟩ := by
    by_contra hgt; push Not at hgt
    let j0 := descPerm y_add ⟨0, by omega⟩
    let j1 := descPerm y_add ⟨1, by omega⟩
    have hj01 : j0 ≠ j1 := fun e => by
      have := (descPerm y_add).injective e
      have : (0 : ℕ) = 1 := congrArg Fin.val this
      omega
    have hv1 : sortedDesc y ⟨0, by omega⟩ < y_add j1 := hgt
    have hv0 : sortedDesc y ⟨0, by omega⟩ < y_add j0 :=
      lt_of_lt_of_le hgt (sortedDesc_antitone y_add (by show (0 : ℕ) ≤ 1; omega))
    by_cases h0i : j0 = i
    · have h1i : j1 ≠ i := fun h => hj01 (h0i.trans h.symm)
      have : y_add j1 = y j1 := Function.update_of_ne h1i _ _
      linarith [sortedDesc_zero_ge hm0 y j1]
    · have : y_add j0 = y j0 := Function.update_of_ne h0i _ _
      linarith [sortedDesc_zero_ge hm0 y j0]
  constructor
  · intro heq01
    unfold orderPot
    linarith [hadd0, hadd1_le0]
  · intro hlt01 hh_gap
    let i0 := descPerm y ⟨0, by omega⟩
    have hy_i0 : y i0 = sortedDesc y ⟨0, by omega⟩ := rfl
    have hy_other : ∀ k : Fin m, k ≠ i0 → y k ≤ sortedDesc y ⟨1, by omega⟩ := by
      intro k hk
      let r := (descPerm y).symm k
      have hr0 : r ≠ ⟨0, by omega⟩ := fun e => hk (by
        have := congrArg (descPerm y) e; simpa [r, i0] using this)
      have hr1 : (⟨1, by omega⟩ : Fin m) ≤ r := by
        show 1 ≤ r.1; have : r.1 ≠ 0 := fun e => hr0 (Fin.ext e); omega
      simpa [sortedDesc, r] using sortedDesc_antitone y hr1
    constructor
    · intro hi_eq
      subst hi_eq
      -- Increasing `y i0` by `h`: `y_add 0 = y 0 + h`, `y_add 1 ≤ y 1` (since all `k ≠ i0`
      -- unchanged ≤ `y 1`)
      have hadd1 : sortedDesc y_add ⟨1, by omega⟩ ≤ sortedDesc y ⟨1, by omega⟩ := by
        by_contra hgt; push Not at hgt
        let j0 := descPerm y_add ⟨0, by omega⟩
        let j1 := descPerm y_add ⟨1, by omega⟩
        have hj01 : j0 ≠ j1 := fun e => by
          have := (descPerm y_add).injective e; have : (0 : ℕ) = 1 := congrArg Fin.val this; omega
        have hv1 : sortedDesc y ⟨1, by omega⟩ < y_add j1 := hgt
        have hv0 : sortedDesc y ⟨1, by omega⟩ < y_add j0 :=
          lt_of_lt_of_le hgt (sortedDesc_antitone y_add (by show (0 : ℕ) ≤ 1; omega))
        by_cases h0i : j0 = i0
        · have h1i : j1 ≠ i0 := fun h => hj01 (h0i.trans h.symm)
          have : y_add j1 = y j1 := Function.update_of_ne h1i _ _
          linarith [hy_other j1 h1i]
        · have : y_add j0 = y j0 := Function.update_of_ne h0i _ _
          linarith [hy_other j0 h0i]
      -- Decreasing `y i0` by `h ≤ y 0 - y 1`: `y_sub k ≤ y 0 - h` for ALL `k`, and `y_sub 1 ≤ y 1`
      let y_sub := Function.update y i0 (y i0 - h)
      have hsub0 : sortedDesc y_sub ⟨0, by omega⟩ ≤ sortedDesc y ⟨0, by omega⟩ - h := by
        -- Every coordinate of `y_sub` is `≤ sortedDesc y 0 - h`
        have hall : ∀ k : Fin m, y_sub k ≤ sortedDesc y ⟨0, by omega⟩ - h := by
          intro k; dsimp [y_sub]
          by_cases hk : k = i0
          · subst hk; simp [hy_i0]
          · rw [Function.update_of_ne hk]; linarith [hy_other k hk]
        exact hall (descPerm y_sub ⟨0, by omega⟩)
      have hsub1 : sortedDesc y_sub ⟨1, by omega⟩ ≤ sortedDesc y ⟨1, by omega⟩ :=
        sortedDesc_mono (fun k => by
          dsimp [y_sub]; by_cases hk : k = i0
          · subst hk; simp; linarith
          · rw [Function.update_of_ne hk]) _
      constructor <;> (unfold orderPot; linarith)
    · intro hi_ne
      -- Increasing `y i` (`i ≠ i0`) by `h ≤ y 0 - y 1`:
      -- Every coordinate of `y_add` is `≤ sortedDesc y 0` (since `y i + h ≤ y 1 + h ≤ y 0`!),
      -- so `sortedDesc y_add 0 ≤ sortedDesc y 0`, and `sortedDesc y_add 1 ≤ sortedDesc y 1 + h`.
      have hadd0_eq : sortedDesc y_add ⟨0, by omega⟩ ≤ sortedDesc y ⟨0, by omega⟩ := by
        have hall : ∀ k : Fin m, y_add k ≤ sortedDesc y ⟨0, by omega⟩ := by
          intro k; dsimp [y_add]
          by_cases hk : k = i
          · rw [hk]; simp; linarith [hy_other i hi_ne]
          · rw [Function.update_of_ne hk]; exact sortedDesc_zero_ge hm0 y k
        exact hall (descPerm y_add ⟨0, by omega⟩)
      have hadd1_le : sortedDesc y_add ⟨1, by omega⟩ ≤ sortedDesc y ⟨1, by omega⟩ + h := by
        rw [← sortedDesc_add_const]
        refine sortedDesc_mono (fun k => ?_) _
        dsimp [y_add]; by_cases hk : k = i
        · rw [hk]; simp
        · rw [Function.update_of_ne hk]; linarith
      unfold orderPot; linarith

/-- **Contact Structure at a Minimizer `y` of `V(x)`:**
Either `∀ i, π i ≤ 1 / 3`, or `∃ i₀, π i₀ = 1 / 3 ∧ ∀ i ≠ i₀, π i ≤ 2 / 3`. -/
lemma minimizer_grad_structure {m : ℕ} (hm : 2 ≤ m) {lam A : ℝ} (hlam : 0 < lam) (hA : 0 < A)
    {x y π : Fin m → ℝ}
    (hy_min : ∀ z : Fin m → ℝ, orderPot hm y + conjK lam A (fun i => x i - y i) ≤
        orderPot hm z + conjK lam A (fun i => x i - z i))
    (hπ : π ∈ simplex m)
    (hπ_eq : conjObj lam A (fun i => x i - y i) π = conjK lam A (fun i => x i - y i))
    (hπ_max : ∀ ν ∈ simplex m, conjObj lam A (fun i => x i - y i) ν ≤
        conjObj lam A (fun i => x i - y i) π) :
    (∀ i : Fin m, π i ≤ 1 / 3) ∨
    (∃ i₀ : Fin m, π i₀ = 1 / 3 ∧ ∀ i : Fin m, i ≠ i₀ → π i ≤ 2 / 3) := by
  have hm0 : 0 < m := by omega
  let u : Fin m → ℝ := fun i => x i - y i
  -- Key consequence of `(1/A)`-smoothness:
  -- For any `i` and any `c`, if `orderPot (update y i (y i + h)) ≤ orderPot y + c * h` for small `h
  -- > 0`,
  -- then `π i ≤ c`.
  have hbound_upper : ∀ (i : Fin m) (c δ : ℝ), 0 < δ →
      (∀ h : ℝ, 0 < h → h ≤ δ →
        orderPot hm (Function.update y i (y i + h)) ≤ orderPot hm y + c * h) →
      π i ≤ c := by
    intro i c δ hδ hF
    by_contra hgt; push Not at hgt
    let h := min δ (A * (π i - c))
    have hh_pos : 0 < h := lt_min hδ (mul_pos hA (by linarith))
    have hh_le_δ : h ≤ δ := min_le_left _ _
    have hopt := hy_min (Function.update y i (y i + h))
    have hF_le := hF h hh_pos hh_le_δ
    -- Note `x - update y i (y i + h) = u + (-h e_i)`
    let v : Fin m → ℝ := fun k => if k = i then -h else 0
    have huv : (fun k => x k - Function.update y i (y i + h) k) = fun k => u k + v k := by
      ext k; dsimp [u, v]
      by_cases hk : k = i
      · subst hk; simp; ring
      · rw [Function.update_of_ne hk, ite_eq_right hk]; ring
    have hsm := conjK_smooth hm0 hlam hA hπ hπ_eq hπ_max v
    have hdot : ∑ k : Fin m, π k * v k = -(π i * h) := by
      have : ∀ k : Fin m, π k * v k = if k = i then -(π i * h) else 0 := fun k => by
        dsimp [v]; split_ifs with hk
        · subst hk; ring
        · ring
      simp [this]
    have hsq : ∑ k : Fin m, (v k) ^ 2 = h ^ 2 := by
      have : ∀ k : Fin m, (v k) ^ 2 = if k = i then h ^ 2 else 0 := fun k => by
        dsimp [v]; split_ifs <;> ring
      simp [this]
    rw [← huv, hdot, hsq] at hsm
    -- From `hopt`, `hF_le`, and `hsm`: `c * h ≥ π i * h - h^2 / (2 A)`, i.e. `h ≥ 2 A (π i - c)`,
    -- contradicting `h ≤ A (π i - c)`.
    have hle_half : h ≤ A * (π i - c) := min_le_right _ _
    have hcomb : (π i - c) * h ≤ h ^ 2 / (2 * A) := by
      have : (1 / (2 * A)) * h ^ 2 = h ^ 2 / (2 * A) := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt (show 0 < 2 * A by positivity))
    have hcancel : 2 * A * (h ^ 2 / (2 * A)) = h ^ 2 := by field_simp [ne_of_gt hA]
    rw [hcancel] at hmul
    nlinarith
  have hbound_lower : ∀ (i : Fin m) (c δ : ℝ), 0 < δ →
      (∀ h : ℝ, 0 < h → h ≤ δ →
        orderPot hm (Function.update y i (y i - h)) ≤ orderPot hm y - c * h) →
      c ≤ π i := by
    intro i c δ hδ hF
    by_contra hlt; push Not at hlt
    let h := min δ (A * (c - π i))
    have hh_pos : 0 < h := lt_min hδ (mul_pos hA (by linarith))
    have hh_le_δ : h ≤ δ := min_le_left _ _
    have hopt := hy_min (Function.update y i (y i - h))
    have hF_le := hF h hh_pos hh_le_δ
    let v : Fin m → ℝ := fun k => if k = i then h else 0
    have huv : (fun k => x k - Function.update y i (y i - h) k) = fun k => u k + v k := by
      ext k; dsimp [u, v]
      by_cases hk : k = i
      · subst hk; simp; ring
      · rw [Function.update_of_ne hk, ite_eq_right hk]; ring
    have hsm := conjK_smooth hm0 hlam hA hπ hπ_eq hπ_max v
    have hdot : ∑ k : Fin m, π k * v k = π i * h := by
      have : ∀ k : Fin m, π k * v k = if k = i then π i * h else 0 := fun k => by
        dsimp [v]; split_ifs with hk
        · subst hk; rfl
        · ring
      simp [this]
    have hsq : ∑ k : Fin m, (v k) ^ 2 = h ^ 2 := by
      have : ∀ k : Fin m, (v k) ^ 2 = if k = i then h ^ 2 else 0 := fun k => by
        dsimp [v]; split_ifs <;> ring
      simp [this]
    rw [← huv, hdot, hsq] at hsm
    have hle_half : h ≤ A * (c - π i) := min_le_right _ _
    have hcomb : (c - π i) * h ≤ h ^ 2 / (2 * A) := by
      have : (1 / (2 * A)) * h ^ 2 = h ^ 2 / (2 * A) := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt (show 0 < 2 * A by positivity))
    have hcancel : 2 * A * (h ^ 2 / (2 * A)) = h ^ 2 := by field_simp [ne_of_gt hA]
    rw [hcancel] at hmul
    nlinarith
  -- Split on `sortedDesc y 0 = sortedDesc y 1` vs `sortedDesc y 1 < sortedDesc y 0`
  have h10 : sortedDesc y ⟨1, by omega⟩ ≤ sortedDesc y ⟨0, by omega⟩ :=
    sortedDesc_antitone y (by show (0 : ℕ) ≤ 1; omega)
  rcases eq_or_lt_of_le h10 with heq | hlt
  · left
    intro i
    exact hbound_upper i (1 / 3) 1 one_pos fun h hh _ =>
      (orderPot_update_le_top2 hm y i (le_of_lt hh)).1 heq.symm
  · right
    let i₀ := descPerm y ⟨0, by omega⟩
    let δ := sortedDesc y ⟨0, by omega⟩ - sortedDesc y ⟨1, by omega⟩
    have hδ : 0 < δ := by dsimp [δ]; linarith
    refine ⟨i₀, ?_, ?_⟩
    · refine le_antisymm ?_ ?_
      · exact hbound_upper i₀ (1 / 3) δ hδ fun h hh hle =>
          ((orderPot_update_le_top2 hm y i₀ (le_of_lt hh)).2 hlt hle).1 rfl |>.1
      · exact hbound_lower i₀ (1 / 3) δ hδ fun h hh hle =>
          ((orderPot_update_le_top2 hm y i₀ (le_of_lt hh)).2 hlt hle).1 rfl |>.2
    · intro i hi
      exact hbound_upper i (2 / 3) δ hδ fun h hh hle =>
        ((orderPot_update_le_top2 hm y i (le_of_lt hh)).2 hlt hle).2 hi

/-- Elementary greedy sign balancing on a finset `S` with weights in `[0, M]`:
there exists `s : Fin m → ℝ` (`s i = ±1`) such that `|∑_{i ∈ S} w i * s i| ≤ M`. -/
lemma exists_greedy_signs_finset {m : ℕ} (S : Finset (Fin m)) (w : Fin m → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hw0 : ∀ i ∈ S, 0 ≤ w i) (hwM : ∀ i ∈ S, w i ≤ M) :
    ∃ s : Fin m → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ |∑ i ∈ S, w i * s i| ≤ M := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 1, fun _ => Or.inl rfl, by simpa using hM⟩
  | @insert a S' ha ih =>
    have hw0' : ∀ i ∈ S', 0 ≤ w i := fun i hi => hw0 i (Finset.mem_insert_of_mem hi)
    have hwM' : ∀ i ∈ S', w i ≤ M := fun i hi => hwM i (Finset.mem_insert_of_mem hi)
    obtain ⟨s', hs', habs'⟩ := ih hw0' hwM'
    let acc := ∑ i ∈ S', w i * s' i
    have hwa0 : 0 ≤ w a := hw0 a (Finset.mem_insert_self a S')
    have hwaM : w a ≤ M := hwM a (Finset.mem_insert_self a S')
    let sa : ℝ := if acc ≤ 0 then 1 else -1
    let s := Function.update s' a sa
    refine ⟨s, ?_, ?_⟩
    · intro i; dsimp [s]
      by_cases hi : i = a
      · subst hi; by_cases hacc : acc ≤ 0 <;> simp [sa, hacc]
      · rw [Function.update_of_ne hi]; exact hs' i
    · rw [Finset.sum_insert ha]
      have hrest : ∑ i ∈ S', w i * s i = acc := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ a := fun h => ha (h ▸ hi)
        simp [s, Function.update_of_ne hne]
      rw [hrest]
      have hsa : s a = sa := Function.update_self a sa s'
      rw [hsa]
      dsimp [sa]
      rw [abs_le] at habs' ⊢
      split_ifs with hacc
      · constructor <;> linarith
      · constructor <;> linarith

/-- Elementary discrete sign stepping on a finset `B` with weights in `[0, η]`:
for any target `z* ∈ [-T, T]` where `T = ∑_{i ∈ B} w i`, there exist signs `s_i = ±1`
such that `|∑_{i ∈ B} w i * s i - z*| ≤ η`. -/
lemma exists_signs_near_target {m : ℕ} (B : Finset (Fin m)) (w : Fin m → ℝ)
    {η : ℝ} (hη : 0 ≤ η) (hw0 : ∀ i ∈ B, 0 ≤ w i) (hwη : ∀ i ∈ B, w i ≤ η)
    (zStar : ℝ) (hz1 : -(∑ i ∈ B, w i) ≤ zStar) (hz2 : zStar ≤ ∑ i ∈ B, w i) :
    ∃ s : Fin m → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ |(∑ i ∈ B, w i * s i) - zStar| ≤ η := by
  induction B using Finset.induction_on generalizing zStar with
  | empty =>
    simp only [Finset.sum_empty, neg_zero] at hz1 hz2 ⊢
    have hz0 : zStar = 0 := le_antisymm hz2 hz1
    exact ⟨fun _ => 1, fun _ => Or.inl rfl, by simpa [hz0] using hη⟩
  | @insert a B' ha ih =>
    have hw0' : ∀ i ∈ B', 0 ≤ w i := fun i hi => hw0 i (Finset.mem_insert_of_mem hi)
    have hwη' : ∀ i ∈ B', w i ≤ η := fun i hi => hwη i (Finset.mem_insert_of_mem hi)
    have hwa0 : 0 ≤ w a := hw0 a (Finset.mem_insert_self a B')
    have hwaη : w a ≤ η := hwη a (Finset.mem_insert_self a B')
    rw [Finset.sum_insert ha] at hz1 hz2
    let T' := ∑ i ∈ B', w i
    have hT'0 : 0 ≤ T' := Finset.sum_nonneg hw0'
    -- Pick `sa = +1` if `zStar ≥ 0` else `sa = -1`; check whether `zStar - sa * w a ∈ [-T', T']`
    by_cases hpos : 0 ≤ zStar
    · by_cases hin : -T' ≤ zStar - w a
      · obtain ⟨s', hs', herr⟩ := ih hw0' hwη' (zStar - w a) hin (by linarith)
        let s := Function.update s' a (1 : ℝ)
        have hs_pm : ∀ i, s i = 1 ∨ s i = -1 := by
          intro i
          by_cases hi : i = a
          · rw [hi]; simp [s]
          · rw [show s i = s' i from Function.update_of_ne hi _ _]; exact hs' i
        refine ⟨s, hs_pm, ?_⟩
        rw [Finset.sum_insert ha]
        have hrest : ∑ i ∈ B', w i * s i = ∑ i ∈ B', w i * s' i :=
          Finset.sum_congr rfl fun i hi => by
            have hne : i ≠ a := fun h => ha (h ▸ hi)
            simp [s, Function.update_of_ne hne]
        rw [hrest, show s a = 1 from Function.update_self a 1 s']
        have heq : w a * 1 + ∑ i ∈ B', w i * s' i - zStar = (∑ i ∈ B',
            w i * s' i) - (zStar - w a) := by ring
        rw [heq]; exact herr
      · -- `zStar - w a < -T'`, so `0 ≤ zStar < w a - T'`; setting `s a = 1` and all `B'` to `-1`
        -- gives `w a - T'`, error `≤ w a ≤ η`.
        push Not at hin
        let s : Fin m → ℝ := fun i => if i = a then 1 else -1
        refine ⟨s, fun i => by dsimp [s]; split_ifs <;> simp, ?_⟩
        rw [Finset.sum_insert ha]
        have hrest : ∑ i ∈ B', w i * s i = -T' := by
          dsimp [T', s]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ a := fun h => ha (h ▸ hi)
          rw [ite_eq_right hne]; ring
        rw [hrest, show s a = 1 by simp [s], mul_one]
        rw [abs_le]; constructor <;> linarith
    · push Not at hpos
      by_cases hin : zStar + w a ≤ T'
      · obtain ⟨s', hs', herr⟩ := ih hw0' hwη' (zStar + w a) (by linarith) hin
        let s := Function.update s' a (-1 : ℝ)
        have hs_pm : ∀ i, s i = 1 ∨ s i = -1 := by
          intro i
          by_cases hi : i = a
          · rw [hi]; simp [s]
          · rw [show s i = s' i from Function.update_of_ne hi _ _]; exact hs' i
        refine ⟨s, hs_pm, ?_⟩
        rw [Finset.sum_insert ha]
        have hrest : ∑ i ∈ B', w i * s i = ∑ i ∈ B', w i * s' i :=
          Finset.sum_congr rfl fun i hi => by
            have hne : i ≠ a := fun h => ha (h ▸ hi)
            simp [s, Function.update_of_ne hne]
        rw [hrest, show s a = -1 from Function.update_self a (-1) s']
        have heq : w a * (-1) + ∑ i ∈ B', w i * s' i - zStar = (∑ i ∈ B',
            w i * s' i) - (zStar + w a) := by ring
        rw [heq]; exact herr
      · push Not at hin
        let s : Fin m → ℝ := fun i => if i = a then -1 else 1
        refine ⟨s, fun i => by dsimp [s]; split_ifs <;> simp, ?_⟩
        rw [Finset.sum_insert ha]
        have hrest : ∑ i ∈ B', w i * s i = T' := by
          dsimp [T', s]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ a := fun h => ha (h ▸ hi)
          rw [ite_eq_right hne]; ring
        rw [hrest, show s a = -1 by simp [s]]
        rw [abs_le]; constructor <;> linarith

/-- Standalone pure-real cancellation lemma for the `D < T` branch of Lemma 5:
if `0 < lam`, `0 ≤ D < T ≤ 1`, `zStar = -T * tanh(lam D / T) / tanh lam`, `|z| ≤ T`, and `|z -
zStar| ≤ η`,
then for both `b = ±1`,
`b * D + (T / lam) * log (cosh lam + b * (z / T) * sinh lam) ≤ log (cosh lam) / lam + (exp lam *
sinh lam / lam) * η`. -/
lemma light_cancel_bound {lam D T z η : ℝ} (hlam : 0 < lam) (hD0 : 0 ≤
    D) (hTD : D < T) (hT1 : T ≤ 1)
    (hz_abs : |z| ≤ T) (hdist : |z - (-T * (Real.tanh (lam * D / T) / Real.tanh lam))| ≤ η)
    (b : ℝ) (hb : b = 1 ∨ b = -1) :
    b * D + (T / lam) * Real.log (Real.cosh lam + b * (z / T) * Real.sinh lam) ≤
      Real.log (Real.cosh lam) / lam + (Real.exp lam * Real.sinh lam / lam) * η := by
  have hTpos : 0 < T := by linarith
  have hTne : T ≠ 0 := ne_of_gt hTpos
  have hsh_pos : 0 < Real.sinh lam := by
    rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.2 (show -lam < lam by linarith)]
  have hth_pos : 0 < Real.tanh lam := by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos hsh_pos (Real.cosh_pos lam)
  have harg_lt : lam * D / T < lam := by
    rw [div_lt_iff₀ hTpos]; nlinarith
  have harg_nn : 0 ≤ lam * D / T := div_nonneg (mul_nonneg (le_of_lt hlam) hD0) (le_of_lt hTpos)
  have hth_mono : ∀ u v : ℝ, 0 ≤ u → u ≤ v → Real.tanh u ≤ Real.tanh v := by
    intro u v _ huv
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
        div_le_div_iff₀ (Real.cosh_pos u) (Real.cosh_pos v)]
    have hdiff : Real.sinh v * Real.cosh u - Real.sinh u * Real.cosh v = Real.sinh (v - u) := by
      rw [Real.sinh_eq, Real.sinh_eq, Real.sinh_eq, Real.cosh_eq, Real.cosh_eq]
      have h1 : Real.exp (v - u) = Real.exp v * Real.exp (-u) := by rw [← Real.exp_add]; rfl
      have h2 : Real.exp (-(v - u)) = Real.exp (-v) * Real.exp u := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [h1, h2]; ring
    have hsh_nn : 0 ≤ Real.sinh (v - u) := by
      rw [Real.sinh_eq]; linarith [Real.exp_le_exp.2 (show -(v - u) ≤ v - u by linarith)]
    linarith
  have hth_nn : 0 ≤ Real.tanh (lam * D / T) := by
    have := hth_mono 0 (lam * D / T) le_rfl harg_nn; simpa using this
  have hth_le : Real.tanh (lam * D / T) ≤ Real.tanh lam := hth_mono _ _ harg_nn (le_of_lt harg_lt)
  set zStar : ℝ := -T * (Real.tanh (lam * D / T) / Real.tanh lam)
  have hzStar_abs : |zStar / T| ≤ 1 := by
    have hrat1 : Real.tanh (lam * D / T) / Real.tanh lam ≤ 1 := (div_le_one hth_pos).2 hth_le
    have hrat0 : 0 ≤ Real.tanh (lam * D / T) / Real.tanh lam := div_nonneg hth_nn (le_of_lt hth_pos)
    have hzT : zStar / T = -(Real.tanh (lam * D / T) / Real.tanh lam) := by
      dsimp [zStar]; field_simp [hTne]
    rw [hzT, abs_neg, abs_of_nonneg hrat0]; exact hrat1
  let f : ℝ → ℝ → ℝ :=
      fun s w => s * D + (T / lam) * Real.log (Real.cosh lam + s * (w / T) * Real.sinh lam)
  have hratio_star : (Real.cosh lam + (zStar / T) * Real.sinh lam) /
      (Real.cosh lam - (zStar / T) * Real.sinh lam) = Real.exp (-2 * (lam * D / T)) := by
    have hzT : zStar / T = -(Real.tanh (lam * D / T) / Real.tanh lam) := by
      dsimp [zStar]; field_simp [hTne]
    rw [hzT]
    have hth_eq : (Real.tanh (lam * D / T) / Real.tanh lam) * Real.sinh lam =
        Real.tanh (lam * D / T) * Real.cosh lam := by
      rw [Real.tanh_eq_sinh_div_cosh lam]
      field_simp [ne_of_gt (Real.cosh_pos lam), ne_of_gt hsh_pos]
    have hch_ne : Real.cosh lam ≠ 0 := ne_of_gt (Real.cosh_pos lam)
    have h1 : Real.cosh lam + -(Real.tanh (lam * D / T) / Real.tanh lam) * Real.sinh lam =
        Real.cosh lam * (1 - Real.tanh (lam * D / T)) := by linarith [hth_eq]
    have h2 : Real.cosh lam - -(Real.tanh (lam * D / T) / Real.tanh lam) * Real.sinh lam =
        Real.cosh lam * (1 + Real.tanh (lam * D / T)) := by linarith [hth_eq]
    rw [h1, h2, mul_div_mul_left _ _ hch_ne]
    set u0 := lam * D / T
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hcu : (Real.exp u0 + Real.exp (-u0)) / 2 ≠ 0 := by
      rw [← Real.cosh_eq]; exact ne_of_gt (Real.cosh_pos u0)
    have h1p : 1 + (Real.exp u0 - Real.exp (-u0)) / 2 / ((Real.exp u0 + Real.exp (-u0)) / 2) =
        2 * Real.exp u0 / (Real.exp u0 + Real.exp (-u0)) := by field_simp [hcu]; ring
    have h1m : 1 - (Real.exp u0 - Real.exp (-u0)) / 2 / ((Real.exp u0 + Real.exp (-u0)) / 2) =
        2 * Real.exp (-u0) / (Real.exp u0 + Real.exp (-u0)) := by field_simp [hcu]; ring
    rw [h1m, h1p, div_div_div_cancel_right₀ (by linarith [Real.exp_pos u0, Real.exp_pos (-u0)]),
        mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0), ← Real.exp_sub]
    congr 1; ring
  have harg_ge : ∀ s w : ℝ, (s = 1 ∨ s = -1) → |w / T| ≤ 1 →
      Real.exp (-lam) ≤ Real.cosh lam + s * (w / T) * Real.sinh lam := by
    intro s w hs hw
    have hsw : -1 ≤ s * (w / T) := by
      have := abs_le.mp hw
      rcases hs with rfl | rfl <;> linarith
    have hmul : -Real.sinh lam ≤ s * (w / T) * Real.sinh lam := by
      have := mul_le_mul_of_nonneg_right hsw (le_of_lt hsh_pos)
      linarith
    have hcs : Real.cosh lam - Real.sinh lam = Real.exp (-lam) := by
      rw [Real.cosh_eq, Real.sinh_eq]
      ring
    linarith
  have hp1_ge := harg_ge 1 zStar (Or.inl rfl) hzStar_abs
  have hm1_ge := harg_ge (-1) zStar (Or.inr rfl) hzStar_abs
  have hp1 : 0 < Real.cosh lam + zStar / T * Real.sinh lam := by
    simpa [one_mul] using lt_of_lt_of_le (Real.exp_pos _) hp1_ge
  have hm1 : 0 < Real.cosh lam - zStar / T * Real.sinh lam := by
    have : Real.cosh lam + (-1) * (zStar / T) * Real.sinh lam = Real.cosh lam -
        zStar / T * Real.sinh lam := by ring
    linarith [lt_of_lt_of_le (Real.exp_pos _) hm1_ge]
  have hf_eq : f 1 zStar = f (-1) zStar := by
    dsimp [f]
    simp only [one_mul, neg_one_mul]
    have hlog_diff : Real.log (Real.cosh lam + zStar / T * Real.sinh lam) -
        Real.log (Real.cosh lam - zStar / T * Real.sinh lam) = -2 * (lam * D / T) := by
      rw [← Real.log_div (ne_of_gt hp1) (ne_of_gt hm1), hratio_star, Real.log_exp]
    have hmul : T / lam * (-2 * (lam * D / T)) = -2 * D := by field_simp [ne_of_gt hlam, hTne]
    have hsub : Real.cosh lam + -(zStar / T) * Real.sinh lam = Real.cosh lam -
        zStar / T * Real.sinh lam := by ring
    rw [hsub]; linarith [congrArg (fun t => T / lam * t) hlog_diff]
  have hf_star_le : f b zStar ≤ Real.log (Real.cosh lam) / lam := by
    have hval : f b zStar = (f 1 zStar + f (-1) zStar) / 2 := by
      rcases hb with rfl | rfl <;> linarith [hf_eq]
    rw [hval]; dsimp [f]; simp only [one_mul, neg_one_mul]
    have hsub : Real.cosh lam + -(zStar / T) * Real.sinh lam = Real.cosh lam -
        zStar / T * Real.sinh lam := by ring
    rw [hsub]
    have hprod_le : (Real.cosh lam + zStar / T * Real.sinh lam) *
        (Real.cosh lam - zStar / T * Real.sinh lam) ≤ (Real.cosh lam) ^ 2 := by
      nlinarith [sq_nonneg (zStar / T * Real.sinh lam)]
    have hlog_sum : Real.log (Real.cosh lam + zStar / T * Real.sinh lam) +
        Real.log (Real.cosh lam - zStar / T * Real.sinh lam) ≤ 2 * Real.log (Real.cosh lam) := by
      rw [← Real.log_mul (ne_of_gt hp1) (ne_of_gt hm1)]
      have := Real.log_le_log (mul_pos hp1 hm1) hprod_le
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    have hlog_nn : 0 ≤ Real.log (Real.cosh lam) := Real.log_nonneg (Real.one_le_cosh lam)
    have hTlam : (T / lam) * Real.log (Real.cosh lam) ≤ Real.log (Real.cosh lam) / lam := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hlam)
    have havg := mul_le_mul_of_nonneg_left hlog_sum (by positivity : 0 ≤ T / lam)
    linarith
  -- Lipschitz bound via `log(u/v) ≤ (u - v)/v`
  have hz_div : |z / T| ≤ 1 := by rw [abs_div, abs_of_pos hTpos, div_le_one hTpos]; exact hz_abs
  let u1 := Real.cosh lam + b * (z / T) * Real.sinh lam
  let v1 := Real.cosh lam + b * (zStar / T) * Real.sinh lam
  have hu1_pos : 0 < u1 := lt_of_lt_of_le (Real.exp_pos _) (harg_ge b z hb hz_div)
  have hv1_ge : Real.exp (-lam) ≤ v1 := harg_ge b zStar hb hzStar_abs
  have hv1_pos : 0 < v1 := lt_of_lt_of_le (Real.exp_pos _) hv1_ge
  have hlog_diff : Real.log u1 - Real.log v1 ≤ (u1 - v1) / v1 := by
    rw [← Real.log_div (ne_of_gt hu1_pos) (ne_of_gt hv1_pos)]
    have h := Real.log_le_sub_one_of_pos (div_pos hu1_pos hv1_pos)
    have : u1 / v1 - 1 = (u1 - v1) / v1 := by field_simp [ne_of_gt hv1_pos]
    linarith
  have hdiff_abs : |u1 - v1| ≤ (η / T) * Real.sinh lam := by
    have hrew : u1 - v1 = b * ((z - zStar) / T) * Real.sinh lam := by dsimp [u1, v1]; ring
    rw [hrew, abs_mul, abs_mul, abs_div, abs_of_pos hTpos, abs_of_pos hsh_pos]
    have hb1 : |b| = 1 := by rcases hb with rfl | rfl <;> simp
    rw [hb1, one_mul]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hdist
        (le_of_lt hTpos)) (le_of_lt hsh_pos)
  have hη_nn : 0 ≤ η := le_trans (abs_nonneg _) hdist
  have hquot : (u1 - v1) / v1 ≤ Real.exp lam * (η / T) * Real.sinh lam := by
    calc (u1 - v1) / v1 ≤ |u1 - v1| / v1 :=
        div_le_div_of_nonneg_right (le_abs_self _) (le_of_lt hv1_pos)
      _ ≤ ((η / T) * Real.sinh lam) / Real.exp (-lam) :=
          div_le_div₀ (by positivity) hdiff_abs (Real.exp_pos _) hv1_ge
      _ = Real.exp lam * (η / T) * Real.sinh lam := by rw [Real.exp_neg, div_inv_eq_mul]; ring
  have hmul := mul_le_mul_of_nonneg_left (le_trans hlog_diff hquot) (by positivity : 0 ≤ T / lam)
  have hcancel : T / lam * (Real.exp lam * (η / T) * Real.sinh lam) =
      (Real.exp lam * Real.sinh lam / lam) * η := by
    field_simp [hTne, ne_of_gt hlam]
  have hlip : f b z ≤ f b zStar + (Real.exp lam * Real.sinh lam / lam) * η := by
    dsimp [f, u1, v1] at hmul ⊢; linarith
  linarith [hlip, hf_star_le]

/-- **Lemma 5 (Single-step exponential average bound, Equation (9)).**
Given `x : Fin m → ℝ`, `0 < λ ≤ κ`, `a = κ / λ`, `A > 0`, and `0 < η < 1/3`,
there exists a bit assignment `s_b : Fin m → Bool` such that, writing
`sign i = if s_b i then 1 else -1`,
`(exp(κ V(x + sign)) + exp(κ V(x - sign))) / 2 ≤
  exp(κ V(x) + κ ε) * max (cosh(κ / 3)) ((cosh λ) ^ (κ / λ))`,
with `ε = 2 / (A η) + (exp λ * sinh λ / λ) * η`. -/
theorem hybridPot_step_exp_avg {m : ℕ} (hm : 2 ≤ m) {lam κ A η : ℝ}
    (hlam : 0 < lam) (hκ_ge : lam ≤ κ) (hA : 0 < A) (hη0 : 0 < η) (hη1 : η < 1 / 3)
    (x : Fin m → ℝ) :
    let K_lam := Real.exp lam * Real.sinh lam / lam
    let eps := 2 / (A * η) + K_lam * η
    ∃ s_b : Fin m → Bool,
      let s : Fin m → ℝ := fun i => if s_b i then 1 else -1
      (Real.exp (κ * hybridPot hm lam A (fun i => x i + s i)) +
       Real.exp (κ * hybridPot hm lam A (fun i => x i - s i))) / 2 ≤
      Real.exp (κ * hybridPot hm lam A x + κ * eps) *
        max (Real.cosh (κ / 3)) ((Real.cosh lam) ^ (κ / lam)) := by
  intro K_lam eps
  have hm0 : 0 < m := by omega
  have hκ : 0 < κ := lt_of_lt_of_le hlam hκ_ge
  -- Pick minimizer `y` of `V(x)` and maximizer `π` of `K(x - y)`
  obtain ⟨y, hy_eq, hy_min⟩ := exists_minimizer_hybridPot hm hlam hA x
  let u : Fin m → ℝ := fun i => x i - y i
  obtain ⟨π, hπ, hπ_eq, hπ_max⟩ := exists_maximizer_conjK hm0 lam A u
  have hpi_pos : ∀ i, 0 < π i := maximizer_pos hlam hA hπ hπ_max
  let H : Finset (Fin m) := Finset.univ.filter fun i => η ≤ π i
  let B : Finset (Fin m) := Hᶜ
  let T : ℝ := ∑ i ∈ B, π i
  have hH_card : (H.card : ℝ) ≤ 1 / η := by
    have h1 : (H.card : ℝ) * η ≤ ∑ i ∈ H, π i := by
      calc (H.card : ℝ) * η = ∑ _i ∈ H, η := by simp
        _ ≤ ∑ i ∈ H, π i := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
    have h2 : ∑ i ∈ H, π i ≤ 1 := by
      rw [← hπ.2]
      exact Finset.sum_le_univ_sum_of_nonneg fun i => hπ.1 i
    rw [le_div_iff₀ hη0]; linarith
  -- Step 1: choose signs on `H` so `0 ≤ D ≤ 1/3`
  have hex_sH : ∃ sH : Fin m → ℝ, (∀ i, sH i = 1 ∨ sH i = -1) ∧
      0 ≤ ∑ i ∈ H, π i * sH i ∧ ∑ i ∈ H, π i * sH i ≤ 1 / 3 := by
    have hgrad := minimizer_grad_structure hm hlam hA hy_min hπ hπ_eq hπ_max
    have hex_abs : ∃ s0 : Fin m → ℝ, (∀ i, s0 i = 1 ∨ s0 i = -1) ∧
        |∑ i ∈ H, π i * s0 i| ≤ 1 / 3 := by
      rcases hgrad with hall | ⟨i₀, hi₀_eq, hrest⟩
      · exact exists_greedy_signs_finset H π (by norm_num)
          (fun i _ => hπ.1 i) (fun i _ => hall i)
      · have hi₀_mem : i₀ ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
        obtain ⟨s1, hs1, habs1⟩ := exists_greedy_signs_finset (H.erase i₀) π (by norm_num)
          (fun i _ => hπ.1 i) (fun i hi => hrest i (Finset.mem_erase.mp hi).1)
        let acc := ∑ i ∈ H.erase i₀, π i * s1 i
        let s_i0 : ℝ := if acc ≤ 0 then 1 else -1
        let s0 := Function.update s1 i₀ s_i0
        have hs0_pm : ∀ i, s0 i = 1 ∨ s0 i = -1 := by
          intro i
          by_cases hi : i = i₀
          · rw [hi]; by_cases hacc : acc ≤ 0 <;> simp [s0, s_i0, hacc]
          · rw [show s0 i = s1 i from Function.update_of_ne hi _ _]; exact hs1 i
        refine ⟨s0, hs0_pm, ?_⟩
        have hsum : ∑ i ∈ H, π i * s0 i = π i₀ * s_i0 + acc := by
          rw [← Finset.add_sum_erase H (fun i => π i * s0 i) hi₀_mem]
          congr 1
          · simp [s0]
          · refine Finset.sum_congr rfl fun i hi => ?_
            simp [s0, Function.update_of_ne (Finset.mem_erase.mp hi).1]
        rw [hsum, hi₀_eq]
        rw [abs_le] at habs1 ⊢
        dsimp [s_i0]; split_ifs <;> (constructor <;> linarith)
    obtain ⟨s0, hs0, habs⟩ := hex_abs
    by_cases hnn : 0 ≤ ∑ i ∈ H, π i * s0 i
    · exact ⟨s0, hs0, hnn, (abs_le.mp habs).2⟩
    · refine ⟨fun i => -s0 i, fun i => by rcases hs0 i with h | h <;> simp [h], ?_, ?_⟩
      · have : ∑ i ∈ H, π i * (-s0 i) = -(∑ i ∈ H, π i * s0 i) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [this]; linarith
      · have : ∑ i ∈ H, π i * (-s0 i) = -(∑ i ∈ H, π i * s0 i) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [this]; linarith [(abs_le.mp habs).1]
  obtain ⟨sH, hsH_pm, hD0, hD1⟩ := hex_sH
  let D := ∑ i ∈ H, π i * sH i
  have hT_nn : 0 ≤ T := Finset.sum_nonneg fun i _ => hπ.1 i
  have hT_le1 : T ≤ 1 := by
    rw [← hπ.2]; exact Finset.sum_le_univ_sum_of_nonneg fun i => hπ.1 i
  -- Common Step-2 inequality for any full sign vector `s` agreeing with `sH` on `H`
  have hstep_V : ∀ (s : Fin m → ℝ), (∀ i, s i = 1 ∨ s i = -1) → (∀ i ∈ H, s i = sH i) →
      ∀ b : ℝ, (b = 1 ∨ b = -1) →
      hybridPot hm lam A (fun i => x i + b * s i) - hybridPot hm lam A x ≤
        b * D + (if T = 0 then 0 else
          (T / lam) * Real.log (Real.cosh lam + b * ((∑ i ∈ B, π i * s i) / T) * Real.sinh lam)) +
        2 / (A * η) := by
    intro s hs_pm hs_H b hb
    have hV_le : hybridPot hm lam A (fun i => x i + b * s i) - hybridPot hm lam A x ≤
        conjK lam A (fun i => u i + b * s i) - conjK lam A u := by
      have h1 := hybridPot_le hm hlam hA (fun i => x i + b * s i) y
      have hrew : (fun i => x i + b * s i - y i) = fun i => u i + b * s i := by
        ext i; dsimp [u]; ring
      rw [hrew] at h1
      linarith [hy_eq]
    have hsplit := conjK_step_split hm0 hlam hA hπ hπ_eq hπ_max H s hs_pm b hb
    have hD_eq : ∑ i ∈ H, π i * s i = D :=
      Finset.sum_congr rfl fun i hi => by rw [hs_H i hi]
    have h2H_le : 2 * (H.card : ℝ) / A ≤ 2 / (A * η) := by
      calc 2 * (H.card : ℝ) / A ≤ 2 * (1 / η) / A :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH_card
                (by norm_num)) (le_of_lt hA)
        _ = 2 / (A * η) := by field_simp [ne_of_gt hA, ne_of_gt hη0]
    rw [hD_eq] at hsplit
    linarith
  have hK_lam_nn : 0 ≤ K_lam := by
    dsimp [K_lam]
    have hs0 : 0 ≤ Real.sinh lam := by
      rw [Real.sinh_eq]; linarith [Real.exp_le_exp.2 (show -lam ≤ lam by linarith)]
    exact div_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) hs0) (le_of_lt hlam)
  -- Step 3: choose signs on `B` depending on `T ≤ D` vs `D < T`
  by_cases hTD : T ≤ D
  · -- Case 1: set `s i = -1` on `B`
    let s : Fin m → ℝ := fun i => if i ∈ H then sH i else -1
    let s_b : Fin m → Bool := fun i => decide (s i = 1)
    have hs_pm : ∀ i, s i = 1 ∨ s i = -1 := fun i => by
      dsimp [s]; split_ifs with hi
      · exact hsH_pm i
      · exact Or.inr rfl
    have hs_eq : ∀ i, (if s_b i then (1 : ℝ) else -1) = s i := fun i => by
      by_cases h1 : s i = 1
      · simp [s_b, h1]
      · rcases hs_pm i with h | h
        · exact absurd h h1
        · simp [s_b, h]; norm_num
    refine ⟨s_b, ?_⟩
    dsimp only
    have hplus : (fun i => x i + (if s_b i then (1 : ℝ) else -1)) = fun i => x i + 1 * s i := by
      ext i; rw [hs_eq i, one_mul]
    have hminus : (fun i => x i - (if s_b i then (1 : ℝ) else -1)) = fun i => x i + (-1) * s i := by
      ext i; rw [hs_eq i]; ring
    rw [hplus, hminus]
    have hboth : ∀ b : ℝ, (b = 1 ∨ b = -1) →
        hybridPot hm lam A (fun i => x i + b * s i) - hybridPot hm lam A x ≤
          b * (D - T) + 2 / (A * η) := by
      intro b hb
      have hst := hstep_V s hs_pm (fun i hi => ite_eq_left hi) b hb
      by_cases hT0 : T = 0
      · rw [ite_eq_left hT0, add_zero] at hst; rw [hT0, sub_zero]; exact hst
      · rw [ite_eq_right hT0] at hst
        have hzB : ∑ i ∈ B, π i * s i = -T := by
          dsimp [T, s]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hnotH : i ∉ H := Finset.mem_compl.mp hi
          rw [ite_eq_right hnotH]; ring
        rw [hzB, neg_div, div_self hT0] at hst
        have hlog_eq : Real.log (Real.cosh lam + b * (-1) * Real.sinh lam) = -b * lam := by
          rcases hb with rfl | rfl
          · have : Real.cosh lam + 1 * (-1) * Real.sinh lam = Real.exp (-lam) := by
              rw [Real.cosh_eq, Real.sinh_eq]; ring
            rw [this, Real.log_exp]; ring
          · have : Real.cosh lam + (-1) * (-1) * Real.sinh lam = Real.exp lam := by
              rw [Real.cosh_eq, Real.sinh_eq]; ring
            rw [this, Real.log_exp]; ring
        rw [hlog_eq] at hst
        have hcancel : T / lam * (-b * lam) = -(b * T) := by field_simp [ne_of_gt hlam]
        rw [hcancel] at hst
        linarith
    have h1 := hboth 1 (Or.inl rfl)
    have h2 := hboth (-1) (Or.inr rfl)
    have hch_le : Real.cosh (κ * (D - T)) ≤ Real.cosh (κ / 3) := by
      have harg_le : κ * (D - T) ≤ κ / 3 := by nlinarith
      have harg_nn : 0 ≤ κ * (D - T) := mul_nonneg (le_of_lt hκ) (by linarith)
      rw [Real.cosh_eq, Real.cosh_eq]
      have h_e1 : Real.exp (κ * (D - T)) ≤ Real.exp (κ / 3) := Real.exp_le_exp.2 harg_le
      have h_prod1 : Real.exp (κ * (D - T)) * Real.exp (-(κ * (D - T))) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h_prod2 : Real.exp (κ / 3) * Real.exp (-(κ / 3)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      -- `t + 1/t` is increasing for `t ≥ 1`
      have ht1 : 1 ≤ Real.exp (κ * (D - T)) := Real.one_le_exp harg_nn
      have hdiff_nn : 0 ≤ (Real.exp (κ / 3) - Real.exp (κ * (D - T))) *
          (Real.exp (κ / 3) * Real.exp (κ * (D - T)) - 1) :=
        mul_nonneg (by linarith) (by nlinarith)
      have hid : (Real.exp (κ / 3) + Real.exp (-(κ / 3))) -
          (Real.exp (κ * (D - T)) + Real.exp (-(κ * (D - T)))) =
          (Real.exp (κ / 3) - Real.exp (κ * (D - T))) *
          (Real.exp (κ / 3) * Real.exp (κ * (D - T)) - 1) /
          (Real.exp (κ / 3) * Real.exp (κ * (D - T))) := by
        have hp1 : Real.exp (κ / 3) ≠ 0 := ne_of_gt (Real.exp_pos _)
        have hp2 : Real.exp (κ * (D - T)) ≠ 0 := ne_of_gt (Real.exp_pos _)
        field_simp [hp1, hp2]
        nlinarith [h_prod1, h_prod2]
      have hquot_nn : 0 ≤ (Real.exp (κ / 3) - Real.exp (κ * (D - T))) *
          (Real.exp (κ / 3) * Real.exp (κ * (D - T)) - 1) /
          (Real.exp (κ / 3) * Real.exp (κ * (D - T))) :=
        div_nonneg hdiff_nn (le_of_lt (mul_pos (Real.exp_pos _) (Real.exp_pos _)))
      linarith
    have hKη : 0 ≤ K_lam * η := mul_nonneg hK_lam_nn (le_of_lt hη0)
    have he1 : Real.exp (κ * hybridPot hm lam A (fun i => x i + 1 * s i)) ≤
        Real.exp (κ * hybridPot hm lam A x + κ * eps) * Real.exp (κ * (D - T)) := by
      rw [← Real.exp_add, Real.exp_le_exp]; dsimp [eps]; nlinarith [h1, hKη]
    have he2 : Real.exp (κ * hybridPot hm lam A (fun i => x i + (-1) * s i)) ≤
        Real.exp (κ * hybridPot hm lam A x + κ * eps) * Real.exp (-(κ * (D - T))) := by
      rw [← Real.exp_add, Real.exp_le_exp]; dsimp [eps]; nlinarith [h2, hKη]
    calc (Real.exp (κ * hybridPot hm lam A (fun i => x i + 1 * s i)) +
          Real.exp (κ * hybridPot hm lam A (fun i => x i + (-1) * s i))) / 2
        ≤ Real.exp (κ * hybridPot hm lam A x + κ * eps) * Real.cosh (κ * (D - T)) := by
          rw [Real.cosh_eq]; linarith
      _ ≤ Real.exp (κ * hybridPot hm lam A x + κ * eps) * Real.cosh (κ / 3) :=
          mul_le_mul_of_nonneg_left hch_le (le_of_lt (Real.exp_pos _))
      _ ≤ Real.exp (κ * hybridPot hm lam A x + κ * eps) *
          max (Real.cosh (κ / 3)) ((Real.cosh lam) ^ (κ / lam)) :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (le_of_lt (Real.exp_pos _))
  · -- Case 2: `D < T` (so `T > 0`); pick continuous cancellation `zStar = -T * tanh(lam * D / T) /
    -- tanh lam ∈ (-T, 0]`
    push Not at hTD
    have hTpos : 0 < T := lt_of_le_of_lt hD0 hTD
    have hTne : T ≠ 0 := ne_of_gt hTpos
    have hsh_pos : 0 < Real.sinh lam := by
      rw [Real.sinh_eq]
      have hgt : Real.exp (-lam) < Real.exp lam := Real.exp_lt_exp.2 (by linarith)
      linarith
    have hth_pos : 0 < Real.tanh lam := by
      rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos hsh_pos (Real.cosh_pos lam)
    -- `tanh(lam * D / T) < tanh lam` since `0 ≤ lam * D / T < lam`
    have harg_lt : lam * D / T < lam := by
      rw [div_lt_iff₀ hTpos]; nlinarith
    have harg_nn : 0 ≤ lam * D / T := div_nonneg (mul_nonneg (le_of_lt hlam) hD0) (le_of_lt hTpos)
    have hth_mono : ∀ u v : ℝ, 0 ≤ u → u ≤ v → Real.tanh u ≤ Real.tanh v := by
      intro u v _ huv
      rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.sinh_eq,
          Real.cosh_eq, Real.cosh_eq]
      have hcu : 0 < (Real.exp u + Real.exp (-u)) / 2 := by
        rw [← Real.cosh_eq]
        exact Real.cosh_pos u
      have hcv : 0 < (Real.exp v + Real.exp (-v)) / 2 := by
        rw [← Real.cosh_eq]
        exact Real.cosh_pos v
      rw [div_le_div_iff₀ hcu hcv]
      have hpu : Real.exp u * Real.exp (-u) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hpv : Real.exp v * Real.exp (-v) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have heuv : Real.exp u ≤ Real.exp v := Real.exp_le_exp.2 huv
      have hneguv : Real.exp (-v) ≤ Real.exp (-u) := Real.exp_le_exp.2 (by linarith)
      have h1 : Real.exp u * Real.exp (-v) ≤ 1 := by
        calc Real.exp u * Real.exp (-v) ≤ Real.exp v * Real.exp (-v) :=
              mul_le_mul_of_nonneg_right heuv (le_of_lt (Real.exp_pos _))
          _ = 1 := hpv
      have h2 : 1 ≤ Real.exp v * Real.exp (-u) := by
        calc 1 = Real.exp u * Real.exp (-u) := hpu.symm
          _ ≤ Real.exp v * Real.exp (-u) :=
              mul_le_mul_of_nonneg_right heuv (le_of_lt (Real.exp_pos _))
      nlinarith
    have hth_nn : 0 ≤ Real.tanh (lam * D / T) := by
      have := hth_mono 0 (lam * D / T) le_rfl harg_nn
      simpa [Real.tanh_eq_sinh_div_cosh] using this
    have hth_le : Real.tanh (lam * D / T) ≤ Real.tanh lam := hth_mono _ _ harg_nn (le_of_lt harg_lt)
    let zStar : ℝ := -T * (Real.tanh (lam * D / T) / Real.tanh lam)
    have hz1 : -T ≤ zStar := by
      have hrat : Real.tanh (lam * D / T) / Real.tanh lam ≤ 1 := (div_le_one hth_pos).2 hth_le
      dsimp [zStar]; nlinarith
    have hz2 : zStar ≤ 0 := by
      have hrat : 0 ≤ Real.tanh (lam * D / T) / Real.tanh lam :=
          div_nonneg hth_nn (le_of_lt hth_pos)
      dsimp [zStar]; nlinarith
    -- Pick signs `sB` on `B` with `|z - zStar| ≤ η`
    have hwB_le : ∀ i ∈ B, π i ≤ η := fun i hi => by
      have hnotH : i ∉ H := Finset.mem_compl.mp hi
      simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotH
      exact le_of_lt hnotH
    obtain ⟨sB, hsB_pm, hdist_z⟩ :=
      exists_signs_near_target B π (le_of_lt hη0) (fun i _ => hπ.1 i) hwB_le zStar hz1 (by linarith)
    let s : Fin m → ℝ := fun i => if i ∈ H then sH i else sB i
    let s_b : Fin m → Bool := fun i => decide (s i = 1)
    have hs_pm : ∀ i, s i = 1 ∨ s i = -1 := fun i => by
      dsimp [s]; split_ifs
      · exact hsH_pm i
      · exact hsB_pm i
    have hs_eq : ∀ i, (if s_b i then (1 : ℝ) else -1) = s i := fun i => by
      by_cases h1 : s i = 1
      · simp [s_b, h1]
      · rcases hs_pm i with h | h
        · exact absurd h h1
        · simp [s_b, h]; norm_num
    refine ⟨s_b, ?_⟩
    dsimp only
    have hplus : (fun i => x i + (if s_b i then (1 : ℝ) else -1)) = fun i => x i + 1 * s i := by
      ext i; rw [hs_eq i, one_mul]
    have hminus : (fun i => x i - (if s_b i then (1 : ℝ) else -1)) = fun i => x i + (-1) * s i := by
      ext i; rw [hs_eq i]; ring
    rw [hplus, hminus]
    let z := ∑ i ∈ B, π i * s i
    have hz_eq_sB : z = ∑ i ∈ B, π i * sB i := Finset.sum_congr rfl fun i hi => by
      simp [s, Finset.mem_compl.mp hi]
    rw [← hz_eq_sB] at hdist_z
    have hz_bounds : |z| ≤ T := by
      dsimp [z, T]
      calc |∑ i ∈ B, π i * s i| ≤ ∑ i ∈ B, |π i * s i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ B, π i := Finset.sum_congr rfl fun i _ => by
            rw [abs_mul, abs_of_nonneg (hπ.1 i)]
            rcases hs_pm i with h | h <;> simp [h]
    -- Combine for both branches `b = ±1` using `light_cancel_bound`
    have hbranch : ∀ b : ℝ, (b = 1 ∨ b = -1) →
        Real.exp (κ * hybridPot hm lam A (fun i => x i + b * s i)) ≤
          Real.exp (κ * hybridPot hm lam A x + κ * eps) * (Real.cosh lam) ^ (κ / lam) := by
      intro b hb
      have hst := hstep_V s hs_pm (fun i hi => ite_eq_left hi) b hb
      rw [ite_eq_right hTne] at hst
      have hfb := light_cancel_bound hlam hD0 hTD hT_le1 hz_bounds hdist_z b hb
      have hinc : hybridPot hm lam A (fun i => x i + b * s i) ≤
          hybridPot hm lam A x + (Real.log (Real.cosh lam) / lam + eps) := by
        have h1 : hybridPot hm lam A (fun i => x i + b * s i) - hybridPot hm lam A x ≤
            (Real.log (Real.cosh lam) / lam + K_lam * η) + 2 / (A * η) :=
          le_trans hst (add_le_add hfb le_rfl)
        have heps_def : eps = 2 / (A * η) + K_lam * η := rfl
        linarith only [h1, heps_def]
      have hrpow : (Real.cosh lam) ^ (κ / lam) = Real.exp (κ *
          (Real.log (Real.cosh lam) / lam)) := by
        rw [Real.rpow_def_of_pos (Real.cosh_pos lam)]
        congr 1; ring
      rw [hrpow, ← Real.exp_add, Real.exp_le_exp]
      have hmul := mul_le_mul_of_nonneg_left hinc (le_of_lt hκ)
      linarith only [hmul]
    have hb1 := hbranch 1 (Or.inl rfl)
    have hb2 := hbranch (-1) (Or.inr rfl)
    calc (Real.exp (κ * hybridPot hm lam A (fun i => x i + 1 * s i)) +
          Real.exp (κ * hybridPot hm lam A (fun i => x i + (-1) * s i))) / 2
        ≤ Real.exp (κ * hybridPot hm lam A x + κ * eps) * (Real.cosh lam) ^ (κ / lam) := by linarith
      _ ≤ Real.exp (κ * hybridPot hm lam A x + κ * eps) *
          max (Real.cosh (κ / 3)) ((Real.cosh lam) ^ (κ / lam)) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (le_of_lt (Real.exp_pos _))

end InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport
