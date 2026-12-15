import InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport.Analytics

/-!
# Attainment, uniqueness and duality for BSC feedback

The model is that of `G4-BSC`, equations (1) and (2). The error is minimized over a
finite, nonempty set of codes when $m>0$. Both branches agree at the critical rate.
The dual formula uses the entire interval $a\ge 1$.
-/

namespace InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport

/-- A positive message count suffices for attainment, even at block length zero. -/
theorem minAvgErrorProb_attained {m n : ℕ} (hm : 0 < m) (p : ℝ) :
    ∃ (enc : FeedbackEncoder m n) (dec : Decoder m n),
      minAvgErrorProb p n m = avgErrorProb p enc dec := by
  classical
  let codes : Finset (FeedbackEncoder m n × Decoder m n) := Finset.univ
  have hne : codes.Nonempty :=
    ⟨⟨fun _ _ _ => false, fun _ => ⟨0, hm⟩⟩, Finset.mem_univ _⟩
  obtain ⟨⟨enc, dec⟩, _, hmin⟩ :=
    Finset.exists_min_image codes (fun c => avgErrorProb p c.1 c.2) hne
  refine ⟨enc, dec, IsLeast.csInf_eq ⟨⟨enc, dec, rfl⟩, ?_⟩⟩
  rintro _ ⟨other, decode, rfl⟩
  exact hmin (other, decode) (Finset.mem_univ _)

/-- The sphere-packing parameter is unique for each interior rate. -/
theorem existsUnique_RParam_eq {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 < R) (hRC : R < bscCapacity p) :
    ∃! a : ℝ, 1 < a ∧ RParam p a = R := by
  obtain ⟨a, ha, he⟩ := exists_unique_RParam_eq hp0 hp1 hR0 hRC
  refine ⟨a, ⟨ha, he⟩, ?_⟩
  rintro b ⟨hb, hbe⟩
  exact (strictAntiOn_RParam hp0 hp1).injOn hb.le ha.le (hbe.trans he.symm)

/-- Uniqueness holds on the whole domain $a>1$. The witness in `exists_unique_aStar`
also satisfies the stronger inequality $a>3$. -/
theorem existsUnique_aStar {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    ∃! a : ℝ, 1 < a ∧ B_func p a = zeroRateExp p := by
  obtain ⟨a, ha, he⟩ := exists_unique_aStar hp0 hp1
  have ha1 : 1 < a := by linarith
  refine ⟨a, ⟨ha1, he⟩, ?_⟩
  rintro b ⟨hb, hbe⟩
  exact (strictMonoOn_B_func hp0 hp1).injOn hb.le ha1.le (hbe.trans he.symm)

/-- The transition is interior, and the straight line meets the sphere-packing curve. -/
theorem bsc_transition {p a : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (ha : 1 < a) (he : B_func p a = zeroRateExp p) :
    0 < RParam p a ∧ RParam p a < bscCapacity p ∧
      spherePackingExp p (RParam p a) = zeroRateExp p - (a - 1) * RParam p a := by
  refine ⟨RParam_pos hp0 hp1 ha.le, ?_, ?_⟩
  · rw [← RParam_one hp0 hp1]
    exact strictAntiOn_RParam hp0 hp1 (Set.mem_Ici.mpr le_rfl) ha.le ha
  · rw [spherePackingExp_RParam hp0 hp1 ha.le, he]

/-- The supremum in equation (2) equals the infimum in equation (1). -/
theorem tangentBound_eq_dual {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 < R) (hRC : R < bscCapacity p) :
    tangentBound p R =
      sSup {v : ℝ | ∃ a : ℝ, 1 ≤ a ∧
        v = min (zeroRateExp p) (B_func p a) - (a - 1) * R} := by
  obtain ⟨a, ha, he⟩ := exists_dual_attaining_tangentBound hp0 hp1 hR0 hRC
  symm
  apply IsGreatest.csSup_eq
  refine ⟨⟨a, ha, he.symm⟩, ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  apply le_csInf
  · have ht : R / bscCapacity p ≤ 1 := (div_le_one (bscCapacity_pos hp0 hp1)).2 hRC.le
    exact ⟨_, 1, ⟨ht, le_rfl⟩, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact dual_le_primal hp0 hp1 hR0 hRC ht.1 ht.2 hb

end InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport
