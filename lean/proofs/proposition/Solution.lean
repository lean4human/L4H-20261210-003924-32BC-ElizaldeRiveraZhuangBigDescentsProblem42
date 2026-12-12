-- trureturing-ref: b253d330cf4d798996da941c53ba792e34f46e40
import Target
import D5.S3.Combinatorics.BigDescents.DistributionAssembly

open D5.S3.Combinatorics.BigDescents
open D5.S3.Combinatorics.Nonnesting

theorem wishpool_solution : wishpool_target_prop := by
  intro P hP hcard
  obtain ⟨Q, hQ, hQP, hfrequency⟩ := problem42_distribution_set P hP hcard
  refine ⟨Q, hQ, hQP, ?_⟩
  intro n k
  have hcount : ERZ42Frequency P n k = problem42Coefficient Q n k := by
    simpa [ERZ42Frequency, ERZ42Occurs, NonnestingDefs.Occurs,
      NonnestingDefs.letters, D5.S3.Combinatorics.ArrowWilfDefs.Contains] using hfrequency n k
  rw [hcount]
  by_cases hF : [1, 2, 3] ∈ Q ∧ [3, 2, 1] ∈ Q
  · simp only [ERZ42Coefficient, problem42Coefficient, problem42Case, hF, if_true] <;> rfl
  by_cases hL : [2, 3, 1] ∈ Q ∧ [3, 1, 2] ∈ Q
  · simp only [ERZ42Coefficient, problem42Coefficient, problem42Case, hF, hL,
      if_false, if_true]
    -- The two catalogs filter the same ordered list of six patterns.
    with_unfolding_all
      change caseLCoefficient (ERZ42PatternList Q) n k =
        ERZ42LayeredCoefficient (ERZ42PatternList Q) n k
    by_cases hk : k = 0
    · simp only [caseLCoefficient, ERZ42LayeredCoefficient, if_pos hk] <;>
        apply Finset.sum_congr rfl
      all_goals
        intro j _
        let cp := (ERZ42PatternList Q).map (ERZ42Complement 3)
        with_unfolding_all
          change caseCCoefficient (cp.contains [3, 2, 1]) (cp.contains [1, 2, 3])
              (cp.contains [3, 1, 2]) (cp.contains [2, 3, 1]) n j =
            ERZ42SkewCoefficient (cp.contains [3, 2, 1]) (cp.contains [1, 2, 3])
              (cp.contains [3, 1, 2]) (cp.contains [2, 3, 1]) n j
        rfl'
    · simp only [caseLCoefficient, ERZ42LayeredCoefficient, if_neg hk]
  by_cases hC : [1, 3, 2] ∈ Q ∧ [2, 1, 3] ∈ Q
  · simp only [ERZ42Coefficient, problem42Coefficient, problem42Case,
      if_neg hF, if_neg hL, if_pos hC]
    unfold caseCCoefficient ERZ42SkewCoefficient
    refine Finset.sum_congr ?_ ?_
    · rfl'
    · intro m _
      rfl'
  · simp only [ERZ42Coefficient, problem42Coefficient, problem42Case, hF, hL, hC,
      if_false] <;> rfl
