import KochSnowflake.Construction

/-! # Hausdorff dimension upper bound and zero boundary area. -/

open Filter
open scoped Topology MeasureTheory ENNReal NNReal

namespace KochSnowflake

/-! ## 4. Hausdorff measure and dimension: mathlib definitions -/

/-- Two-dimensional Hausdorff measure of the boundary; this is *not*
    the positive area of the filled-in snowflake. -/
noncomputable def boundaryArea : ℝ≥0∞ :=
  μH[2] snowflakeBoundary

/-- One-dimensional Hausdorff measure of the boundary. -/
noncomputable def boundaryLength : ℝ≥0∞ :=
  μH[1] snowflakeBoundary

/-- Finite self-similar covers imply zero d-dimensional measure whenever
    their total cost decreases geometrically. No dimension lower bound is used. -/
lemma side_measure_zero_of_ratio (d : ℝ) (hd : 0 ≤ d)
    (hr : (4 : ℝ≥0∞) * (1 / 3 : ℝ≥0∞) ^ d < 1) : μH[d] sideLimit = 0 := by
  let D := Metric.ediam sideLimit
  have hD : D ≠ ⊤ := sideLimit_compact.isBounded.ediam_ne_top
  have ht : Tendsto (fun n : ℕ => (1 / 3 : ℝ≥0∞) ^ n * D) atTop (nhds 0) := by
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num [ENNReal.div_lt_iff] : (1 / 3 : ℝ≥0∞) < 1)) (Or.inr hD)
  have hcover := MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum d sideLimit
    (fun n : ℕ => (1 / 3 : ℝ≥0∞) ^ n * D) ht levelPiece
    (Eventually.of_forall levelPiece_diameter_le) (Eventually.of_forall levelPieces_cover)
  have hcost (n : ℕ) : (∑ w : LevelWord n, Metric.ediam (levelPiece n w) ^ d) ≤
      D ^ d * ((4 : ℝ≥0∞) * (1 / 3 : ℝ≥0∞) ^ d) ^ n := by
    calc
      _ ≤ ∑ _w : LevelWord n, ((1 / 3 : ℝ≥0∞) ^ n * D) ^ d :=
        Finset.sum_le_sum fun w _ => ENNReal.rpow_le_rpow (levelPiece_diameter_le n w) hd
      _ = D ^ d * ((4 : ℝ≥0∞) * (1 / 3 : ℝ≥0∞) ^ d) ^ n := by
        have hp : ((1 / 3 : ℝ≥0∞) ^ n) ^ d = ((1 / 3 : ℝ≥0∞) ^ d) ^ n := by
          rw [← ENNReal.rpow_natCast_mul, mul_comm (n : ℝ), ENNReal.rpow_mul_natCast]
        simp only [Finset.sum_const, Finset.card_univ, levelWord_card, nsmul_eq_mul,
          Nat.cast_pow, Nat.cast_ofNat, ENNReal.mul_rpow_of_nonneg _ _ hd, hp, mul_pow]
        ring
  have hlim : Tendsto (fun n : ℕ => D ^ d * ((4 : ℝ≥0∞) * (1 / 3 : ℝ≥0∞) ^ d) ^ n)
      atTop (nhds 0) := by
    simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr)
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg hd hD))
  apply le_antisymm _ bot_le
  calc
    μH[d] sideLimit ≤ _ := hcover
    _ ≤ _ := liminf_le_liminf (Eventually.of_forall hcost)
    _ = 0 := hlim.liminf_eq

lemma side_three_halves_measure_zero : μH[(3 / 2 : ℝ)] sideLimit = 0 := by
  apply side_measure_zero_of_ratio _ (by norm_num)
  apply (ENNReal.rpow_lt_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.rpow_mul]
  norm_num [ENNReal.rpow_natCast, ← ENNReal.inv_pow, ← div_eq_mul_inv, ENNReal.div_lt_iff]

/-- The critical exponent is positive and strictly between one and two. -/
lemma similarity_dimension_bounds :
    1 < Real.log 4 / Real.log 3 ∧ Real.log 4 / Real.log 3 < 2 := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  constructor
  · apply (lt_div_iff₀ h3).mpr
    simpa using Real.strictMonoOn_log (by norm_num : (3 : ℝ) ∈ Set.Ioi 0)
      (by norm_num : (4 : ℝ) ∈ Set.Ioi 0) (by norm_num : (3 : ℝ) < 4)
  · apply (div_lt_iff₀ h3).mpr
    have h : Real.log 4 < Real.log ((3 : ℝ) ^ 2) :=
      Real.strictMonoOn_log (by norm_num) (by norm_num) (by norm_num)
    simpa [Real.log_pow] using h

/-- The critical exponent balances the four similarities. -/
lemma critical_ratio : (4 : ℝ≥0∞) *
    (1 / 3 : ℝ≥0∞) ^ (Real.log 4 / Real.log 3) = 1 := by
  have h3 : Real.log 3 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 3))
  have hp : (1 / 3 : ℝ) ^ (Real.log 4 / Real.log 3) = 1 / 4 := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have he : Real.log (1 / 3 : ℝ) * (Real.log 4 / Real.log 3) = - Real.log 4 := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
      field_simp
    rw [he, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have he : (1 / 3 : ℝ≥0∞) ^ (Real.log 4 / Real.log 3) = 1 / 4 := by
    have h := ENNReal.ofReal_rpow_of_pos (p := Real.log 4 / Real.log 3)
      (by norm_num : (0 : ℝ) < 1 / 3)
    rw [hp] at h
    simpa [ENNReal.ofReal_div_of_pos, ENNReal.ofReal_ofNat] using h
  rw [he]
  rw [one_div, ← div_eq_mul_inv]
  exact ENNReal.div_self (by norm_num) (by norm_num)

/-- The upper half of the exact dimension formula is independent of the
    unproved lower half. See Hutchinson §5.1(4)(i). -/
lemma side_dimension_le_similarity :
    dimH sideLimit ≤ ENNReal.ofReal (Real.log 4 / Real.log 3) := by
  apply dimH_le
  intro d hd
  by_contra h
  have hlt : ENNReal.ofReal (Real.log 4 / Real.log 3) < (d : ℝ≥0∞) := lt_of_not_ge h
  have hreal : Real.log 4 / Real.log 3 < (d : ℝ) := by
    by_contra hh
    have hle : (d : ℝ) ≤ Real.log 4 / Real.log 3 := le_of_not_gt hh
    have he := ENNReal.ofReal_le_ofReal hle
    exact (not_le_of_gt hlt) (by simpa using he)
  have hr : (4 : ℝ≥0∞) * (1 / 3 : ℝ≥0∞) ^ (d : ℝ) < 1 := by
    calc
      _ < (4 : ℝ≥0∞) * (1 / 3 : ℝ≥0∞) ^ (Real.log 4 / Real.log 3) := by
        simpa only [mul_comm (4 : ℝ≥0∞)] using
          ENNReal.mul_lt_mul_left (a := (4 : ℝ≥0∞)) (by norm_num) (by norm_num)
            (ENNReal.rpow_lt_rpow_of_exponent_gt (by norm_num)
              (by norm_num [ENNReal.div_lt_iff]) hreal)
      _ = 1 := critical_ratio
  have hz := side_measure_zero_of_ratio d d.property hr
  rw [hz] at hd
  exact ENNReal.zero_ne_top hd

/-- This upper bound can be proved using the small-diameter
    covers introduced above, even without the exact dimension. -/
theorem side_dimension_lt_two :
    dimH sideLimit < (2 : ℝ≥0∞) := by
  have hd : dimH sideLimit ≤ ((3 / 2 : ℝ≥0) : ℝ≥0∞) :=
    dimH_le_of_hausdorffMeasure_ne_top (d := 3 / 2)
      (by simpa using (show μH[(3 / 2 : ℝ)] sideLimit ≠ ⊤ from by
        rw [side_three_halves_measure_zero]; exact ENNReal.zero_ne_top))
  exact hd.trans_lt (by norm_num [ENNReal.div_lt_iff])

/-- The snowflake boundary and a single side have equal dimension.
    Unlike the preceding geometry lemmas, this follows immediately
    from mathlib's `dimH_union` and `Isometry.dimH_image`. -/
theorem snowflake_dimension_eq_side :
    dimH snowflakeBoundary =
      dimH sideLimit := by
  change dimH
    (sideLimit ∪ (secondSide '' sideLimit) ∪ (thirdSide '' sideLimit)) =
      dimH sideLimit
  simp [dimH_union,
    secondSide_isometry.dimH_image,
    thirdSide_isometry.dimH_image]

/-! ## 5. Main results: fully explicit uses of existing mathlib theorems -/

/-- The Koch snowflake boundary has zero 2-dimensional Hausdorff measure.
    The geometry is used through `side_dimension_lt_two`. -/
theorem koch_zero_area : μH[2] snowflakeBoundary = 0 := by
  have hdim : dimH snowflakeBoundary < (2 : ℝ≥0∞) := by
    rw [snowflake_dimension_eq_side]
    exact side_dimension_lt_two
  exact hausdorffMeasure_of_dimH_lt (d := 2) hdim

/-! ## 6. Optional direct-cover method for zero area -/

/-- Any Hausdorff area bounded by a geometric sequence with ratio 4/9
    must be zero.  This is a reusable quantitative covering lemma. -/
theorem zero_area_of_geometric_bound
    (s : Set Point) (C : ℝ≥0)
    (h : ∀ n : ℕ,
      μH[2] s ≤ (C : ℝ≥0∞) * ((4 / 9 : ℝ≥0∞) ^ n)) :
    μH[2] s = 0 := by
  exact ENNReal.eq_zero_of_le_mul_pow
    (by norm_num [ENNReal.div_lt_iff] : (4 / 9 : ℝ≥0∞) < 1) h

/-- The cover argument above already gives zero area, so `C = 0`
    satisfies this existential bound. This theorem is a consequence of
    that argument, rather than a separate quantitative estimate. -/
theorem snowflake_geometric_area_bound :
    ∃ C : ℝ≥0, ∀ n : ℕ,
      μH[2] snowflakeBoundary ≤
        (C : ℝ≥0∞) * ((4 / 9 : ℝ≥0∞) ^ n) := by
  refine ⟨0, fun n => ?_⟩
  rw [koch_zero_area]
  exact bot_le

/-- Repackages the cover-based zero-area result. The exact dimension
    formula is not used. -/
theorem koch_zero_area_by_covers : μH[2] snowflakeBoundary = 0 := by
  obtain ⟨C, hC⟩ := snowflake_geometric_area_bound
  exact zero_area_of_geometric_bound snowflakeBoundary C hC

end KochSnowflake
