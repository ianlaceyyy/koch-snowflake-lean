import KochSnowflake.Construction

/-! # Infinite Hausdorff length

The four first-level pieces meet only at vertices. Each has one third
of the length of the original side, so a positive finite length is impossible.
-/

open Filter MeasureTheory
open scoped Topology MeasureTheory ENNReal NNReal
open Set

namespace KochSnowflake

private noncomputable def height (z : Point) : ℝ := Real.sqrt 3 * z.im

/-- In coordinates x = re z and y = √3 im z, this is the triangle
    with vertices (0,0), (1,0), and (1/2,1/2). -/
private def triangle : Set Point :=
  {z | 0 ≤ height z ∧ height z ≤ z.re ∧ height z ≤ 1 - z.re}

private lemma branch_coordinates (z : Point) :
    ((branch 0 z).re = z.re / 3 ∧ height (branch 0 z) = height z / 3) ∧
    ((branch 1 z).re = (2 + z.re - height z) / 6 ∧
      height (branch 1 z) = (3 * z.re + height z) / 6) ∧
    ((branch 2 z).re = (3 + z.re + height z) / 6 ∧
      height (branch 2 z) = (3 - 3 * z.re + height z) / 6) ∧
    ((branch 3 z).re = (2 + z.re) / 3 ∧ height (branch 3 z) = height z / 3) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  norm_num [branch, height, omega, Complex.div_re, Complex.div_im,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · ring
  · ring
  · linear_combination (z.re / 6) * hs
  · ring
  · linear_combination ((1 - z.re) / 6) * hs
  · ring
  · ring

private lemma branch_mem_triangle (i : Fin 4) {z : Point} (hz : z ∈ triangle) :
    branch i z ∈ triangle := by
  obtain ⟨hpos, hleft, hright⟩ := hz
  obtain ⟨h0, h1, h2, h3⟩ := branch_coordinates z
  fin_cases i
  · change branch 0 z ∈ triangle
    exact ⟨by rw [h0.2]; linarith, by rw [h0.2, h0.1]; linarith,
      by rw [h0.2, h0.1]; linarith⟩
  · change branch 1 z ∈ triangle
    exact ⟨by rw [h1.2]; linarith, by rw [h1.2, h1.1]; linarith,
      by rw [h1.2, h1.1]; linarith⟩
  · change branch 2 z ∈ triangle
    exact ⟨by rw [h2.2]; linarith, by rw [h2.2, h2.1]; linarith,
      by rw [h2.2, h2.1]; linarith⟩
  · change branch 3 z ∈ triangle
    exact ⟨by rw [h3.2]; linarith, by rw [h3.2, h3.1]; linarith,
      by rw [h3.2, h3.1]; linarith⟩

private lemma sideLimit_subset_triangle : sideLimit ⊆ triangle := by
  intro z hz
  obtain ⟨a, ha⟩ := hz
  have hheight : Continuous height := continuous_const.mul Complex.continuous_im
  have hclosed : IsClosed triangle :=
    (isClosed_le continuous_const hheight).inter
      ((isClosed_le hheight Complex.continuous_re).inter
        (isClosed_le hheight (continuous_const.sub Complex.continuous_re)))
  apply hclosed.mem_of_tendsto ha
  apply Eventually.of_forall
  clear ha z
  intro n
  induction n generalizing a with
  | zero => norm_num [addressPrefix, triangle, height]
  | succ n ih =>
    rw [prefix_head]
    exact branch_mem_triangle _ (ih _)

private lemma branch_endpoints :
    branch 0 0 = 0 ∧ branch 0 1 = branch 1 0 ∧
      branch 1 1 = branch 2 0 ∧ branch 2 1 = branch 3 0 ∧ branch 3 1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [branch]
  · norm_num [branch]
  · norm_num [branch]
  · apply Complex.ext <;>
      norm_num [branch, omega, Complex.div_re, Complex.div_im, Complex.normSq_apply]; ring
  · norm_num [branch]

private lemma sideApprox_connected (n : ℕ) :
    IsPreconnected (sideApprox n) ∧ (0 : Point) ∈ sideApprox n ∧ (1 : Point) ∈ sideApprox n := by
  induction n with
  | zero =>
    have hseg : baseSegment = (fun x : ℝ => (x : ℂ)) '' Icc 0 1 := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
    rw [sideApprox_zero, hseg]
    refine ⟨isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn, ?_, ?_⟩
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨1, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨hconnected, hzero, hone⟩ := ih
    obtain ⟨h0, h01, h12, h23, h3⟩ := branch_endpoints
    let piece (i : Fin 4) := branch i '' sideApprox n
    have hc (i : Fin 4) : IsPreconnected (piece i) :=
      hconnected.image _ (branch_lipschitz i).continuous.continuousOn
    have hz (i : Fin 4) : branch i 0 ∈ piece i := mem_image_of_mem _ hzero
    have ho (i : Fin 4) : branch i 1 ∈ piece i := mem_image_of_mem _ hone
    have hc01 : IsPreconnected (piece 0 ∪ piece 1) := by
      apply (hc 0).union (branch 0 1) (ho 0) _ (hc 1)
      rw [h01]
      exact hz 1
    have hc012 : IsPreconnected (piece 0 ∪ piece 1 ∪ piece 2) := by
      apply hc01.union (branch 1 1) (Or.inr (ho 1)) _ (hc 2)
      rw [h12]
      exact hz 2
    have hc0123 : IsPreconnected (piece 0 ∪ piece 1 ∪ piece 2 ∪ piece 3) := by
      apply hc012.union (branch 2 1) (Or.inr (ho 2)) _ (hc 3)
      rw [h23]
      exact hz 3
    change IsPreconnected (⋃ i, piece i) ∧ 0 ∈ (⋃ i, piece i) ∧ 1 ∈ (⋃ i, piece i)
    refine ⟨?_, mem_iUnion.mpr ⟨0, h0 ▸ hz 0⟩, mem_iUnion.mpr ⟨3, h3 ▸ ho 3⟩⟩
    have hunion : (⋃ i, piece i) = piece 0 ∪ piece 1 ∪ piece 2 ∪ piece 3 := by
      ext z
      constructor
      · intro hz
        obtain ⟨i, hi⟩ := mem_iUnion.mp hz
        fin_cases i
        · exact Or.inl (Or.inl (Or.inl hi))
        · exact Or.inl (Or.inl (Or.inr hi))
        · exact Or.inl (Or.inr hi)
        · exact Or.inr hi
      · rintro (((h0 | h1) | h2) | h3)
        · exact mem_iUnion.mpr ⟨0, h0⟩
        · exact mem_iUnion.mpr ⟨1, h1⟩
        · exact mem_iUnion.mpr ⟨2, h2⟩
        · exact mem_iUnion.mpr ⟨3, h3⟩
    rw [hunion]
    exact hc0123

private lemma real_part_lipschitz : LipschitzWith 1 Complex.re := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simpa [Real.dist_eq, dist_eq_norm] using Complex.abs_re_le_norm (z - w)

private lemma projection_covers_unit_interval :
    Icc 0 1 ⊆ Complex.re '' sideLimit := by
  intro x hx
  have hclosed : IsClosed (Complex.re '' sideLimit) :=
    (sideLimit_compact.image Complex.continuous_re).isClosed
  rw [← hclosed.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hsmall : ∀ᶠ n in atTop,
      Metric.hausdorffEDist (sideApprox n) sideLimit < ENNReal.ofReal ε :=
    approximations_converge.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))
  obtain ⟨n, hn⟩ := hsmall.exists
  obtain ⟨hc, hzero, hone⟩ := sideApprox_connected n
  have hproj := hc.image _ Complex.continuous_re.continuousOn
  have hxproj : x ∈ Complex.re '' sideApprox n := by
    apply hproj.ordConnected.out (show 0 ∈ Complex.re '' sideApprox n from ⟨0, hzero, by simp⟩)
      (show 1 ∈ Complex.re '' sideApprox n from ⟨1, hone, by simp⟩)
    exact hx
  obtain ⟨z, hz, rfl⟩ := hxproj
  obtain ⟨w, hw, hdist⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hz hn
  have hdist' : dist z w < ε := by
    rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff hε] at hdist
  refine ⟨w.re, mem_image_of_mem _ hw, ?_⟩
  exact lt_of_le_of_lt (by simpa using real_part_lipschitz.dist_le_mul z w) hdist'

private lemma side_length_pos : 0 < μH[1] sideLimit := by
  have hle : μH[1] (Icc (0 : ℝ) 1) ≤ μH[1] sideLimit := by
    calc
      _ ≤ μH[1] (Complex.re '' sideLimit) := measure_mono projection_covers_unit_interval
      _ ≤ _ := by simpa using
        real_part_lipschitz.hausdorffMeasure_image_le (d := 1) zero_le_one sideLimit
  have hinterval : 1 ≤ μH[1] (Icc (0 : ℝ) 1) := by
    have hendpoints : edist (0 : ℝ) 1 ≤ μH[1] (Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.edist_le_hausdorffMeasure (by simp) (by simp)
    simpa only [edist_dist, Real.dist_eq, zero_sub, abs_neg, abs_one, ENNReal.ofReal_one]
      using hendpoints
  exact zero_lt_one.trans_le (hinterval.trans hle)

private lemma eq_real_of_height_zero {z : Point} {x : ℝ}
    (hx : z.re = x) (hy : height z = 0) : z = (x : ℂ) := by
  apply Complex.ext
  · simpa using hx
  · have hroot : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
    have him : z.im = 0 := (mul_eq_zero.mp hy).resolve_left hroot
    simpa using him

/-- Only the three junctions can belong to two different first-level pieces. -/
private lemma branch_overlap (i j : Fin 4) (hij : i < j) :
    (branch i '' sideLimit) ∩ (branch j '' sideLimit) ⊆
      {branch 0 1, branch 1 1, branch 3 0} := by
  intro z hz
  obtain ⟨⟨u, hu, rfl⟩, ⟨v, hv, heq⟩⟩ := hz
  obtain ⟨hup, hul, hur⟩ := sideLimit_subset_triangle hu
  obtain ⟨hvp, hvl, hvr⟩ := sideLimit_subset_triangle hv
  obtain ⟨hu0, hu1, hu2, hu3⟩ := branch_coordinates u
  obtain ⟨hv0, hv1, hv2, hv3⟩ := branch_coordinates v
  fin_cases i <;> fin_cases j <;> norm_num at hij
  · change branch 1 v = branch 0 u at heq
    have hx := congrArg Complex.re heq
    rw [hv1.1, hu0.1] at hx
    have huone : u = 1 := by
      simpa using eq_real_of_height_zero (x := 1) (by linarith) (by linarith)
    rw [huone]
    exact mem_insert _ _
  · change branch 2 v = branch 0 u at heq
    have hx := congrArg Complex.re heq
    rw [hv2.1, hu0.1] at hx
    exfalso
    linarith
  · change branch 3 v = branch 0 u at heq
    have hx := congrArg Complex.re heq
    rw [hv3.1, hu0.1] at hx
    exfalso
    linarith
  · change branch 2 v = branch 1 u at heq
    have hx := congrArg Complex.re heq
    rw [hv2.1, hu1.1] at hx
    have huone : u = 1 := by
      simpa using eq_real_of_height_zero (x := 1) (by linarith) (by linarith)
    rw [huone]
    exact mem_insert_of_mem _ (mem_insert _ _)
  · change branch 3 v = branch 1 u at heq
    have hx := congrArg Complex.re heq
    rw [hv3.1, hu1.1] at hx
    exfalso
    linarith
  · change branch 3 v = branch 2 u at heq
    have hx := congrArg Complex.re heq
    rw [hv3.1, hu2.1] at hx
    have hvzero : v = 0 := by
      simpa using eq_real_of_height_zero (x := 0) (by linarith) (by linarith)
    change branch 2 u ∈ {branch 0 1, branch 1 1, branch 3 0}
    rw [← heq, hvzero]
    exact mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))

private lemma branch_length (i : Fin 4) :
    μH[1] (branch i '' sideLimit) = (1 / 3 : ℝ≥0∞) * μH[1] sideLimit := by
  apply le_antisymm
  · simpa using (branch_lipschitz i).hausdorffMeasure_image_le (d := 1) zero_le_one sideLimit
  · have hinv : AntilipschitzWith 3 (branch i) := by
      apply AntilipschitzWith.of_le_mul_dist
      intro z w
      rw [branch_scales_distance]
      simp
    have h := hinv.le_hausdorffMeasure_image (d := 1) zero_le_one sideLimit
    have h' : μH[1] sideLimit ≤ 3 * μH[1] (branch i '' sideLimit) := by simpa using h
    calc
      (1 / 3 : ℝ≥0∞) * μH[1] sideLimit ≤ (1 / 3 : ℝ≥0∞) *
          (3 * μH[1] (branch i '' sideLimit)) := by gcongr
      _ = μH[1] (branch i '' sideLimit) := by
        rw [← mul_assoc, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

theorem side_infinite_length : μH[1] sideLimit = ⊤ := by
  let μ : Measure Point := μH[1]
  let piece (i : Fin 4) := branch i '' sideLimit
  have : NullSingletonClass μ := Measure.nullSingletonClass_hausdorff _ (by norm_num)
  have hnull : μ ({branch 0 1, branch 1 1, branch 3 0} : Set Point) = 0 :=
    (by simp : ({branch 0 1, branch 1 1, branch 3 0} : Set Point).Countable).measure_zero _
  have hlt (i j : Fin 4) (hij : i < j) : AEDisjoint μ (piece i) (piece j) := by
    change μ (piece i ∩ piece j) = 0
    exact measure_mono_null (branch_overlap i j hij) hnull
  have hd : Pairwise (Function.onFun (AEDisjoint μ) piece) := by
    intro i j hij
    obtain h | h := (lt_or_gt_of_ne hij)
    · exact hlt i j h
    · exact (hlt j i h).symm
  have hm (i : Fin 4) : NullMeasurableSet (piece i) μ :=
    (sideLimit_compact.image (branch_lipschitz i).continuous).isClosed.measurableSet.nullMeasurableSet
  have hfixed : (⋃ i, piece i) = sideLimit := sideLimit_fixed
  have hlength : μ sideLimit = (4 / 3 : ℝ≥0∞) * μ sideLimit := by
    calc
      μ sideLimit = μ (⋃ i, piece i) := by rw [hfixed]
      _ = ∑' i, μ (piece i) := measure_iUnion₀ hd hm
      _ = (4 / 3 : ℝ≥0∞) * μ sideLimit := by
        simp only [tsum_fintype, show ∀ i, μ (piece i) = _ from branch_length,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
        rw [← mul_assoc, div_eq_mul_inv (1 : ℝ≥0∞), one_mul,
          ← div_eq_mul_inv]
  by_contra hfinite
  have hpos : μ sideLimit ≠ 0 := ne_of_gt side_length_pos
  have hcontr : (1 : ℝ≥0∞) = 4 / 3 := by
    apply (ENNReal.mul_left_inj hpos hfinite).mp
    rw [one_mul]
    exact hlength
  have hratio : (1 : ℝ≥0∞) < 4 / 3 := by
    have h : (1 : ℝ≥0) < 4 / 3 := by norm_num
    simpa only [ENNReal.coe_one, ENNReal.coe_div (by norm_num : (3 : ℝ≥0) ≠ 0),
      ENNReal.coe_ofNat] using ENNReal.coe_lt_coe.mpr h
  exact hratio.ne hcontr

/-- One side already has infinite length, so the entire boundary does too. -/
theorem koch_infinite_length : μH[1] snowflakeBoundary = ⊤ := by
  apply top_unique
  rw [← side_infinite_length]
  exact measure_mono (subset_union_left.trans subset_union_left)

end KochSnowflake
