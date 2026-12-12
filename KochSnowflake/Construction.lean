import Mathlib

/-! # The four Koch similarities and the limit curve.

Finite approximations, infinite addresses, and shrinking covers. -/

open Filter
open scoped Topology MeasureTheory ENNReal NNReal

namespace KochSnowflake

abbrev Point := ℂ

/-! ## 1. Explicit geometric construction -/

/-- The unit complex number `exp (iπ/3)`, written using radicals. -/
noncomputable def omega : Point :=
  ((1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I

/-- The third vertex of the *downward* initial equilateral triangle.
    Thus the upward Koch bumps point outside the triangle on its base. -/
noncomputable def thirdVertex : Point :=
  ((1 / 2 : ℝ) : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I

/-- The four similarity maps defining the standard upward Koch curve.
    Each one scales Euclidean distances by exactly `1/3`. -/
noncomputable def branch (i : Fin 4) (z : Point) : Point :=
  if i = 0 then z / 3
  else if i = 1 then (1 / 3 : ℂ) + omega * z / 3
  else if i = 2 then
    (1 / 3 : ℂ) + omega / 3 + (star omega) * z / 3
  else (2 / 3 : ℂ) + z / 3

/-- Initial horizontal unit segment from `0` to `1`. -/
def baseSegment : Set Point :=
  { z | ∃ t : ℝ, t ∈ Set.Icc 0 1 ∧ z = (t : ℂ) }

/-- Apply the four similarities to a subset of the complex plane. -/
noncomputable def sideStep (s : Set Point) : Set Point :=
  ⋃ i : Fin 4, branch i '' s

/-- The n-th polygonal approximation to a single Koch side. -/
noncomputable def sideApprox : ℕ → Set Point
  | 0 => baseSegment
  | n + 1 => sideStep (sideApprox n)

@[simp] theorem sideApprox_zero : sideApprox 0 = baseSegment := rfl

@[simp] theorem sideApprox_succ (n : ℕ) :
    sideApprox (n + 1) = sideStep (sideApprox n) := rfl

/-- The composition `branch (a 0) ∘ ... ∘ branch (a (n-1))`.
    Infinite digit sequences encode points in the limit fractal. -/
noncomputable def addressPrefix (a : ℕ → Fin 4) : ℕ → Point → Point
  | 0 => id
  | n + 1 => (addressPrefix a n) ∘ branch (a n)

/-- The Koch curve as all limits of infinite addresses.  This is an
    explicit set definition, not an assumed abstract attractor. -/
def sideLimit : Set Point :=
  { z | ∃ a : ℕ → Fin 4,
      Tendsto (fun n : ℕ => addressPrefix a n 0) atTop (nhds z) }

/-- Second edge of the initial downward equilateral triangle. -/
noncomputable def secondSide (z : Point) : Point :=
  1 + (thirdVertex - 1) * z

/-- Third edge, going from `thirdVertex` back to `0`. -/
noncomputable def thirdSide (z : Point) : Point :=
  thirdVertex * (1 - z)

/-- The Koch snowflake *boundary*: a union of three Koch curves. -/
noncomputable def snowflakeBoundary : Set Point :=
  sideLimit ∪ (secondSide '' sideLimit) ∪ (thirdSide '' sideLimit)

/-! ## 2. Finite levels, covers, and geometric lemmas -/

/-- A word of length `n` over the four-letter alphabet. -/
abbrev LevelWord (n : ℕ) := Fin n → Fin 4

/-- A finite composition of the four similarity maps. -/
noncomputable def wordMap (w : List (Fin 4)) : Point → Point :=
  w.foldr (fun i f => branch i ∘ f) id

/-- A level-`n` copy of the limit curve. -/
noncomputable def levelPiece (n : ℕ) (w : LevelWord n) : Set Point :=
  wordMap (List.ofFn w) '' sideLimit

/-- There are `4^n` digit words, hence that many level-n pieces per side. -/
theorem levelWord_card (n : ℕ) :
    Fintype.card (LevelWord n) = 4 ^ n := by
  simp [LevelWord]

lemma omega_norm : ‖omega‖ = 1 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hn : ‖omega‖ ^ 2 = 1 := by
    rw [Complex.sq_norm]
    norm_num [omega, Complex.normSq_apply]
    nlinarith
  nlinarith [norm_nonneg omega]

lemma thirdVertex_norm : ‖thirdVertex‖ = 1 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hn : ‖thirdVertex‖ ^ 2 = 1 := by
    rw [Complex.sq_norm]
    norm_num [thirdVertex, Complex.normSq_apply]
    nlinarith
  nlinarith [norm_nonneg thirdVertex]

lemma thirdVertex_sub_one_norm : ‖thirdVertex - 1‖ = 1 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hn : ‖(thirdVertex - 1)‖ ^ 2 = 1 := by
    rw [Complex.sq_norm]
    norm_num [thirdVertex, Complex.normSq_apply]
    nlinarith
  nlinarith [norm_nonneg (thirdVertex - 1)]

/-- All four branches contract distances by `1/3`.
    The proof factors each difference and uses the unit norm of `omega`. -/
theorem branch_scales_distance (i : Fin 4) (z w : Point) :
    dist (branch i z) (branch i w) =
      (1 / 3 : ℝ) * dist z w := by
  fin_cases i
  · change dist (branch 0 z) (branch 0 w) = (1 / 3 : ℝ) * dist z w
    have hdiff : branch 0 z - branch 0 w = (z - w) / 3 := by
      simp [branch, sub_div]
    rw [dist_eq_norm, hdiff, norm_div, dist_eq_norm]
    norm_num
    ring
  · change dist (branch 1 z) (branch 1 w) = (1 / 3 : ℝ) * dist z w
    have hdiff : branch 1 z - branch 1 w = omega * (z - w) / 3 := by
      simp [branch]
      ring
    rw [dist_eq_norm, hdiff, norm_div, norm_mul, omega_norm, one_mul, dist_eq_norm]
    norm_num
    ring
  · change dist (branch 2 z) (branch 2 w) = (1 / 3 : ℝ) * dist z w
    have hdiff : branch 2 z - branch 2 w = star omega * (z - w) / 3 := by
      simp [branch]
      ring
    have hrot : ‖star omega‖ = 1 := by rw [norm_star, omega_norm]
    rw [dist_eq_norm, hdiff, norm_div, norm_mul, hrot, one_mul, dist_eq_norm]
    norm_num
    ring
  · change dist (branch 3 z) (branch 3 w) = (1 / 3 : ℝ) * dist z w
    have hdiff : branch 3 z - branch 3 w = (z - w) / 3 := by
      simp [branch]
      ring
    rw [dist_eq_norm, hdiff, norm_div, dist_eq_norm]
    norm_num
    ring

lemma branch_lipschitz (i : Fin 4) : LipschitzWith (1 / 3) (branch i) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simpa using (branch_scales_distance i z w).le

/-- Composing n contractions multiplies their Lipschitz constants. -/
lemma prefix_lipschitz (a : ℕ → Fin 4) (n : ℕ) :
    LipschitzWith ((1 / 3) ^ n) (addressPrefix a n) := by
  induction n with
  | zero => simpa [addressPrefix] using LipschitzWith.id
  | succ n hn =>
    have hcomp : LipschitzWith (((1 / 3 : ℝ≥0) ^ n) * (1 / 3))
        (addressPrefix a n ∘ branch (a n)) := hn.comp (branch_lipschitz (a n))
    rw [pow_succ]
    exact hcomp

lemma branch_zero_bound (i : Fin 4) : dist 0 (branch i 0) ≤ 1 := by
  fin_cases i <;> norm_num [branch, dist_eq_norm, norm_div]
  have h := norm_add_le (1 / 3 : ℂ) (omega / 3)
  norm_num [norm_div, omega_norm] at h
  simpa only [← neg_add, norm_neg, add_comm] using h.trans (by norm_num : (2 / 3 : ℝ) ≤ 1)

lemma prefix_step_bound (a : ℕ → Fin 4) (n : ℕ) :
    dist (addressPrefix a n 0) (addressPrefix a (n + 1) 0) ≤ (1 / 3 : ℝ) ^ n := by
  calc
    _ ≤ ((1 / 3 : ℝ≥0) ^ n : ℝ) * dist 0 (branch (a n) 0) :=
      (prefix_lipschitz a n).dist_le_mul _ _
    _ ≤ (1 / 3 : ℝ) ^ n := by
      simpa using mul_le_mul_of_nonneg_left (branch_zero_bound (a n))
        (show 0 ≤ ((1 / 3 : ℝ≥0) ^ n : ℝ) from pow_nonneg (by norm_num) _)

lemma address_converges (a : ℕ → Fin 4) :
    ∃ z, Tendsto (fun n => addressPrefix a n 0) atTop (nhds z) := by
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_le_geometric (1 / 3 : ℝ) 1 (by norm_num)
  simpa using prefix_step_bound a

/-- The coding map; existence follows from a geometric Cauchy estimate. -/
noncomputable def addressPoint (a : ℕ → Fin 4) : Point := (address_converges a).choose

lemma addressPoint_tendsto (a : ℕ → Fin 4) :
    Tendsto (fun n => addressPrefix a n 0) atTop (nhds (addressPoint a)) :=
  (address_converges a).choose_spec

lemma prefix_error (a : ℕ → Fin 4) (n : ℕ) :
    dist (addressPrefix a n 0) (addressPoint a) ≤ (3 / 2 : ℝ) * (1 / 3 : ℝ) ^ n := by
  have h := dist_le_of_le_geometric_of_tendsto (1 / 3 : ℝ) 1
    (by norm_num) (by simpa using prefix_step_bound a) (addressPoint_tendsto a) n
  convert h using 1; ring

lemma sideLimit_eq_range : sideLimit = Set.range addressPoint := by
  ext z
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, tendsto_nhds_unique (addressPoint_tendsto a) ha⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, addressPoint_tendsto a⟩

lemma prefix_continuous (n : ℕ) : Continuous (fun a : ℕ → Fin 4 => addressPrefix a n 0) := by
  have h : ∀ n, Continuous (fun p : (ℕ → Fin 4) × Point => addressPrefix p.1 n p.2) := by
    intro n
    induction n with
    | zero => simpa [addressPrefix] using continuous_snd
    | succ n hn =>
      have hbc : Continuous (fun q : Fin 4 × Point => branch q.1 q.2) :=
        continuous_prod_of_discrete_left.mpr (fun i => (branch_lipschitz i).continuous)
      have hp : Continuous (fun p : (ℕ → Fin 4) × Point => (p.1 n, p.2)) :=
        ((continuous_apply n).comp continuous_fst).prodMk continuous_snd
      have hb : Continuous (fun p : (ℕ → Fin 4) × Point => branch (p.1 n) p.2) :=
        hbc.comp hp
      exact hn.comp (continuous_fst.prodMk hb)
  exact (h n).comp (continuous_id.prodMk continuous_const)

lemma addressPoint_continuous : Continuous addressPoint := by
  have hu : TendstoUniformly (fun n a => addressPrefix a n 0) addressPoint atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have ht : Tendsto (fun n : ℕ => (3 / 2 : ℝ) * (1 / 3 : ℝ) ^ n) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/3)
        (by norm_num : (1 / 3 : ℝ) < 1)).const_mul (3 / 2 : ℝ)
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn a
    exact lt_of_le_of_lt (by simpa [dist_comm] using prefix_error a n) hn
  exact hu.continuous (Filter.Eventually.of_forall prefix_continuous).frequently

/-- The set of address limits is a compact nonempty Koch curve.
    The coding map is a uniform limit of continuous prefix maps on the
    compact address space; its range is exactly `sideLimit`. -/
theorem sideLimit_compact : IsCompact sideLimit := by
  rw [sideLimit_eq_range]
  exact isCompact_range addressPoint_continuous

theorem sideLimit_nonempty : sideLimit.Nonempty := by
  refine ⟨0, (fun _ => 0), ?_⟩
  have hp : ∀ n, addressPrefix (fun _ => 0) n 0 = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n hn => simpa [addressPrefix, Function.comp_apply, branch] using hn
  simpa only [hp] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (nhds 0))

lemma prefix_head (a : ℕ → Fin 4) (n : ℕ) (z : Point) :
    addressPrefix a (n + 1) z = branch (a 0) (addressPrefix (fun k => a (k + 1)) n z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n hn =>
    change addressPrefix a (n + 1) (branch (a (n + 1)) z) = _
    rw [hn]
    rfl

lemma addressPoint_head (a : ℕ → Fin 4) :
    addressPoint a = branch (a 0) (addressPoint (fun k => a (k + 1))) := by
  apply tendsto_nhds_unique ((addressPoint_tendsto a).comp (tendsto_add_atTop_nat 1))
  simpa only [Function.comp_def, prefix_head] using
    ((branch_lipschitz (a 0)).continuous.tendsto _).comp
      (addressPoint_tendsto (fun k => a (k + 1)))

lemma branch_addressPoint (i : Fin 4) (a : ℕ → Fin 4) :
    branch i (addressPoint a) = addressPoint (fun n => if n = 0 then i else a (n - 1)) := by
  rw [addressPoint_head (fun n => if n = 0 then i else a (n - 1))]
  simp

/-- The limit is invariant under its four branch maps.
    Split each address into its first digit and its infinite tail. -/
theorem sideLimit_fixed : sideStep sideLimit = sideLimit := by
  rw [sideLimit_eq_range]
  ext z
  constructor
  · intro hz
    obtain ⟨i, x, ⟨a, rfl⟩, rfl⟩ := Set.mem_iUnion.mp hz
    exact ⟨_, (branch_addressPoint i a).symm⟩
  · rintro ⟨a, rfl⟩
    apply Set.mem_iUnion.mpr
    exact ⟨a 0, addressPoint (fun k => a (k + 1)), ⟨_, rfl⟩, (addressPoint_head a).symm⟩

lemma zero_mem_sideLimit : (0 : Point) ∈ sideLimit := by
  refine ⟨(fun _ => 0), ?_⟩
  have hp : ∀ n, addressPrefix (fun _ => 0) n 0 = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n hn => simpa [addressPrefix, Function.comp_apply, branch] using hn
  simpa only [hp] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (nhds 0))

lemma prefix_mem_sideLimit (a : ℕ → Fin 4) (n : ℕ) {z : Point} (hz : z ∈ sideLimit) :
    addressPrefix a n z ∈ sideLimit := by
  induction n generalizing z with
  | zero => exact hz
  | succ n hn =>
    apply hn
    rw [← sideLimit_fixed]
    exact Set.mem_iUnion.mpr ⟨a n, z, hz, rfl⟩

lemma prefix_mem_sideApprox (a : ℕ → Fin 4) (n : ℕ) {z : Point} (hz : z ∈ baseSegment) :
    addressPrefix a n z ∈ sideApprox n := by
  induction n generalizing a with
  | zero => exact hz
  | succ n hn =>
    rw [prefix_head]
    exact Set.mem_iUnion.mpr ⟨a 0, _, hn _, rfl⟩

lemma sideApprox_representation (n : ℕ) {z : Point} (hz : z ∈ sideApprox n) :
    ∃ a : ℕ → Fin 4, ∃ t ∈ baseSegment, addressPrefix a n t = z := by
  induction n generalizing z with
  | zero => exact ⟨fun _ => 0, z, hz, rfl⟩
  | succ n hn =>
    obtain ⟨i, y, hy, rfl⟩ := Set.mem_iUnion.mp hz
    obtain ⟨a, t, ht, rfl⟩ := hn hy
    refine ⟨(fun k => if k = 0 then i else a (k - 1)), t, ht, ?_⟩
    rw [prefix_head]
    simp

lemma hausdorff_approx_bound (n : ℕ) :
    Metric.hausdorffEDist (sideApprox n) sideLimit ≤
      ENNReal.ofReal ((3 / 2 : ℝ) * (1 / 3 : ℝ) ^ n) := by
  apply Metric.hausdorffEDist_le_of_mem_edist
  · intro z hz
    obtain ⟨a, t, ⟨u, hu, rfl⟩, rfl⟩ := sideApprox_representation n hz
    refine ⟨addressPrefix a n 0, prefix_mem_sideLimit a n zero_mem_sideLimit, ?_⟩
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (by positivity)]
    have h := (prefix_lipschitz a n).dist_le_mul (u : ℂ) 0
    have hd : dist (u : ℂ) 0 ≤ 1 := by simpa [dist_eq_norm, abs_of_nonneg hu.1] using hu.2
    have hp : 0 ≤ (1 / 3 : ℝ) ^ n := by positivity
    have hh : dist (addressPrefix a n (u : ℂ)) (addressPrefix a n 0) ≤ (1 / 3 : ℝ) ^ n := by
      exact h.trans (by simpa using mul_le_mul_of_nonneg_left hd hp)
    nlinarith
  · intro z hz
    rw [sideLimit_eq_range] at hz
    obtain ⟨a, rfl⟩ := hz
    refine ⟨addressPrefix a n 0, prefix_mem_sideApprox a n ⟨0, by simp, by simp⟩, ?_⟩
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (by simpa [dist_comm] using prefix_error a n)

/-- Polygonal approximations converge in Hausdorff distance to the curve.
    This is the Hausdorff-distance concept from the project notes. -/
theorem approximations_converge :
    Tendsto (fun n : ℕ => Metric.hausdorffEDist (sideApprox n) sideLimit)
      atTop (nhds 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n : ℕ => ENNReal.ofReal ((3 / 2 : ℝ) * (1 / 3 : ℝ) ^ n))
      atTop (nhds 0) from by
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
            (by norm_num : (0 : ℝ) ≤ 1/3) (by norm_num : (1 / 3 : ℝ) < 1)).const_mul (3 / 2 : ℝ)))
    (fun _ => bot_le) hausdorff_approx_bound

/-- The level-n pieces cover the entire limiting Koch curve. -/
theorem levelPieces_cover (n : ℕ) :
    sideLimit ⊆ ⋃ w : LevelWord n, levelPiece n w := by
  intro z hz
  have h : ∀ n, ∀ z ∈ sideLimit, ∃ w : LevelWord n, z ∈ levelPiece n w := by
    intro n
    induction n with
    | zero =>
      intro z hz
      refine ⟨Fin.elim0, z, hz, ?_⟩
      simp [wordMap]
    | succ n hn =>
      intro z hz
      rw [← sideLimit_fixed] at hz
      obtain ⟨i, y, hy, rfl⟩ := Set.mem_iUnion.mp hz
      obtain ⟨w, x, hx, rfl⟩ := hn y hy
      refine ⟨Fin.cons i w, x, hx, ?_⟩
      simp [wordMap, List.ofFn_succ]
  obtain ⟨w, hw⟩ := h n z hz
  exact Set.mem_iUnion.mpr ⟨w, hw⟩

lemma wordMap_lipschitz (w : List (Fin 4)) :
    LipschitzWith ((1 / 3) ^ w.length) (wordMap w) := by
  induction w with
  | nil => simpa [wordMap] using LipschitzWith.id
  | cons i w hw =>
    have hcomp : LipschitzWith ((1 / 3 : ℝ≥0) * (1 / 3) ^ w.length)
        (branch i ∘ wordMap w) := (branch_lipschitz i).comp hw
    change LipschitzWith ((1 / 3 : ℝ≥0) ^ (w.length + 1)) (branch i ∘ wordMap w)
    rw [pow_succ, mul_comm]
    exact hcomp

/-- Every level-n piece has diameter at most `3^(-n)` times the
    diameter of the original Koch curve. -/
theorem levelPiece_diameter_le (n : ℕ) (w : LevelWord n) :
    Metric.ediam (levelPiece n w) ≤
      ((1 / 3 : ℝ≥0∞) ^ n) * Metric.ediam sideLimit := by
  have h := (wordMap_lipschitz (List.ofFn w)).ediam_image_le sideLimit
  have hc : (((1 / 3 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) = (1 / 3 : ℝ≥0∞) ^ n := by
    push_cast
    rfl
  simpa only [List.length_ofFn, hc, levelPiece] using h

/-- The affine maps placing the other two Koch sides are isometries.
    Their complex multipliers have modulus one. -/
theorem secondSide_isometry : Isometry secondSide := by
  apply Isometry.of_dist_eq
  intro z w
  have h : secondSide z - secondSide w = (thirdVertex - 1) * (z - w) := by
    simp only [secondSide]
    ring
  rw [dist_eq_norm, h, norm_mul, thirdVertex_sub_one_norm, one_mul, dist_eq_norm]

theorem thirdSide_isometry : Isometry thirdSide := by
  apply Isometry.of_dist_eq
  intro z w
  have h : thirdSide z - thirdSide w = -(thirdVertex * (z - w)) := by
    simp only [thirdSide]
    ring
  rw [dist_eq_norm, h, norm_neg, norm_mul, thirdVertex_norm, one_mul, dist_eq_norm]

end KochSnowflake
