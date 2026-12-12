import Mathlib

/-! # Polygonal perimeter.

The recursive calculation follows the October 8 lecture and Macbeth §6.2. -/

open Filter
open scoped Topology MeasureTheory ENNReal NNReal

namespace KochSnowflake

/-! ## 3. Finite polygonal length calculations -/

/-- The number of edges in the n-th approximating snowflake polygon. -/
def polygonSegmentCount (n : ℕ) : ℕ := 3 * 4 ^ n

/-- Every edge at level n has length `(1/3)^n`. -/
noncomputable def polygonSegmentLength (n : ℕ) : ℝ := (1 / 3 : ℝ) ^ n

/-- The exact perimeter of the level-n polygon. -/
noncomputable def polygonPerimeter (n : ℕ) : ℝ := 3 * ((4 : ℝ) / 3) ^ n

theorem polygonPerimeter_zero : polygonPerimeter 0 = 3 := by
  norm_num [polygonPerimeter]

theorem polygonPerimeter_succ (n : ℕ) :
    polygonPerimeter (n + 1) = (4 / 3 : ℝ) * polygonPerimeter n := by
  calc
    polygonPerimeter (n + 1) = 3 * (((4 : ℝ) / 3) ^ n * (4 / 3)) := by
      rw [polygonPerimeter, pow_succ]
    _ = (4 / 3 : ℝ) * (3 * ((4 : ℝ) / 3) ^ n) := by ring
    _ = (4 / 3 : ℝ) * polygonPerimeter n := rfl

/-- Start with three unit edges. At each step, replace one unit of
    perimeter by four thirds of that amount. -/
noncomputable def perimeterByRecursion : ℕ → ℝ
  | 0 => 3
  | n + 1 => (4 / 3 : ℝ) * perimeterByRecursion n

/-- The recursive and closed-form descriptions agree at every level. -/
theorem perimeterByRecursion_eq (n : ℕ) :
    perimeterByRecursion n = polygonPerimeter n := by
  induction n with
  | zero =>
    calc
      perimeterByRecursion 0 = 3 := rfl
      _ = polygonPerimeter 0 := polygonPerimeter_zero.symm
  | succ n ih =>
    calc
      perimeterByRecursion (n + 1) =
          (4 / 3 : ℝ) * perimeterByRecursion n := rfl
      _ = (4 / 3 : ℝ) * polygonPerimeter n := by rw [ih]
      _ = polygonPerimeter (n + 1) := (polygonPerimeter_succ n).symm

/-- Multiplying the number of segments by the length of a segment
    gives the same perimeter. -/
theorem polygonPerimeter_eq_count_mul_length (n : ℕ) :
    polygonPerimeter n = (polygonSegmentCount n : ℝ) * polygonSegmentLength n := by
  have hratio : (4 / 3 : ℝ) = 4 * (1 / 3) := by norm_num
  calc
    polygonPerimeter n = 3 * (4 / 3 : ℝ) ^ n := rfl
    _ = 3 * (4 ^ n * (1 / 3 : ℝ) ^ n) := by rw [hratio, mul_pow]
    _ = (polygonSegmentCount n : ℝ) * polygonSegmentLength n := by
      simp only [polygonSegmentCount, polygonSegmentLength, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_ofNat]
      ring

/-- The perimeter of the polygonal approximations tends to infinity. -/
theorem polygonPerimeter_diverges :
    Tendsto polygonPerimeter atTop atTop := by
  have h : Tendsto (fun n : ℕ => ((4 : ℝ) / 3) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4 / 3)
  apply Filter.tendsto_atTop.2
  intro b
  filter_upwards [Filter.tendsto_atTop.1 h (b / 3)] with n hn
  dsimp [polygonPerimeter]
  linarith

end KochSnowflake
