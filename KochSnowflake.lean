import KochSnowflake.Perimeter
import KochSnowflake.Area
import KochSnowflake.Length

open scoped MeasureTheory

namespace KochSnowflake

/-- The boundary has zero area and infinite length in Hausdorff measure. -/
theorem koch_main :
    μH[2] snowflakeBoundary = 0 ∧ μH[1] snowflakeBoundary = ⊤ := by
  constructor
  · exact koch_zero_area
  · exact koch_infinite_length

end KochSnowflake
