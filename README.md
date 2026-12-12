# Infinite Length and Zero Boundary Area of the Koch Snowflake in Lean

Ian Lacey · Amherst College · Math 222, Interactive Theorem Proving

I formalized two properties of the Koch snowflake boundary in Lean 4. The boundary has infinite one-dimensional Hausdorff measure and zero two-dimensional Hausdorff measure. The second statement concerns the curve itself. It says nothing about the area of the region it encloses.

The main result is in [KochSnowflake.lean](KochSnowflake.lean).

```lean
theorem koch_main :
    μH[2] snowflakeBoundary = 0 ∧ μH[1] snowflakeBoundary = ⊤ := by
  constructor
  · exact koch_zero_area
  · exact koch_infinite_length
```

## Reproduce the verification

Install [Elan](https://github.com/leanprover/elan) and Git. In a terminal, run the following commands from the repository root. The first command downloads Mathlib’s precompiled files to speed up the build.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The project pins Lean and Mathlib to `v4.37.0-rc2`. The committed `lake-manifest.json` records the dependency revisions. The first build requires internet access.

[Audit.lean](Audit.lean) prints the axioms used by the main result, its two component theorems, and the perimeter divergence theorem. Each reports only `propext`, `Classical.choice`, and `Quot.sound`.

## How the proofs fit together

- [Perimeter.lean](KochSnowflake/Perimeter.lean) proves by induction that the recursive perimeter equals $3(4/3)^n$ and shows that this sequence diverges. Convergence of sets in Hausdorff distance alone does not imply convergence of their lengths.
- [Construction.lean](KochSnowflake/Construction.lean) constructs one side from infinite sequences of choices among four similarities. The error bound in Hausdorff distance between the stage-$n$ approximation and the limiting side is $\tfrac32\,3^{-n}$.
- [Length.lean](KochSnowflake/Length.lean) uses projection onto the real axis to prove that one side has positive length. Its four copies intersect only at junctions of measure zero. Their lengths therefore add to give $L=4L/3$, ruling out finite positive length.
- [Area.lean](KochSnowflake/Area.lean) covers the curve by smaller copies and proves that its Hausdorff dimension is at most $\log 4/\log 3$. The zero-area proof uses the weaker bound $\dim_H K\leq 3/2<2$. The exact dimension would also require a matching lower bound, which is outside this formalization.

## References

- John E. Hutchinson, [Fractals and Self-Similarity](https://doi.org/10.1512/iumj.1981.30.30055), *Indiana University Mathematics Journal* 30 (1981), 713–747.
- Heather Macbeth, [The Mechanics of Proof, Section 6.2](https://hrmacbeth.github.io/math2001/06_Induction.html), particularly Example 6.2.3.
- Nathan Pflueger, Math 222 lectures, Amherst College, October 6 and 8, 2026.
