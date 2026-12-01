# Planar Gates of Hell: Lean formalization

This project proves the universal planar equal-weight discrepancy upper bound
for every Borel probability measure on the closed unit square.

For every n > 0, writing h = Nat.clog 2 n = ceil(log₂ n), the checked theorem gives

    e*_n(μ) <= (h/2 + 1)/n
    e_n(μ)  <= (2h + 4)/n.

The same n-point configuration satisfies both bounds. The result is universal
in μ and therefore rules out an ω(log n/n) worst-measure construction in two
dimensions.

## Main theorem

The declaration is `Planar.planar_gates_of_hell_bound` in `Planar/Main.lean`:

```lean
theorem planar_gates_of_hell_bound (μ : Measure Square)
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) :
    equalWeightStarError μ n ≤ ((Nat.clog 2 n : ℝ) / 2 + 1) / n ∧
      equalWeightRectangleError μ n ≤ (2 * (Nat.clog 2 n : ℝ) + 4) / n
```

`Square` is `unitInterval × unitInterval`, with its Borel measurable structure.
The error functions in `Planar/Discrepancy.lean` are actual suprema and infima:
the infimum ranges over every function `Fin n → Square`, and the empirical
measure is exactly `(n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (z i)`.
Nodes can coincide and can lie outside the original measure's support.
There is no assumption of atomlessness, finite support, density, rational
masses, uniform marginals, or existence of a copula lift in the final theorem.

## Rectangle endpoints

The explicit `rectangleError` uses all closed axis-parallel rectangles.
The stronger checked declaration `exists_equalWeight_lowerStarBound_clog`
produces a configuration whose star error is bounded on products of every
pair of measurable lower sets. The checked theorem `lowerStarBound_rect_diff`
therefore gives the same rectangle bound for all endpoint conventions.
For a < b, the intervals are represented by

    [a,b] = Iic b \ Iio a
    (a,b] = Iic b \ Iic a
    [a,b) = Iio b \ Iio a
    (a,b) = Iio b \ Iic a.

Both factors in each difference are measurable lower sets. Products are
handled by the proved four-term inclusion-exclusion formula. Boundary atoms,
singleton closed intervals, and empty intervals are included.

## Proof structure

1. `QuantileSplit.lean`: a finite minimum-of-cones interpolant, monotone and
   1-Lipschitz, followed by nearest-integer rounding. This proves simultaneous
   child-error bounds at every column cut.
2. `TreeCorridor.lean` and `CumulativeRounding.lean`: the local inequality
   |e_left| + |e_right| <= |e_parent| + 1 gives a half-height bound on every
   ordered prefix, and the recursive construction actually produces the
   integer cumulative rows.
3. `PermutationExtraction.lean`, `ListMatrixBridge.lean`, `MatrixCDF.lean`, and
   `MatrixRounding.lean`: these rows give an actual permutation. Every doubly
   stochastic real matrix has prefix rounding error at most (clog₂ n)/2.
4. `MeasureTransfer.lean` and `PermutonApproximation.lean`: the genuine cell-mass
   matrix of a measure with uniform marginals is doubly stochastic. Midpoint
   nodes and grid interpolation give the additional 1/n term.
5. `RandomizedCDF.lean`, `QuantileFoundation.lean`, `QuantileLaw.lean`, and
   `CopulaLift.lean`: the randomized CDF handles atoms; the right quantile
   recovers the original distribution; a joint lift preserves the original
   dependence between coordinates.
6. `EndpointTransfer.lean`: closed-prefix bounds extend to all lower sets by
   continuity of finite measures, preserving atoms and endpoint choices.
7. `Discrepancy.lean` and `Main.lean`: the actual discrepancy suprema/infima
   and the unconditional arbitrary-measure theorem.

The finite theorem is `Planar.doublyStochastic_rounding_clog`. The full
measure theorem is `Planar.planar_gates_of_hell_bound`.

The formal splitting construction uses

    G(t) = min_j (L_j + max(0, t - C_j)).

It proves the same splitting properties as the piecewise linear interpolant
in the preceding mathematical proof. This project verifies the mathematical
existence theorem; it does not assert bit-for-bit equivalence with the earlier
Python implementation.

## Reproduce the verification

Pinned dependencies:

- Lean 4.19.0 (toolchain `leanprover/lean4:v4.19.0`).
- mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b` (v4.19.0).
- Transitive revisions are fixed by `lake-manifest.json`.

With Lean/Lake available through elan, from this project directory run:

```sh
python3 verify.py --fetch-cache
```

The helper fetches only the mathlib cache modules required by this project,
builds `Planar` (which imports `Planar.Main`), and runs:

```sh
lake env lean --trust=0 AxiomAudit.lean
```

The `--trust=0` option type-checks all imported modules as well. The script also
rejects proof-admission tokens in the project sources and checks the axiom
lists for all 15 audited declarations. It exits nonzero on any failure.
If dependency caches are already present, omit `--fetch-cache`.
The optional `--lake /absolute/path/to/lake` selects a particular executable.

The generated evidence is in `verification/`:

- `build.log`: full project build.
- `axioms.log`: printed theorem types and their axiom dependencies.
- `lean_version.txt`: compiler identification.
- `summary.json`: exit statuses, the 15 axiom lists, and SHA-256 hashes of all
  audited Lean source files.

## Verification result

The supplied source was built successfully. The trust-zero check exited with
code 0. Every audited theorem, including the final unconditional theorem,
depends only on the ordinary Lean foundational axioms

    propext, Classical.choice, Quot.sound.

There is no `sorryAx`, admitted proof, or added mathematical axiom. The
formalization includes the finite construction and the passage to arbitrary
Borel probability measures.
