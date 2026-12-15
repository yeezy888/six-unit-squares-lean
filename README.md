# Covering a square with six unit squares: Lean 4 formalization

[Weiqi Tao](https://orcid.org/0009-0002-1121-4015) and [Zi Ye](https://orcid.org/0009-0005-2698-2932) jointly authored this Lean 4 formalization and the companion paper *Covering a square with six unit squares*.

The largest square coverable by six closed unit squares has side length **2**. Each covering square may be translated and rotated independently. Overlaps and protrusions are allowed.

To cite the formalization, use the software citation in [CITATION.cff](CITATION.cff).

## Statements

See [Complete.lean](SixCover/Complete.lean) in the namespace `SixCover` and [Rotation.lean](SixCover/Rotation.lean) for the geometric model.

- `uncovered_point` proves that every proposed cover for side length greater than 2 misses a point. This is an existence proof.
- `at_two_distinct` proves attainability by six distinct squares.
- `world_maximum` and `S6_eq_two` give the maximum and supremum.

## Reproduce

With elan and Git installed, run from the repository root. Initial setup requires network access or cached dependencies. Lean and mathlib are pinned to 4.31.0. Keep [lake-manifest.json](lake-manifest.json) unchanged.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean Dependencies.lean
lake env leanchecker --verbose SixCover
lake env lean --run Replay.lean
```

The three audit scripts are separate from the proof library. [Sample outputs](verification/) show the axiom reports, dependency checks and combined kernel replay. The 74 modules contain 1,506 declaration records with 1,502 distinct names. The only axiom dependencies are `propext`, `Classical.choice` and `Quot.sound`.

## Context

The manuscript discusses [N. Zhou's geometric argument](https://github.com/ZhouNingyu327/S6-eq-2) and [R. Hu's formalization](https://github.com/Ruicheng-Hu/six-unit-squares-formalization/releases/tag/v0.1.0). This development imports no results from Hu's project. Some local estimates differ from the paper. Generative AI assisted with the geometric arguments, formalization and manuscript preparation.

## License

The Lean formalization and its accompanying software documentation are available under the [MIT License](LICENSE). Copyright © 2026 Weiqi Tao and Zi Ye. The paper is distributed separately.
