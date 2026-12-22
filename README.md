# JPUE-IRUP-Lean

> **Public preprint — Independent review pending**  

**Integer Rounding for Binary Covering with at Most Six Constraints: The Sharp Additive Gap and Eight Residual Obstructions**

This repository is a reproducible Lean 4 formalization for bounded binary covering with an integer right-hand side and uniform objective. For a feasible system with at most six constraints, the formal theorem establishes

```text
0 ≤ τ_Z − τ_R ≤ 1.
```

With at most five constraints, or when the real optimum is nonintegral in the six-constraint regime, the integer optimum equals the ceiling of the real optimum. The additive bound one is attained. If fixing the integral coordinates of a vertex produces an obstruction at the residual ceiling, it must belong to one of eight residual types, modulo the stated isomorphisms. Each representative has a verified optimum and exact gap.

The residual classification is not a classification of global instances: a residual obstruction need not imply a global gap. No claim of scientific priority is made. The known packing antecedent is credited in the manuscript. This development proves the value and residual-classification theorems; it does not formalize the separate applications to Hamming balls and local lattice rounding.

## Read and check

- [English manuscript (PDF)](paper/JPUE-IRUP-EN-REV0.pdf) and [LaTeX source](paper/JPUE-IRUP-EN-REV0.tex).
- [Lean sources](lean/), including the exact declarations:
  - `PubLean05.real_optimal_values`
  - `PubLean05.real_vertex_classification`
  - `PubLean05.real_sharp_gap`.
- [Representative certificates](certificates/).
- [Compilation and axiom checks](logs/).
- [Contributions](CONTRIBUTIONS.md).
- [Rebuild instructions and script](build.sh).

## Reproduce

Requirements: Git, Lean and Lake 4.19.0, Python 3 (optional certificate generation), sha256sum, and access to Mathlib and its cache.

From this directory:

```bash
sha256sum -c SHA256SUMS
bash build.sh /path/to/nonexistent/rebuild-directory
```

The script clones Mathlib v4.19.0, verifies its exact commit,
`c44e0c8ee63ca166450922a373c7409c5d26b00b`, retrieves its dependencies and cache,
copies the source modules into the clean checkout, compiles in dependency order
and runs the audit files. It refuses to overwrite an existing destination.
Lean 4.19.0 corresponds to commit `6caaee842e94`.

The complete clean rebuild on 22 December 2026 returned zero at 58 compilation/audit stages.
There were 523 axiom-dependency outputs across the checks, all limited to the standard Lean
axioms `propext`, `Classical.choice`, and `Quot.sound` or their subsets.
These are observed outputs, not a count of distinct theorems.
The verification was executed by the development assistant; independent human/third-party
recompilation and mathematical review remain pending. A successful machine check does not
establish priority, peer review or independent evaluation.

## Citation and licence

Martin Laurence is the human author and research lead. See [CONTRIBUTIONS.md](CONTRIBUTIONS.md) and [CITATION.cff](CITATION.cff). Original code and certificates are MIT-licensed; the manuscript is licensed under CC BY 4.0. See [LICENSE](LICENSE) and [paper/LICENSE.md](paper/LICENSE.md).
No public DOI has yet been obtained.
