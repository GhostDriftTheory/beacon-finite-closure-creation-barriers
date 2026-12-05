# Beacon × Finite Closure — Formal Foundations of Creation Barriers

[![Verify Lean and independent finite models](https://github.com/GhostDriftTheory/beacon-finite-closure-creation-barriers/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/GhostDriftTheory/beacon-finite-closure-creation-barriers/actions/workflows/verify.yml)

This repository complements [Responsibility OS — Mathematical Foundations](https://github.com/GhostDriftTheory/responsibility-os-foundations) by formalizing the structural barriers that can arise when independently creating a cross-domain mathematical assurance framework such as Beacon × Finite Closure.

Using category theory and Lean 4, it connects four dimensions of independent creation:

- **Problem discovery** — the additional design burden when relevant requirements remain unidentified.
- **Mathematical integration** — the conditions under which locally valid results can be assembled into a globally compatible design.
- **Economic constraints** — the minimum repair cost and its relationship to available resources.
- **Organizational constraints** — the reachability of technically feasible designs under permitted research paths.

The central question is not whether individual mathematical components can be understood or reproduced, but how changing requirements, interdependent design choices, costs, and research constraints can jointly obstruct independent creation. The formal results also establish conditions under which these barriers can be reduced or removed.

**Scope.** These are machine-checked conditional models, not empirical estimates of actual research cost, researcher scarcity, commercial value, or competitors' capabilities. The hitting-set duality and categorical constructions build on established mathematics.

## Read first

| File | Purpose |
|---|---|
| [Independent Creation Barriers](Beacon_Finite_Closure_Independent_Creation_Barriers.md) | Japanese research evaluation of independent creation barriers, supported by primary literature, institutional analysis, and conditional quantitative models. Historical verification notes are retained. |
| [Formal Foundations](Beacon_Finite_Closure_Formal_Foundations_of_Creation_Barriers.md) | Japanese formal research report: theorem statements, proof map, interpretation, verification scope, and primary references. |
| [VALIDATION.log](VALIDATION.log) | Local build, axiom-audit, and independent finite-model verification logs for the original release. |

### What is proved

- A `Type`-valued constraint diagram has a limit equivalent to its globally compatible designs. Local nonempty or surjective constraints need not have a joint solution; rooted forests with the specified extension property do.
- A repair within the permitted coordinates and a given nonnegative budget exists **if and only if** a permitted hitting set of all minimal frozen obstructions fits the same budget. Empty obstructions and zero weights are included.
- For an explicit family of `n ≥ 2` possible tasks, the optimal coordinate-change cost is exactly `1` when the task is identified and exactly `n` when one fixed design must work for every indistinguishable task. This is a synthetic model, not a measured cost multiplier.
- A goal is unreachable in an explicitly supplied transition system exactly when a closed-cut certificate exists. Approval acquisition is modeled as an available, paid transition in a positive example.
- Every budget-bounded permitted path yields a budget-bounded hitting set under the stated per-edge cost lower bound. The converse holds in the direct-repair model, and can fail for restricted paths.
- A handoff theorem imported from the pinned public Responsibility OS repository establishes that retaining only current joined rows cannot replay all future withdrawal verdicts in its six-profile example. Within two specified retention-format choices, one policy-coordinate change is sufficient and necessary. This does **not** reconstruct already-discarded data.

## Project contents

The formal development is organized into five mathematical modules, a root module, and an axiom audit:

| Source | Contents |
|---|---|
| `CreationBarriers/Repair.lean` | Shared definitions; weighted repair duality; lower bounds; empty/zero/overlap boundaries. |
| `CreationBarriers/Category.lean` | Categories, functors, limits, pullbacks, refinement; cycle and forest examples; connection to repair. |
| `CreationBarriers/Paths.lean` | Reachability, executable finite cut checker, rational incentives, path-cost integration, approval examples. |
| `CreationBarriers/Discovery.lean` | Inhabited information cells, arbitrary-size uncertainty family, coupled/independent changes, integrated path results. |
| `CreationBarriers/Bridge.lean` | Corollaries using the published Responsibility OS handoff definitions and theorems. |
| `CreationBarriers.lean` | Imports every mathematical module. |
| `Audit.lean` | Fails on missing required results, new safe axioms, or unapproved transitive proof axioms. |

The repository also includes a pinned Lake configuration, a Python verifier, GitHub Actions, the research reports, validation logs, and snapshot checksums. Downloaded dependencies and build artifacts are excluded.

## Reproduce locally

Install [Elan](https://github.com/leanprover/elan), Git, and Python 3.9 or newer.
Run from the directory containing `lakefile.toml`:

```sh
lake exe cache get
python3 verify.py
```

`verify.py` performs the source/import checks, a warnings-as-errors Lake build,
dependency-revision checks, explicit root and audit elaboration, and independent
finite enumeration. It stops with a nonzero exit code on failure.

The exact Lean commands are:

```sh
lake --wfail build
lake env lean -DwarningAsError=true CreationBarriers.lean
lake env lean -DwarningAsError=true Audit.lean
```

To repeat only the independent Python checks:

```sh
python3 verify.py --oracle-only
```

This last command deliberately prints **ORACLE-ONLY** and does not certify Lean.

### Pinned versions

| Dependency | Revision |
|---|---|
| Lean | `leanprover/lean4:v4.19.0` |
| mathlib | `c44e0c8ee63ca166450922a373c7409c5d26b00b` (v4.19.0) |
| `GhostDriftTheory/responsibility-os-foundations` | `47d02c898fde3922367d497beaf49f1b39839d22` |

All transitive Git revisions are locked in `lake-manifest.json`. The published Responsibility OS source is imported at the pinned revision. `verifiable-ai-assurance-core` is not a dependency of this project.

## GitHub verification

This repository maintains its own Lean project and [verification workflow](.github/workflows/verify.yml), independent of the build configuration of the original mathematical-foundations repository.

The workflow runs on push, pull request, and manual dispatch. It uses a pinned
checkout action, Elan v4.1.2 with a verified archive SHA-256, the fixed Lean
toolchain, and the same `python3 verify.py` command used locally. It requests only
read access and requires no custom secret. Dependency caches accelerate setup;
this project's proof outputs are built from the checked-out sources.

**Verification status:** The original release passed local build, axiom audit, and independent finite-model checks (see [VALIDATION.log](VALIDATION.log)). For the current `main` branch, consult the CI badge above and the [GitHub Actions run history](https://github.com/GhostDriftTheory/beacon-finite-closure-creation-barriers/actions/workflows/verify.yml). A successful run applies to the checked revision and its declared mathematical assumptions.

## Trust and interpretation

The proof-source check rejects `sorry`, `admit`, `sorryAx`, new `axiom` declarations,
`native_decide`, and user-written `unsafe` code. The Lean audit traverses
every safe kernel declaration originating in the five proof modules, including
private declarations and generated proof auxiliaries. Transitive axiom dependencies
must be contained in `propext`, `Classical.choice`, and `Quot.sound`.

Compiler-generated unsafe runtime stages are counted separately; they cannot be
used in safe proofs. They are not new mathematical assumptions. The source check
and kernel-dependency audit serve different purposes and are both retained.

The general repair theorem is an existence/feasibility equivalence for arbitrary
candidate types. It is **not** an executable general optimizer. The finite Python
oracle distinguishes infeasibility (`None`) from a feasible zero-cost repair.
The Lean cut checker is executable exhaustive search, not an efficient BFS claim.

Weights, coordinate granularity, allowed transitions, and acceptable worlds are
explicit model inputs. The proofs do not establish that these inputs describe a
particular company, university, AI system, or research project. Actual cost and
capability comparisons still require independent observations.

`SHA256SUMS` records a source snapshot; use `sha256sum -c SHA256SUMS` to check the corresponding files. Update the checksums when intentionally changing the snapshot. Third-party
dependencies retain their own rights and licensing terms; this package does not
grant additional rights to them.
