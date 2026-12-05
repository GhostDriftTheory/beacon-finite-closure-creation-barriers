# Beacon × Finite Closure — Formal Foundations of Creation Barriers

[![Verify Lean and independent finite models](https://github.com/GhostDriftTheory/beacon-finite-closure-creation-barriers/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/GhostDriftTheory/beacon-finite-closure-creation-barriers/actions/workflows/verify.yml)

A compact Lean 4 companion to the **Independent Creation Barriers** evaluation.
It formalizes how local compatibility, changing requirements, incomplete task
information, repair costs, and permitted research paths interact. Both barriers
and conditions that remove them are proved.

**This is a verified conditional model, not an estimate of actual research cost,
researcher scarcity, commercial value, or competitors' capabilities.** The
hitting-set duality and categorical constructions build on existing mathematics.

## Read first

| File | Purpose |
|---|---|
| [Independent Creation Barriers](Beacon_Finite_Closure_Independent_Creation_Barriers.md) | The supplied Japanese evaluation, preserved byte-for-byte under its English filename. Its historical verification notes have not been silently rewritten. |
| [Formal Foundations](Beacon_Finite_Closure_Formal_Foundations_of_Creation_Barriers.md) | Japanese companion report: mathematical statements, theorem map, interpretation, verification scope, self-check, and primary references. |
| [VALIDATION.log](VALIDATION.log) | Actual local build, axiom-audit, and independent-oracle output for the delivered source. |

### What is proved

- A genuine `Type`-valued constraint diagram has a limit equivalent to its globally compatible designs. Local nonempty or surjective constraints need not have a joint solution; rooted forests with the specified extension property do.
- A repair within the permitted coordinates and a given nonnegative budget exists **if and only if** a permitted hitting set of all minimal frozen obstructions fits the same budget. Empty obstructions and zero weights are included.
- For an explicit family of `n ≥ 2` possible tasks, the optimal coordinate-change cost is exactly `1` when the task is identified and exactly `n` when one fixed design must work for every indistinguishable task. This is a synthetic model, not a measured cost multiplier.
- A goal is unreachable in an explicitly supplied transition system exactly when a closed-cut certificate exists. Approval acquisition is modeled as an available, paid transition in a positive example.
- Every budget-bounded permitted path yields a budget-bounded hitting set under the stated per-edge cost lower bound. The converse holds in the direct-repair model, and can fail for restricted paths.
- A pinned public handoff theorem is actually imported: retaining only current joined rows cannot replay all future withdrawal verdicts in its six-profile example. Within two specified retention-format choices, one policy-coordinate change is sufficient and necessary. This does **not** reconstruct already-discarded data.

## Project contents

Seven Lean files, rather than a separate file for every theorem or example:

| Source | Contents |
|---|---|
| `CreationBarriers/Repair.lean` | Shared definitions; weighted repair duality; lower bounds; empty/zero/overlap boundaries. |
| `CreationBarriers/Category.lean` | Actual categories, functors, limits, pullbacks, refinement; cycle and forest examples; connection to repair. |
| `CreationBarriers/Paths.lean` | Reachability, executable finite cut checker, rational incentives, path-cost integration, approval examples. |
| `CreationBarriers/Discovery.lean` | Inhabited information cells, arbitrary-size uncertainty family, coupled/independent changes, integrated path results. |
| `CreationBarriers/Bridge.lean` | Corollaries using the real public handoff definitions and theorems. |
| `CreationBarriers.lean` | Imports every mathematical module. |
| `Audit.lean` | Fails on missing required results, new safe axioms, or unapproved transitive proof axioms. |

The other files are the three Lake/toolchain files, one GitHub workflow, one
Python verifier, this README, the two reports, the validation log, `.gitignore`,
and `SHA256SUMS`. The delivered repository has **18 files**. Downloaded dependencies
and build artifacts are excluded from the archive.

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

All transitive Git revisions are locked in `lake-manifest.json`. The public source
is fetched as a dependency, not copied or redefined under a lookalike name.
`verifiable-ai-assurance-core` is not a dependency: its different toolchain is
not silently merged into this project.

## GitHub verification

Use this package as the root of a **separate repository**, preserving the
`.github/workflows/verify.yml` directory. This avoids replacing the Lake
configuration of the existing mathematical-foundations repository.

The workflow runs on push, pull request, and manual dispatch. It uses a pinned
checkout action, Elan v4.1.2 with a verified archive SHA-256, the fixed Lean
toolchain, and the same `python3 verify.py` command used locally. It requests only
read access and requires no custom secret. Dependency caches accelerate setup;
this project's proof outputs are built from the checked-out sources.

**Delivery status:** local execution passed; the workflow YAML and its commands
were checked. A hosted GitHub Actions run is not claimed, because this archive
has not been pushed to a new repository. No public repository was modified.

## Trust and interpretation

The proof-source check rejects `sorry`, `admit`, `sorryAx`, new `axiom` declarations,
`native_decide`, and user-written `unsafe` code. The actual Lean audit traverses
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

`SHA256SUMS` records the delivered snapshot; use `sha256sum -c SHA256SUMS` before
editing. Update that snapshot if you intentionally change the files. Third-party
dependencies retain their own rights and licensing terms; this package does not
grant additional rights to them.
