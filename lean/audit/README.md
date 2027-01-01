# Verification evidence

Run commands in `lean/` with the pinned toolchain. See [setup](../README.md) for the dependency cache.

```sh
python3 -B -S check.py --replay
lake env lean audit/ReplayExactUmbrella.lean
```

The first command builds the solution, compares the 72 axiom reports with [the expected output](axioms.txt), checks the four files in [Tests](../Tests/), then replays each of the 35 modules separately with Lean's kernel. The second replays just the import entry. This avoids queuing the whole project at once. The kernel used for these checks is Lean's own.

## Scope checks

[ExactTargetAlignment](../Tests/ExactTargetAlignment.lean) checks eleven definitions by definitional equality in two namespaces. Three assignments check that the solutions prove the separately named targets. The [negative controls](negative-controls/) deliberately change the second-order coefficient, deletion inequality or covering domain. After a successful build, run `python3 -B -S audit/controls.py`. It requires each altered file to fail at the designated type comparison. This checks sensitivity to changes in the target. It does not prove the altered propositions false.

## Recorded runs

A clean build on 1 January 2027 used Lean 4.34.1 and the pinned public package revisions. Public library objects were cached. The project started with no compiled output. A temporary manifest resolved the same dependencies by local path. The build, axiom comparison, four tests, 35 individual replays and umbrella replay passed. All three negative controls failed at the intended line. These runs refer to the same proof and test files that ship here.

The [strict Comparator log](comparator-strict.log) and [earlier auxiliary log](replay-v0.4.0.txt) come from prior runs. The strict run used the default Lean kernel and a Landrun shim without OS sandboxing. No separate verifier is implied. See the [Comparator instructions](../ComparatorChallenges/README.md). Historical working directories, diagnostic scratch files and reviewer scripts tied to local paths are excluded from this edition.
