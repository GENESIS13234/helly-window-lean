# Replay the full main-window theorem challenges

[MainWindow.lean](MainWindow.lean) independently mirrors the concrete definitions and the three main theorem statements; its three theorem holes are intentionally separate from the solution. [MainWindow.json](MainWindow.json) is strict: `definition_names=[]`, so the recursively used concrete definitions are compared rather than treated as definition holes.

```sh
lake env comparator ComparatorChallenges/MainWindow.json
```

The same permitted three standard axioms are enforced. The configuration uses a separate installation of the tools listed below. The v0.4.0 auxiliary task remains historical and is described below.

# Historical auxiliary challenge (v0.4.0)

The [full task](Window.lean) mirrors all 45 public statements. The [configuration](Window.json) checks the [solution library](../Vale.lean) with Lean's standard kernel. Each challenge deliberately contains one `sorry` per target. No solution imports a task. The paper-to-interface comparison is an internal review. The tool checks matching types and proof terms after the interfaces are fixed. The [older two-target configuration](Lemma5.json) is retained for the original [Lemma 5 task](Lemma5.lean).

From the parent directory, first follow the [Lean build instructions](../README.md). Provide the following executables on PATH. The tested revisions were built with Lean 4.34.1 where applicable.

| Tool | Upstream revision |
| --- | --- |
| comparator | [d03acab](https://github.com/leanprover/comparator/tree/d03acab154d269c06e60e4de7e4cc85deebff94b) |
| lean4export | [076e8e5](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680) |
| landrun | [68b39a3](https://github.com/Zouuup/landrun/tree/68b39a385e2fa545f3c1ff25cdece2e921e590c5) |

```sh
lake env comparator ComparatorChallenges/Window.json
```

Check for an exit code of zero and kernel acceptance at the end of the log. Use a Linux environment with Landlock for sandboxed replay. The [original log](../audit/replay-v0.4.0.txt) documents this host's isolation limitation. This project is independent of OpenAI.
