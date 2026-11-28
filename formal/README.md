# Tier 1 formal proofs

The build reuses the predecessor at commit `5f4f35d1f3d475c6c9fe5e600e1d44f9f3a0b895`. In the shared workspace its formal source is `../white-box-undetectable-structure/release/layer-rate-bias/formal`, relative to the research repository. The Python utilities require Python 3.11 or later, Git and elan with Lean 4.35.0 installed. Set `CIRCLE_PREDECESSOR` to the root of a different checkout of that exact revision when needed. For a fresh installation, prepare the predecessor's pinned Mathlib and Lean cache in your private copy using the setup in its `formal/README.md`. [Numerical and dependency setup](../REPRODUCE-next.md)

From the current research repository root, compile any named module or test a scratch file with the same search path.

```sh
python3 formal/build.py CounterRadial MirrorParity
python3 formal/build.py --check /tmp/scratch.lean
```

The incremental command loads editor objects for prerequisite predecessor modules. New objects and dependency fingerprints live under `formal/.build/lean/`. `--build-dir DIR` selects an isolated directory. The wrapper rebuilds local imports, locks individual module writers, promotes successful compiler outputs and treats compiler warnings as errors when installing a module.

For a clean kernel replay, run the following command. `--workers` controls concurrent frontend compilations. Both kernel checkers read the same immutable exported proof stream concurrently. Set `--checker-workers 1` to replay them sequentially with lower peak memory use.

```sh
python3 formal/verify.py --workers 4 --report formal/verification
```

The verifier compiles the local modules and every transitively imported predecessor source in a fresh directory. It checks the predecessor sources against the pinned Git objects and checks the exact Git revisions and tracked sources of the Mathlib dependencies. It scans project sources for unchecked proof commands, obtains an inventory from Lean including private declarations, and exports the dependency closure of every safe declaration. Every exported theorem must carry its proof body. The export's axioms are restricted to `propext`, `Quot.sound` and `Classical.choice`. Both `leanchecker` and `leanchecker-paranoid` independently replay the closed export. The JSON receipt records module names, source digests, dependency revisions, safe-root count and the proof-stream digest. The accompanying TSV enumerates the axiom dependencies of each declaration.

To repeat a smaller verification during development, specify the module names and a separate receipt directory.

```sh
python3 formal/verify.py --modules CounterRadial --report /tmp/radial-replay
```

For the intermediate odd grids, the executable interval test encloses the folded polar kernel, both spectral rates, both face orientations and the full signed contribution allowed on weak faces. It checks the strict lower margin (0.11684) for every odd size from 7 through 99. The block modules use `decide +kernel`. The generator emits their Lean statements, and this command checks that every emitted file matches the release.

```sh
python3 formal/finite_certificate_sources.py --check
```


## Verified release

Both Lean kernels accepted the proof export from a clean checkout of `f7af390`. The rebuild covered all 66 local modules and 44 modules from the pinned predecessor. Their inventory contains 4,044 safe declarations, including 3,203 theorems. The local modules contribute 1,994 declarations and 1,461 theorems. The export uses only `propext`, `Quot.sound` and `Classical.choice`. [Verification receipt](verification/receipt.json) · [Declaration inventory](verification/declarations.tsv)

The closed export contains 570,418,032 bytes and has SHA-256 `b4e1a041bf9fe1de1e2f3bb1e53eb92ad30319feca8bd60377d000f191c2344c`. With seven frontend workers and the two checker processes running concurrently, the full verification took 46 minutes 10 seconds. The standard checker took 23 minutes 2 seconds and the paranoid checker took 34 minutes 9 seconds. [Standard kernel log](verification/leanchecker.log) · [Paranoid kernel log](verification/leanchecker-paranoid.log)
