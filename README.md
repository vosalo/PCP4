# Ordinary binary PCP with four pairs — Lean 4

This project formalizes the four-pair reduction. It uses Halava's published
Lean companion for the repaired cyclic-tag source and universal halting
problem. It does not use any PCP undecidability result as a premise.

## The statements

The endpoint is [PCP4Undecidable.lean](PCP4Undecidable.lean).

- **PCP4.ordinary_four_solvable_not_computable** is ordinary binary PCP
  undecidability for inputs with exactly four pairs. Its input predicate
  permits repeated pairs and empty words.
- **PCP4.indexed_ordinary_four_solvable_not_computable** states the same
  result directly with a list of tile indices as the match witness.
- **PCP4.source_halts_iff_four_pairs** connects a source machine and input
  to the ordinary PCP instance constructed from it.
- **PCP4.halting_reduces_to_four_pairs** gives a computable function from
  codes in the universal halting problem to binary tile lists. Every list
  contains exactly four distinct pairs, and both words in every pair are
  nonempty. The machine halts if and only if its list has a match.
- **PCP4.no_computable_promise_solver** rules out even a computable decision
  predicate that needs to give correct answers only on those legal lists.
  **PCP4.solvable_not_computable** is the undecidability conclusion phrased
  for the language of legal lists with a solution.

The ordinary match predicate is spelled out in
[PCP4Reduction.lean](PCP4Reduction.lean). It allows arbitrary nonempty
sequences of pairs from the list, including repetitions, with no first
or last tile condition and no length bound.

## Build and audit

Use Lean and Lake **4.35.0**, with Mathlib **v4.35.0**
(commit 56a005855ea17e0b0958f73ec801ae140b0a1679). Elan reads the
included lean-toolchain file.

Download and unpack Halava's companion source from
[Zenodo 10.5281/zenodo.24778217](https://doi.org/10.5281/zenodo.24778217).
The archive is lean-pcp5-main.zip, snapshot
f9dc84a294db60f3e624551de1ca24baa7fc84e7. Its SHA-256 is:

    499854f5dde11a9ad8290523e3570aa8617b2705d851dfa616f0bc8c465ea038

Build the companion dependencies in that directory.

    lake exe cache get
    lake build Pcp5Lean.PCP5Unconditional Pcp5Lean.PCP5SourceSeedComputable \
      Pcp5Lean.PCP5TrackComputable

Then run this project's clean build from this directory.

    bash check.sh /absolute/path/to/lean-pcp5-main

The unmodified companion imports all of Mathlib in several modules. If that
is too slow or memory-intensive, the included companion replay narrows those
imports in a separate scratch copy. It requires the already downloaded
Mathlib cache, but does not require the companion modules to have been built.
Declaration statements and proof bodies remain unchanged.

    python3 replay_companion.py /absolute/path/to/lean-pcp5-main ./source-build
    PCP5_LEAN_PATH="$(cat source-build/lean-path.txt)" \
      bash check.sh /absolute/path/to/lean-pcp5-main

The clean build treats warnings in the new modules as errors. Checks.lean
audits the final declarations transitively, rejecting any axiom other than
propext, Classical.choice and Quot.sound, including sorryAx. Set
LEAN_TRUST_ZERO=1 to request a further transitive kernel replay of imports
at audit time. Rechecking all imported Mathlib modules can take much longer.

The recorded [clean build and audit](verification.log) passed. The run
used the import-only companion replay with 110 rebuilt upstream modules
and compiled this project's modules into a fresh output directory.

For a build without Mathlib or the companion, use bash check.sh --core.
That checks the guarded compiler and both directions to ordinary PCP but
does not check the Turing-machine source, computability or undecidability
conclusion. Set LEAN_BIN to an absolute path for a standalone Lean install.

## Where the proof lives

| Layer | Modules |
| --- | --- |
| Ordinary tile equality, forced groups, genuine startup and singleton closure | PCP4Grouping, PCP4Groups, PCP4Startup, PCP4Continuation, PCP4Reduction |
| Guarded appendant, exact padding and the phase clock | PCP4Tokens, PCP4Tracks, PCP4LayoutBasics, PCP4Layout |
| Legal physical tag traversal, bootstrap, FIFO simulation and halt drain | PCP4Walk, PCP4Sampling, PCP4LayoutSamples, PCP4FIFO, PCP4Drain, PCP4CompilerControl, PCP4Compiler |
| Computable transformations and the checked cyclic source | PCP4Alphabet, PCP4TokensComputable, PCP4LayoutBasicsComputable, PCP4LayoutComputable, PCP4BinaryComputable, PCP4Source, PCP4SourceCorrect |
| Universal halting reduction and final statements | PCP4Hardness, PCP4Undecidable |

The paper's deletion number is d. In the tile proof k denotes d minus 1.
The long appendant is U followed by b. The new source compiler is primitive
recursive on inputs of each fixed finite source machine, which is enough
for the universal halting reduction. The formalized reverse implication
uses the negative-balance argument in the independent review of the prose
proof. It reasons about all ordinary matches and does not assume that the
lower row stays ahead.
