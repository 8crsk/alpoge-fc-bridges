# Erdős 52, end to end

`Erdos52EndToEnd.lean` proves the formal-conjectures statement of Erdős Problem 52 with no hypotheses:

```lean
theorem erdos_52_end_to_end : FC.Erdos52.erdos_52_statement
-- ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C, 0 < C ∧ ∀ A : Finset ℤ,
--   max ↑(A + A).card ↑(A * A).card ≥ C * ↑A.card ^ (2 - ε)
```

This is not the first Lean proof of the statement. [jxzd123452/erdos-52-lean](https://github.com/jxzd123452/erdos-52-lean) has commits
dated 2026-12-14, three days before this build, and is registered as [PALOMAR-2026-12-18-000108](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000108).
It builds on OpenAI's Lean modules rather than on Alpöge et al.'s proof.

`Erdos52EndToEnd.lean` is compiled inside project `03-effective-mordell-skolem-ridout` of
[AndrewVSutherland/alpoge-anon-claude](https://github.com/AndrewVSutherland/alpoge-anon-claude) at commit
`91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14`, which contains Alpöge et al.'s proof `ErdosSzemerediProof.theoremProved` of
`ErdosSzemeredi.Statement`. The file:
- imports `Statements.ErdosSzemerediProved` from that project;
- contains the bridge theorems of `../Bridges/ErdosSzemerediBridge.lean` unchanged, except that its copy of Alpöge's
  definitions is dropped in favour of the project's own `Statements.ErdosSzemeredi`, which is identical to the published
  statement file;
- applies them to `theoremProved`.

## Result (`Erdos52EndToEnd.log`)

```
'ErdosSzemerediProof.theoremProved' depends on axioms: [propext, Classical.choice, Quot.sound]
'erdos_52_end_to_end' depends on axioms: [propext, Classical.choice, Quot.sound]
'erdos_52_end_to_end_threeSets' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## How it was built (2026-12-17, one Windows laptop: 12 cores, 28 GB RAM)

1. Copy project 03 to a short path (Windows long paths were off), with Mathlib `d13f23b7` taken from an existing build of
   the same revision.
2. Build: `lake build Statements.ErdosSzemerediProved` finished with "Build completed successfully (12659 jobs)", of
   which 8,923 are Mathlib.
3. Compile this file: `lake env lean E2E/Erdos52EndToEnd.lean`, exit 0.

The build took several passes, all resuming from the previous one:
- Two passes failed with "failed to read file" errors. Running 24 parallel jobs exhausted Windows' memory commit limit:
  on Windows each Lean process holds its own copy of the imported `.olean` files, about 4–8 GB per process.
- The final pass used `LEAN_NUM_THREADS=4`.

No Lean error other than these resource failures occurred. `build_tail.log` is the end of the final pass.

The formal-conjectures statement is compiled here against Mathlib `d13f23b7`, the proofs' revision, rather than against the
Mathlib that formal-conjectures pins.
