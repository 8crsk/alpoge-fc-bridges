# alpoge-fc-bridges

This repository contains Lean 4 bridges from Levent Alpöge's 41 published statements into
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) (FC) at `dafc97c4`. It also contains a
semantic audit of those 41 statements.

Andrew Sutherland checked Alpöge's statements against their proofs
([verification page](https://math.mit.edu/~drew/alpoge-anon-claude/)). Each bridge has the form `Alpöge.Statement → FC.statement`,
so every result here is **conditional on that check**. The bridges add no mathematics beyond Alpöge's statements.

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25337658.svg)](https://doi.org/10.5281/zenodo.25337658)

**Note:** a short write-up is published as [iis:2612.01832](https://isitsolved.com/journal/20db0c132ab3) (version 2, correcting [iis:2612.01581](https://isitsolved.com/journal/16e5f30def84)) and archived on Zenodo, [10.5281/zenodo.25337658](https://doi.org/10.5281/zenodo.25337658) (PDF in `paper/`). It was refereed before publication by a model family different from the drafting agent.

**Correction (2026-12-23):** v1.0 of this repository called Erdős 52 the one new result and said that no other formalization was
found. That was wrong: jxzd123452's Lean proof is three days older than ours. Our search missed it because it was not on Palomar
until 18 December. Nothing in the Lean files changes.

## Toolchain
- Lean v4.34.1 with Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`, the toolchain Sutherland used.
- Each `.lean` file is standalone and imports only `Mathlib`. The exception is `Palomar42Compose/` (see below).
- Each `.log` file is the full compiler output, ending with `exit=<code> <UTC>`.
- `#print axioms` on every bridge theorem lists only `propext`, `Classical.choice`, `Quot.sound`.
- File hashes are in `Bridges/bridges.sha256`.

```
lake exe cache get
lake env lean Bridges/ErdosSzemerediBridge.lean
```

## Erdős 52, end to end (`EndToEnd/`)

`EndToEnd/Erdos52EndToEnd.lean` closes the chain for Erdős 52 with no hypotheses. It was compiled inside project 03 of
Sutherland's edition (commit `91ea0fd9`) after a full build of that project (12,659 jobs), and gives
`theorem erdos_52_end_to_end : FC.Erdos52.erdos_52_statement`. `#print axioms` lists only `propext`, `Classical.choice`
and `Quot.sound`. Details are in `EndToEnd/README.md`.

## Bridges (`Bridges/`)

| FC statement | From | Status elsewhere |
|---|---|---|
| `Erdos52.erdos_52` (sum-product, ε-form) | `ErdosSzemeredi` | already proved in Lean by [jxzd123452](https://github.com/jxzd123452/erdos-52-lean), on top of OpenAI's modules (commits dated 2026-12-14; [Palomar 2026-12-18-000108](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000108)). This is a second, separate route, **verified end to end** (`EndToEnd/`) |
| `erdos_393` and the negation of `variants.infinitely_often_one` | `AbcInequalityRationals` | also via OpenAI's abc (Palomar 2026-12-15-000042); also Sutherland's `FactorialBridge` (from a further theorem of the source) |
| `erdos_935.parts.iii` | `AbcInequalityRationals` | also Palomar 2026-12-08-000057 |
| `erdos_936` (2ⁿ±1, n!±1) | `AbcInequalityRationals` | also Palomar 2026-12-15-000038 |
| `erdos_977.variants.factorial` | `AbcInequalityRationals` | abc-conditional: Palomar 2026-12-09-000033; also Sutherland's `FactorialBridge` |
| `fermat_catalan` | `AbcInequalityRationals` | abc-conditional: Palomar 2026-12-15-000011 |
| `HooleyHypothesis a` (all a) | `ExtendedRiemannHypothesis` | feeds Palomar 000042 (Artin under Hooley) |
| `riemannHypothesis` | `ExtendedRiemannHypothesis` | FC already marks it solved |
| `serre_uniformity` | `SerreUniformityQuestion` | **conditional on an extra hypothesis H** (below) |

**H, for Serre.** FC writes non-CM as `j ∉ cmJInvariants`, while Alpöge uses non-CM of the period lattice. H says: if a lattice has
complex multiplication and its j-invariant is rational, then that j-invariant is one of FC's 13 CM values. This follows from
CM theory plus Baker–Heegner–Stark, neither of which is in Mathlib.

**Artin (`Palomar42Compose/ArtinAlpoge.lean`).** This file composes the Hooley bridge with S. Niedzielski's Palomar entry
PALOMAR-2026-12-09-000042 to get the four FC Artin statements. It builds inside that entry's project, on Lean v4.35.0 with
Mathlib 56a00585, not on the toolchain above. `ArtinAlpoge.log` is the compile log (exit 0, standard axioms).

Sutherland's readable edition of the proofs ([AndrewVSutherland/alpoge-anon-claude](https://github.com/AndrewVSutherland/alpoge-anon-claude),
`further/formal-conjectures/`) independently bridges further theorems of the source to Erdős 393, 935.i, 977.factorial, 208, 145,
367, 978, Büchi, Erdős–Ulam, `ABC.abc` and others. It does not include Erdős 52.

## Audit summary (`AUDIT_REPORT.md`)
- No counterexample, vacuity or junk-value trivialization was found in any of the 41 statements. Six claimed defects were each refuted.
- Several statements are narrower than their names suggest, including `FueterPolyaExplicit`, `SkolemPositivity` (scope) and
  `BombieriLangHeights`.
- One encoding defect was found in FC itself: `fermat_catalan.variants.darmon_granville` uses `({a, b, c} : Set ℕ).Pairwise`,
  which admits the triple (2, 2, 2). Its truth value is unchanged. The Lean reproducer is in `Reproducers/`.
- Supporting Lean files: `Audit/` (audit lemmas) and `NonVacuity/` (16 sanity suites). Every file in those folders compiles with exit 0
  and only standard axioms.
- `tools/check_fidelity.py` checks that each bridge's copies of the FC and Alpöge statements are verbatim.

## How this was made
The bridge proofs and the statement audit were drafted by AI models (Anthropic Claude, OpenAI GPT, Google Gemini, xAI Grok and
others), which cross-checked one another. Every Lean file was compiled locally with only the standard axioms, and I am
responsible for the claims. `AUDIT_REPORT.md` lists which model families agreed on each verdict.

## Credits
- Statements: Levent Alpöge and collaborators. Their statement text is reproduced verbatim inside the bridges so that each file can
  be checked on its own.
- Verification: Andrew Sutherland. The bridge format follows his `ABCBridge.lean` and `ERHBridge.lean`. The lemma
  `ERHBridge.eqOn_compl_one` is copied verbatim from his file.
- Target statements: the formal-conjectures contributors (Apache-2.0).
- Artin composition: S. Niedzielski's Palomar 000042.

## License
Apache-2.0 (see `LICENSE`) for the original material in this repository. Copied statement text remains its authors'.
