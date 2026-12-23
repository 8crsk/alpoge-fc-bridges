# Alpöge's 41 statements: Formal Conjectures bridges and semantic audit

Date: 2026-12-17. Worker codes (W4, N8, C1c, …) name individual AI reviewer runs; the families are listed in §4.

Inputs:
- Alpöge's 41 statement files. Tarball sha256 `8320c39d…6636796`, the same value as on Sutherland's page.
- Sutherland's verification page (last updated 2026-12-14), checked on Lean v4.34.1 with Mathlib `d13f23b7`.
- google-deepmind/formal-conjectures (FC) at `dafc97c4`.

All Lean work uses that same toolchain unless marked otherwise.

Labels used throughout:
- `PROVED (Lean, std axioms)`: compiled here; `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound`.
- `BUG REPRODUCED (Lean)`
- `VERIFIED (code/log)`
- `AUDITED (multi-model)`: at least two model families agree.
- `OPEN / UNCERTAIN`

## 1. Headline results

1. **Bridges, PROVED (Lean, std axioms).** Each theorem has the form `Alpöge.Statement → FC.statement`, so each FC statement is settled
   *conditionally on Sutherland's check of Alpöge's proofs*. Sections 2 and 3 have the full table. The FC statements reached are:
   - **Erdős 52**, from `ErdosSzemeredi`. *Corrected 2026-12-23:* this is not a new result. jxzd123452 already had a Lean proof
     (`jxzd123452/erdos-52-lean`, commits dated 2026-12-14; PALOMAR-2026-12-18-000108), built on OpenAI's modules. Every abc and ERH
     corollary below also has prior art from OpenAI's abc/ERH or from abc-conditional Palomar entries (§2), so for those the
     Alpöge route is an independent second source.
   - **Erdős 393**, the negation of its "infinitely often 1" variant, **935.iii**, **977** (factorial variant), **936** (all four variants)
     and **Fermat–Catalan**, all from `AbcInequalityRationals`.
   - **Hooley's hypothesis** (∀ a) and **RH**, from `ExtendedRiemannHypothesis`. The four FC Artin statements follow by composing with
     Palomar 000042, but that composition is on a different toolchain (§3).
   - **Serre uniformity**, *conditional on an extra hypothesis H*: the CM-lattice ⇒ CM-j-invariant direction of the theory of complex
     multiplication (CM) plus Baker–Heegner–Stark. H is not in Mathlib.
2. **No bug was reproduced in any of Alpöge's 41 statements.** Six claimed defects, raised by four model families, were each refuted by
   at least two other families. Three were refuted in Lean or by direct source citation (§5).
3. **One FC encoding defect, BUG REPRODUCED (Lean).** It is in formal-conjectures, not in Alpöge's files.
   `fermat_catalan.variants.darmon_granville` (FermatCatalanConjecture.lean:72, `research solved`) writes coprimality as
   `({a, b, c} : Set ℕ).Pairwise Nat.Coprime`. A set literal collapses equal elements, so the non-coprime triple (2,2,2) with
   2³+2³=2⁴ is admitted. The truth value is unchanged (the extra solutions are finite), but the formal statement admits the wrong
   triples. A scan of all 2364 FC files found no other harmful use of the pattern.
4. **Naming and scope:** five statements are AUDITED (multi-model) as WEAKER than their names suggest. None is wrong as written (§4).
5. **Checker limits:** 15 statements were flagged "a checker reached a limit". They cover 18 targets in 9 projects, and every target
   was still accepted by at least 3 non-Lean-kernel checkers (VERIFIED (code/log), §6).

## 2. Bridges (`Bridges/`)

All files are compiled with `lake env lean`. Each `.log` ends with `exit=<code> <UTC>`. File hashes are in `bridges.sha256`.

| FC target (dafc97c4) | Alpöge statement | File / theorem | Label | Referees |
|---|---|---|---|---|
| `Erdos52.erdos_52` | `ErdosSzemeredi` | `ErdosSzemerediBridge.lean` · `fc_erdos_52_of_alpoge`, `_threeSets` | PROVED (Lean, std axioms) | Claude author; OpenAI R1 ACCEPT; Google C2 ACCEPT |
| `erdos_393`, ¬`variants.infinitely_often_one` | `AbcInequalityRationals` | `Erdos393Bridge.lean` | PROVED (Lean, std axioms) | OpenAI R2 ACCEPT w/ notes; Google C2 |
| `erdos_935.parts.iii` | `AbcInequalityRationals` | `Erdos935Bridge.lean` | PROVED (Lean, std axioms) | OpenAI R2; Google C2 |
| `erdos_977.variants.factorial` | `AbcInequalityRationals` | `Erdos977Bridge.lean` | PROVED (Lean, std axioms) | OpenAI R3 ACCEPT w/ notes; Google C3 ACCEPT |
| `erdos_936` (2ⁿ±1, n!±1) | `AbcInequalityRationals` | `Erdos936Bridge.lean` | PROVED (Lean, std axioms) | OpenAI R3; Google C3 |
| `fermat_catalan` | `AbcInequalityRationals` | `FermatCatalanBridge.lean` | PROVED (Lean, std axioms) | OpenAI R3; Google C3 |
| `HooleyHypothesis a`, ∀ a | `ExtendedRiemannHypothesis` | `HooleyBridge.lean` (reuses Sutherland's `ERHBridge.fc_of_alpoge`) | PROVED (Lean, std axioms) | OpenAI R2; Google C2 |
| `riemannHypothesis` | `ExtendedRiemannHypothesis` | `RHBridge.lean` · `fc_riemannHypothesis_of_alpoge` | PROVED (Lean, std axioms) | Claude author (W10); fidelity checker PASS. FC already marks RH solved, so this is corroboration only |
| `serre_uniformity` | `SerreUniformityQuestion` | `SerreUniformityBridge.lean` · `fc_serre_uniformity_of_alpoge_of_H` | PROVED (Lean, std axioms) **conditional on H** | OpenAI R1 ACCEPT w/ notes; Google W2 |

Notes:
- **Serre.** FC writes non-CM as `j ∉ cmJInvariants` (the 13 rational CM j-invariants). Alpöge's statement uses non-CM of the period lattice.
  - The bridge needs `H : ∀ L α, (α·L ⊆ L) → α ∉ ℤ → ∀ q : ℚ, Δ ≠ 0 → j(L) = q → q ∈ cmJInvariants`.
  - The converse direction is proved: `alpoge_nonCM_of_fc`, `not_withoutCM_ofJ0/1728`.
  - `bound_37` (the explicit 37) does not follow.
  - The constant used is C = 2^2^161.
- **Prior art** (checked against FC origin/main `b8206805` and FC GitHub search, 2026-12-17). The Alpöge routes give an
  *independent* second source for each of these:
  - Erdős 393: Palomar 2026-12-15-000042 (OpenAI abc).
  - Erdős 935.i and 935.iii: Palomar 2026-12-08-000057. v1 is conditional on abc; v2 is unconditional via openai/math. FC recorded the
    abc-conditional variants in #10671 (merged 2026-12-17).
  - Erdős 936, four variants: Palomar 2026-12-15-000038 (OpenAI abc).
  - Erdős 977.factorial: Palomar 2026-12-09-000033 (abc ⇒ 977.factorial). FC records it as `erdos_977.variants.factorial_of_abc`
    (#9926, merged).
  - Fermat–Catalan: Palomar 2026-12-15-000011 (abc ⇒ FC) and open FC PR #9921.
  - Artin: Palomar 000042 (conditional on Hooley) and 000073 (unconditional, via OpenAI's ERH).
  - RH from Alpöge's RH, and the Density Hypothesis: open FC PR #8456 (2026-11-27) claims a full Lean proof of the zeta density
    hypothesis from Alpöge's RH plus Mercuri's summability theorem. That supersedes our DH reduction (§3).
  - So every abc and ERH corollary above already exists, either from OpenAI's abc/ERH or as an abc-conditional proof that composes
    with Sutherland's ABC bridge. The Alpöge bridges here are direct, single-file, std-axiom routes from a second, independently
    verified source. **That redundancy is their whole value; none of them settles anything new.**
  - Sutherland's readable edition (github.com/AndrewVSutherland/alpoge-anon-claude, `further/formal-conjectures/`, 2026-12-16) bridges further
    theorems of the same source to Erdős 393, 935.i, 977.factorial and others. It has no Erdős 52 bridge.
  - **Erdős 52** (from `ErdosSzemeredi`): no FC PR or Palomar entry was found up to 2026-12-17, and FC main `b8206805` tags it `research open`.
    *Corrected 2026-12-23:* an earlier version called this the one clearly new settlement. It is not. jxzd123452's Lean proof has commits
    dated 2026-12-14 and was registered on 2026-12-18 as PALOMAR-2026-12-18-000108. It builds on OpenAI's modules, so the Alpöge route is a
    second, separate one. That route is PROVED (Lean, std axioms) end to end, with no hypotheses,
    by compiling the bridge against Alpöge's proof in project 03 of Sutherland's edition (`EndToEnd/`, 2026-12-17). The conditional Serre bridge (modulo H) also
    has no counterpart that we found.
- **Fidelity.** The fidelity script `tools/check_fidelity.py` found every FC copy verbatim. W10 found a checker bug (now fixed): a binder `(h : T)` was
  rewritten as `T → …` without parentheses, which is wrong when T contains ∀/→. No current bridge has such a binder, and all Artin
  statement shapes were also checked by `Iff.rfl` in Lean.

## 3. Conditional and partial results (not settlements)

- **Artin (4 FC statements: parts.i, parts.ii and the two odd-power variants)** follow from Alpöge ERH, via `HooleyBridge`, then
  Palomar 000042. File: `Palomar42Compose/ArtinAlpoge.lean` (build inside the Palomar 000042 project).
  - Compiled with std axioms on **000042's own toolchain** (Lean v4.35.0, Mathlib 56a00585), twice (W10 and orchestrator): PROVED (Lean, std axioms) on that toolchain.
  - OPEN / UNCERTAIN (minor): Alpöge's statement text is re-elaborated on a newer Mathlib than Sutherland checked. Porting 000042 back
    to v4.34.1 needs proof repair.
- **Density Hypothesis.** `fc_density_hypothesis_of_alpoge` is PROVED, but it assumes N(1/2,T) ≪_ε T^{1+ε}, a classical zero-count bound
  that is not in Mathlib, so our own result is only a reduction. Under RH, N(σ,T) = 0 for σ > 1/2 is PROVED. FC PR #8456 claims a
  full proof of DH (not checked by us).
- **Serre:** see H above. **Darmon–Granville:** not bridged, because of the FC encoding defect (§1.3).

## 4. Semantic-faithfulness verdicts, all 41 statements (AUDITED (multi-model) unless stated)

Families: G = Google (gemini-4-neon W4/N9, gemini-4-carbon W2/C1c/C2/C3), O = OpenAI (gpt-6-luna W6/R1–R3/C1d, gpt-5.6-luna N8),
A = Anthropic (Claude orchestrator/opus/sonnet), X = xAI (grok-4.7 W7/W11b), DS = DeepSeek (N1), M = Muse (N2/N7b),
C = Composer (N3/N10). "NV" means a Lean non-vacuity file exists (`NonVacuity/`, 16 files, all exit 0, std axioms).
"FAITHFUL" means the decisive audits agree that the formal statement expresses the named conjecture or an explicit strengthening of it.
"FAITHFUL" is an audit judgement, not a proof.

| # | Statement | Verdict | Agreeing families | Lean / notes |
|---:|---|---|---|---|
| 1 | AbcInequalityFields | FAITHFUL | G, O, DS | NV |
| 2 | AbcInequalityRationals | FAITHFUL | G, O, X | NV; Sutherland ABC bridge + 6 bridges here |
| 3 | AbcInequalityRelative | FAITHFUL | G, O, DS | |
| 4 | ArtinHolomorphy | FAITHFUL | G, O, X | NV (Euler factor not evaluated at a concrete place) |
| 5 | BogomolovMiyaokaYau | FAITHFUL (caveats) | X, O (N8); W4 risk-2 resolved | |
| 6 | BombieriLangConjecture | FAITHFUL | G, O, M | |
| 7 | BombieriLangHeights | **WEAKER than name** | O (N8), C (N3); G said F(c) | Pointwise height bound off a bounded exceptional locus, not BL finiteness |
| 8 | BombieriLangHypersurface | FAITHFUL | G, O, A | N2 "BROKEN: omits `0 < n`" refuted: `0 < n` is present at line 160 |
| 9 | ClassGroupsAndFields | FAITHFUL | G, M | |
| 10 | DedekindConjecture | FAITHFUL | G, O, X | NV; `Compositum` part is an open strengthening (N9) |
| 11 | EffectiveFaltings | FAITHFUL | G, M | |
| 12 | EffectiveFaltingsCosets | FAITHFUL (caveats) | G, M; C dissents | N3 "WEAKER" is single-model and unconfirmed: OPEN / UNCERTAIN (minor) |
| 13 | EffectiveMordell | FAITHFUL | G, DS | |
| 14 | EffectiveMordellSharp | FAITHFUL | G, DS | |
| 15 | EffectiveRidout | FAITHFUL | G, M, O | NV; ∏ₚ\|x\|ₚ\|y\|ₚ is the standard (strongest) Ridout normalization |
| 16 | EffectiveRoth | FAITHFUL | G, O, X | NV |
| 17 | EffectiveShafarevich | FAITHFUL | G, DS | |
| 18 | EffectiveSubspace | FAITHFUL | G, O, DS | |
| 19 | ErdosSzemeredi | FAITHFUL | G, O, X | NV; Erdős 52 bridge |
| 20 | ExtendedRiemannHypothesis | FAITHFUL | G, O, X | NV; Sutherland ERH bridge + Hooley/RH bridges |
| 21 | FourTermEquation | FAITHFUL (caveat N≠8) | G, O, X | NV |
| 22 | FueterPolyaConjecture | FAITHFUL | G, O | N3 "WEAKER" rested on a misidentification of the classical theorem (refuted by C1c, C1d) |
| 23 | FueterPolyaExplicit | **WEAKER than name** | O, X, G | NV; content is the rational injectivity of x^n+3y^n (large odd n), not the Fueter–Pólya bijection classification |
| 24 | HeightConjecture | FAITHFUL | G, M, O | N3 "SUSPECT: sInf ∅ = 0" refuted: `IsGLB (bounds m) (stableHeight m)` at line 292 |
| 25 | LangSilvermanConjecture | FAITHFUL (caveats) | X, O | |
| 26 | MordellPlaneCurves | FAITHFUL | G, M | NV gap: `HasLargeHeight` never shown inhabited (OPEN) |
| 27 | PolynomialValues | FAITHFUL | G, O, X | NV |
| 28 | SerreUniformityQuestion | FAITHFUL (caveats) | G, O, A | W7 "BROKEN over ℚ(√5)" refuted: p ∤ disc F ⇒ F ∩ ℚ(ζₚ) = ℚ; bridge conditional on H |
| 29 | ShafarevichVarieties | FAITHFUL | G, C | |
| 30 | SharpMordellConjecture | FAITHFUL (caveats) | X, O | |
| 31 | SkolemPositivity | **WEAKER in scope** | G, O, M | Restricted recurrence classes only |
| 32 | SkolemProblem | FAITHFUL | G, O, X | NV |
| 33 | SzpiroConjecture | FAITHFUL | G, X | NV; an empty `oggValues` would only *strengthen* it (O, G) |
| 34 | SzpiroConjectureSharp | FAITHFUL | G, X | |
| 35 | TorsionConjecture | FAITHFUL | G, A; O dissent | NV proves `CMFieldProperties`; W7/C1d "CM torsion infinite" refuted (§5) |
| 36 | UniformBombieriLang | FAITHFUL | G, M | |
| 37 | UniformMordellCount | FAITHFUL | G, O, M | NV |
| 38 | UniformMordellCountSharp | FAITHFUL | G, M | |
| 39 | VojtaConjecture | FAITHFUL | G, C | |
| 40 | ZilberPinkConjecture | FAITHFUL (caveats) | X, O | |
| 41 | ZilberPinkHeights | FAITHFUL (caveats) | X, A, G | N8 "WEAKER: ℕ junk live" refuted in Lean (Z1, §5) |

Coverage limits:
- W6 (OpenAI) returned UNCERTAIN on 23 files. The rows above count only decisive verdicts.
- 25 of the 41 statements have no Lean non-vacuity file.

## 5. Claimed defects in Alpöge's statements: all refuted

| Claim (raised by) | Resolution | Refuted by |
|---|---|---|
| BombieriLangHypersurface omits `0 < n` (N2, Muse) | Source line 160: `IsGeneralType k V.functionField n → 0 < n →` | A (source), O (C1b/C1d, compiled type), G (C1c) |
| Serre false over ℚ(√5), p ≡ 1 mod 5 (W7, xAI) | ℚ(√5) ⊄ ℚ(ζₚ) for p ≠ 5; full image is only claimed when p ∤ disc F | A, G (W2, C1c), O (C1d) |
| Torsion over ℚ^CM infinite for CM curves (W7, xAI; C1d, OpenAI) | `{x \| IsCM x}` is the fixed field of the normal closure of {[c,g]}. For E: y²=x³−x, Gal(ℚ(E[3])/ℚ) = SD16, [c,r] = r² acts without nonzero fixed points, so E[3](ℚ^CM) = 0. In general [c,α] = ᾱ/α leaves only boundedly many torsion points fixed. C1d's premise "ray class fields of ℚ(i) are CM" is false: c is not central | A, G (C1c) |
| HeightConjecture `sInf` junk (N3, Composer) | Guarded by `IsGLB` (line 292); `IsGLB s a` on ℝ forces s nonempty and bounded below | A, M, O (C1b, with a compiled Lean lemma), G |
| ZilberPinkHeights ℕ `sSup`/`sInf` junk makes it weaker (N8, OpenAI) | PROVED (Lean, std axioms), `audit_lean/Z1Faithful.lean`. The `defect` junk is unreachable unconditionally (U = ⊤ special cover). Given the kernel-proved `ZilberPinkConjecture.Statement`, the `krullDimension` junk is also unreachable, and `defect = dim S₀ − dim W` | A (Lean), G (C1c) |
| Szpiro empty `oggValues` (W6/W11b) | `sInf ∅ = 0` lowers the conductor, which makes the inequality *harder*, never weaker. Good-reduction witness is in Lean | O, G, X |

## 6. Checker limits (VERIFIED (code/log))

The flags cover statements 5, 6, 7, 8, 9, 19, 22, 24, 25, 28, 29, 30, 36, 38 and 39: 18 targets across projects
01, 02, 03, 04, 05, 06, 08, 09 and 11.

What the logs show:
- 15 targets passed all four of nanoda, con-leche `5dc36dc`, con-ron `3f22699` and lean4lean `--fresh`.
- LangSilverman and SharpMordell overflowed nanoda's stack (exit 134) and passed the other three.
- Vojta hit a lean4lean deterministic timeout and passed the other three.

Root causes:
- Bundled con-* v4.36.0 refused a reflexive inductive on 10 targets (exit 2).
- Bundled con-* hit `whnfCore` fuel exhaustion on 8 targets (exit 3).
- The newer con-* builds accept all 18.

There is no checker-coverage gap on any flagged target, and the two analyses that checked this agree (W4 Google, N5 Claude). Minor
procedural notes:
- SharpMordell has no green `lake comparator` run posted.
- LangSilverman's "16 GB stack" and Vojta's "raised step budgets" appear only in Sutherland's prose; no logs of those runs are posted.
- Whether the checkers are truly independent of each other is not established (OPEN / UNCERTAIN).

## 7. Reproduction

1. This repository is a Lake project. Its lakefile pins Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`, with Lean v4.34.1. Run `lake exe cache get` first.
2. Compile a file with `lake env lean <file>`.
3. Check that every `#print axioms` line is a subset of `[propext, Classical.choice, Quot.sound]`.
4. Compare file hashes against `Bridges/bridges.sha256`.

Folders:
- Reproducer: `Reproducers/SemAudit.lean`, theorem `set_pairwise_collapse_defect`.
- Audit Lean files: `Audit/`.
- Non-vacuity suite: `NonVacuity/`.

Compile notes:
- Two audit Lean files failed to compile: C1c's `CarbonVerified.lean` (exit 1) and N9's `SanityCheck.lean` (sorry). Neither is used
  as Lean evidence; those reviewers count only through their written verdicts.
- `ArtinAlpoge.lean` (Palomar v4.35 toolchain) was compiled by W10 and recompiled independently by the orchestrator: exit 0, std axioms (`Palomar42Compose/ArtinAlpoge.log`).
