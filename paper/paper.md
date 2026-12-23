*Changes in this version (v2, 23 December 2026).* This version corrects the status of Erdős #52. Version 1 reported that our search had found no earlier formalization and did not mention an existing Lean proof by jxzd123452, whose commits are dated 14 December, three days before our build. We now cite it (Sections 1, 5 and 7). Section 6 records that the formal-conjectures fix was merged. No Lean file, theorem or audit verdict changes.

## 1. Summary

On 7 December 2026 L. Alpöge announced 41 statements in arithmetic geometry and number theory as Lean 4 files. They are proved by an obfuscated, machine-generated Lean development written with an anonymous collaborator and Claude. Between 12 and 14 December A. V. Sutherland checked the proofs against the published statements with several independent proof checkers ([verification page](https://math.mit.edu/~drew/alpoge-anon-claude/)). His page notes that whether the statements say what is intended "is a separate question, not settled here". On 16 December he released a readable edition of the proofs ([AndrewVSutherland/alpoge-anon-claude](https://github.com/AndrewVSutherland/alpoge-anon-claude)).

This note reports three things.

1. **Erdős Problem #52 (the sum-product problem over $\mathbb Z$), end to end.** We give a short Lean bridge from Alpöge's statement `ErdosSzemeredi.Statement` to the statement `Erdos52.erdos_52` of google-deepmind/formal-conjectures (FC). We then compiled it against Alpöge's proof in project 03 of Sutherland's edition. The result is a Lean theorem
   $$\forall \varepsilon\in(0,1)\ \exists C>0\ \forall A\subset\mathbb Z \text{ finite}:\quad \max(|A+A|,|AA|)\ \ge\ C\,|A|^{2-\varepsilon},$$
   whose `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`. It has no hypotheses. **This is not the first Lean proof of #52.** The repository [jxzd123452/erdos-52-lean](https://github.com/jxzd123452/erdos-52-lean) proves the same statement on top of OpenAI's Lean modules. Its commits are dated 14 December 2026, and it was registered on Palomar on 18 December as [PALOMAR-2026-12-18-000108](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000108). Our search on 17 December covered FC and Palomar and missed it. Our result is a second route to the same statement, through a different Lean development. We know of no other bridge from `ErdosSzemeredi.Statement` to FC's statement.
2. **Eight further bridges** to FC statements: Erdős 393 (and the negation of a variant), 935(iii), 936 (four variants), 977 (factorial variant), Fermat–Catalan, Hooley's hypothesis for Artin's conjecture, RH, and Serre's uniformity question. The last is conditional on one extra hypothesis. Every target except Serre's already had a formalization, via OpenAI's Lean proofs of abc/ERH or via abc-conditional Palomar entries. For those, ours are an independent second route, not new results.
3. **A semantic audit of all 41 statements**, cross-checked by seven AI model families. It looked for junk values, vacuity, and mismatches between names and content. No defect was found in any statement. Six claimed defects were raised and each was refuted, some in Lean. Three statements are narrower than their names suggest. The audit also found one encoding defect in FC itself (§6).

The mathematics of #52 is entirely in Alpöge et al.'s proof. Our contribution is the formal link to the standard statement, the end-to-end check, and the audit.

## 2. The sum-product statement and the bridge

Alpöge's file `ErdosSzemeredi.lean` defines, for a field $F$ and $h\ge 2$, `sums h A` $=\{a_1+\dots+a_h : a_i\in A\}$ and `prods h A` $=\{a_1\cdots a_h\}$. Its `Statement` is the conjunction of two explicit-constant forms. The one we use is

> **ManyTerms.** For all $h\ge 2$, $d$, $n\ge 0$, every number field $F$ with $[F:\mathbb Q]\le d$, and every nonempty finite $A\subset F$,
> $$|A|^{\,h-\frac1{n+1}}\ \le\ c(h,d,n)\cdot \max\big(|hA|,\ |A^{h}|\big),\qquad c(h,d,n)=\mathrm{tower}_9\!\big(10^9h^4(n+1)^2+d+1\big).$$

The other conjunct, `ThreeSets`, is an asymmetric three-set version. `Statement` is `ThreeSets ∧ ManyTerms`, and the bridge uses its second component `h.2`.

The FC statement `Erdos52.erdos_52` at commit `dafc97c4` reads `∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℤ, max (A+A).card (A*A).card ≥ C * A.card ^ (2 - ε)`.

**Bridge** (`Bridges/ErdosSzemerediBridge.lean`, theorem `fc_erdos_52_of_alpoge`). Given $\varepsilon\in(0,1)$, choose $n$ with $\frac1{n+1}<\varepsilon$. For a nonempty finite $A\subset\mathbb Z$, map it into $\mathbb Q$. The cast is injective and a ring homomorphism, so $|A|$, $|A+A|$ and $|AA|$ are unchanged (`card_cast`), and `sums 2`/`prods 2` agree with pointwise $A+A$/$AA$ (`sums_two_eq`, `prods_two_eq`). ManyTerms with $h=2$, $d=1$, $F=\mathbb Q$ gives $|A|^{2-1/(n+1)}\le T\max(|A+A|,|AA|)$ with $T=c(2,1,n)$. Since $|A|\ge1$, $|A|^{2-\varepsilon}\le|A|^{2-1/(n+1)}$, so $C=1/T$ works. The empty set is trivial.

A second, independent proof, `fc_erdos_52_of_alpoge_threeSets`, uses `ThreeSets` with $A=B=C$; small sets are handled by an explicit threshold.

The file copies the FC statement verbatim as `def erdos_52_statement : Prop` and Alpöge's definitions verbatim, following the format of Sutherland's own bridges. A script diffs both copies against their sources.

**End to end** (`EndToEnd/Erdos52EndToEnd.lean`). We built project `03-effective-mordell-skolem-ridout` of Sutherland's edition (commit `91ea0fd9`) on Lean v4.34.1 with Mathlib `d13f23b7`. The final, successful pass covered all 12,659 build jobs; earlier passes stopped only because of memory exhaustion on the build machine. The target `Statements.ErdosSzemerediProved` and its 3,736 non-Mathlib modules built with no Lean errors. The end-to-end file:

- imports that module;
- reuses the bridge with the project's own copy of the statement, which is identical to the published file;
- proves `theorem erdos_52_end_to_end : FC.Erdos52.erdos_52_statement`.

`#print axioms` reports `[propext, Classical.choice, Quot.sound]`, as it does for `ErdosSzemerediProof.theoremProved` itself.

**Consistency check.** T. F. Bloom, W. Sawin, C. Schildkraut and D. Zhelezov, *The sum-product conjecture is false for real numbers*, arXiv:2605.28781 (2026), construct arbitrarily large finite $A\subset\mathbb R$ with $\max(|A+A|,|AA|)\le|A|^{2-c}$ for an absolute $c>0$. Their sets lie in number fields of growing degree. ManyTerms does not contradict this, because its constant $c(h,d,n)$ depends on the degree bound $d$. For $d=1$ the theorem specializes to $\mathbb Q$. With $h=2$ and arbitrary exponent loss, it implies the usual integer sum-product formulation. The same argument with general $h$ gives the $h$-fold form $\max(|hA|,|A^h|)\gg_{h,\varepsilon}|A|^{h-\varepsilon}$ over $\mathbb Z$. That form is not in FC and we did not formalize it.

## 3. Other bridges

| FC target (`dafc97c4`) | From | Status of the target elsewhere |
|---|---|---|
| `erdos_393`, ¬`variants.infinitely_often_one` | `AbcInequalityRationals` | PALOMAR-2026-12-15-000042 (OpenAI abc; a different entry from the Artin one); Sutherland `FactorialBridge` |
| `erdos_935.parts.iii` | same | Palomar 2026-12-08-000057; FC #10671 |
| `erdos_936` (2ⁿ±1, n!±1) | same | Palomar 2026-12-15-000038 |
| `erdos_977.variants.factorial` | same | Palomar 2026-12-09-000033 (abc-conditional); Sutherland `FactorialBridge` |
| `fermat_catalan` | same | Palomar 2026-12-15-000011 (abc-conditional) |
| `HooleyHypothesis a` for all `a` | `ExtendedRiemannHypothesis` | feeds PALOMAR-2026-12-09-000042 (Artin under Hooley); PALOMAR-2026-12-15-000073 is unconditional |
| `riemannHypothesis` | same | already marked solved in FC |
| `serre_uniformity` | `SerreUniformityQuestion` + **H** | none found |

All bridges compile on Lean v4.34.1 with Mathlib `d13f23b7`, and `#print axioms` shows only the three standard axioms.

Composing `HooleyBridge` with S. Niedzielski's Artin entry PALOMAR-2026-12-09-000042 gives the four FC Artin statements. That composition was compiled on 000042's toolchain (v4.35.0), which is newer than the toolchain Sutherland checked.

**H for Serre.** FC writes "non-CM" as $j\notin\{$the 13 rational CM $j$-invariants$\}$, while Alpöge uses "the period lattice has no complex multiplication". The bridge assumes the theory-of-CM fact that a CM lattice with rational $j$ has $j$ among those 13 values (Baker–Heegner–Stark). That fact is not in Mathlib. The converse direction is proved. Alpöge's explicit constant $2^{2^{161}}$ does not give FC's `bound_37`.

## 4. Semantic audit of the 41 statements

**Method.** Each statement was read independently by reviewers from seven model families: Anthropic Claude, OpenAI GPT, Google Gemini, xAI Grok, DeepSeek, Muse and Composer. They looked for Lean junk values ($x/0=0$, `sInf ∅ = 0`, an unbounded ℕ `sSup` being 0, `tsum` of a non-summable series being 0), vacuous hypotheses, and statements weaker than their names.

Kernel checking establishes that the supplied proofs prove the formal propositions. It does not establish that those propositions match the intended mathematics. A claim that a formal proposition is *false* contradicts the kernel check, so such a claim is always a misreading of the formal statement. The real questions are therefore junk values, vacuity and scope, and the audit focused on those. A verdict counts only if at least two families agree. Sixteen statements also have Lean non-vacuity suites, which show that their hypotheses are inhabited and that junk cases are excluded. All 16 compile with standard axioms.

**Result.** The audit found no confirmed junk-value or vacuity defect. Its reviewers judged the statements faithful or explicitly stronger, subject to the scope caveats below. This is a multi-model assessment, not a proof of semantic faithfulness; in particular, 25 statements have no Lean non-vacuity suite. Six claimed defects were refuted:

- `BombieriLangHypersurface` "omits `0<n`": the hypothesis is present at line 160.
- `SerreUniformityQuestion` "false over $\mathbb Q(\sqrt5)$, $p\equiv1\bmod5$": full image is only claimed when $p\nmid\operatorname{disc}F$, and then $F\cap\mathbb Q(\zeta_p)=\mathbb Q$.
- `TorsionConjecture` "infinite CM torsion over $\mathbb Q^{\mathrm{CM}}$": refuted, explained below.
- `HeightConjecture` "`sInf ∅` junk": guarded by an `IsGLB` conjunct.
- `ZilberPinkHeights` "live ℕ junk": proved unreachable in Lean, given the kernel-proved `ZilberPinkConjecture.Statement`.
- `SzpiroConjecture` "empty `oggValues`": this would only lower the conductor, which makes the inequality harder.

For the Torsion claim: the statement is kernel-proved, so the objection must misread it. The misreading is the assumption that torsion fields of CM elliptic curves are CM fields. `IsCM` cuts out the fixed field of the commutators $[c,g]$, where $c$ is complex conjugation. For $E: y^2=x^3-x$, $\operatorname{Gal}(\mathbb Q(E[3])/\mathbb Q)$ is semidihedral of order 16, and $c$ is not central. With $r$ generating the Cartan subgroup, $[c,r]=r^2$ acts on $E[3]$ without nonzero fixed points, so $E[3](\mathbb Q^{\mathrm{CM}})=0$. One reviewer (GPT) initially accepted the objection, on the premise that ray class fields of $\mathbb Q(i)$ are CM fields, which this example contradicts.

**Naming notes.** These three statements are narrower than their names. Each verdict was confirmed by at least two families; two further single-reviewer "weaker" verdicts were not confirmed.

- `FueterPolyaExplicit` states rational injectivity of $x^n+3y^n$ for large odd $n$, not the Fueter–Pólya classification.
- `SkolemPositivity` covers restricted recurrence classes only.
- `BombieriLangHeights` gives a pointwise height bound off an exceptional locus, not finiteness.

**Checker limits.** Sutherland's page flags 15 statements as "a checker reached a limit", covering 18 targets in 9 projects. Each of these targets was still accepted by at least three proof checkers other than Lean's own kernel. The limits come from bundled checker builds, a stack overflow and a timeout, not from any rejection. Whether these checker implementations are fully independent of one another was not established.

## 5. Trust base and limitations

- **Trust base.** The end-to-end theorem relies on the Lean v4.34.1 kernel, Mathlib `d13f23b7`, and the source of Sutherland's edition at the pinned commit. Sutherland's verification adds independent checkers to that. We did not rerun those checkers on the end-to-end file.
- **Not registered.** Our end-to-end file is not on Palomar, the registry FC uses for `formal_proof` links; the registered proof of #52 is jxzd123452's. Palomar requires Lean ≥ v4.35.0-rc2 and module-system sources, while the proofs we used are on v4.34.1 and 651 of the files in the required closure predate the module system.
- **Readability.** The proof of `ErdosSzemeredi.Statement` is machine-generated and about 500k lines in the relevant closure. A human-readable account of its mathematics does not yet exist. "Lean-checked" here means correct relative to the trust base above, not reviewed by mathematicians.
- **Nature of the audit.** The audit is a consensus judgement of AI reviewers, supported by Lean lemmas where stated. It is not a proof that each statement captures the intended mathematics.

## 6. An encoding defect in formal-conjectures

`fermat_catalan.variants.darmon_granville` (FC, tagged `research solved`) wrote coprimality as `({a, b, c} : Set ℕ).Pairwise Nat.Coprime`. A set literal merges equal entries, so $(2,2,2)$ with $2^3+2^3=2^4$ was admitted. The truth value is unchanged. For fixed $(m,n,k)$, a collapsed triple has a repeated entry. If $a=b=c$, then $a^m+a^n=a^k$, which has finitely many solutions; for example $m=n$ forces $a^{k-m}=2$. If exactly two entries are equal, coprimality with the third forces the repeated value to be 1. Then $1+b^n=1^k$ is impossible, $a^m+1=1^k$ is impossible, and $1+1=c^k$ is impossible for $k\ge2$; the case $k=1$ is excluded, because $\frac1m+\frac1n+\frac1k<1$ forces $k\ge2$. We reported the defect as [FC issue #10693](https://github.com/google-deepmind/formal-conjectures/issues/10693) with a Lean reproducer, and fixed it in [FC PR #10725](https://github.com/google-deepmind/formal-conjectures/pull/10725), merged on 20 December. A scan of all 2,364 FC files found no other occurrence that changes membership.

## 7. Credits, AI use and artifacts

**Credits.**

- Statements and proofs: L. Alpöge, an anonymous collaborator, and Claude.
- Verification and the readable edition: A. V. Sutherland. Our bridge format follows his, and one lemma is copied from his `ERHBridge.lean`.
- Target statements: the formal-conjectures contributors.
- Earlier Lean proof of #52: jxzd123452, building on OpenAI's modules (PALOMAR-2026-12-18-000108).
- Artin composition: S. Niedzielski (Palomar 000042).

**AI use.** The bridges, the audit and this note were drafted by AI models (Anthropic Claude, OpenAI GPT, Google Gemini, xAI Grok and others), which cross-checked one another. Every Lean file was compiled locally with only the standard axioms. The author is responsible for the claims.

**Artifacts.** [github.com/8crsk/alpoge-fc-bridges](https://github.com/8crsk/alpoge-fc-bridges) contains:

- the bridge files with their compile logs and SHA-256 hashes;
- `EndToEnd/`;
- the audit report;
- the non-vacuity suites;
- the FC reproducer.
