# `pss-quasiplanar-topological-lean`

> To the best of our knowledge as of December 18, 2026, this is the **first publicly available Lean 4 formalization** of the O(k²n) edge bound for general topological quasiplanar graphs (Theorem 1.1 of Milojević et al.).

**Contribution and AI disclosure**

洪浩淼 (Hong Haomiao) (GitHub: dumbjack) helped design the automation workflow and serves as project maintainer. AI agents generated the new mathematical reasoning and Lean proofs for this project. The maintainer claims no personal authorship of the mathematical arguments or proof code. Credit for prior results and formalizations belongs to the cited authors. Verification used automated tools. No independent human mathematical review is claimed.


Unconditional Lean 4 formalization of the general topological $O(k^2 n)$ edge bound for $k$-quasiplanar graphs (Theorem 1.1 of [arXiv:2611.21416](https://arxiv.org/abs/2611.21416), *Quadratic and linear bounds for quasiplanar graphs*, by Aleksa Milojević, Patryk Morawski, János Pach, Ankan Sadhu, Benny Sudakov, Gábor Tardos, Istvan Tomon, and Ji Zeng), with explicit constant **108**.

> **Scope note:** This repository covers **general topological** $k$-quasiplanar drawings ($O(k^2 n)$). It is strictly separate from the straight-line geometric track ($8kn$ and $10|V|$ for $k=3$).

## Main Theorems

Defined in [`src/PSS/Topology/UnconditionalTheorem11.lean`](src/PSS/Topology/UnconditionalTheorem11.lean) (exported via [`src/PSS.lean`](src/PSS.lean)):

```lean
theorem PSS.Topology.topological_quasiplanar_108_k2_n
    {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    (D : PSS.Topology.Drawing G) {k : ℕ} (hQ : D.IsKQuasiplanar k) :
    PSS.Topology.edgeCount G ≤ 108 * k ^ 2 * Fintype.card V

theorem PSS.Topology.edgeCount_eq_card_edgeFinset
    {V : Type*} [LinearOrder V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    PSS.Topology.edgeCount G = G.edgeFinset.card

theorem PSS.Topology.topological_quasiplanar_108_k2_n_edgeFinset
    {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : PSS.Topology.Drawing G) {k : ℕ} (hQ : D.IsKQuasiplanar k) :
    G.edgeFinset.card ≤ 108 * k ^ 2 * Fintype.card V

theorem PSS.Topology.topological_quasiplanar_uniform_O_k2_n.{u} :
    ∃ C : ℕ, ∀ {V : Type u} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
      (D : PSS.Topology.Drawing G) {k : ℕ}, D.IsKQuasiplanar k →
      PSS.Topology.edgeCount G ≤ C * k ^ 2 * Fintype.card V
```

Also included:
- `PSS.Topology.topological_quasiplanar_180_k2_n`: `180 * k ^ 2 * Fintype.card V` corollary matching the abstract pipeline bound.
- `PSS.Topology.topological_quasiplanar_O_k2_n`: pointwise `∃ C` form retained for interface compatibility (see `topological_quasiplanar_uniform_O_k2_n` for the uniform constant `108` outside all quantifiers).
- `PSS.Topology.topological_quasiplanar_small_k`: explicit bounds `432`, `972`, `1728`, `2700` times `Fintype.card V` for `k = 2, 3, 4, 5`.

## Core Definitions & Semantic Notes

All statement-level definitions live in [`src/PSS/Topology/Basic.lean`](src/PSS/Topology/Basic.lean):

- `Point := ℝ × ℝ`.
- `Arc`: a continuous map `toFun : ℝ → Point` whose restriction to `[0, 1]` is injective (any continuous injective arc `[0, 1] → ℝ²` extends continuously to `ℝ` by clamping).
- `Edge G := {p : V × V // p.1 < p.2 ∧ G.Adj p.1 p.2}`, with `edgeCount G := Fintype.card (Edge G)` (proved equal to Mathlib's `G.edgeFinset.card` in `edgeCount_eq_card_edgeFinset`). Every finite type admits a `LinearOrder`.
- `Drawing G`: injective `vertexPoint : V → Point`, one `Arc` per edge matching its endpoints, and no edge interior passing through any non-incident vertex.
- `Crosses e f := e ≠ f ∧ InteriorMeet (D.curve e) (D.curve f)`, where `InteriorMeet` holds iff the arcs meet at parameters strictly in `(0, 1)`.
  - **Generality:** allows arbitrarily many crossings between the same pair of edges and crossings between adjacent edges; imposes **no** piecewise-linearity, finite-crossing, or no-triple-crossing assumption on the input drawing (polygonal/finite-cut normalization and return elimination are proved unconditionally in `GenericTriangleSystem.Drawing.exists_normalized_maximal_mesh`).
  - **Crossing convention:** follows the standard non-endpoint interior-intersection convention. On drawings without tangential touchings, `InteriorMeet` coincides with proper transverse crossing; if two arcs touch tangentially at an interior point without crossing, `InteriorMeet` counts them as crossing.
- `IsKQuasiplanar k := 2 ≤ k ∧ ¬ D.HasCrossingFamily k`, where `HasCrossingFamily k` asserts the existence of an injective `Fin k → Edge G` of pairwise-crossing edges.

## Proof Architecture

The repository contains `127` Lean modules under `src/` (`src/PSS.lean` plus `126` modules under `src/PSS/Topology/`). The exact transitive `PSS.*` dependency closure of `PSS.Topology.UnconditionalTheorem11` consists of **`90` modules** (listed in [`evidence/unconditional_theorem11_closure_90.txt`](evidence/unconditional_theorem11_closure_90.txt)). The remaining modules record intermediate interface/reduction layers built during development and are retained under `PSS`.

The final five closing modules assemble the normalized mesh into concrete charging resources with `|Corner| = 3(|V| + 1) ≤ 6|V|`, `|DSide| ≤ 12|Corner| ≤ 72|V|`, `|meshFaces| ≤ 2|Corner| ≤ 12|V|` (for `|V| ≥ 1`, handling `|V| = 0` directly), yielding `(k - 1)·72n + 6k²·12n ≤ 108k²n`:

1. `PSS.Topology.DirectedMeshGeometry` — `NormalizedMeshCtx`, directed mesh sides `DSide`, canonical non-hole `meshFaces`, `leftCorner`, and linear side/face bounds.
2. `PSS.Topology.DirectedMeshStep` — transverse crossing orientation (`CrossesPos`/`CrossesNeg`, `goingFwd`) and single-step traversal across empty triangles.
3. `PSS.Topology.DirectedTrajectorySystem` — forward/backward trajectory words (`fwdPath`/`fwdKey`), crossing from order reversal (`fwdKey_reversal_crosses`), and `sideSystem : TwoOrderCrossingSystem`.
4. `PSS.Topology.ActualPairResources` — six oriented exit pairs per triangle face, verification of the Lemma 2.6 initial/final-segment condition (`directedExitPair_paperPairCondition`), and `actualPairResources`.
5. `PSS.Topology.UnconditionalTheorem11` — concrete `actualTrace`, `edgeCount_le_108_k2_n`, and the top-level unconditional theorems.

## Palomar submission

[Challenge.lean](Challenge.lean) states the topological upper bound against
Mathlib alone. [Solution.lean](Solution.lean) proves the same declaration using
the existing formalization. [comparator.json](comparator.json) selects that
declaration and allows the three standard Lean axioms.
[formalization.yaml](formalization.yaml) records the source, attribution, scope
and AI provenance.

```bash
lake build Challenge Solution
lake comparator --config comparator.json
```

## Verification Summary (2026-12-17)

The recorded counts and logs below are from the original proof snapshot,
before the Palomar module port. The Palomar Challenge contains one intentional
proof placeholder for Comparator. The Solution and proof development are
checked independently of that file.

- **Toolchain:** Lean `4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `arm64-apple-darwin24.6.0`.
- **Compilation (`PSS` root):** **`127/127` passed, `failed=0`** (exit code `0`; per-module exit codes and warning counts in [`evidence/compile_summary.tsv`](evidence/compile_summary.tsv)). All 5 closing modules and `PSS` compiled with **0 errors and 0 warnings**. Across the 61 older upstream modules with warnings, there are 181 pre-existing linter warnings (none containing `sorry`, `admit`, `unsafe`, or `error`).
- **Forbidden-token scan:** comment- and string-stripping scan (`sorry`, `admit`, `sorryAx`, `native_decide`, `trustCompiler`, `implemented_by`, `unsafe`, custom `axiom`) returned **`hits=0`** on all `127` source files in `src/` (and `0` hits across all `204` `.lean` files in the full local workspace including standalone audit files). Additional grep for `@[extern]`, `@[csimp]`, `opaque`, `ARCHIVED_ALTERNATIVES`, `unsafe` returned `0` hits.
- **Axiom audit ([`evidence/AxiomAudit_UnconditionalTheorem11.lean`](evidence/AxiomAudit_UnconditionalTheorem11.lean) → [`evidence/axiom_audit_unconditional_theorem11.log`](evidence/axiom_audit_unconditional_theorem11.log), exit code `0`):** all 10 checked declarations (`topological_quasiplanar_108_k2_n`, `edgeCount_eq_card_edgeFinset`, `topological_quasiplanar_108_k2_n_edgeFinset`, `topological_quasiplanar_180_k2_n`, `topological_quasiplanar_uniform_O_k2_n`, `topological_quasiplanar_O_k2_n`, `topological_quasiplanar_small_k`, `NormalizedMeshCtx.edgeCount_le_108_k2_n`, `NormalizedMeshCtx.actualPairResources`, `NormalizedMeshCtx.actualTrace`) depend strictly on:
  ```text
  [propext, Classical.choice, Quot.sound]
  ```
- **Independent kernel replay (`leanchecker --verbose`, per [`evidence/RULES_P0.md`](evidence/RULES_P0.md) P0-2):** **9/9** checked modules exited `0` (summary in [`evidence/leanchecker_summary_t009.log`](evidence/leanchecker_summary_t009.log)):
  - `PSS.Topology.Basic` (`rc=0`, `12.76s`)
  - `PSS.Topology.GlobalTraceCharging` (`rc=0`, `9.10s`)
  - `PSS.Topology.NormalizedMeshSetup` (`rc=0`, `10.68s`)
  - `PSS.Topology.OrderedActualTraversal` (`rc=0`, `9.14s`)
  - `PSS.Topology.DirectedMeshGeometry` (`rc=0`, `11.28s`)
  - `PSS.Topology.DirectedMeshStep` (`rc=0`, `9.35s`)
  - `PSS.Topology.DirectedTrajectorySystem` (`rc=0`, `9.05s`)
  - `PSS.Topology.ActualPairResources` (`rc=0`, `9.16s`)
  - `PSS.Topology.UnconditionalTheorem11` (`rc=0`, `11s`)
  - *Honest disclosure:* An attempted umbrella-prefix invocation `leanchecker --verbose PSS` terminated with `rc=139` (`Segmentation fault: 11`) after `581s` with empty stdout (recorded in [`evidence/leanchecker_PSS.log`](evidence/leanchecker_PSS.log) and **not** counted as a pass). The remaining 81 upstream modules in the 90-module closure were compiled cleanly by Lean `4.36.0` (`EXIT 0`) and transitively audited via `#print axioms`, rather than individually replayed by `leanchecker` in this batch (per P0-2).

## Reproduction

Local verification was performed with `scripts/build_local.py` (invoking `lean -j 1` directly against the pinned Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` `.olean` cache) rather than a fresh networked `lake build` from GitHub. `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json` pin the exact same Lean and Mathlib/dependency commits.

### Option 1: Using Lake

```bash
lake exe cache get
lake build PSS
lake env lean evidence/AxiomAudit_UnconditionalTheorem11.lean
lake env leanchecker --verbose PSS.Topology.UnconditionalTheorem11
```

### Option 2: Using a prebuilt local Mathlib cache

```bash
export TOOLCHAIN_BIN=/path/to/lean-4.36.0/bin
export PKGS=/path/to/mathlib-workspace/.lake/packages
python3 -u scripts/build_local.py PSS
python3 scripts/audit_forbidden.py
```

### Integrity

SHA-256 checksums for all `127` Lean source files under `src/` are recorded in [`SHA256SUMS.txt`](SHA256SUMS.txt):

```bash
shasum -a 256 -c SHA256SUMS.txt
```

## License

Apache License 2.0 (see [`LICENSE`](LICENSE)).
