# Erdős 1047 — Pommerenke / Goodman (scaffold)

## Status: SCAFFOLDED, not proved

One-line problem: must the $m$ components of $\{z : |f(z)| \le c\}$ (small
$c$, $m$ distinct roots) all be convex? **No** — Pommerenke [Po61] and
Goodman [Go66] gave explicit counterexamples. Status on
[erdosproblems.com/1047](https://www.erdosproblems.com/1047): **DISPROVED
(LEAN)** — solved in the negative, proof verified in Lean.

## Verification (done firsthand, 2026-12-07)

- **fc file**: `FormalConjectures/ErdosProblems/1047.lean` at fc commit
  `599cfdfc` is **byte-identical to live `main`** (diffed against
  raw.githubusercontent.com). 6 sorries: `erdos_1047`, `pommerenke`,
  `goodman`, `goodman_simple_roots`, `referee`, `max_non_convex_components`.
  The scan entry's "four variants are still sorries" is right for the four
  named targets; the two other sorries are the main theorem and the
  value question (see below).
- **Problem page matches the fc statements**: Pommerenke family
  $z^k(z-a)$, $a$ near $(1+1/k)k^{1/(k+1)}$; Goodman
  $(z^2+1)(z-2)^2$ at $5^{3/2}/4$, 3 components; referee $z(z^5-1)$ at
  $5\cdot 6^{-6/5}$; max-non-convex-components question. All agree.
- **Main theorem — DO NOT duplicate**: `erdos_1047` carries a
  `formal_proof` link to
  [plby/lean-proofs `Erdos1047.lean`](https://github.com/plby/lean-proofs/blob/main/src/latest/ErdosProblems/Erdos1047.lean)
  (1034 lines, **zero `sorry`**, `#print axioms` = `[propext, choice,
  Quot.sound]`). It proves the negation via the referee's example
  $f = X^6 - X$ at rational level $c' = 0.582$, using explicit segments +
  barrier sets. Formalized by Alexeev using Aristotle.
- **`max_non_convex_components` — also already done in Lean**: linked
  formal_proof to KitaKen1's repo (fc PR #6040; forum thread confirms
  axioms clean). It is still `sorry` in fc only because nobody has wired
  the link into a PR replacing the sorry. Not a target here.
- **No Palomar entry for 1047 found** (registry search 2026-12-07). A
  Palomar entry for the Goodman variant would be new as a registry entry.
- **Novelty verdict**: this is a **formalization of known classical
  counterexamples (1961/1966), NOT a new theorem**. No priority is claimed.
  The new work is the Lean proof of the fc variants, starting with Goodman.

## The four targets

| Variant | fc status | Lean status elsewhere |
|---|---|---|
| `pommerenke` | sorry, no link | not proved anywhere known |
| `goodman` | sorry, no link | **not proved anywhere known — FIRST TARGET** |
| `goodman_simple_roots` | sorry, no link | explicit polynomial not in fc/page; must be extracted from [Go66] |
| `referee` | sorry, no link | **mathematics proved** in plby (different formulation); needs a bridge |
| `erdos_1047` (main) | sorry, linked | proved in plby — do not duplicate |
| `max_non_convex_components` | sorry, linked | proved by KitaKen1 — do not duplicate |

## Goodman first lemma — exact rational witness (NEW, verified)

$f(z) = (z^2+1)(z-2)^2$, $c = 5^{3/2}/4$, $c^2 = 125/16$. Critical points
of $|f|$: $2$ (value 0) and $(1\pm i)/2$ (value exactly $c$). Grid flood
fill confirms 3 components; the big one containing 2 is the non-convex one
(the $\pm i$ components test convex on a fine grid).

- $p = (11/20,\,-1/2)$, $|f(p)|^2 = 199800818321/25600000000 < 125/16$ ✓ in
- $q = (23/20,\,-13/20)$, $|f(q)|^2 = 12260758241/1600000000 < 125/16$ ✓ in
- midpoint $m = (17/20,\,-23/40)$, $|f(m)|^2 = 3315836009/419430400 > 125/16$ ✓ out

All exact rational arithmetic (Python `fractions`). The dent is in the
"armpit" between the lower arm (reaching to the saddle $(1-i)/2$) and the
main disk around 2. Both $p, q$ have $\mathrm{Re} > 1/2$; the segments
$[2,p]$, $[2,q]$ stay in the set ($|f|^2$ on each segment is maximal at its
endpoint — see the factorisations in `Solution.lean`), so $p, q$ lie in the
component of 2.

Supporting exact identities (sympy-verified, in `Solution.lean`):

- **Barrier**: on $\mathrm{Re}\, z = 1/2$, $z = 1/2 + iy$:
  $\|f(z)\|^2 - c^2 = (4y^2-1)^2(16y^4+56y^2+25)/256 \ge 0$, $= 0$ iff
  $y = \pm 1/2$. The line is a wall; no strict-sublevel point has
  $\mathrm{Re}\, z = 1/2$.
- **Real axis**: $\min_{x \le 1/2} |f(x)|^2 = 7.91015625 > c^2$, so the
  cover $\{ \mathrm{Re}<1/2, \mathrm{Im}>0 \}$, $\{ \mathrm{Re}<1/2,
  \mathrm{Im}<0 \}$, $\{ \mathrm{Re}>1/2 \}$ is complete.
- **Segments**: $|f(z(1))|^2 - |f(z(t))|^2 = (1-t)\,P(t)\cdot K/D$ with
  $P_p$ decreasing on $[0,1]$, $\min P_p = P_p(1) = 38568 > 0$, and
  $\min P_q = P_q(0) = 233801 > 0$. Same shape as the univariate
  `nlinarith` argument plby used.

## Missing-machinery inventory (the deliverable)

**Correction to the scan entry**: the scan said 1047 shares 114's
"lemniscate/Hausdorff machinery" gap. That is wrong in the important sense:
counting components of polynomial sublevel sets and proving non-convexity
needs **no Hausdorff measure at all**. The 114 lane needs Hausdorff measure
of the *level set* (length); 1047 only needs the *topology* of sublevel
sets, and plby already showed it is doable with elementary barriers. What
1047 shares with 114 is only the principle "critical values control
component topology", plus the need to compute critical values exactly.

What is actually missing / needed (all else exists in Mathlib):

1. **Sublevel-set component count, general lemma** (the one real gap):
   if $c$ is below every non-root critical value of $|f|$, the components
   of $\{|f| < c\}$ are exactly one per distinct root. Missing from
   Mathlib. Two sub-lemmas:
   - (a) **Separation**: distinct roots lie in distinct components — done
     in each case by *explicit* barrier sets (here: the line
     $\mathrm{Re}\, z = 1/2$ + real axis; in plby: a circle + rays) plus
     `connected_subset_disjoint_union_open`. No general Mathlib lemma;
     the barrier is problem-specific but the pattern is reusable.
   - (b) **Every component contains a root**: needs that a local minimum
     of $|f|$ on an open set is a root — i.e. the holomorphic **open
     mapping theorem / maximum modulus principle** (Mathlib name to verify
     at build time) — applied to $1/f$ near a non-root minimum, plus
     compactness of the component closure (sublevel sets of polynomials
     are bounded since $|f| \to \infty$). This is the single most
     general-purpose missing lemma; it is also the lemma the 114 lane
     needs for its extremal-existence machinery (there: a maximizer of
     length exists and its lemniscate is connected).
2. **Univariate polynomial positivity on $[0,1]$** for the segment
   lemmas: `nlinarith` + `pow_nonneg` hints, as in plby — no new Mathlib
   needed, just the factorisations (recorded in `Solution.lean`).
3. **Squared-norm rational identities** (`‖f.eval z‖² < c²` at rational
   points, $c^2 = 125/16$): `norm_num` after rewriting
   `Complex.normSq` — no new Mathlib needed.
4. **Pommerenke only**: the family/asymptotic estimates (critical value
   $= 1$ exactly at the threshold — hand-checked in `Solution.lean` —
   and $> 1$ just above; $\delta$ small enough that the 0-component stays
   non-convex). No new Mathlib, but genuinely more analysis than Goodman.
5. **`goodman_simple_roots` only**: the explicit degree-4 simple-root
   polynomial from [Go66] — a literature-extraction task, not a Lean task.
   Do not guess it.
6. **Referee bridge only**: pass from plby's rational level $c' = 0.582$
   (non-strict set, root-image components) to fc's exact critical level
   (strict set, `componentsIn` ncard). Needs (1b) above plus a saddle
   analysis at the exact level (all 5 non-root critical values equal the
   level exactly — verified numerically: $|f| = 5\cdot 6^{-6/5}$ at
   $6^{-1/5}\zeta_5^k$).

NOT needed, contra the scan: Hausdorff measure, lemniscate length,
logarithmic capacity, Cartan's lemma, Riemann–Hurwitz. None of the 114
hard gap is on 1047's critical path.

## Layout

- `Challenge.lean` — verbatim fc copies of the four target variants (sorry).
- `Solution.lean` — Goodman-first skeleton with the exact witness, barrier
  and segment factorisations, and the count strategy; Pommerenke / referee /
  simple-roots stubs.
- `Erdos1047.lean`, `lakefile.toml`, `lean-toolchain` (v4.35.0-rc2).
  Mathlib pinned to rev `065356127b…` — the checkout already built on this
  cell by the sibling erdos-514 project, so a future `lake build` can reuse
  those oleans.
- `formalization.yaml` — draft Palomar metadata (not submitted).

## Build status

- `lean Challenge.lean` against the sibling erdos-514 built Mathlib
  oleans (v4.35.0-rc2 toolchain, `LEAN_PATH` in `/tmp/leanpath.txt`):
  **attempted, NOT completed**. The process (pid 19346, log
  `/tmp/lean1047-challenge.log`, left running) was still importing Mathlib
  after ~13 minutes with an empty log — the cell is saturated with
  ~10 concurrent sibling Lean builds (675, 770, 985, 1046, 1168, …), and
  this process is getting ~2% CPU. The first foreground attempt was
  killed by a 280 s timeout (exit 124). **Nothing here is Lean-checked.**
  All theorems are sorry-marked, so CI is the checker for a future PR;
  do not claim a build until the log shows a clean elaboration.
- No `lake build` has been run (no `.lake` in this dir yet); the full
  `lake build` should reuse the 514 Mathlib checkout once the manifest is
  generated.

## Next burner

1. Elaborate `Challenge.lean`/`Solution.lean` (fix import/module layout if
   needed), then close the computational lemmas (`goodmanLevel_sq`,
   witness memberships, barrier factorisation — all `norm_num`/`ring`).
2. Segment lemmas via the recorded factorisations (`nlinarith`).
3. Component count: barrier cover (a) + every-component-has-a-root (b).
4. Assemble `goodman`; then Pommerenke; then the referee bridge.
5. No submission or PR without Sven's tap.
