-- Erdős 1047 — Solution skeleton (Goodman first).
--
-- STATUS: scaffolded, NOT proved. Every theorem below is a sorry-marked TODO,
-- except where a proof is sketched in comments. Nothing here is Lean-checked
-- (no Mathlib oleans for v4.35.0-rc2 on this cell; see README.md).
--
-- The one genuinely new piece of work in this file is the exact rational
-- non-convexity witness for Goodman's polynomial, found by numerical search
-- and verified by exact rational arithmetic (Python `fractions`, 2026-12-07):
--
--   f(z) = (z²+1)(z-2)²,  c = 5^{3/2}/4,  c² = 125/16.
--   p = (11/20, -1/2),   |f(p)|² = 199800818321/25600000000 < 125/16
--   q = (23/20, -13/20), |f(q)|² = 12260758241/1600000000   < 125/16
--   m = (p+q)/2 = (17/20, -23/40), |f(m)|² = 3315836009/419430400 > 125/16
--
-- so p, q are in the strict sublevel set and their midpoint is not. The
-- non-convex component is the one containing 2 (verified numerically: the
-- strict sublevel set has 3 components, the big one containing 2 is the
-- non-convex one; the two small ones around ±i test convex on a fine grid).
-- p and q both have Re > 1/2, and the segments [2, p], [2, q] stay inside
-- the sublevel set (max of |f|² on each segment is attained at the endpoint;
-- see `goodman_segment_p` / `goodman_segment_q` below), so p and q lie in
-- the component of 2. That is the whole non-convexity argument, modulo the
-- component-membership segment lemmas and the component count.
--
-- Proof technique throughout follows plby/lean-proofs Erdos1047.lean
-- (Aristotle/Alexeev), which proves the referee variant in a different
-- formulation: segments in the sublevel set + `IsPreconnected
-- .subset_connectedComponentIn` for membership, explicit barrier sets +
-- `connected_subset_disjoint_union_open` for the component count.
module

public import Challenge

open Polynomial Erdos1047Challenge

namespace Erdos1047Solution

/-- Goodman's polynomial. -/
noncomputable def goodmanPoly : ℂ[X] := (X ^ 2 + 1) * (X - C 2) ^ 2

/-- Goodman's level. -/
noncomputable def goodmanLevel : ℝ := (5 : ℝ) ^ ((3 : ℝ) / 2) / 4

/-- Goodman's strict sublevel set. -/
def goodmanSet : Set ℂ := strictSublevelSet goodmanPoly goodmanLevel

/-- c² = 125/16 exactly. Proof sketch: (5^{3/2})² = 5³ = 125. -/
lemma goodmanLevel_sq : goodmanLevel ^ 2 = 125 / 16 := by
  sorry

/-- The two saddle (critical) points of |f| at the level: (1 ± i)/2.
    |f| there is exactly c. This is why the level is critical: the three
    components touch pairwise only at these two points, which are excluded
    from the STRICT sublevel set. -/
lemma goodman_saddle_value :
    ‖goodmanPoly.eval ((1 + Complex.I) / 2)‖ = goodmanLevel ∧
      ‖goodmanPoly.eval ((1 - Complex.I) / 2)‖ = goodmanLevel := by
  sorry

/-- BARRIER LEMMA (exact factorisation, sympy-verified 2026-12-07).
    On the line Re z = 1/2, writing z = 1/2 + iy:
      ‖f(z)‖² - c² = (4y² - 1)² (16y⁴ + 56y² + 25) / 256 ≥ 0,
    with equality iff y = ±1/2 (the saddles). Hence NO point of the strict
    sublevel set has Re z = 1/2: the line is a wall separating the
    2-component (Re > 1/2) from the ±i-components (Re < 1/2). -/
lemma goodman_barrier_line (y : ℝ) :
    ‖goodmanPoly.eval ((1 / 2 : ℂ) + y * Complex.I)‖ ^ 2 - goodmanLevel ^ 2 =
      (4 * y ^ 2 - 1) ^ 2 * (16 * y ^ 4 + 56 * y ^ 2 + 25) / 256 := by
  sorry

/-- No point of the strict sublevel set lies on the real axis left of the
    wall: for real x ≤ 1/2, |f(x)|² ≥ 7.91015625 > c² (numerically verified;
    (x²+1)(x-2)² is strictly decreasing on [0, 1/2], from 4 down to 2.8125,
    and ≥ 4 for x ≤ 0). This completes the open cover below. -/
lemma goodman_barrier_real_axis (x : ℝ) (hx : x ≤ 1 / 2) :
    goodmanLevel ^ 2 < ‖goodmanPoly.eval (x : ℂ)‖ ^ 2 := by
  sorry

/-- WITNESS, part 1 (exact rational arithmetic; `norm_num` after squaring):
    p = 11/20 - i/2 is in the strict sublevel set. -/
lemma goodman_witness_p_mem :
    (⟨11 / 20, -1 / 2⟩ : ℂ) ∈ goodmanSet := by
  sorry

/-- WITNESS, part 1: q = 23/20 - 13i/20 is in the strict sublevel set. -/
lemma goodman_witness_q_mem :
    (⟨23 / 20, -13 / 20⟩ : ℂ) ∈ goodmanSet := by
  sorry

/-- WITNESS, part 2 (exact rational arithmetic): the midpoint
    m = (17/20, -23/40) is NOT in the strict sublevel set, since
    |f(m)|² = 3315836009/419430400 > 125/16 = c². -/
lemma goodman_witness_mid_not_mem :
    (⟨17 / 20, -23 / 40⟩ : ℂ) ∉ goodmanSet := by
  sorry

/-- SEGMENT LEMMA (exact factorisation, sympy-verified). Along [2, p],
    with z(t) = 2 + t(p - 2), t ∈ [0, 1]:
      |f(z(1))|² - |f(z(t))|²
        = (1 - t) · P_p(t) · 885481 / 25600000000,
      P_p(t) = 885481t⁷ - 3480759t⁶ + 5505641t⁵ - 3774359t⁴
               + 225641(t³ + t² + t + 1),
    and P_p is decreasing on [0, 1] with P_p(1) = 38568 > 0, so the
    left side is ≥ 0: |f|² is maximal at the endpoint p, where it is < c².
    Hence the whole segment lies in the strict sublevel set. In Lean this
    is a univariate polynomial inequality on [0, 1], the same shape plby
    closed with `nlinarith` + `pow_nonneg` hints. -/
lemma goodman_segment_p :
    segment ℝ (2 : ℂ) (⟨11 / 20, -1 / 2⟩ : ℂ) ⊆ goodmanSet := by
  sorry

/-- SEGMENT LEMMA for q: |f(z(1))|² - |f(z(t))|²
      = (1 - t) · P_q(t) · 52441 / 1600000000,
    P_q(t) = 52441t⁷ - 258999t⁶ + 593801t⁵ - 766199t⁴
             + 233801(t³ + t² + t + 1),
    with P_q ≥ 233801 > 0 on [0, 1] (minimum at t = 0). -/
lemma goodman_segment_q :
    segment ℝ (2 : ℂ) (⟨23 / 20, -13 / 20⟩ : ℂ) ⊆ goodmanSet := by
  sorry

/-- p and q lie in the component of 2: a segment is preconnected, it lies
    in the sublevel set, and it starts at 2, so it lies in
    `connectedComponentIn goodmanSet 2` (`IsPreconnected
    .subset_connectedComponentIn`, as in plby). -/
lemma goodman_witness_in_component_2 :
    (⟨11 / 20, -1 / 2⟩ : ℂ) ∈ connectedComponentIn goodmanSet 2 ∧
      (⟨23 / 20, -13 / 20⟩ : ℂ) ∈ connectedComponentIn goodmanSet 2 := by
  sorry

/-- FIRST LEMMA (the non-convexity): the component containing 2 is not
    convex. Proof: if it were, the midpoint of p and q would be in it,
    hence in the sublevel set — contradicting `goodman_witness_mid_not_mem`. -/
theorem goodman_component_2_not_convex :
    ¬ Convex ℝ (connectedComponentIn goodmanSet 2) := by
  sorry

/-- COMPONENT COUNT (hardest remaining piece for Goodman). Strategy:
    (a) The three open sets U₊ = {Re < 1/2, Im > 0}, U₋ = {Re < 1/2, Im < 0},
        U₂ = {Re > 1/2} are pairwise disjoint, open, and cover `goodmanSet`:
        the barrier lemmas above exclude Re = 1/2 and (Re < 1/2, Im = 0).
        Each contains exactly one root (i, -i, 2). By
        `connected_subset_disjoint_union_open`, every component lies in one
        U, so the three root-components are pairwise distinct.
    (b) Every component contains a root: a component T is open and bounded
        (‖f‖ → ∞), so ‖f‖ attains its minimum on closure(T) at a point of T
        (the minimum is < c, hence the point is in the set, hence in T as T
        is closed in the set); a local minimum of ‖f‖ on an open set at a
        non-root contradicts the open mapping theorem (Mathlib name to
        verify: the holomorphic open-mapping / maximum-modulus principle).
        So the minimum is 0, i.e. T contains a root.
    Together: `componentsIn goodmanSet` has exactly the three root-components.
    Part (b) is the one genuinely general lemma in this file; it is the
    "sublevel-set component = one per root below all non-root critical
    values" principle, shared with the 114 lane (there it is needed for the
    extremal-existence machinery, here only for the count). -/
theorem goodman_components_card :
    (componentsIn goodmanSet).ncard = 3 := by
  sorry

/-- GOODMAN, assembled. -/
theorem erdos_1047_variants_goodman :
    (componentsIn goodmanSet).ncard = 3 ∧
      ∃ t ∈ componentsIn goodmanSet, ¬ Convex ℝ t := by
  sorry

-- ---------------------------------------------------------------------------
-- Pommerenke (second burner) and referee (bridge) stubs.
-- ---------------------------------------------------------------------------

/-- POMMERENKE, key computation (checked by hand): for f(z) = z^k (z - a),
    the non-root critical point is z* = ka/(k+1) and its critical value is
      |f(z*)| = (ka/(k+1))^k · a/(k+1).
    At the threshold a = (1 + 1/k) k^{1/(k+1)} this is exactly 1, since
    ka/(k+1) = k^{1/(k+1)}, so (ka/(k+1))^k = k^{k/(k+1)} and
    a/(k+1) = k^{1/(k+1)}/k, giving k^{k/(k+1)} · k^{1/(k+1)}/k = 1.
    For a just above the threshold the critical value is > 1, so {|f| ≤ 1}
    has 2 components (one per root), and the 0-component is non-convex
    (same arm-and-dent picture as Goodman, with the dent at the saddle). This is a family/asymptotic argument
    ("for large k", "δ small"): strictly harder than Goodman, which is why
    Goodman goes first. TODO: write the k-asymptotics and the explicit
    non-convexity witness for the 0-component as a function of k. -/
theorem erdos_1047_variants_pommerenke :
    ∀ᶠ k : ℕ in Filter.atTop, ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℝ,
      (1 + 1 / (k : ℝ)) * (k : ℝ) ^ ((1 : ℝ) / ((k : ℝ) + 1)) < a →
        a < (1 + 1 / (k : ℝ)) * (k : ℝ) ^ ((1 : ℝ) / ((k : ℝ) + 1)) + δ →
          (componentsIn (sublevelSet (X ^ k * (X - C (a : ℂ))) 1)).ncard = 2 ∧
          ¬ Convex ℝ (connectedComponentIn (sublevelSet (X ^ k * (X - C (a : ℂ))) 1) 0) := by
  sorry

/-- REFEREE, bridge TODO: plby/lean-proofs Erdos1047.lean already proves the
    mathematics (f = X⁶ - X, rational level c' = 0.582, 6 root-components,
    0-component non-convex via the r_test / rotation witness). The remaining
    work is a BRIDGE to the fc statement: (i) pass from the non-strict set
    at rational level c' < 5·6^{-6/5} to the strict set at the exact critical
    level — the component count at the exact level needs the saddle analysis
    (all 5 non-root critical values equal the level exactly), and (ii) pass
    from plby's root-image component formulation to fc's `componentsIn`
    ncard formulation — needs the same every-component-contains-a-root lemma
    as `goodman_components_card` (b). This variant is the closest to done;
    Goodman is the first NEW proof. -/
theorem erdos_1047_variants_referee :
    (componentsIn (strictSublevelSet (X * (X ^ 5 - 1))
        (5 * (6 : ℝ) ^ (-(6 : ℝ) / 5)))).ncard = 6 ∧
      ∃ t ∈ componentsIn (strictSublevelSet (X * (X ^ 5 - 1))
        (5 * (6 : ℝ) ^ (-(6 : ℝ) / 5))), ¬ Convex ℝ t := by
  sorry

/-- GOODMAN SIMPLE ROOTS (degree 4, all roots simple): TODO. Goodman's paper
    constructs such an example, but the explicit polynomial is NOT recorded
    in the fc file or the problem page — it must be extracted from [Go66]
    before this variant can be attacked the same way. Do not guess it. -/
theorem erdos_1047_variants_goodman_simple_roots :
    ∃ (f : ℂ[X]) (c : ℝ), f.Monic ∧ f.natDegree = 4 ∧ (f.rootSet ℂ).ncard = 4 ∧ 0 < c ∧
      (componentsIn (sublevelSet f c)).ncard = 4 ∧
      ∃ t ∈ componentsIn (sublevelSet f c), ¬ Convex ℝ t := by
  sorry

end Erdos1047Solution
