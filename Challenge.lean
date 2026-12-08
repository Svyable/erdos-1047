-- Erdős 1047 — Challenge (Palomar-style statement file).
--
-- Verbatim copies of the four unlinked-sorry variants from
-- google-deepmind/formal-conjectures, FormalConjectures/ErdosProblems/1047.lean
-- (Apache-2.0), at fc commit 599cfdfc (verified identical to live main
-- 2026-12-07). The main theorem `erdos_1047` is NOT copied here: it already
-- has a formal_proof link to a complete Lean proof (plby/lean-proofs,
-- Erdos1047.lean, 1034 lines, axioms [propext, choice, Quot.sound]) and must
-- not be duplicated. The `max_non_convex_components` value question is also
-- NOT copied: it already has a formal_proof link (KitaKen1, fc PR #6040).
--
-- All theorems below are sorry-marked TODOs. Nothing here is proved.
module

public import Mathlib

open Polynomial

namespace Erdos1047Challenge

/-- The sublevel set {z : ‖f(z)‖ ≤ c} of a polynomial f ∈ ℂ[X]. -/
def sublevelSet (f : ℂ[X]) (c : ℝ) : Set ℂ := {z : ℂ | ‖f.eval z‖ ≤ c}

/-- The strict sublevel set {z : ‖f(z)‖ < c} of a polynomial f ∈ ℂ[X]. -/
def strictSublevelSet (f : ℂ[X]) (c : ℝ) : Set ℂ := {z : ℂ | ‖f.eval z‖ < c}

/-- The connected components of a set `s ⊆ ℂ`, viewed as subsets of `ℂ`. -/
def componentsIn (s : Set ℂ) : Set (Set ℂ) :=
  {t : Set ℂ | ∃ z ∈ s, t = connectedComponentIn s z}

/-- Pommerenke [Po61]: for large k and a near (1 + 1/k) k^{1/(k+1)}, the
    sublevel set of z^k (z - a) at level 1 has two components, and the
    component containing 0 is not convex. -/
theorem erdos_1047_variants_pommerenke :
    ∀ᶠ k : ℕ in Filter.atTop, ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℝ,
      (1 + 1 / (k : ℝ)) * (k : ℝ) ^ ((1 : ℝ) / ((k : ℝ) + 1)) < a →
        a < (1 + 1 / (k : ℝ)) * (k : ℝ) ^ ((1 : ℝ) / ((k : ℝ) + 1)) + δ →
          (componentsIn (sublevelSet (X ^ k * (X - C (a : ℂ))) 1)).ncard = 2 ∧
          ¬ Convex ℝ (connectedComponentIn (sublevelSet (X ^ k * (X - C (a : ℂ))) 1) 0) := by
  sorry

/-- Goodman [Go66]: one of the three components of
    {z : |(z²+1)(z-2)²| < 5^{3/2}/4} is not convex. FIRST TARGET. -/
theorem erdos_1047_variants_goodman :
    (componentsIn (strictSublevelSet ((X ^ 2 + 1) * (X - C 2) ^ 2)
        ((5 : ℝ) ^ ((3 : ℝ) / 2) / 4))).ncard = 3 ∧
      ∃ t ∈ componentsIn (strictSublevelSet ((X ^ 2 + 1) * (X - C 2) ^ 2)
        ((5 : ℝ) ^ ((3 : ℝ) / 2) / 4)), ¬ Convex ℝ t := by
  sorry

/-- Goodman [Go66]: an example with simple roots, of degree 4. -/
theorem erdos_1047_variants_goodman_simple_roots :
    ∃ (f : ℂ[X]) (c : ℝ), f.Monic ∧ f.natDegree = 4 ∧ (f.rootSet ℂ).ncard = 4 ∧ 0 < c ∧
      (componentsIn (sublevelSet f c)).ncard = 4 ∧
      ∃ t ∈ componentsIn (sublevelSet f c), ¬ Convex ℝ t := by
  sorry

/-- The referee of [Go66]: |z(z⁵-1)| < 5·6^{-6/5} has 6 components, one
    non-convex. NOTE: the mathematics of this variant is already proved in
    Lean in plby/lean-proofs (Erdos1047.lean, f = X⁶ - X, rational level
    c' = 0.582 < 5·6^{-6/5}), in a different formulation (roots-image
    components, non-strict set). What is missing is the bridge to THIS exact
    fc statement (strict set, exact critical level, componentsIn ncard). -/
theorem erdos_1047_variants_referee :
    (componentsIn (strictSublevelSet (X * (X ^ 5 - 1))
        (5 * (6 : ℝ) ^ (-(6 : ℝ) / 5)))).ncard = 6 ∧
      ∃ t ∈ componentsIn (strictSublevelSet (X * (X ^ 5 - 1))
        (5 * (6 : ℝ) ^ (-(6 : ℝ) / 5))), ¬ Convex ℝ t := by
  sorry

end Erdos1047Challenge
