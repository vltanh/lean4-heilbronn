module

public import Heilbronn.Nine.EightBoundary.Setting

/-! # Boundary triangle budgets at doubled area 7/64

The eight consecutive boundary triangles give eight product inequalities.
The largest-gap estimate bounds each side gap by `11/16`. These real
hypotheses are shared by the single-cap, no-cap and R6 geometric exclusions.
-/

@[expose] public section
noncomputable section
namespace Heilbronn.Nine.EightBoundary

/-- The common hypotheses: the normal form, the eight boundary budgets at `7/64` and the gap
bounds. -/
structure BoundaryBounds (a b c d e f g h x y : ℝ) : Prop where
  hA : EightAnchors a b c d e f g h
  hx0 : 0 < x
  hx1 : x < 1
  hy0 : 0 < y
  hy1 : y < 1
  t1 : 7 / 64 ≤ b * (h - a)
  t2 : 7 / 64 ≤ a * (c - b)
  t3 : 7 / 64 ≤ d * (c - b)
  t4 : 7 / 64 ≤ (1 - c) * (e - d)
  t5 : 7 / 64 ≤ (1 - f) * (e - d)
  t6 : 7 / 64 ≤ (1 - e) * (f - g)
  t7 : 7 / 64 ≤ (1 - h) * (f - g)
  t8 : 7 / 64 ≤ g * (h - a)
  gL : h - a ≤ 11 / 16
  gB : c - b ≤ 11 / 16
  gR : e - d ≤ 11 / 16
  gT : f - g ≤ 11 / 16


end Heilbronn.Nine.EightBoundary
