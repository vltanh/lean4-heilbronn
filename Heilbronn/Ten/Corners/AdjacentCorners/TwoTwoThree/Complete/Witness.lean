module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoTwoThree.CentralRegions

/-!
# The nine actual labels used by the final rows
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoTwoThree.Complete

open Nine.TypeII Nine.CornerFamilies

local notation "σ" => ((93 : ℝ) / 1000)

/-- The eight-point core and its selected central point. -/
structure Witness (Q : Fin 10 → Point) where
  b : ℝ
  l : ℝ
  p : Fin 10
  r : Fin 3 → Fin 10
  j : Fin 3
  k : Fin 3
  x : Fin 3
  R : Point
  y : Fin 10
  config : CaseData Q b l p r
  support : RightSupport Q b r j k x R
  central : y ∈ centralLabels b Q
  selected : sarea (Q (r k)) (Q p) (Q y) < 0

namespace Witness

variable {Q : Fin 10 → Point} (W : Witness Q)

def E : Point := ptE W.l
def B : Point := ptB W.b
def H : Point := Q (W.r W.j)
def F : Point := Q (W.r W.k)
def P : Point := Q W.p
def X : Point := Q (W.r W.x)
def Y : Point := Q W.y

def label : Fin 9 → Fin 10 := ![0, 2, 3, W.r W.j, W.r W.k, 1, W.p, W.r W.x, W.y]

def vertex (i : Fin 9) : Point := Q (W.label i)

theorem v0 : W.vertex 0 = ptD := W.config.d_eq
theorem v1 : W.vertex 1 = W.E := W.config.e_eq
theorem v2 : W.vertex 2 = W.B := W.config.b_eq
theorem v3 : W.vertex 3 = W.H := rfl
theorem v4 : W.vertex 4 = W.F := rfl
theorem v6 : W.vertex 6 = W.P := rfl
theorem v7 : W.vertex 7 = W.X := rfl
theorem v8 : W.vertex 8 = W.Y := rfl
theorem v5 : W.vertex 5 = ptC := W.config.c_eq

theorem box : CoreBox W.b W.l W.H W.F W.P W.X := core_box W.config W.support

theorem placement : CorePlacement W.b W.l W.H W.F W.P W.X := core_placement W.config W.support

theorem signs : CentralSigns W.b W.l W.H W.F W.P W.X W.Y :=
  central_signs W.config W.support W.central W.selected

theorem region : ∃ g : Region, InRegion W.B W.P W.X W.Y g :=
  central_region W.config W.support W.central W.signs

theorem tri_ne (i j : Fin 8) (hij : i ≠ j) :
    sarea (vertices W.b W.l W.H W.F W.P W.X i) (vertices W.b W.l W.H W.F W.P W.X j) W.Y ≠ 0 :=
  central_sarea_ne W.config W.support W.central i j hij

theorem top_below : W.Y.2 < 1 := by
  have e : sarea ptC ptD W.Y = 1 - W.Y.2 := by unfold ptC ptD sarea; ring
  linarith only [e, W.signs.inside.2.2]

theorem triangle_floor (i j k : Fin 9) (h : 0 < sarea (W.vertex i) (W.vertex j) (W.vertex k)) :
    σ ≤ sarea (W.vertex i) (W.vertex j) (W.vertex k) :=
  positive_clearance W.config.floor _ _ _ h

theorem floor_three (i j k x : Fin 9) (h : InTriangle (W.vertex x) (W.vertex i) (W.vertex j) (W.vertex k)) :
    3 * σ ≤ sarea (W.vertex i) (W.vertex j) (W.vertex k) :=
  subdivision_clearance W.config.floor _ _ _ _ h

theorem floor_two (i j k x : Fin 9) (h : InTriangle (W.vertex x) (W.vertex i) (W.vertex j) (W.vertex k))
    (hy : InTriangle W.Y (W.vertex i) (W.vertex j) (W.vertex k)) (hn : W.y ≠ W.label x) :
    (149 / 20 : ℝ) * σ ≤ sarea (W.vertex i) (W.vertex j) (W.vertex k) :=
  two_subdivision_clearance W.config.floor _ _ _ _ _ h hy hn.symm

/-- The strict top clearance in the selected point's box. -/
theorem top_clearance : σ ≤ 1 - W.Y.2 := by
  have h := W.triangle_floor 5 0 8 (by rw [W.v5, W.v0]; exact W.signs.inside.2.2)
  rwa [W.v5, W.v0, W.v8, show sarea ptC ptD W.Y = 1 - W.Y.2 by unfold ptC ptD sarea; ring] at h

end Witness

end Heilbronn.Ten.AdjacentCorners.TwoTwoThree.Complete
