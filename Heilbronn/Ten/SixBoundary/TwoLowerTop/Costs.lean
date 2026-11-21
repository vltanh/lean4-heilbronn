module

public import Heilbronn.Ten.SixBoundary.TwoLowerTop.Factors
public import Heilbronn.Ten.SixBoundary.TwoLowerTop.Signs
public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Costs
public import Heilbronn.Ten.SixBoundary.TwoLowerCaps.CapBounds
import Heilbronn.Ten.Hulls.SquareQuadrilateralThree

/-! The upper quadrilateral and the square-dependent occupancy cost. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.TwoLowerTop

open TwoLowerSide
open Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => sixConfig a h b c e f X

theorem Placement.upper_area_bound (p : Placement a h b c e f X) :
    (24/5)*(93/1000) ≤ 1 - (h-e)*(c-f) := by
  have hu := QuadrilateralThree.one_quad_cost (t := .affine) p.lower.clearance 1 3 4 5 8
    (by decide) p.upperR
  norm_num [QuadrilateralThree.Threshold.real] at hu
  have he := upper_area (h := h) (c := c) (e := e) (f := f)
  change _ ≤ sarea (0,h) (c,0) (1,e) + sarea (0,h) (1,e) (f,1) at hu
  unfold quadArea at he
  linarith only [hu,he]

/-- With three strictly interior points, use the square-dependent area bound. -/
theorem three_quad_cost (p : LowerData a h b c e f X)
    (i j k l x y z : Fin 10) (hinj : Function.Injective ![i,j,k,l,x,y,z])
    (hQ : ConvexQuad (V i) (V j) (V k) (V l))
    (hX : InQuad (V x) (V i) (V j) (V k) (V l))
    (hY : InQuad (V y) (V i) (V j) (V k) (V l))
    (hZ : InQuad (V z) (V i) (V j) (V k) (V l)) :
    93/91 ≤ sarea (V i) (V j) (V k) + sarea (V i) (V k) (V l) := by
  have hm : 93/2000 ≤ minTriangleArea ![V i,V j,V k,V l,V x,V y,V z] :=
    min_sub p.clearance _ ![i,j,k,l,x,y,z] (by decide) hinj (fun n => by fin_cases n <;> rfl)
  have hs (n : Fin 7) : ![V i,V j,V k,V l,V x,V y,V z] n ∈ unitSquare := by
    fin_cases n
    exacts [p.actual_square i,p.actual_square j,p.actual_square k,p.actual_square l,
      p.actual_square x,p.actual_square y,p.actual_square z]
  have ha := SquareQuadrilateralThree.area_gt hQ hX hY hZ hs hm
  unfold quadArea at ha
  linarith only [ha]

end Heilbronn.Ten.SixBoundary.TwoLowerTop
