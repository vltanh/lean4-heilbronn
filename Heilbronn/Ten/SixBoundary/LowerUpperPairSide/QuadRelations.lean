module

public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.PositiveRelations

/-! Quadrilateral support with the individual costs of the opposite triangles. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide

open Cover SignTrace
open OneCorner.Pentagon (areaQuadOK areaTriangleOK triangleCost)
open OneCorner.LowerCentralSidePair (Domain quad_holds orientedPoint_area)

local notation "σ" => (93/1000 : ℝ)

theorem opposite_triangle_support {W : ℕ → Point} (D : Domain W) {tb : List SFact}
    (hs : AllHold (SFact.Holds W) tb) (a b c d : ℕ) (sg : Bool) (ps zs ws : List ℕ)
    (q k l : ℝ) (hq : areaQuadOK tb (a,b,c,d) sg ps = true)
    (hZ : areaTriangleOK tb (a,c,d) sg zs = true) (hW : areaTriangleOK tb (b,c,d) sg ws = true)
    (hq₀ : 0 ≤ q) (hk : 0 < k) (hdisc : (q-k-l)^2 ≤ 4*k*l)
    (hz : k*σ ≤ (triangleCost zs.length : ℝ)) (hw : l*σ ≤ (triangleCost ws.length : ℝ)) :
    q*σ*(sgArea sg (sarea (W a) (W b) (W d))-sgArea sg (sarea (W a) (W c) (W d))) ≤
      sgArea sg (sarea (W a) (W b) (W c))*sgArea sg (sarea (W a) (W b) (W d)) := by
  obtain ⟨_,hquad,_⟩ := quad_holds hs hq
  have hza := hz.trans (D.triangle_checked hs hZ)
  have hwa := hw.trans (D.triangle_checked hs hW)
  have hp := QuadrilateralSupport.opposite_areas_core (s := σ) (q := q) (k := k) (l := l)
    (by norm_num) hquad hq₀ hk hdisc
    (by simpa only [orientedPoint_area,Bracket.eval] using hza)
    (by simpa only [orientedPoint_area,Bracket.eval] using hwa)
  simpa only [orientedPoint_area] using hp

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide
