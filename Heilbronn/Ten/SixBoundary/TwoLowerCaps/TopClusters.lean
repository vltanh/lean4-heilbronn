module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Costs
public import Heilbronn.Ten.SixBoundary.TwoLowerCaps.TopTraceData
public import Heilbronn.Ten.SixBoundary.TwoLowerCaps.TopGeometry

/-! Geometric verification of the mixed exterior factors. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.TwoLowerCaps

open Cert.Expr Cover SignTrace TwoLowerSide

set_option maxRecDepth 8192
set_option maxHeartbeats 0

section

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => sixConfig a h b c e f X
local notation "W" => vertices a h b c e f X
local notation "z" => physical a h b c e f X

theorem geometryX0005 (p : LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsX0005) : False :=
  p.cluster_false 0 8 1 7 6 9 (by decide)
    (triangleTests_sound (a := 0) (b := 8) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 1) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 0) (b := 8) (c := 7) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 7) (x := 9) hs (by decide +kernel))

theorem geometryX0009 (p : LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsX0009) : False :=
  p.cluster_false 8 0 3 6 7 9 (by decide)
    (triangleTests_sound (a := 8) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 0) (c := 3) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 8) (b := 0) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 0) (c := 6) (x := 9) hs (by decide +kernel))

end

end Heilbronn.Ten.SixBoundary.TwoLowerCaps
