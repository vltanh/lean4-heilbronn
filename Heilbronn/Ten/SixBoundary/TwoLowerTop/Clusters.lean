module

public import Heilbronn.Ten.SixBoundary.TwoLowerTop.Costs
public import Heilbronn.Ten.SixBoundary.TwoLowerTop.TraceData


/-! Geometric verification of the two-lower upper/top-cap leaf factors. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.TwoLowerTop

open Cert.Expr Cover SignTrace TwoLowerSide

set_option maxRecDepth 8192
set_option maxHeartbeats 0

section

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => sixConfig a h b c e f X
local notation "W" => vertices a h b c e f X
local notation "z" => physical a h b c e f X

theorem geometryX0056 (p : LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsX0056) : False :=
  p.cluster_false 0 4 1 7 6 8 (by decide)
    (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 0) (b := 4) (c := 7) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 7) (x := 8) hs (by decide +kernel))

theorem geometryX0058 (p : LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsX0058) : False :=
  p.cluster_false 2 4 1 7 6 8 (by decide)
    (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 2) (b := 4) (c := 7) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 7) (x := 8) hs (by decide +kernel))

theorem geometryX0063 (p : LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsX0063) : False :=
  p.cluster_false 2 4 1 7 6 8 (by decide)
    (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 2) (b := 4) (c := 7) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 7) (x := 8) hs (by decide +kernel))

theorem geometryX0065 (p : LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsX0065) : False :=
  p.cluster_false 0 4 1 7 6 8 (by decide)
    (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 0) (b := 4) (c := 7) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 7) (x := 8) hs (by decide +kernel))

theorem geometryX0080 (p : LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsX0080) : False :=
  p.cluster_false 9 0 3 6 7 8 (by decide)
    (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 9) (b := 0) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 6) (x := 8) hs (by decide +kernel))

theorem geometryX0081 (p : LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsX0081) : False :=
  p.cluster_false 9 0 3 6 7 8 (by decide)
    (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 9) (b := 0) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 6) (x := 8) hs (by decide +kernel))

theorem geometryX0084 (p : LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsX0084) : False :=
  p.cluster_false 0 4 1 7 6 8 (by decide)
    (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 0) (b := 4) (c := 7) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 7) (x := 8) hs (by decide +kernel))

theorem geometryX0086 (p : LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsX0086) : False :=
  p.cluster_false 2 4 1 7 6 8 (by decide)
    (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 2) (b := 4) (c := 7) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 7) (x := 8) hs (by decide +kernel))

theorem geometryX0104 (p : LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsX0104) : False :=
  p.cluster_false 5 0 3 6 7 8 (by decide)
    (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 8) hs (by decide +kernel))

theorem geometryX0105 (p : LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsX0105) : False :=
  p.cluster_false 5 0 3 6 7 8 (by decide)
    (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 8) hs (by decide +kernel))

theorem geometryX0108 (p : LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsX0108) : False :=
  p.cluster_false 0 4 1 7 6 8 (by decide)
    (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 0) (b := 4) (c := 7) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 7) (x := 8) hs (by decide +kernel))

theorem geometryX0110 (p : LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsX0110) : False :=
  p.cluster_false 2 4 1 7 6 8 (by decide)
    (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 2) (b := 4) (c := 7) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 7) (x := 8) hs (by decide +kernel))

theorem geometryX0113 (p : LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsX0113) : False :=
  p.cluster_false 5 0 3 6 7 8 (by decide)
    (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 8) hs (by decide +kernel))

theorem geometryX0120 (p : LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsX0120) : False :=
  p.cluster_false 5 0 3 6 7 8 (by decide)
    (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 8) hs (by decide +kernel))

theorem geometryX0121 (p : LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsX0121) : False :=
  p.cluster_false 2 9 1 7 6 8 (by decide)
    (triangleTests_sound (a := 2) (b := 9) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 9) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 9) (c := 1) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 2) (b := 9) (c := 7) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 9) (c := 7) (x := 8) hs (by decide +kernel))

theorem geometryX0122 (p : LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsX0122) : False :=
  p.cluster_false 0 9 1 7 6 8 (by decide)
    (triangleTests_sound (a := 0) (b := 9) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 9) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 9) (c := 1) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 0) (b := 9) (c := 7) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 9) (c := 7) (x := 8) hs (by decide +kernel))

theorem geometryX0139 (p : LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsX0139) : False :=
  p.cluster_false 5 0 3 6 7 8 (by decide)
    (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 8) hs (by decide +kernel))

theorem geometryX0141 (p : LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsX0141) : False :=
  p.cluster_false 5 0 3 6 7 8 (by decide)
    (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 8) hs (by decide +kernel))

theorem geometryX0149 (p : LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsX0149) : False :=
  p.cluster_false 5 0 3 6 7 8 (by decide)
    (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 8) hs (by decide +kernel))

theorem geometryX0027 (p : LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsX0027) : False :=
  p.cluster_false 5 0 3 6 7 8 (by decide)
    (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 8) hs (by decide +kernel))

theorem geometryX0029 (p : LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsX0029) : False :=
  p.cluster_false 5 0 3 6 7 8 (by decide)
    (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 8) hs (by decide +kernel))

theorem geometryX0173 (p : LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsX0173) : False :=
  p.cluster_false 3 9 0 6 7 8 (by decide)
    (triangleTests_sound (a := 3) (b := 9) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 9) (c := 0) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 9) (c := 0) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 3) (b := 9) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 9) (c := 6) (x := 8) hs (by decide +kernel))

theorem geometryX0185 (p : LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsX0185) : False :=
  p.cluster_false 3 9 0 6 7 8 (by decide)
    (triangleTests_sound (a := 3) (b := 9) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 9) (c := 0) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 9) (c := 0) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 3) (b := 9) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 9) (c := 6) (x := 8) hs (by decide +kernel))

theorem geometryX0193 (p : LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsX0193) : False :=
  p.cluster_false 0 9 1 6 7 8 (by decide)
    (triangleTests_sound (a := 0) (b := 9) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 9) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 9) (c := 1) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 0) (b := 9) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 9) (c := 6) (x := 8) hs (by decide +kernel))

theorem geometryX0202 (p : LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsX0202) : False :=
  p.cluster_false 3 5 0 6 7 8 (by decide)
    (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 3) (b := 5) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 6) (x := 8) hs (by decide +kernel))

theorem geometryX0240 (p : LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsX0240) : False :=
  p.cluster_false 0 4 1 6 7 8 (by decide)
    (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 0) (b := 4) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 6) (x := 8) hs (by decide +kernel))

theorem geometryX0247 (p : LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsX0247) : False :=
  p.cluster_false 9 0 3 7 6 8 (by decide)
    (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 9) (b := 0) (c := 7) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 7) (x := 8) hs (by decide +kernel))

theorem geometryX0252 (p : LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsX0252) : False :=
  p.cluster_false 0 4 1 6 7 8 (by decide)
    (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 0) (b := 4) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 6) (x := 8) hs (by decide +kernel))

theorem geometryX0256 (p : LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsX0256) : False :=
  p.cluster_false 0 9 1 6 7 8 (by decide)
    (triangleTests_sound (a := 0) (b := 9) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 9) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 9) (c := 1) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 0) (b := 9) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 9) (c := 6) (x := 8) hs (by decide +kernel))

end

end Heilbronn.Ten.SixBoundary.TwoLowerTop
