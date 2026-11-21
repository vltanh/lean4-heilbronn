module

public import Heilbronn.Ten.SixBoundary.ExactHull.Costs
public import Heilbronn.Ten.SixBoundary.ExactHull.TraceData01
public import Heilbronn.Ten.SixBoundary.ExactHull.TraceData02


/-! Geometric verification of the exact-hull leaf factors. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.ExactHull

open Cert.Expr Cover SignTrace
open TwoLowerSide (physical vertices triangleTests_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

section

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => sixConfig a h b c e f X
local notation "W" => vertices a h b c e f X
local notation "z" => physical a h b c e f X

theorem geometryN0253 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0253) : False :=
  four_false p 0 3 4 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 9) hs (by decide +kernel))

theorem geometryN0254 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0254) : False :=
  four_false p 0 3 5 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 9) hs (by decide +kernel))

theorem geometryN0260 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0260) : False :=
  p.cluster_false 0 4 1 7 6 9 (by decide)
    (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 0) (b := 4) (c := 7) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 7) (x := 9) hs (by decide +kernel))

theorem geometryN0262 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0262) : False :=
  p.cluster_false 2 4 1 7 6 9 (by decide)
    (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 2) (b := 4) (c := 7) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 7) (x := 9) hs (by decide +kernel))

theorem geometryN0267 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0267) : False :=
  p.cluster_false 5 1 0 7 8 9 (by decide)
    (triangleTests_sound (a := 5) (b := 1) (c := 0) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 0) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 0) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 5) (b := 1) (c := 7) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 7) (x := 9) hs (by decide +kernel))

theorem geometryN0270 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0270) : False :=
  four_false p 2 5 1 6 7 8 9 (by decide)
    (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 9) hs (by decide +kernel))

theorem geometryN0273 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0273) : False :=
  four_false p 0 5 1 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 9) hs (by decide +kernel))

theorem geometryN0274 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0274) : False :=
  p.cluster_false 3 4 0 6 8 9 (by decide)
    (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0276 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0276) : False :=
  p.cluster_false 1 2 5 8 6 7 (by decide)
    (triangleTests_sound (a := 1) (b := 2) (c := 5) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 5) (x := 7) hs (by decide +kernel))
    (triangleTests_sound (a := 1) (b := 2) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 8) (x := 7) hs (by decide +kernel))

theorem geometryN0279 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0279) : False :=
  p.cluster_false 1 0 5 8 6 7 (by decide)
    (triangleTests_sound (a := 1) (b := 0) (c := 5) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 0) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 0) (c := 5) (x := 7) hs (by decide +kernel))
    (triangleTests_sound (a := 1) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 0) (c := 8) (x := 7) hs (by decide +kernel))

theorem geometryN0286 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0286) : False :=
  four_false p 2 5 1 6 7 8 9 (by decide)
    (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 9) hs (by decide +kernel))

theorem geometryN0288 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0288) : False :=
  four_false p 0 5 1 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 9) hs (by decide +kernel))

theorem geometryN0290 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0290) : False :=
  p.cluster_false 1 2 5 8 6 7 (by decide)
    (triangleTests_sound (a := 1) (b := 2) (c := 5) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 5) (x := 7) hs (by decide +kernel))
    (triangleTests_sound (a := 1) (b := 2) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 8) (x := 7) hs (by decide +kernel))

theorem geometryN0292 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0292) : False :=
  p.cluster_false 1 0 5 8 6 7 (by decide)
    (triangleTests_sound (a := 1) (b := 0) (c := 5) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 0) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 0) (c := 5) (x := 7) hs (by decide +kernel))
    (triangleTests_sound (a := 1) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 0) (c := 8) (x := 7) hs (by decide +kernel))

theorem geometryN0296 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0296) : False :=
  p.cluster_false 3 4 7 6 8 9 (by decide)
    (triangleTests_sound (a := 3) (b := 4) (c := 7) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 7) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 7) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0297 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0297) : False :=
  p.cluster_false 8 1 0 7 6 9 (by decide)
    (triangleTests_sound (a := 8) (b := 1) (c := 0) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 1) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 1) (c := 0) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 8) (b := 1) (c := 7) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 1) (c := 7) (x := 9) hs (by decide +kernel))

theorem geometryN0299 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0299) : False :=
  p.cluster_false 3 4 7 6 8 9 (by decide)
    (triangleTests_sound (a := 3) (b := 4) (c := 7) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 7) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 7) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0307 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0307) : False :=
  four_false p 2 4 1 6 7 8 9 (by decide)
    (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 9) hs (by decide +kernel))

theorem geometryN0308 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0308) : False :=
  four_false p 2 4 1 6 7 8 9 (by decide)
    (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 9) hs (by decide +kernel))

theorem geometryN0310 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0310) : False :=
  four_false p 0 4 1 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 9) hs (by decide +kernel))

theorem geometryN0311 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0311) : False :=
  four_false p 0 4 1 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 9) hs (by decide +kernel))

theorem geometryN0312 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0312) : False :=
  p.cluster_false 7 3 4 8 6 9 (by decide)
    (triangleTests_sound (a := 7) (b := 3) (c := 4) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 7) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 7) (b := 3) (c := 4) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 7) (b := 3) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 7) (b := 3) (c := 8) (x := 9) hs (by decide +kernel))

theorem geometryN0313 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0313) : False :=
  p.cluster_false 3 4 7 6 8 9 (by decide)
    (triangleTests_sound (a := 3) (b := 4) (c := 7) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 7) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 7) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0315 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0315) : False :=
  p.cluster_false 3 4 7 6 8 9 (by decide)
    (triangleTests_sound (a := 3) (b := 4) (c := 7) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 7) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 7) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0329 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0329) : False :=
  four_false p 2 5 1 6 7 8 9 (by decide)
    (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 9) hs (by decide +kernel))

end

end Heilbronn.Ten.SixBoundary.ExactHull
