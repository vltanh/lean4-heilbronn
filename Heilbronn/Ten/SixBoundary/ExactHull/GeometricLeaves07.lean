module

public import Heilbronn.Ten.SixBoundary.ExactHull.Costs
public import Heilbronn.Ten.SixBoundary.ExactHull.TraceData07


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

theorem geometryN0434 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0434) : False :=
  four_false p 0 4 1 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 9) hs (by decide +kernel))

theorem geometryN0437 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0437) : False :=
  p.cluster_false 1 0 4 9 6 7 (by decide)
    (triangleTests_sound (a := 1) (b := 0) (c := 4) (x := 9) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 0) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 0) (c := 4) (x := 7) hs (by decide +kernel))
    (triangleTests_sound (a := 1) (b := 0) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 0) (c := 9) (x := 7) hs (by decide +kernel))

theorem geometryN0438 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0438) : False :=
  p.cluster_false 1 0 4 9 6 7 (by decide)
    (triangleTests_sound (a := 1) (b := 0) (c := 4) (x := 9) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 0) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 0) (c := 4) (x := 7) hs (by decide +kernel))
    (triangleTests_sound (a := 1) (b := 0) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 0) (c := 9) (x := 7) hs (by decide +kernel))

theorem geometryN0440 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0440) : False :=
  p.cluster_false 4 1 0 6 8 9 (by decide)
    (triangleTests_sound (a := 4) (b := 1) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 0) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 0) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 4) (b := 1) (c := 6) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0441 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0441) : False :=
  p.cluster_false 4 1 0 6 8 9 (by decide)
    (triangleTests_sound (a := 4) (b := 1) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 0) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 0) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 4) (b := 1) (c := 6) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0442 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0442) : False :=
  p.cluster_false 6 3 4 8 7 9 (by decide)
    (triangleTests_sound (a := 6) (b := 3) (c := 4) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 6) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 6) (b := 3) (c := 4) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 6) (b := 3) (c := 8) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 6) (b := 3) (c := 8) (x := 9) hs (by decide +kernel))

theorem geometryN0443 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0443) : False :=
  p.cluster_false 3 4 6 7 8 9 (by decide)
    (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 3) (b := 4) (c := 7) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 7) (x := 9) hs (by decide +kernel))

theorem geometryN0445 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0445) : False :=
  p.cluster_false 8 1 0 6 7 9 (by decide)
    (triangleTests_sound (a := 8) (b := 1) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 1) (c := 0) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 1) (c := 0) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 8) (b := 1) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 1) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0446 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0446) : False :=
  p.cluster_false 3 4 6 7 8 9 (by decide)
    (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 3) (b := 4) (c := 7) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 7) (x := 9) hs (by decide +kernel))

theorem geometryN0454 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0454) : False :=
  p.cluster_false 5 1 0 6 8 9 (by decide)
    (triangleTests_sound (a := 5) (b := 1) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 0) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 0) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 5) (b := 1) (c := 6) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0459 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0459) : False :=
  p.cluster_false 3 4 6 7 8 9 (by decide)
    (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 3) (b := 4) (c := 7) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 7) (x := 9) hs (by decide +kernel))

theorem geometryN0467 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0467) : False :=
  four_false p 0 3 4 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 9) hs (by decide +kernel))

theorem geometryN0468 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0468) : False :=
  four_false p 0 3 5 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 9) hs (by decide +kernel))

theorem geometryN0469 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0469) : False :=
  p.cluster_false 3 8 0 6 7 9 (by decide)
    (triangleTests_sound (a := 3) (b := 8) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 8) (c := 0) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 8) (c := 0) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 3) (b := 8) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 8) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0470 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0470) : False :=
  p.cluster_false 6 3 4 8 7 9 (by decide)
    (triangleTests_sound (a := 6) (b := 3) (c := 4) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 6) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 6) (b := 3) (c := 4) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 6) (b := 3) (c := 8) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 6) (b := 3) (c := 8) (x := 9) hs (by decide +kernel))

theorem geometryN0471 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0471) : False :=
  p.cluster_false 6 3 5 8 7 9 (by decide)
    (triangleTests_sound (a := 6) (b := 3) (c := 5) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 6) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 6) (b := 3) (c := 5) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 6) (b := 3) (c := 8) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 6) (b := 3) (c := 8) (x := 9) hs (by decide +kernel))

theorem geometryN0474 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0474) : False :=
  p.cluster_false 3 4 6 7 8 9 (by decide)
    (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 3) (b := 4) (c := 7) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 7) (x := 9) hs (by decide +kernel))

theorem geometryN0479 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0479) : False :=
  four_false p 0 3 4 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 9) hs (by decide +kernel))

theorem geometryN0483 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0483) : False :=
  p.cluster_false 3 4 0 6 7 9 (by decide)
    (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0492 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0492) : False :=
  p.cluster_false 5 1 2 7 8 9 (by decide)
    (triangleTests_sound (a := 5) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 2) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 2) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 5) (b := 1) (c := 7) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 7) (x := 9) hs (by decide +kernel))

theorem geometryN0494 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0494) : False :=
  p.cluster_false 0 4 1 6 7 9 (by decide)
    (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 0) (b := 4) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0495 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0495) : False :=
  p.cluster_false 0 4 1 6 7 9 (by decide)
    (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 0) (b := 4) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0497 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0497) : False :=
  p.cluster_false 5 1 0 6 8 9 (by decide)
    (triangleTests_sound (a := 5) (b := 1) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 0) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 0) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 5) (b := 1) (c := 6) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0506 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0506) : False :=
  p.cluster_false 5 6 3 7 8 9 (by decide)
    (triangleTests_sound (a := 5) (b := 6) (c := 3) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 6) (c := 3) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 6) (c := 3) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 5) (b := 6) (c := 7) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 6) (c := 7) (x := 9) hs (by decide +kernel))

theorem geometryN0509 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0509) : False :=
  p.cluster_false 5 1 2 7 8 9 (by decide)
    (triangleTests_sound (a := 5) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 2) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 2) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 5) (b := 1) (c := 7) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 7) (x := 9) hs (by decide +kernel))

end

end Heilbronn.Ten.SixBoundary.ExactHull
