module

public import Heilbronn.Ten.SixBoundary.ExactHull.Costs
public import Heilbronn.Ten.SixBoundary.ExactHull.TraceData07
public import Heilbronn.Ten.SixBoundary.ExactHull.TraceData08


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

theorem geometryN0511 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0511) : False :=
  p.cluster_false 0 4 1 6 7 9 (by decide)
    (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 0) (b := 4) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0512 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0512) : False :=
  p.cluster_false 0 4 1 6 7 9 (by decide)
    (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 0) (b := 4) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0516 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0516) : False :=
  p.cluster_false 0 5 1 6 7 8 (by decide)
    (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 0) (b := 5) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 5) (c := 6) (x := 8) hs (by decide +kernel))

theorem geometryN0526 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0526) : False :=
  p.cluster_false 5 1 2 7 8 9 (by decide)
    (triangleTests_sound (a := 5) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 2) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 2) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 5) (b := 1) (c := 7) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 7) (x := 9) hs (by decide +kernel))

theorem geometryN0528 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0528) : False :=
  p.cluster_false 0 4 1 6 7 9 (by decide)
    (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 0) (b := 4) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0529 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0529) : False :=
  p.cluster_false 0 4 1 6 7 9 (by decide)
    (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 0) (b := 4) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0531 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0531) : False :=
  p.cluster_false 1 0 5 8 6 7 (by decide)
    (triangleTests_sound (a := 1) (b := 0) (c := 5) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 0) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 0) (c := 5) (x := 7) hs (by decide +kernel))
    (triangleTests_sound (a := 1) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 0) (c := 8) (x := 7) hs (by decide +kernel))

theorem geometryN0533 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0533) : False :=
  p.cluster_false 5 1 0 6 8 9 (by decide)
    (triangleTests_sound (a := 5) (b := 1) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 0) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 0) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 5) (b := 1) (c := 6) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0535 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0535) : False :=
  four_false p 0 3 4 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 9) hs (by decide +kernel))

theorem geometryN0536 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0536) : False :=
  p.cluster_false 9 5 0 6 7 8 (by decide)
    (triangleTests_sound (a := 9) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 5) (c := 0) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 9) (b := 5) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 5) (c := 6) (x := 8) hs (by decide +kernel))

theorem geometryN0538 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0538) : False :=
  p.cluster_false 4 6 3 9 7 8 (by decide)
    (triangleTests_sound (a := 4) (b := 6) (c := 3) (x := 9) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 6) (c := 3) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 6) (c := 3) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 4) (b := 6) (c := 9) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 6) (c := 9) (x := 8) hs (by decide +kernel))

theorem geometryN0541 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0541) : False :=
  p.cluster_false 3 4 6 7 8 9 (by decide)
    (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 3) (b := 4) (c := 7) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 7) (x := 9) hs (by decide +kernel))

theorem geometryN0546 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0546) : False :=
  p.cluster_false 0 3 4 8 6 7 (by decide)
    (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 7) hs (by decide +kernel))
    (triangleTests_sound (a := 0) (b := 3) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 8) (x := 7) hs (by decide +kernel))

theorem geometryN0550 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0550) : False :=
  four_false p 0 3 4 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 9) hs (by decide +kernel))

theorem geometryN0559 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0559) : False :=
  p.cluster_false 1 0 4 9 6 7 (by decide)
    (triangleTests_sound (a := 1) (b := 0) (c := 4) (x := 9) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 0) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 0) (c := 4) (x := 7) hs (by decide +kernel))
    (triangleTests_sound (a := 1) (b := 0) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 0) (c := 9) (x := 7) hs (by decide +kernel))

theorem geometryN0560 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0560) : False :=
  p.cluster_false 1 0 4 9 6 7 (by decide)
    (triangleTests_sound (a := 1) (b := 0) (c := 4) (x := 9) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 0) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 0) (c := 4) (x := 7) hs (by decide +kernel))
    (triangleTests_sound (a := 1) (b := 0) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 0) (c := 9) (x := 7) hs (by decide +kernel))

theorem geometryN0562 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0562) : False :=
  p.cluster_false 4 1 0 6 8 9 (by decide)
    (triangleTests_sound (a := 4) (b := 1) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 0) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 0) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 4) (b := 1) (c := 6) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0563 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0563) : False :=
  p.cluster_false 4 1 0 6 8 9 (by decide)
    (triangleTests_sound (a := 4) (b := 1) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 0) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 0) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 4) (b := 1) (c := 6) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0566 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0566) : False :=
  four_false p 0 3 4 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 9) hs (by decide +kernel))

theorem geometryN0572 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0572) : False :=
  p.cluster_false 4 1 2 7 8 9 (by decide)
    (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 4) (b := 1) (c := 7) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 7) (x := 9) hs (by decide +kernel))

theorem geometryN0573 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0573) : False :=
  p.cluster_false 4 1 2 7 8 9 (by decide)
    (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 4) (b := 1) (c := 7) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 7) (x := 9) hs (by decide +kernel))

theorem geometryN0574 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0574) : False :=
  p.cluster_false 0 8 1 6 7 9 (by decide)
    (triangleTests_sound (a := 0) (b := 8) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 1) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 0) (b := 8) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0575 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0575) : False :=
  four_false p 0 4 1 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 9) hs (by decide +kernel))

theorem geometryN0576 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0576) : False :=
  four_false p 0 4 1 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 9) hs (by decide +kernel))

theorem geometryN0583 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0583) : False :=
  p.cluster_false 5 1 0 6 8 9 (by decide)
    (triangleTests_sound (a := 5) (b := 1) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 0) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 0) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 5) (b := 1) (c := 6) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 6) (x := 9) hs (by decide +kernel))

end

end Heilbronn.Ten.SixBoundary.ExactHull
