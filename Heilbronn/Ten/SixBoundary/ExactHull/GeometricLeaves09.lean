module

public import Heilbronn.Ten.SixBoundary.ExactHull.Costs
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

theorem geometryN0586 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0586) : False :=
  four_false p 0 3 4 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 9) hs (by decide +kernel))

theorem geometryN0587 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0587) : False :=
  p.cluster_false 8 0 3 7 6 9 (by decide)
    (triangleTests_sound (a := 8) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 0) (c := 3) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 8) (b := 0) (c := 7) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 0) (c := 7) (x := 9) hs (by decide +kernel))

theorem geometryN0593 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0593) : False :=
  four_false p 0 3 4 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 9) hs (by decide +kernel))

theorem geometryN0596 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0596) : False :=
  p.cluster_false 3 4 0 7 8 9 (by decide)
    (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 3) (b := 4) (c := 7) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 7) (x := 9) hs (by decide +kernel))

theorem geometryN0598 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0598) : False :=
  p.cluster_false 3 4 0 7 8 9 (by decide)
    (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 3) (b := 4) (c := 7) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 7) (x := 9) hs (by decide +kernel))

theorem geometryN0601 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0601) : False :=
  p.cluster_false 0 4 1 6 7 8 (by decide)
    (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 0) (b := 4) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 6) (x := 8) hs (by decide +kernel))

theorem geometryN0613 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0613) : False :=
  p.cluster_false 5 1 2 7 8 9 (by decide)
    (triangleTests_sound (a := 5) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 2) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 2) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 5) (b := 1) (c := 7) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 7) (x := 9) hs (by decide +kernel))

theorem geometryN0614 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0614) : False :=
  four_false p 0 5 1 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 9) hs (by decide +kernel))

theorem geometryN0616 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0616) : False :=
  four_false p 0 3 4 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 9) hs (by decide +kernel))

theorem geometryN0617 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0617) : False :=
  four_false p 0 3 5 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 9) hs (by decide +kernel))

theorem geometryN0622 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0622) : False :=
  p.cluster_false 3 5 0 7 8 9 (by decide)
    (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 3) (b := 5) (c := 7) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 7) (x := 9) hs (by decide +kernel))

theorem geometryN0624 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0624) : False :=
  p.cluster_false 3 5 0 7 8 9 (by decide)
    (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 3) (b := 5) (c := 7) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 7) (x := 9) hs (by decide +kernel))

theorem geometryN0627 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0627) : False :=
  p.cluster_false 0 5 1 6 7 8 (by decide)
    (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 0) (b := 5) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 5) (c := 6) (x := 8) hs (by decide +kernel))

theorem geometryN0633 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0633) : False :=
  p.cluster_false 1 0 5 8 6 7 (by decide)
    (triangleTests_sound (a := 1) (b := 0) (c := 5) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 0) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 0) (c := 5) (x := 7) hs (by decide +kernel))
    (triangleTests_sound (a := 1) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 0) (c := 8) (x := 7) hs (by decide +kernel))

theorem geometryN0635 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0635) : False :=
  p.cluster_false 5 1 0 6 8 9 (by decide)
    (triangleTests_sound (a := 5) (b := 1) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 0) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 0) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 5) (b := 1) (c := 6) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0638 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0638) : False :=
  four_false p 0 3 4 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 9) hs (by decide +kernel))

theorem geometryN0642 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0642) : False :=
  p.cluster_false 3 4 0 7 8 9 (by decide)
    (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 3) (b := 4) (c := 7) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 7) (x := 9) hs (by decide +kernel))

theorem geometryN0645 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0645) : False :=
  p.cluster_false 3 4 0 7 8 9 (by decide)
    (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 3) (b := 4) (c := 7) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 7) (x := 9) hs (by decide +kernel))

theorem geometryN0649 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0649) : False :=
  p.cluster_false 0 4 1 6 7 8 (by decide)
    (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 0) (b := 4) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 6) (x := 8) hs (by decide +kernel))

theorem geometryN0650 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0650) : False :=
  p.cluster_false 0 4 1 6 7 8 (by decide)
    (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 0) (b := 4) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 6) (x := 8) hs (by decide +kernel))

theorem geometryN0660 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0660) : False :=
  p.cluster_false 5 1 2 7 8 9 (by decide)
    (triangleTests_sound (a := 5) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 2) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 2) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 5) (b := 1) (c := 7) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 7) (x := 9) hs (by decide +kernel))

theorem geometryN0662 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0662) : False :=
  p.cluster_false 0 4 1 6 7 9 (by decide)
    (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 0) (b := 4) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0663 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0663) : False :=
  p.cluster_false 0 4 1 6 7 9 (by decide)
    (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 0) (b := 4) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0667 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0667) : False :=
  p.cluster_false 0 5 1 6 7 8 (by decide)
    (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 0) (b := 5) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 5) (c := 6) (x := 8) hs (by decide +kernel))

theorem geometryN0677 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0677) : False :=
  p.cluster_false 5 1 2 7 8 9 (by decide)
    (triangleTests_sound (a := 5) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 2) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 2) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 5) (b := 1) (c := 7) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 7) (x := 9) hs (by decide +kernel))

end

end Heilbronn.Ten.SixBoundary.ExactHull
