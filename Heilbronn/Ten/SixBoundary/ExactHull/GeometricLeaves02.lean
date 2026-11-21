module

public import Heilbronn.Ten.SixBoundary.ExactHull.Costs
public import Heilbronn.Ten.SixBoundary.ExactHull.TraceData01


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

theorem geometryN0058 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0058) : False :=
  p.cluster_false 0 8 1 7 6 9 (by decide)
    (triangleTests_sound (a := 0) (b := 8) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 1) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 0) (b := 8) (c := 7) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 7) (x := 9) hs (by decide +kernel))

theorem geometryN0059 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0059) : False :=
  four_false p 0 4 1 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 9) hs (by decide +kernel))

theorem geometryN0060 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0060) : False :=
  four_false p 0 4 1 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 9) hs (by decide +kernel))

theorem geometryN0071 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0071) : False :=
  p.cluster_false 5 0 3 6 7 9 (by decide)
    (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0073 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0073) : False :=
  p.cluster_false 5 0 3 6 7 9 (by decide)
    (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0078 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0078) : False :=
  p.cluster_false 5 0 3 6 7 8 (by decide)
    (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 8) hs (by decide +kernel))

theorem geometryN0080 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0080) : False :=
  p.cluster_false 5 0 3 6 7 8 (by decide)
    (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 8) hs (by decide +kernel))

theorem geometryN0081 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0081) : False :=
  p.cluster_false 5 1 2 7 8 9 (by decide)
    (triangleTests_sound (a := 5) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 2) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 2) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 5) (b := 1) (c := 7) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 7) (x := 9) hs (by decide +kernel))

theorem geometryN0083 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0083) : False :=
  p.cluster_false 5 1 0 7 8 9 (by decide)
    (triangleTests_sound (a := 5) (b := 1) (c := 0) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 0) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 0) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 5) (b := 1) (c := 7) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 7) (x := 9) hs (by decide +kernel))

theorem geometryN0085 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0085) : False :=
  four_false p 2 5 1 6 7 8 9 (by decide)
    (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 9) hs (by decide +kernel))

theorem geometryN0087 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0087) : False :=
  four_false p 0 5 1 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 9) hs (by decide +kernel))

theorem geometryN0092 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0092) : False :=
  four_false p 0 3 4 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 9) hs (by decide +kernel))

theorem geometryN0093 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0093) : False :=
  p.cluster_false 5 0 3 6 7 9 (by decide)
    (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0094 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0094) : False :=
  four_false p 0 3 4 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 9) hs (by decide +kernel))

theorem geometryN0095 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0095) : False :=
  p.cluster_false 5 0 3 6 7 9 (by decide)
    (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0099 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0099) : False :=
  p.cluster_false 0 4 1 7 6 9 (by decide)
    (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 0) (b := 4) (c := 7) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 7) (x := 9) hs (by decide +kernel))

theorem geometryN0101 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0101) : False :=
  p.cluster_false 2 4 1 7 6 9 (by decide)
    (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 2) (b := 4) (c := 7) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 7) (x := 9) hs (by decide +kernel))

theorem geometryN0106 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0106) : False :=
  p.cluster_false 5 0 3 6 7 9 (by decide)
    (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0109 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0109) : False :=
  p.cluster_false 2 8 1 7 6 9 (by decide)
    (triangleTests_sound (a := 2) (b := 8) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 8) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 8) (c := 1) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 2) (b := 8) (c := 7) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 8) (c := 7) (x := 9) hs (by decide +kernel))

theorem geometryN0110 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0110) : False :=
  four_false p 2 5 1 6 7 8 9 (by decide)
    (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 9) hs (by decide +kernel))

theorem geometryN0111 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0111) : False :=
  p.cluster_false 0 8 1 7 6 9 (by decide)
    (triangleTests_sound (a := 0) (b := 8) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 1) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 0) (b := 8) (c := 7) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 7) (x := 9) hs (by decide +kernel))

theorem geometryN0112 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0112) : False :=
  four_false p 0 5 1 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 9) hs (by decide +kernel))

theorem geometryN0114 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0114) : False :=
  p.cluster_false 3 4 0 6 8 9 (by decide)
    (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0119 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0119) : False :=
  p.cluster_false 4 5 2 6 8 9 (by decide)
    (triangleTests_sound (a := 4) (b := 5) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 5) (c := 2) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 5) (c := 2) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 4) (b := 5) (c := 6) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 5) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0121 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0121) : False :=
  p.cluster_false 4 5 0 6 8 9 (by decide)
    (triangleTests_sound (a := 4) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 5) (c := 0) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 5) (c := 0) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 4) (b := 5) (c := 6) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 5) (c := 6) (x := 9) hs (by decide +kernel))

end

end Heilbronn.Ten.SixBoundary.ExactHull
