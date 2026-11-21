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

theorem geometryN0122 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0122) : False :=
  p.cluster_false 3 4 0 6 8 9 (by decide)
    (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0131 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0131) : False :=
  four_false p 0 3 4 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 9) hs (by decide +kernel))

theorem geometryN0132 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0132) : False :=
  four_false p 0 3 5 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 9) hs (by decide +kernel))

theorem geometryN0133 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0133) : False :=
  p.cluster_false 8 0 3 6 7 9 (by decide)
    (triangleTests_sound (a := 8) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 0) (c := 3) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 8) (b := 0) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 0) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0134 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0134) : False :=
  four_false p 0 3 4 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 9) hs (by decide +kernel))

theorem geometryN0135 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0135) : False :=
  four_false p 0 3 5 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 9) hs (by decide +kernel))

theorem geometryN0136 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0136) : False :=
  p.cluster_false 8 0 3 6 7 9 (by decide)
    (triangleTests_sound (a := 8) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 0) (c := 3) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 8) (b := 0) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 0) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0142 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0142) : False :=
  p.cluster_false 5 1 0 7 8 9 (by decide)
    (triangleTests_sound (a := 5) (b := 1) (c := 0) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 0) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 0) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 5) (b := 1) (c := 7) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 7) (x := 9) hs (by decide +kernel))

theorem geometryN0143 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0143) : False :=
  four_false p 2 5 1 6 7 8 9 (by decide)
    (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 9) hs (by decide +kernel))

theorem geometryN0144 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0144) : False :=
  four_false p 0 5 1 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 9) hs (by decide +kernel))

theorem geometryN0146 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0146) : False :=
  p.cluster_false 3 4 0 6 8 9 (by decide)
    (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0147 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0147) : False :=
  p.cluster_false 3 5 0 6 8 9 (by decide)
    (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 3) (b := 5) (c := 6) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0154 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0154) : False :=
  four_false p 2 5 1 6 7 8 9 (by decide)
    (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 9) hs (by decide +kernel))

theorem geometryN0157 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0157) : False :=
  four_false p 0 5 1 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 9) hs (by decide +kernel))

theorem geometryN0158 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0158) : False :=
  p.cluster_false 3 4 0 6 8 9 (by decide)
    (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0159 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0159) : False :=
  p.cluster_false 3 5 0 6 8 9 (by decide)
    (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 3) (b := 5) (c := 6) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0160 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0160) : False :=
  p.cluster_false 1 2 5 8 6 7 (by decide)
    (triangleTests_sound (a := 1) (b := 2) (c := 5) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 5) (x := 7) hs (by decide +kernel))
    (triangleTests_sound (a := 1) (b := 2) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 8) (x := 7) hs (by decide +kernel))

theorem geometryN0163 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0163) : False :=
  p.cluster_false 1 0 5 8 6 7 (by decide)
    (triangleTests_sound (a := 1) (b := 0) (c := 5) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 0) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 0) (c := 5) (x := 7) hs (by decide +kernel))
    (triangleTests_sound (a := 1) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 0) (c := 8) (x := 7) hs (by decide +kernel))

theorem geometryN0165 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0165) : False :=
  p.cluster_false 3 4 0 6 8 9 (by decide)
    (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0168 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0168) : False :=
  p.cluster_false 0 3 4 9 6 7 (by decide)
    (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 9) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 7) hs (by decide +kernel))
    (triangleTests_sound (a := 0) (b := 3) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 9) (x := 7) hs (by decide +kernel))

theorem geometryN0169 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0169) : False :=
  p.cluster_false 0 3 4 9 6 7 (by decide)
    (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 9) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 7) hs (by decide +kernel))
    (triangleTests_sound (a := 0) (b := 3) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 9) (x := 7) hs (by decide +kernel))

theorem geometryN0171 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0171) : False :=
  four_false p 0 3 4 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 9) hs (by decide +kernel))

theorem geometryN0173 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0173) : False :=
  four_false p 0 3 4 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 9) hs (by decide +kernel))

theorem geometryN0179 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0179) : False :=
  p.cluster_false 4 5 2 6 8 9 (by decide)
    (triangleTests_sound (a := 4) (b := 5) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 5) (c := 2) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 5) (c := 2) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 4) (b := 5) (c := 6) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 5) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0181 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0181) : False :=
  p.cluster_false 4 5 0 6 8 9 (by decide)
    (triangleTests_sound (a := 4) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 5) (c := 0) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 5) (c := 0) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 4) (b := 5) (c := 6) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 5) (c := 6) (x := 9) hs (by decide +kernel))

end

end Heilbronn.Ten.SixBoundary.ExactHull
