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

theorem geometryN0182 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0182) : False :=
  p.cluster_false 3 4 0 6 8 9 (by decide)
    (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0187 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0187) : False :=
  p.cluster_false 3 4 0 6 8 9 (by decide)
    (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0192 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0192) : False :=
  p.cluster_false 4 5 2 6 8 9 (by decide)
    (triangleTests_sound (a := 4) (b := 5) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 5) (c := 2) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 5) (c := 2) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 4) (b := 5) (c := 6) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 5) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0194 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0194) : False :=
  p.cluster_false 4 5 0 6 8 9 (by decide)
    (triangleTests_sound (a := 4) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 5) (c := 0) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 5) (c := 0) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 4) (b := 5) (c := 6) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 5) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0197 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0197) : False :=
  p.cluster_false 0 3 4 9 6 7 (by decide)
    (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 9) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 7) hs (by decide +kernel))
    (triangleTests_sound (a := 0) (b := 3) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 9) (x := 7) hs (by decide +kernel))

theorem geometryN0198 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0198) : False :=
  p.cluster_false 0 3 4 9 6 7 (by decide)
    (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 9) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 7) hs (by decide +kernel))
    (triangleTests_sound (a := 0) (b := 3) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 9) (x := 7) hs (by decide +kernel))

theorem geometryN0200 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0200) : False :=
  four_false p 0 3 4 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 9) hs (by decide +kernel))

theorem geometryN0201 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0201) : False :=
  p.cluster_false 5 0 3 6 7 8 (by decide)
    (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 8) hs (by decide +kernel))

theorem geometryN0203 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0203) : False :=
  four_false p 0 3 4 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 9) hs (by decide +kernel))

theorem geometryN0204 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0204) : False :=
  p.cluster_false 5 0 3 6 7 8 (by decide)
    (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 8) hs (by decide +kernel))

theorem geometryN0211 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0211) : False :=
  p.cluster_false 5 0 3 6 7 8 (by decide)
    (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 8) hs (by decide +kernel))

theorem geometryN0212 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0212) : False :=
  four_false p 0 3 4 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 9) hs (by decide +kernel))

theorem geometryN0218 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0218) : False :=
  p.cluster_false 4 0 3 6 7 9 (by decide)
    (triangleTests_sound (a := 4) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 0) (c := 3) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 4) (b := 0) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 0) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0220 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0220) : False :=
  p.cluster_false 4 0 3 6 7 9 (by decide)
    (triangleTests_sound (a := 4) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 0) (c := 3) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 4) (b := 0) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 0) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0223 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0223) : False :=
  four_false p 0 3 4 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 9) hs (by decide +kernel))

theorem geometryN0224 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0224) : False :=
  p.cluster_false 5 0 3 6 7 8 (by decide)
    (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 8) hs (by decide +kernel))

theorem geometryN0226 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0226) : False :=
  four_false p 0 3 4 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 9) hs (by decide +kernel))

theorem geometryN0227 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0227) : False :=
  p.cluster_false 5 0 3 6 7 8 (by decide)
    (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 8) hs (by decide +kernel))

theorem geometryN0231 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0231) : False :=
  p.cluster_false 0 4 1 7 6 9 (by decide)
    (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 0) (b := 4) (c := 7) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 7) (x := 9) hs (by decide +kernel))

theorem geometryN0233 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0233) : False :=
  p.cluster_false 2 4 1 7 6 9 (by decide)
    (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 2) (b := 4) (c := 7) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 7) (x := 9) hs (by decide +kernel))

theorem geometryN0240 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0240) : False :=
  p.cluster_false 5 0 3 6 7 8 (by decide)
    (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 8) hs (by decide +kernel))

theorem geometryN0243 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0243) : False :=
  p.cluster_false 5 0 3 6 7 8 (by decide)
    (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 8) hs (by decide +kernel))

theorem geometryN0245 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0245) : False :=
  p.cluster_false 5 0 3 6 7 8 (by decide)
    (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 8) hs (by decide +kernel))

theorem geometryN0250 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0250) : False :=
  four_false p 0 3 4 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 9) hs (by decide +kernel))

theorem geometryN0251 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0251) : False :=
  four_false p 0 3 5 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 9) hs (by decide +kernel))

end

end Heilbronn.Ten.SixBoundary.ExactHull
