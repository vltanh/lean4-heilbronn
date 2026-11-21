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

theorem geometryN0005 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0005) : False :=
  p.cluster_false 3 4 0 6 8 9 (by decide)
    (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0007 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0007) : False :=
  p.cluster_false 0 3 4 8 6 7 (by decide)
    (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 7) hs (by decide +kernel))
    (triangleTests_sound (a := 0) (b := 3) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 8) (x := 7) hs (by decide +kernel))

theorem geometryN0008 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0008) : False :=
  p.cluster_false 0 3 4 8 6 7 (by decide)
    (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 7) hs (by decide +kernel))
    (triangleTests_sound (a := 0) (b := 3) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 8) (x := 7) hs (by decide +kernel))

theorem geometryN0010 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0010) : False :=
  four_false p 0 3 4 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 9) hs (by decide +kernel))

theorem geometryN0012 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0012) : False :=
  four_false p 0 3 4 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 9) hs (by decide +kernel))

theorem geometryN0017 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0017) : False :=
  p.cluster_false 0 3 4 8 6 7 (by decide)
    (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 7) hs (by decide +kernel))
    (triangleTests_sound (a := 0) (b := 3) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 8) (x := 7) hs (by decide +kernel))

theorem geometryN0018 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0018) : False :=
  p.cluster_false 0 3 4 8 6 7 (by decide)
    (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 7) hs (by decide +kernel))
    (triangleTests_sound (a := 0) (b := 3) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 8) (x := 7) hs (by decide +kernel))

theorem geometryN0020 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0020) : False :=
  four_false p 0 3 4 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 9) hs (by decide +kernel))

theorem geometryN0021 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0021) : False :=
  p.cluster_false 5 0 3 6 7 9 (by decide)
    (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0023 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0023) : False :=
  four_false p 0 3 4 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 9) hs (by decide +kernel))

theorem geometryN0024 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0024) : False :=
  p.cluster_false 5 0 3 6 7 9 (by decide)
    (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0032 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0032) : False :=
  p.cluster_false 4 0 3 6 7 8 (by decide)
    (triangleTests_sound (a := 4) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 0) (c := 3) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 4) (b := 0) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 0) (c := 6) (x := 8) hs (by decide +kernel))

theorem geometryN0034 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0034) : False :=
  p.cluster_false 4 0 3 6 7 8 (by decide)
    (triangleTests_sound (a := 4) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 0) (c := 3) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 4) (b := 0) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 0) (c := 6) (x := 8) hs (by decide +kernel))

theorem geometryN0035 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0035) : False :=
  p.cluster_false 4 1 2 7 8 9 (by decide)
    (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 4) (b := 1) (c := 7) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 7) (x := 9) hs (by decide +kernel))

theorem geometryN0037 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0037) : False :=
  p.cluster_false 4 1 0 7 8 9 (by decide)
    (triangleTests_sound (a := 4) (b := 1) (c := 0) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 0) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 0) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 4) (b := 1) (c := 7) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 7) (x := 9) hs (by decide +kernel))

theorem geometryN0040 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0040) : False :=
  four_false p 2 4 1 6 7 8 9 (by decide)
    (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 9) hs (by decide +kernel))

theorem geometryN0041 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0041) : False :=
  four_false p 2 4 1 6 7 8 9 (by decide)
    (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 9) hs (by decide +kernel))

theorem geometryN0043 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0043) : False :=
  four_false p 0 4 1 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 9) hs (by decide +kernel))

theorem geometryN0044 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0044) : False :=
  four_false p 0 4 1 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 9) hs (by decide +kernel))

theorem geometryN0046 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0046) : False :=
  four_false p 0 3 4 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 9) hs (by decide +kernel))

theorem geometryN0047 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0047) : False :=
  four_false p 0 3 4 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 9) hs (by decide +kernel))

theorem geometryN0050 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0050) : False :=
  p.cluster_false 3 4 0 6 8 9 (by decide)
    (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0055 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0055) : False :=
  p.cluster_false 2 8 1 7 6 9 (by decide)
    (triangleTests_sound (a := 2) (b := 8) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 8) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 8) (c := 1) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 2) (b := 8) (c := 7) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 8) (c := 7) (x := 9) hs (by decide +kernel))

theorem geometryN0056 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0056) : False :=
  four_false p 2 4 1 6 7 8 9 (by decide)
    (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 9) hs (by decide +kernel))

theorem geometryN0057 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0057) : False :=
  four_false p 2 4 1 6 7 8 9 (by decide)
    (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 9) hs (by decide +kernel))

end

end Heilbronn.Ten.SixBoundary.ExactHull
