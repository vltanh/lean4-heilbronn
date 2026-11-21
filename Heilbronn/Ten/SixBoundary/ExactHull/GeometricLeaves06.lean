module

public import Heilbronn.Ten.SixBoundary.ExactHull.Costs
public import Heilbronn.Ten.SixBoundary.ExactHull.TraceData02
public import Heilbronn.Ten.SixBoundary.ExactHull.TraceData06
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

theorem geometryN0331 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0331) : False :=
  four_false p 0 5 1 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 9) hs (by decide +kernel))

theorem geometryN0335 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0335) : False :=
  p.cluster_false 3 4 7 6 8 9 (by decide)
    (triangleTests_sound (a := 3) (b := 4) (c := 7) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 7) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 7) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0345 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0345) : False :=
  p.cluster_false 3 4 7 6 8 9 (by decide)
    (triangleTests_sound (a := 3) (b := 4) (c := 7) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 7) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 7) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0349 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0349) : False :=
  p.cluster_false 3 4 0 6 8 9 (by decide)
    (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0354 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0354) : False :=
  p.cluster_false 4 0 3 6 7 9 (by decide)
    (triangleTests_sound (a := 4) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 0) (c := 3) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 4) (b := 0) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 0) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0356 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0356) : False :=
  p.cluster_false 4 0 3 6 7 9 (by decide)
    (triangleTests_sound (a := 4) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 0) (c := 3) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 4) (b := 0) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 0) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0363 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0363) : False :=
  four_false p 2 5 1 6 7 8 9 (by decide)
    (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 9) hs (by decide +kernel))

theorem geometryN0366 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0366) : False :=
  four_false p 0 5 1 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 9) hs (by decide +kernel))

theorem geometryN0367 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0367) : False :=
  p.cluster_false 3 4 0 6 8 9 (by decide)
    (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0369 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0369) : False :=
  p.cluster_false 1 2 5 8 6 7 (by decide)
    (triangleTests_sound (a := 1) (b := 2) (c := 5) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 5) (x := 7) hs (by decide +kernel))
    (triangleTests_sound (a := 1) (b := 2) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 8) (x := 7) hs (by decide +kernel))

theorem geometryN0370 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0370) : False :=
  p.cluster_false 3 4 7 6 8 9 (by decide)
    (triangleTests_sound (a := 3) (b := 4) (c := 7) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 7) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 7) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0372 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0372) : False :=
  p.cluster_false 1 0 5 8 6 7 (by decide)
    (triangleTests_sound (a := 1) (b := 0) (c := 5) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 0) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 0) (c := 5) (x := 7) hs (by decide +kernel))
    (triangleTests_sound (a := 1) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 0) (c := 8) (x := 7) hs (by decide +kernel))

theorem geometryN0383 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0383) : False :=
  p.cluster_false 4 5 0 6 7 8 (by decide)
    (triangleTests_sound (a := 4) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 5) (c := 0) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 4) (b := 5) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 5) (c := 6) (x := 8) hs (by decide +kernel))

theorem geometryN0386 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0386) : False :=
  p.cluster_false 5 1 0 6 8 9 (by decide)
    (triangleTests_sound (a := 5) (b := 1) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 0) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 0) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 5) (b := 1) (c := 6) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 1) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0387 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0387) : False :=
  p.cluster_false 6 4 5 8 7 9 (by decide)
    (triangleTests_sound (a := 6) (b := 4) (c := 5) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 6) (b := 4) (c := 5) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 6) (b := 4) (c := 5) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 6) (b := 4) (c := 8) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 6) (b := 4) (c := 8) (x := 9) hs (by decide +kernel))

theorem geometryN0390 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0390) : False :=
  p.cluster_false 8 1 0 6 7 9 (by decide)
    (triangleTests_sound (a := 8) (b := 1) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 1) (c := 0) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 1) (c := 0) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 8) (b := 1) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 1) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0392 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0392) : False :=
  p.cluster_false 8 1 0 6 7 9 (by decide)
    (triangleTests_sound (a := 8) (b := 1) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 1) (c := 0) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 1) (c := 0) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 8) (b := 1) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 1) (c := 6) (x := 9) hs (by decide +kernel))

theorem geometryN0402 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0402) : False :=
  p.cluster_false 3 5 6 7 8 9 (by decide)
    (triangleTests_sound (a := 3) (b := 5) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 6) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 6) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 3) (b := 5) (c := 7) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 7) (x := 9) hs (by decide +kernel))

theorem geometryN0409 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0409) : False :=
  p.cluster_false 4 5 6 7 8 9 (by decide)
    (triangleTests_sound (a := 4) (b := 5) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 5) (c := 6) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 5) (c := 6) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 4) (b := 5) (c := 7) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 5) (c := 7) (x := 9) hs (by decide +kernel))

theorem geometryN0415 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0415) : False :=
  p.cluster_false 3 4 0 6 7 8 (by decide)
    (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 0) (x := 8) hs (by decide +kernel))
    (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 6) (x := 8) hs (by decide +kernel))

theorem geometryN0419 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0419) : False :=
  four_false p 0 3 4 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 9) hs (by decide +kernel))

theorem geometryN0428 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0428) : False :=
  p.cluster_false 5 6 3 7 8 9 (by decide)
    (triangleTests_sound (a := 5) (b := 6) (c := 3) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 6) (c := 3) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 6) (c := 3) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 5) (b := 6) (c := 7) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 6) (c := 7) (x := 9) hs (by decide +kernel))

theorem geometryN0430 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0430) : False :=
  p.cluster_false 4 1 2 7 8 9 (by decide)
    (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 4) (b := 1) (c := 7) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 7) (x := 9) hs (by decide +kernel))

theorem geometryN0431 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0431) : False :=
  p.cluster_false 4 1 2 7 8 9 (by decide)
    (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 9) hs (by decide +kernel))
    (triangleTests_sound (a := 4) (b := 1) (c := 7) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 7) (x := 9) hs (by decide +kernel))

theorem geometryN0433 (p : TwoLowerSide.LowerData a h b c e f X)
    (hs : AllHold (SFact.Holds W) signsN0433) : False :=
  four_false p 0 4 1 6 7 8 9 (by decide)
    (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 8) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 1) (x := 9) hs (by decide +kernel))

end

end Heilbronn.Ten.SixBoundary.ExactHull
