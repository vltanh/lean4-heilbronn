module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.InitialSigns

/-! Determinant context 55 for the triangular BRTT catalogue. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context55

open Cover SignTrace
open LowerUpperPairSide (pointAt)

set_option maxRecDepth 4096
set_option maxHeartbeats 0

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X

def given : List SFact := [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true,
    Bracket.fact (1,6,9) true,
    Bracket.fact (1,8,9) false]

def signs0 : List SFact := startingSigns false

def signs1 : List SFact := (Bracket.fact (0,2,6) true) :: signs0

def signs2 : List SFact := (Bracket.fact (5,1,6) true) :: signs1

def signs3 : List SFact := (Bracket.fact (0,3,6) false) :: signs2

def signs4 : List SFact := (Bracket.fact (0,6,7) false) :: signs3

def signs5 : List SFact := (Bracket.fact (1,3,6) true) :: signs4

def signs6 : List SFact := (Bracket.fact (1,4,6) false) :: signs5

def signs7 : List SFact := (Bracket.fact (1,6,8) true) :: signs6

def signs8 : List SFact := (Bracket.fact (1,6,9) true) :: signs7

def signs9 : List SFact := (Bracket.fact (1,8,9) false) :: signs8

def trace9 : List (Plucker × SFact) := [(⟨2,0,1,3,7⟩, Bracket.fact (2,0,7) false),
    (⟨2,0,1,4,8⟩, Bracket.fact (2,0,8) false),
    (⟨2,0,1,4,9⟩, Bracket.fact (2,0,9) false),
    (⟨5,0,1,2,7⟩, Bracket.fact (5,1,7) true),
    (⟨5,0,1,2,8⟩, Bracket.fact (5,1,8) true),
    (⟨5,0,1,2,9⟩, Bracket.fact (5,1,9) true),
    (⟨6,0,1,2,7⟩, Bracket.fact (6,1,7) true),
    (⟨6,0,1,2,8⟩, Bracket.fact (6,0,8) false)]

def signs10 : List SFact := [Bracket.fact (6,0,8) false,
    Bracket.fact (6,1,7) true,
    Bracket.fact (5,1,9) true,
    Bracket.fact (5,1,8) true,
    Bracket.fact (5,1,7) true,
    Bracket.fact (2,0,9) false,
    Bracket.fact (2,0,8) false,
    Bracket.fact (2,0,7) false] ++ signs9

def trace10 : List (Plucker × SFact) := [(⟨6,0,1,2,9⟩, Bracket.fact (6,0,9) false),
    (⟨0,1,3,4,6⟩, Bracket.fact (0,4,6) false),
    (⟨3,0,1,5,6⟩, Bracket.fact (3,5,6) true),
    (⟨0,1,3,6,7⟩, Bracket.fact (0,3,7) false),
    (⟨6,0,1,3,7⟩, Bracket.fact (6,3,7) false),
    (⟨1,0,3,6,8⟩, Bracket.fact (1,3,8) true),
    (⟨1,0,3,6,9⟩, Bracket.fact (1,3,9) true),
    (⟨0,1,4,6,7⟩, Bracket.fact (0,4,7) false)]

def signs11 : List SFact := [Bracket.fact (0,4,7) false,
    Bracket.fact (1,3,9) true,
    Bracket.fact (1,3,8) true,
    Bracket.fact (6,3,7) false,
    Bracket.fact (0,3,7) false,
    Bracket.fact (3,5,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (6,0,9) false] ++ signs10

def trace11 : List (Plucker × SFact) := [(⟨1,0,4,6,7⟩, Bracket.fact (1,4,7) false),
    (⟨0,1,6,7,8⟩, Bracket.fact (0,7,8) true),
    (⟨1,0,6,7,8⟩, Bracket.fact (1,7,8) true),
    (⟨0,1,6,7,9⟩, Bracket.fact (0,7,9) true),
    (⟨1,0,6,7,9⟩, Bracket.fact (1,7,9) true),
    (⟨3,0,2,4,8⟩, Bracket.fact (3,0,8) false),
    (⟨3,0,2,4,9⟩, Bracket.fact (3,0,9) false),
    (⟨2,0,3,7,8⟩, Bracket.fact (2,7,8) true)]

def signs12 : List SFact := [Bracket.fact (2,7,8) true,
    Bracket.fact (3,0,9) false,
    Bracket.fact (3,0,8) false,
    Bracket.fact (1,7,9) true,
    Bracket.fact (0,7,9) true,
    Bracket.fact (1,7,8) true,
    Bracket.fact (0,7,8) true,
    Bracket.fact (1,4,7) false] ++ signs11

def trace12 : List (Plucker × SFact) := [(⟨2,0,3,7,9⟩, Bracket.fact (2,7,9) true),
    (⟨2,0,4,5,6⟩, Bracket.fact (2,4,6) true),
    (⟨4,0,2,5,8⟩, Bracket.fact (4,0,8) true),
    (⟨4,0,2,5,9⟩, Bracket.fact (4,0,9) true),
    (⟨4,0,2,6,7⟩, Bracket.fact (4,6,7) true),
    (⟨6,0,2,7,8⟩, Bracket.fact (6,7,8) true),
    (⟨6,0,2,7,9⟩, Bracket.fact (6,7,9) true),
    (⟨4,0,3,7,8⟩, Bracket.fact (4,7,8) true)]

def signs13 : List SFact := [Bracket.fact (4,7,8) true,
    Bracket.fact (6,7,9) true,
    Bracket.fact (6,7,8) true,
    Bracket.fact (4,6,7) true,
    Bracket.fact (4,0,9) true,
    Bracket.fact (4,0,8) true,
    Bracket.fact (2,4,6) true,
    Bracket.fact (2,7,9) true] ++ signs12

def trace13 : List (Plucker × SFact) := [(⟨4,0,3,7,9⟩, Bracket.fact (4,7,9) true),
    (⟨5,0,3,7,8⟩, Bracket.fact (5,7,8) true),
    (⟨5,0,3,7,9⟩, Bracket.fact (5,7,9) true),
    (⟨3,1,2,4,7⟩, Bracket.fact (3,1,7) true),
    (⟨4,1,2,5,8⟩, Bracket.fact (4,1,8) true),
    (⟨4,1,2,5,9⟩, Bracket.fact (4,1,9) true),
    (⟨8,1,3,5,9⟩, Bracket.fact (8,5,9) true)]

def signs14 : List SFact := [Bracket.fact (8,5,9) true,
    Bracket.fact (4,1,9) true,
    Bracket.fact (4,1,8) true,
    Bracket.fact (3,1,7) true,
    Bracket.fact (5,7,9) true,
    Bracket.fact (5,7,8) true,
    Bracket.fact (4,7,9) true] ++ signs13

def signs15 : List SFact := (Bracket.fact (0,8,9) false) :: signs14

def facts : List SFact := signs15

theorem facts_hold (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) given) : AllHold (SFact.Holds W) facts := by
  have holds0 : AllHold (SFact.Holds W) signs0 := S.startingSigns_hold false ht
  have holds1 : AllHold (SFact.Holds W) signs1 :=
    List.forall_mem_cons.mpr ⟨hgiven _ (by decide +kernel), holds0⟩
  have holds2 : AllHold (SFact.Holds W) signs2 :=
    List.forall_mem_cons.mpr ⟨hgiven _ (by decide +kernel), holds1⟩
  have holds3 : AllHold (SFact.Holds W) signs3 :=
    List.forall_mem_cons.mpr ⟨hgiven _ (by decide +kernel), holds2⟩
  have holds4 : AllHold (SFact.Holds W) signs4 :=
    List.forall_mem_cons.mpr ⟨hgiven _ (by decide +kernel), holds3⟩
  have holds5 : AllHold (SFact.Holds W) signs5 :=
    List.forall_mem_cons.mpr ⟨hgiven _ (by decide +kernel), holds4⟩
  have holds6 : AllHold (SFact.Holds W) signs6 :=
    List.forall_mem_cons.mpr ⟨hgiven _ (by decide +kernel), holds5⟩
  have holds7 : AllHold (SFact.Holds W) signs7 :=
    List.forall_mem_cons.mpr ⟨hgiven _ (by decide +kernel), holds6⟩
  have holds8 : AllHold (SFact.Holds W) signs8 :=
    List.forall_mem_cons.mpr ⟨hgiven _ (by decide +kernel), holds7⟩
  have holds9 : AllHold (SFact.Holds W) signs9 :=
    List.forall_mem_cons.mpr ⟨hgiven _ (by decide +kernel), holds8⟩
  have holds10 : AllHold (SFact.Holds W) signs10 :=
    applyTrace_sound holds9 (steps := trace9) (by decide +kernel)
  have holds11 : AllHold (SFact.Holds W) signs11 :=
    applyTrace_sound holds10 (steps := trace10) (by decide +kernel)
  have holds12 : AllHold (SFact.Holds W) signs12 :=
    applyTrace_sound holds11 (steps := trace11) (by decide +kernel)
  have holds13 : AllHold (SFact.Holds W) signs13 :=
    applyTrace_sound holds12 (steps := trace12) (by decide +kernel)
  have holds14 : AllHold (SFact.Holds W) signs14 :=
    applyTrace_sound holds13 (steps := trace13) (by decide +kernel)
  have hin14 : InTriangle (W 9) (W 1) (W 3) (W 8) :=
    ⟨Bracket.read_sound holds14 (b := (1,3,9)) (sg := true) (by decide +kernel),
      Bracket.read_sound holds14 (b := (3,8,9)) (sg := true) (by decide +kernel),
      Bracket.read_sound holds14 (b := (8,1,9)) (sg := true) (by decide +kernel)⟩
  have hv14 : 0 ≤ sarea (W 8) (W 0) (W 9) :=
    QuadrilateralThree.chord_nonneg hin14
      (show 0 < sarea (W 8) (W 0) (W 1) from
        Bracket.read_sound holds14 (b := (8,0,1)) (sg := true) (by decide +kernel)).le (show 0 < sarea (W 8) (W 0) (W 3) from
        Bracket.read_sound holds14 (b := (8,0,3)) (sg := true) (by decide +kernel)).le (by rw [sarea_self₁₃])
  have hn14 := S.domain.nonzero (a := 8) (b := 0) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have holds15 := List.forall_mem_cons.mpr
    ⟨Bracket.fact_intro (8,0,9) true (lt_of_le_of_ne hv14 hn14.symm), holds14⟩
  exact holds15

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context55
