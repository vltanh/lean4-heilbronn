module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.InitialSigns

/-! Determinant context 28 for the triangular BRTT catalogue. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context28

open Cover SignTrace
open LowerUpperPairSide (pointAt)

set_option maxRecDepth 4096
set_option maxHeartbeats 0

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X

def given : List SFact := [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) false,
    Bracket.fact (1,8,9) false,
    Bracket.fact (1,4,6) true,
    Bracket.fact (7,8,9) true,
    Bracket.fact (2,8,9) false]

def signs0 : List SFact := startingSigns false

def signs1 : List SFact := (Bracket.fact (0,2,6) true) :: signs0

def signs2 : List SFact := (Bracket.fact (5,1,6) true) :: signs1

def signs3 : List SFact := (Bracket.fact (0,3,6) true) :: signs2

def signs4 : List SFact := (Bracket.fact (0,4,6) false) :: signs3

def signs5 : List SFact := (Bracket.fact (0,6,8) false) :: signs4

def signs6 : List SFact := (Bracket.fact (0,8,9) false) :: signs5

def signs7 : List SFact := (Bracket.fact (1,8,9) false) :: signs6

def signs8 : List SFact := (Bracket.fact (1,4,6) true) :: signs7

def signs9 : List SFact := (Bracket.fact (7,8,9) true) :: signs8

def signs10 : List SFact := (Bracket.fact (2,8,9) false) :: signs9

def trace10 : List (Plucker × SFact) := [(⟨3,0,1,2,6⟩, Bracket.fact (3,1,6) false),
    (⟨2,0,1,3,7⟩, Bracket.fact (2,0,7) false),
    (⟨4,0,1,2,6⟩, Bracket.fact (4,2,6) false),
    (⟨2,0,1,4,8⟩, Bracket.fact (2,0,8) false),
    (⟨2,0,1,4,9⟩, Bracket.fact (2,0,9) false),
    (⟨5,0,1,2,7⟩, Bracket.fact (5,1,7) true),
    (⟨5,0,1,2,8⟩, Bracket.fact (5,1,8) true),
    (⟨5,0,1,2,9⟩, Bracket.fact (5,1,9) true)]

def signs11 : List SFact := [Bracket.fact (5,1,9) true,
    Bracket.fact (5,1,8) true,
    Bracket.fact (5,1,7) true,
    Bracket.fact (2,0,9) false,
    Bracket.fact (2,0,8) false,
    Bracket.fact (4,2,6) false,
    Bracket.fact (2,0,7) false,
    Bracket.fact (3,1,6) false] ++ signs10

def trace11 : List (Plucker × SFact) := [(⟨6,0,1,2,8⟩, Bracket.fact (6,1,8) true),
    (⟨0,1,4,6,8⟩, Bracket.fact (0,4,8) false),
    (⟨0,1,4,8,9⟩, Bracket.fact (0,4,9) false),
    (⟨8,0,1,4,9⟩, Bracket.fact (8,1,4) false),
    (⟨9,0,1,4,8⟩, Bracket.fact (9,1,4) false),
    (⟨0,1,6,8,9⟩, Bracket.fact (0,6,9) false),
    (⟨1,0,6,8,9⟩, Bracket.fact (1,6,9) false),
    (⟨3,0,2,4,7⟩, Bracket.fact (3,0,7) true)]

def signs12 : List SFact := [Bracket.fact (3,0,7) true,
    Bracket.fact (1,6,9) false,
    Bracket.fact (0,6,9) false,
    Bracket.fact (9,1,4) false,
    Bracket.fact (8,1,4) false,
    Bracket.fact (0,4,9) false,
    Bracket.fact (0,4,8) false,
    Bracket.fact (6,1,8) true] ++ signs11

def trace12 : List (Plucker × SFact) := [(⟨4,0,2,3,7⟩, Bracket.fact (4,0,7) true),
    (⟨3,0,2,4,8⟩, Bracket.fact (3,0,8) false),
    (⟨3,0,2,4,9⟩, Bracket.fact (3,0,9) false),
    (⟨5,0,2,3,6⟩, Bracket.fact (5,3,6) false),
    (⟨0,2,3,6,7⟩, Bracket.fact (0,6,7) false),
    (⟨0,2,3,7,8⟩, Bracket.fact (0,7,8) true),
    (⟨2,0,3,7,8⟩, Bracket.fact (2,7,8) true),
    (⟨0,2,3,7,9⟩, Bracket.fact (0,7,9) true)]

def signs13 : List SFact := [Bracket.fact (0,7,9) true,
    Bracket.fact (2,7,8) true,
    Bracket.fact (0,7,8) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (5,3,6) false,
    Bracket.fact (3,0,9) false,
    Bracket.fact (3,0,8) false,
    Bracket.fact (4,0,7) true] ++ signs12

def trace13 : List (Plucker × SFact) := [(⟨2,0,3,7,9⟩, Bracket.fact (2,7,9) true),
    (⟨4,0,2,6,7⟩, Bracket.fact (4,6,7) true),
    (⟨3,0,4,6,7⟩, Bracket.fact (3,6,7) true),
    (⟨4,0,3,7,8⟩, Bracket.fact (4,7,8) true),
    (⟨4,0,3,7,9⟩, Bracket.fact (4,7,9) true),
    (⟨5,0,3,7,8⟩, Bracket.fact (5,7,8) true),
    (⟨5,0,3,7,9⟩, Bracket.fact (5,7,9) true),
    (⟨8,0,3,5,9⟩, Bracket.fact (8,5,9) true)]

def signs14 : List SFact := [Bracket.fact (8,5,9) true,
    Bracket.fact (5,7,9) true,
    Bracket.fact (5,7,8) true,
    Bracket.fact (4,7,9) true,
    Bracket.fact (4,7,8) true,
    Bracket.fact (3,6,7) true,
    Bracket.fact (4,6,7) true,
    Bracket.fact (2,7,9) true] ++ signs13

def trace14 : List (Plucker × SFact) := [(⟨6,0,3,7,8⟩, Bracket.fact (6,7,8) true),
    (⟨6,0,3,7,9⟩, Bracket.fact (6,7,9) true),
    (⟨8,0,3,6,9⟩, Bracket.fact (8,6,9) true),
    (⟨3,1,2,4,7⟩, Bracket.fact (3,1,7) true),
    (⟨4,1,2,3,7⟩, Bracket.fact (4,1,7) true),
    (⟨3,1,2,4,8⟩, Bracket.fact (3,1,8) false),
    (⟨3,1,2,4,9⟩, Bracket.fact (3,1,9) false),
    (⟨1,2,3,6,7⟩, Bracket.fact (1,6,7) false)]

def signs15 : List SFact := [Bracket.fact (1,6,7) false,
    Bracket.fact (3,1,9) false,
    Bracket.fact (3,1,8) false,
    Bracket.fact (4,1,7) true,
    Bracket.fact (3,1,7) true,
    Bracket.fact (8,6,9) true,
    Bracket.fact (6,7,9) true,
    Bracket.fact (6,7,8) true] ++ signs14

def trace15 : List (Plucker × SFact) := [(⟨1,2,3,7,8⟩, Bracket.fact (1,7,8) true),
    (⟨1,2,3,7,9⟩, Bracket.fact (1,7,9) true)]

def signs16 : List SFact := [Bracket.fact (1,7,9) true,
    Bracket.fact (1,7,8) true] ++ signs15

def facts : List SFact := signs16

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
    List.forall_mem_cons.mpr ⟨hgiven _ (by decide +kernel), holds9⟩
  have holds11 : AllHold (SFact.Holds W) signs11 :=
    applyTrace_sound holds10 (steps := trace10) (by decide +kernel)
  have holds12 : AllHold (SFact.Holds W) signs12 :=
    applyTrace_sound holds11 (steps := trace11) (by decide +kernel)
  have holds13 : AllHold (SFact.Holds W) signs13 :=
    applyTrace_sound holds12 (steps := trace12) (by decide +kernel)
  have holds14 : AllHold (SFact.Holds W) signs14 :=
    applyTrace_sound holds13 (steps := trace13) (by decide +kernel)
  have holds15 : AllHold (SFact.Holds W) signs15 :=
    applyTrace_sound holds14 (steps := trace14) (by decide +kernel)
  have holds16 : AllHold (SFact.Holds W) signs16 :=
    applyTrace_sound holds15 (steps := trace15) (by decide +kernel)
  exact holds16

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context28
