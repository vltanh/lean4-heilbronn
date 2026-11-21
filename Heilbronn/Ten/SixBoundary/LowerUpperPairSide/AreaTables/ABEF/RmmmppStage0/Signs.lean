module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmmmppStage0
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.RegionFacts
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ArcCapacity
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.Extrema
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.InitialSigns

/-! The sign deductions for AB_EF/rmmmpp-0 in the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmmmppStage0.Signs

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint signed_areaVars_index)
open OneCorner.Pentagon (triangleCost)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "V" => hull a h b c e f X
local notation "U" => (0 : Fin 7)
local notation "V'" => (4 : Fin 7)

def holds0 : List SFact := baseSigns ++ signsABEF ++ [Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (2,4,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,8,9) true]

theorem add_fact {P : ℕ → Point} {tb : List SFact} {fact : SFact}
    (hf : SFact.Holds P fact) (ht : AllHold (SFact.Holds P) tb) :
    AllHold (SFact.Holds P) (fact::tb) := by
  intro f h
  rcases List.mem_cons.mp h with rfl | h
  · exact hf
  · exact ht f h


def holds1 : List SFact := (Bracket.fact (7,0,2) true) :: holds0

theorem infer1 (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) holds0) :
    SFact.Holds W (Bracket.fact (7,0,2) true) := by
  have hOut : ¬ InTriangle (W 2) (W 0) (W 7) (W 4) :=
    S.vertex_not_in_triangle 2 0 7 4 (by decide) (by decide) (by decide)
  have hne := S.domain.nonzero (a := 0) (b := 7) (c := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply Bracket.fact_intro (0,7,2) false
  change sarea (W 0) (W 7) (W 2) < 0
  apply lt_of_le_of_ne _ hne
  apply le_of_not_gt
  intro hp
  exact hOut ⟨hp, (Bracket.read_sound hs (b := (7,4,2)) (sg := true) (by decide +kernel)), (Bracket.read_sound hs (b := (4,0,2)) (sg := true) (by decide +kernel))⟩

def holds2 : List SFact := (Bracket.fact (4,7,9) true) :: holds1

theorem infer2 (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) holds1) :
    SFact.Holds W (Bracket.fact (4,7,9) true) := by
  have hOut : ¬ InTriangle (W 9) (W 0) (W 7) (W 4) :=
    S.vertex_not_in_triangle 3 0 7 4 (by decide) (by decide) (by decide)
  have hne := S.domain.nonzero (a := 7) (b := 4) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply Bracket.fact_intro (7,4,9) false
  change sarea (W 7) (W 4) (W 9) < 0
  apply lt_of_le_of_ne _ hne
  apply le_of_not_gt
  intro hp
  exact hOut ⟨(Bracket.read_sound hs (b := (0,7,9)) (sg := true) (by decide +kernel)), hp, (Bracket.read_sound hs (b := (4,0,9)) (sg := true) (by decide +kernel))⟩

def holds3 : List SFact := (Bracket.fact (4,8,9) true) :: holds2

theorem infer3 (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) holds2) :
    SFact.Holds W (Bracket.fact (4,8,9) true) := by
  have hOut : ¬ InTriangle (W 9) (W 0) (W 8) (W 4) :=
    S.vertex_not_in_triangle 3 0 8 4 (by decide) (by decide) (by decide)
  have hne := S.domain.nonzero (a := 8) (b := 4) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply Bracket.fact_intro (8,4,9) false
  change sarea (W 8) (W 4) (W 9) < 0
  apply lt_of_le_of_ne _ hne
  apply le_of_not_gt
  intro hp
  exact hOut ⟨(Bracket.read_sound hs (b := (0,8,9)) (sg := true) (by decide +kernel)), hp, (Bracket.read_sound hs (b := (4,0,9)) (sg := true) (by decide +kernel))⟩

def holds4 : List SFact := (Bracket.fact (5,7,9) true) :: holds3

theorem infer4 (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) holds3) :
    SFact.Holds W (Bracket.fact (5,7,9) true) := by
  have hOut : ¬ InTriangle (W 9) (W 0) (W 7) (W 5) :=
    S.vertex_not_in_triangle 3 0 7 5 (by decide) (by decide) (by decide)
  have hne := S.domain.nonzero (a := 7) (b := 5) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply Bracket.fact_intro (7,5,9) false
  change sarea (W 7) (W 5) (W 9) < 0
  apply lt_of_le_of_ne _ hne
  apply le_of_not_gt
  intro hp
  exact hOut ⟨(Bracket.read_sound hs (b := (0,7,9)) (sg := true) (by decide +kernel)), hp, (Bracket.read_sound hs (b := (5,0,9)) (sg := true) (by decide +kernel))⟩

def holds5 : List SFact := (Bracket.fact (5,7,3) true) :: holds4

theorem infer5 (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) holds4) :
    SFact.Holds W (Bracket.fact (5,7,3) true) := by
  have hOut : ¬ InTriangle (W 3) (W 0) (W 7) (W 5) :=
    S.vertex_not_in_triangle 4 0 7 5 (by decide) (by decide) (by decide)
  have hne := S.domain.nonzero (a := 7) (b := 5) (c := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply Bracket.fact_intro (7,5,3) false
  change sarea (W 7) (W 5) (W 3) < 0
  apply lt_of_le_of_ne _ hne
  apply le_of_not_gt
  intro hp
  exact hOut ⟨(Bracket.read_sound hs (b := (0,7,3)) (sg := true) (by decide +kernel)), hp, (Bracket.read_sound hs (b := (5,0,3)) (sg := true) (by decide +kernel))⟩

def holds6 : List SFact := (Bracket.fact (8,0,2) true) :: holds5

theorem infer6 (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) holds5) :
    SFact.Holds W (Bracket.fact (8,0,2) true) := by
  have hOut : ¬ InTriangle (W 2) (W 0) (W 8) (W 5) :=
    S.vertex_not_in_triangle 2 0 8 5 (by decide) (by decide) (by decide)
  have hne := S.domain.nonzero (a := 0) (b := 8) (c := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply Bracket.fact_intro (0,8,2) false
  change sarea (W 0) (W 8) (W 2) < 0
  apply lt_of_le_of_ne _ hne
  apply le_of_not_gt
  intro hp
  exact hOut ⟨hp, (Bracket.read_sound hs (b := (8,5,2)) (sg := true) (by decide +kernel)), (Bracket.read_sound hs (b := (5,0,2)) (sg := true) (by decide +kernel))⟩

def holds7 : List SFact := (Bracket.fact (5,8,9) true) :: holds6

theorem infer7 (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) holds6) :
    SFact.Holds W (Bracket.fact (5,8,9) true) := by
  have hOut : ¬ InTriangle (W 9) (W 0) (W 8) (W 5) :=
    S.vertex_not_in_triangle 3 0 8 5 (by decide) (by decide) (by decide)
  have hne := S.domain.nonzero (a := 8) (b := 5) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply Bracket.fact_intro (8,5,9) false
  change sarea (W 8) (W 5) (W 9) < 0
  apply lt_of_le_of_ne _ hne
  apply le_of_not_gt
  intro hp
  exact hOut ⟨(Bracket.read_sound hs (b := (0,8,9)) (sg := true) (by decide +kernel)), hp, (Bracket.read_sound hs (b := (5,0,9)) (sg := true) (by decide +kernel))⟩

def holds8 : List SFact := (Bracket.fact (5,8,3) true) :: holds7

theorem infer8 (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) holds7) :
    SFact.Holds W (Bracket.fact (5,8,3) true) := by
  have hOut : ¬ InTriangle (W 3) (W 0) (W 8) (W 5) :=
    S.vertex_not_in_triangle 4 0 8 5 (by decide) (by decide) (by decide)
  have hne := S.domain.nonzero (a := 8) (b := 5) (c := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply Bracket.fact_intro (8,5,3) false
  change sarea (W 8) (W 5) (W 3) < 0
  apply lt_of_le_of_ne _ hne
  apply le_of_not_gt
  intro hp
  exact hOut ⟨(Bracket.read_sound hs (b := (0,8,3)) (sg := true) (by decide +kernel)), hp, (Bracket.read_sound hs (b := (5,0,3)) (sg := true) (by decide +kernel))⟩

def holds9 : List SFact := (Bracket.fact (7,1,4) false) :: holds8

theorem infer9 (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) holds8) :
    SFact.Holds W (Bracket.fact (7,1,4) false) := by
  have hOut : ¬ InTriangle (W 4) (W 1) (W 2) (W 7) :=
    S.vertex_not_in_triangle 5 1 2 7 (by decide) (by decide) (by decide)
  have hne := S.domain.nonzero (a := 7) (b := 1) (c := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply Bracket.fact_intro (7,1,4) false
  change sarea (W 7) (W 1) (W 4) < 0
  apply lt_of_le_of_ne _ hne
  apply le_of_not_gt
  intro hp
  exact hOut ⟨(Bracket.read_sound hs (b := (1,2,4)) (sg := true) (by decide +kernel)), (Bracket.read_sound hs (b := (2,7,4)) (sg := true) (by decide +kernel)), hp⟩

def holds10 : List SFact := (Bracket.fact (7,1,5) false) :: holds9

theorem infer10 (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) holds9) :
    SFact.Holds W (Bracket.fact (7,1,5) false) := by
  have hOut : ¬ InTriangle (W 5) (W 1) (W 2) (W 7) :=
    S.vertex_not_in_triangle 6 1 2 7 (by decide) (by decide) (by decide)
  have hne := S.domain.nonzero (a := 7) (b := 1) (c := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply Bracket.fact_intro (7,1,5) false
  change sarea (W 7) (W 1) (W 5) < 0
  apply lt_of_le_of_ne _ hne
  apply le_of_not_gt
  intro hp
  exact hOut ⟨(Bracket.read_sound hs (b := (1,2,5)) (sg := true) (by decide +kernel)), (Bracket.read_sound hs (b := (2,7,5)) (sg := true) (by decide +kernel)), hp⟩

def holds11 : List SFact := (Bracket.fact (8,1,5) false) :: holds10

theorem infer11 (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) holds10) :
    SFact.Holds W (Bracket.fact (8,1,5) false) := by
  have hOut : ¬ InTriangle (W 5) (W 1) (W 2) (W 8) :=
    S.vertex_not_in_triangle 6 1 2 8 (by decide) (by decide) (by decide)
  have hne := S.domain.nonzero (a := 8) (b := 1) (c := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply Bracket.fact_intro (8,1,5) false
  change sarea (W 8) (W 1) (W 5) < 0
  apply lt_of_le_of_ne _ hne
  apply le_of_not_gt
  intro hp
  exact hOut ⟨(Bracket.read_sound hs (b := (1,2,5)) (sg := true) (by decide +kernel)), (Bracket.read_sound hs (b := (2,8,5)) (sg := true) (by decide +kernel)), hp⟩

def holds12 : List SFact := (Bracket.fact (1,4,8) false) :: holds11

theorem infer12  (hs : AllHold (SFact.Holds W) holds11) :
    SFact.Holds W (Bracket.fact (1,4,8) false) := by
  exact Plucker.infer_sound hs (p := ⟨1,0,4,7,8⟩) (by decide +kernel)

def holds13 : List SFact := (Bracket.fact (2,4,8) false) :: holds12

theorem infer13  (hs : AllHold (SFact.Holds W) holds12) :
    SFact.Holds W (Bracket.fact (2,4,8) false) := by
  exact Plucker.infer_sound hs (p := ⟨2,0,4,7,8⟩) (by decide +kernel)

theorem signs_hold (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V')
    (ht0 : AllHold (SFact.Holds W) holds0) :
    AllHold (SFact.Holds W) facts := by
  have ht1 := add_fact (infer1 S ht0) ht0
  have ht2 := add_fact (infer2 S ht1) ht1
  have ht3 := add_fact (infer3 S ht2) ht2
  have ht4 := add_fact (infer4 S ht3) ht3
  have ht5 := add_fact (infer5 S ht4) ht4
  have ht6 := add_fact (infer6 S ht5) ht5
  have ht7 := add_fact (infer7 S ht6) ht6
  have ht8 := add_fact (infer8 S ht7) ht7
  have ht9 := add_fact (infer9 S ht8) ht8
  have ht10 := add_fact (infer10 S ht9) ht9
  have ht11 := add_fact (infer11 S ht10) ht10
  have ht12 := add_fact (infer12 ht11) ht11
  have ht13 := add_fact (infer13 ht12) ht12
  have hall : facts.all (holds13.contains) = true := by decide +kernel
  intro f hf
  exact ht13 f (List.contains_iff_mem.mp (List.all_eq_true.mp hall f hf))

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmmmppStage0.Signs
