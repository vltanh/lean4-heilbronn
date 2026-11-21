module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmmmStage0
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.RegionFacts
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ArcCapacity
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.Extrema
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.InitialSigns

/-! The sign deductions for CS_EF/rmpmmm-0 in the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmmmStage0.Signs

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint signed_areaVars_index)
open OneCorner.Pentagon (triangleCost)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "V" => hull a h b c e f X
local notation "U" => (2 : Fin 7)
local notation "V'" => (4 : Fin 7)

def holds0 : List SFact := baseSigns ++ signsCSEF ++ [Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false]

theorem add_fact {P : ℕ → Point} {tb : List SFact} {fact : SFact}
    (hf : SFact.Holds P fact) (ht : AllHold (SFact.Holds P) tb) :
    AllHold (SFact.Holds P) (fact::tb) := by
  intro f h
  rcases List.mem_cons.mp h with rfl | h
  · exact hf
  · exact ht f h


def holds1 : List SFact := (Bracket.fact (1,7,9) false) :: holds0

theorem infer1 (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) holds0) :
    SFact.Holds W (Bracket.fact (1,7,9) false) := by
  have hOut : ¬ InTriangle (W 9) (W 0) (W 1) (W 7) :=
    S.vertex_not_in_triangle 3 0 1 7 (by decide) (by decide) (by decide)
  have hne := S.domain.nonzero (a := 1) (b := 7) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply Bracket.fact_intro (1,7,9) false
  change sarea (W 1) (W 7) (W 9) < 0
  apply lt_of_le_of_ne _ hne
  apply le_of_not_gt
  intro hp
  exact hOut ⟨(Bracket.read_sound hs (b := (0,1,9)) (sg := true) (by decide +kernel)), hp, (Bracket.read_sound hs (b := (7,0,9)) (sg := true) (by decide +kernel))⟩

def holds2 : List SFact := (Bracket.fact (1,8,3) false) :: holds1

theorem infer2 (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) holds1) :
    SFact.Holds W (Bracket.fact (1,8,3) false) := by
  have hOut : ¬ InTriangle (W 3) (W 0) (W 1) (W 8) :=
    S.vertex_not_in_triangle 4 0 1 8 (by decide) (by decide) (by decide)
  have hne := S.domain.nonzero (a := 1) (b := 8) (c := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply Bracket.fact_intro (1,8,3) false
  change sarea (W 1) (W 8) (W 3) < 0
  apply lt_of_le_of_ne _ hne
  apply le_of_not_gt
  intro hp
  exact hOut ⟨(Bracket.read_sound hs (b := (0,1,3)) (sg := true) (by decide +kernel)), hp, (Bracket.read_sound hs (b := (8,0,3)) (sg := true) (by decide +kernel))⟩

def holds3 : List SFact := (Bracket.fact (5,7,3) true) :: holds2

theorem infer3 (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) holds2) :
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

def holds4 : List SFact := (Bracket.fact (8,9,0) false) :: holds3

theorem infer4 (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) holds3) :
    SFact.Holds W (Bracket.fact (8,9,0) false) := by
  have hOut : ¬ InTriangle (W 0) (W 3) (W 8) (W 9) :=
    S.vertex_not_in_triangle 0 3 8 9 (by decide) (by decide) (by decide)
  have hne := S.domain.nonzero (a := 8) (b := 9) (c := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply Bracket.fact_intro (8,9,0) false
  change sarea (W 8) (W 9) (W 0) < 0
  apply lt_of_le_of_ne _ hne
  apply le_of_not_gt
  intro hp
  exact hOut ⟨(Bracket.read_sound hs (b := (3,8,0)) (sg := true) (by decide +kernel)), hp, (Bracket.read_sound hs (b := (9,3,0)) (sg := true) (by decide +kernel))⟩

def holds5 : List SFact := (Bracket.fact (8,9,1) false) :: holds4

theorem infer5 (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) holds4) :
    SFact.Holds W (Bracket.fact (8,9,1) false) := by
  have hOut : ¬ InTriangle (W 1) (W 3) (W 8) (W 9) :=
    S.vertex_not_in_triangle 1 3 8 9 (by decide) (by decide) (by decide)
  have hne := S.domain.nonzero (a := 8) (b := 9) (c := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply Bracket.fact_intro (8,9,1) false
  change sarea (W 8) (W 9) (W 1) < 0
  apply lt_of_le_of_ne _ hne
  apply le_of_not_gt
  intro hp
  exact hOut ⟨(Bracket.read_sound hs (b := (3,8,1)) (sg := true) (by decide +kernel)), hp, (Bracket.read_sound hs (b := (9,3,1)) (sg := true) (by decide +kernel))⟩

def holds6 : List SFact := (Bracket.fact (8,9,5) false) :: holds5

theorem infer6 (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) holds5) :
    SFact.Holds W (Bracket.fact (8,9,5) false) := by
  have hOut : ¬ InTriangle (W 5) (W 3) (W 8) (W 9) :=
    S.vertex_not_in_triangle 6 3 8 9 (by decide) (by decide) (by decide)
  have hne := S.domain.nonzero (a := 8) (b := 9) (c := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply Bracket.fact_intro (8,9,5) false
  change sarea (W 8) (W 9) (W 5) < 0
  apply lt_of_le_of_ne _ hne
  apply le_of_not_gt
  intro hp
  exact hOut ⟨(Bracket.read_sound hs (b := (3,8,5)) (sg := true) (by decide +kernel)), hp, (Bracket.read_sound hs (b := (9,3,5)) (sg := true) (by decide +kernel))⟩

theorem signs_hold (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V')
    (ht0 : AllHold (SFact.Holds W) holds0) :
    AllHold (SFact.Holds W) facts := by
  have ht1 := add_fact (infer1 S ht0) ht0
  have ht2 := add_fact (infer2 S ht1) ht1
  have ht3 := add_fact (infer3 S ht2) ht2
  have ht4 := add_fact (infer4 S ht3) ht3
  have ht5 := add_fact (infer5 S ht4) ht4
  have ht6 := add_fact (infer6 S ht5) ht5
  have hall : facts.all (holds6.contains) = true := by decide +kernel
  intro f hf
  exact ht6 f (List.contains_iff_mem.mp (List.all_eq_true.mp hall f hf))

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmmmStage0.Signs
