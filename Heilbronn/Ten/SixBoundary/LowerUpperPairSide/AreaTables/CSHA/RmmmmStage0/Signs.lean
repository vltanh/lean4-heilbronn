module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmmmmStage0
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.RegionFacts
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ArcCapacity
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.Extrema
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.InitialSigns

/-! The sign deductions for CS_HA/rmmmm-0 in the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmmmmStage0.Signs

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint signed_areaVars_index)
open OneCorner.Pentagon (triangleCost)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "V" => hull a h b c e f X
local notation "U" => (2 : Fin 7)
local notation "V'" => (6 : Fin 7)

def holds0 : List SFact := baseSigns ++ signsCSHA ++ [Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false, Bracket.fact (1,3,8) false]

theorem add_fact {P : ℕ → Point} {tb : List SFact} {fact : SFact}
    (hf : SFact.Holds P fact) (ht : AllHold (SFact.Holds P) tb) :
    AllHold (SFact.Holds P) (fact::tb) := by
  intro f h
  rcases List.mem_cons.mp h with rfl | h
  · exact hf
  · exact ht f h


def holds1 : List SFact := (Bracket.fact (4,7,0) false) :: holds0

theorem infer1 (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) holds0) :
    SFact.Holds W (Bracket.fact (4,7,0) false) := by
  have hOut : ¬ InTriangle (W 0) (W 3) (W 4) (W 7) :=
    S.vertex_not_in_triangle 0 3 4 7 (by decide) (by decide) (by decide)
  have hne := S.domain.nonzero (a := 4) (b := 7) (c := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply Bracket.fact_intro (4,7,0) false
  change sarea (W 4) (W 7) (W 0) < 0
  apply lt_of_le_of_ne _ hne
  apply le_of_not_gt
  intro hp
  exact hOut ⟨(Bracket.read_sound hs (b := (3,4,0)) (sg := true) (by decide +kernel)), hp, (Bracket.read_sound hs (b := (7,3,0)) (sg := true) (by decide +kernel))⟩

def holds2 : List SFact := (Bracket.fact (4,7,1) false) :: holds1

theorem infer2 (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) holds1) :
    SFact.Holds W (Bracket.fact (4,7,1) false) := by
  have hOut : ¬ InTriangle (W 1) (W 3) (W 4) (W 7) :=
    S.vertex_not_in_triangle 1 3 4 7 (by decide) (by decide) (by decide)
  have hne := S.domain.nonzero (a := 4) (b := 7) (c := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply Bracket.fact_intro (4,7,1) false
  change sarea (W 4) (W 7) (W 1) < 0
  apply lt_of_le_of_ne _ hne
  apply le_of_not_gt
  intro hp
  exact hOut ⟨(Bracket.read_sound hs (b := (3,4,1)) (sg := true) (by decide +kernel)), hp, (Bracket.read_sound hs (b := (7,3,1)) (sg := true) (by decide +kernel))⟩

def holds3 : List SFact := (Bracket.fact (4,8,0) false) :: holds2

theorem infer3 (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) holds2) :
    SFact.Holds W (Bracket.fact (4,8,0) false) := by
  have hOut : ¬ InTriangle (W 0) (W 3) (W 4) (W 8) :=
    S.vertex_not_in_triangle 0 3 4 8 (by decide) (by decide) (by decide)
  have hne := S.domain.nonzero (a := 4) (b := 8) (c := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply Bracket.fact_intro (4,8,0) false
  change sarea (W 4) (W 8) (W 0) < 0
  apply lt_of_le_of_ne _ hne
  apply le_of_not_gt
  intro hp
  exact hOut ⟨(Bracket.read_sound hs (b := (3,4,0)) (sg := true) (by decide +kernel)), hp, (Bracket.read_sound hs (b := (8,3,0)) (sg := true) (by decide +kernel))⟩

def holds4 : List SFact := (Bracket.fact (4,8,1) false) :: holds3

theorem infer4 (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) holds3) :
    SFact.Holds W (Bracket.fact (4,8,1) false) := by
  have hOut : ¬ InTriangle (W 1) (W 3) (W 4) (W 8) :=
    S.vertex_not_in_triangle 1 3 4 8 (by decide) (by decide) (by decide)
  have hne := S.domain.nonzero (a := 4) (b := 8) (c := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply Bracket.fact_intro (4,8,1) false
  change sarea (W 4) (W 8) (W 1) < 0
  apply lt_of_le_of_ne _ hne
  apply le_of_not_gt
  intro hp
  exact hOut ⟨(Bracket.read_sound hs (b := (3,4,1)) (sg := true) (by decide +kernel)), hp, (Bracket.read_sound hs (b := (8,3,1)) (sg := true) (by decide +kernel))⟩

theorem signs_hold (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V')
    (ht0 : AllHold (SFact.Holds W) holds0) :
    AllHold (SFact.Holds W) facts := by
  have ht1 := add_fact (infer1 S ht0) ht0
  have ht2 := add_fact (infer2 S ht1) ht1
  have ht3 := add_fact (infer3 S ht2) ht2
  have ht4 := add_fact (infer4 S ht3) ht3
  have hall : facts.all (holds4.contains) = true := by decide +kernel
  intro f hf
  exact ht4 f (List.contains_iff_mem.mp (List.all_eq_true.mp hall f hf))

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmmmmStage0.Signs
