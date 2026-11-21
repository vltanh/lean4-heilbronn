module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RStage0
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.RegionFacts
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ArcCapacity
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.Extrema
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.InitialSigns

/-! The sign deductions for EF_HA/r-0 in the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RStage0.Signs

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint signed_areaVars_index)
open OneCorner.Pentagon (triangleCost)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "V" => hull a h b c e f X
local notation "U" => (4 : Fin 7)
local notation "V'" => (6 : Fin 7)

def holds0 : List SFact := baseSigns ++ signsEFHA ++ []

theorem add_fact {P : ℕ → Point} {tb : List SFact} {fact : SFact}
    (hf : SFact.Holds P fact) (ht : AllHold (SFact.Holds P) tb) :
    AllHold (SFact.Holds P) (fact::tb) := by
  intro f h
  rcases List.mem_cons.mp h with rfl | h
  · exact hf
  · exact ht f h


def holds1 : List SFact := (Bracket.fact (7,1,5) false) :: holds0

theorem infer1 (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) holds0) :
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

def holds2 : List SFact := (Bracket.fact (8,1,5) false) :: holds1

theorem infer2 (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) holds1) :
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

def holds3 : List SFact := (Bracket.fact (4,9,8) false) :: holds2

theorem infer3 (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V') (hs : AllHold (SFact.Holds W) holds2) :
    SFact.Holds W (Bracket.fact (4,9,8) false) := by
  have hOut : ¬ InTriangle (W 8) (W 9) (W 3) (W 4) :=
    S.farther_not_inside hc true (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide) (by decide) (by decide)
      (S.small_triangle_ceiling (by decide))
  have hne := S.domain.nonzero (a := 4) (b := 9) (c := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply Bracket.fact_intro (4,9,8) false
  change sarea (W 4) (W 9) (W 8) < 0
  apply lt_of_le_of_ne _ hne
  apply le_of_not_gt
  intro hp
  exact hOut ⟨(Bracket.read_sound hs (b := (9,3,8)) (sg := true) (by decide +kernel)), (Bracket.read_sound hs (b := (3,4,8)) (sg := true) (by decide +kernel)), hp⟩

def holds4 : List SFact := (Bracket.fact (5,3,8) false) :: holds3

theorem infer4 (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V') (hs : AllHold (SFact.Holds W) holds3) :
    SFact.Holds W (Bracket.fact (5,3,8) false) := by
  have hOut : ¬ InTriangle (W 8) (W 3) (W 4) (W 5) :=
    S.farther_not_inside hc true (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide) (by decide) (by decide)
      (S.small_triangle_ceiling (by decide))
  have hne := S.domain.nonzero (a := 5) (b := 3) (c := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply Bracket.fact_intro (5,3,8) false
  change sarea (W 5) (W 3) (W 8) < 0
  apply lt_of_le_of_ne _ hne
  apply le_of_not_gt
  intro hp
  exact hOut ⟨(Bracket.read_sound hs (b := (3,4,8)) (sg := true) (by decide +kernel)), (Bracket.read_sound hs (b := (4,5,8)) (sg := true) (by decide +kernel)), hp⟩

theorem signs_hold (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V')
    (ht0 : AllHold (SFact.Holds W) holds0) :
    AllHold (SFact.Holds W) facts := by
  have ht1 := add_fact (infer1 S ht0) ht0
  have ht2 := add_fact (infer2 S ht1) ht1
  have ht3 := add_fact (infer3 S hc ht2) ht2
  have ht4 := add_fact (infer4 S hc ht3) ht3
  have hall : facts.all (holds4.contains) = true := by decide +kernel
  intro f hf
  exact ht4 f (List.contains_iff_mem.mp (List.all_eq_true.mp hall f hf))

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RStage0.Signs
