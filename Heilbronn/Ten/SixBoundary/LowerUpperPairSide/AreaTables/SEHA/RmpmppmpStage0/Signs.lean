module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmppmpStage0
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.RegionFacts
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ArcCapacity
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.Extrema
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.InitialSigns

/-! The sign deductions for SE_HA/rmpmppmp-0 in the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmppmpStage0.Signs

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint signed_areaVars_index)
open OneCorner.Pentagon (triangleCost)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "V" => hull a h b c e f X
local notation "U" => (3 : Fin 7)
local notation "V'" => (6 : Fin 7)

def holds0 : List SFact := baseSigns ++ signsSEHA ++ [Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) true]

theorem add_fact {P : ℕ → Point} {tb : List SFact} {fact : SFact}
    (hf : SFact.Holds P fact) (ht : AllHold (SFact.Holds P) tb) :
    AllHold (SFact.Holds P) (fact::tb) := by
  intro f h
  rcases List.mem_cons.mp h with rfl | h
  · exact hf
  · exact ht f h


def holds1 : List SFact := (Bracket.fact (0,4,7) false) :: holds0

theorem infer1 (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V') (hs : AllHold (SFact.Holds W) holds0) :
    SFact.Holds W (Bracket.fact (0,4,7) false) := by
  exact S.region_deduction hc hs (Bracket.fact (0,4,7) false) (by decide +kernel)

def holds2 : List SFact := (Bracket.fact (1,3,8) true) :: holds1

theorem infer2 (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V') (hs : AllHold (SFact.Holds W) holds1) :
    SFact.Holds W (Bracket.fact (1,3,8) true) := by
  exact S.region_deduction hc hs (Bracket.fact (1,3,8) true) (by decide +kernel)

def holds3 : List SFact := (Bracket.fact (2,4,8) true) :: holds2

theorem infer3 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds2) :
    SFact.Holds W (Bracket.fact (2,4,8) true) := by
  apply box_sign S hbox (2,4,8) true [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (31317/500000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds4 : List SFact := (Bracket.fact (4,8,9) true) :: holds3

theorem infer4 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds3) :
    SFact.Holds W (Bracket.fact (4,8,9) true) := by
  apply box_sign S hbox (4,8,9) true [((-1),[10, 13]), ((1),[10]), ((1),[4, 13]), ((1),[11, 12]), ((-1),[4, 11]), ((-1),[12])] (10812143097/1000000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds5 : List SFact := (Bracket.fact (7,9,4) true) :: holds4

theorem infer5 (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) holds4) :
    SFact.Holds W (Bracket.fact (7,9,4) true) := by
  have hOut : ¬ InTriangle (W 4) (W 2) (W 9) (W 7) :=
    S.vertex_not_in_triangle 5 2 9 7 (by decide) (by decide) (by decide)
  have hne := S.domain.nonzero (a := 9) (b := 7) (c := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply Bracket.fact_intro (9,7,4) false
  change sarea (W 9) (W 7) (W 4) < 0
  apply lt_of_le_of_ne _ hne
  apply le_of_not_gt
  intro hp
  exact hOut ⟨(Bracket.read_sound hs (b := (2,9,4)) (sg := true) (by decide +kernel)), hp, (Bracket.read_sound hs (b := (7,2,4)) (sg := true) (by decide +kernel))⟩

def holds6 : List SFact := (Bracket.fact (4,1,8) false) :: holds5

theorem infer6 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds5) :
    SFact.Holds W (Bracket.fact (4,1,8) false) := by
  have hOut : ¬ InTriangle (W 8) (W 1) (W 3) (W 4) :=
    by
      intro hi
      have hp : ∀ j ∈ ([7, 8] : List ℕ), InsideTriangle (W j) (W 1) (W 3) (W 4) := by
        simp only [List.forall_mem_cons]
        exact ⟨Or.inl ⟨(Bracket.read_sound hs (b := (1,3,7)) (sg := true) (by decide +kernel)), (Bracket.read_sound hs (b := (3,4,7)) (sg := true) (by decide +kernel)), (Bracket.read_sound hs (b := (4,1,7)) (sg := true) (by decide +kernel))⟩, Or.inl hi, List.forall_mem_nil _⟩
      have hc := S.domain.triangle_cost (a := 1) (b := 3) (c := 4)
        (by decide) (by simp) (by decide) hp
      rw [abs_of_pos (inTri_pos hi)] at hc
      have hu := box_seed hbox hs (1,3,4) true false
          [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (346746978739/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
          (by
            norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
            all_goals ring)
          (by decide +kernel)
      simp [Endpoint.Holds] at hu
      rw [← signed_areaVars_index (1,3,4) true hs
        (by decide) (by decide +kernel)] at hu
      norm_num [triangleCost,OneCorner.Pentagon.σ,sgArea,Bracket.eval,pointAt,cloud,sarea] at hc hu
      linarith only [hc,hu]
  have hne := S.domain.nonzero (a := 4) (b := 1) (c := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply Bracket.fact_intro (4,1,8) false
  change sarea (W 4) (W 1) (W 8) < 0
  apply lt_of_le_of_ne _ hne
  apply le_of_not_gt
  intro hp
  exact hOut ⟨(Bracket.read_sound hs (b := (1,3,8)) (sg := true) (by decide +kernel)), (Bracket.read_sound hs (b := (3,4,8)) (sg := true) (by decide +kernel)), hp⟩

def holds7 : List SFact := (Bracket.fact (5,8,9) true) :: holds6

theorem infer7  (hs : AllHold (SFact.Holds W) holds6) :
    SFact.Holds W (Bracket.fact (5,8,9) true) := by
  exact Plucker.infer_sound hs (p := ⟨5,0,7,8,9⟩) (by decide +kernel)

theorem signs_hold (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V')
    (hbox : box.Holds (physical a h b c e f X)) (ht0 : AllHold (SFact.Holds W) holds0) :
    AllHold (SFact.Holds W) facts := by
  have ht1 := add_fact (infer1 S hc ht0) ht0
  have ht2 := add_fact (infer2 S hc ht1) ht1
  have ht3 := add_fact (infer3 S hbox ht2) ht2
  have ht4 := add_fact (infer4 S hbox ht3) ht3
  have ht5 := add_fact (infer5 S ht4) ht4
  have ht6 := add_fact (infer6 S hbox ht5) ht5
  have ht7 := add_fact (infer7 ht6) ht6
  have hall : facts.all (holds7.contains) = true := by decide +kernel
  intro f hf
  exact ht7 f (List.contains_iff_mem.mp (List.all_eq_true.mp hall f hf))

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmppmpStage0.Signs
