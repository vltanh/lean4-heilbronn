module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmmpmmStage1
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.RegionFacts
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ArcCapacity
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.Extrema
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.InitialSigns

/-! The sign deductions for BC_FH/rmmpmm-1 in the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmmpmmStage1.Signs

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint signed_areaVars_index)
open OneCorner.Pentagon (triangleCost)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "V" => hull a h b c e f X
local notation "U" => (1 : Fin 7)
local notation "V'" => (5 : Fin 7)

def holds0 : List SFact := baseSigns ++ signsBCFH ++ [Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false]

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

def holds2 : List SFact := (Bracket.fact (1,7,9) false) :: holds1

theorem infer2 (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V') (hs : AllHold (SFact.Holds W) holds1) :
    SFact.Holds W (Bracket.fact (1,7,9) false) := by
  exact S.region_deduction hc hs (Bracket.fact (1,7,9) false) (by decide +kernel)

def holds3 : List SFact := (Bracket.fact (0,4,8) false) :: holds2

theorem infer3 (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V') (hs : AllHold (SFact.Holds W) holds2) :
    SFact.Holds W (Bracket.fact (0,4,8) false) := by
  exact S.region_deduction hc hs (Bracket.fact (0,4,8) false) (by decide +kernel)

def holds4 : List SFact := (Bracket.fact (1,8,9) false) :: holds3

theorem infer4 (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V') (hs : AllHold (SFact.Holds W) holds3) :
    SFact.Holds W (Bracket.fact (1,8,9) false) := by
  exact S.region_deduction hc hs (Bracket.fact (1,8,9) false) (by decide +kernel)

def holds5 : List SFact := (Bracket.fact (1,3,8) true) :: holds4

theorem infer5 (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V') (hs : AllHold (SFact.Holds W) holds4) :
    SFact.Holds W (Bracket.fact (1,3,8) true) := by
  exact S.region_deduction hc hs (Bracket.fact (1,3,8) true) (by decide +kernel)

def holds6 : List SFact := (Bracket.fact (0,8,9) false) :: holds5

theorem infer6 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds5) :
    SFact.Holds W (Bracket.fact (0,8,9) false) := by
  apply box_sign S hbox (0,8,9) false [((1),[10, 13]), ((-1),[0, 10]), ((-1),[11, 12]), ((1),[0, 12])] (-12253061679/100000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds7 : List SFact := (Bracket.fact (1,4,8) true) :: holds6

theorem infer7 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds6) :
    SFact.Holds W (Bracket.fact (1,4,8) true) := by
  apply box_sign S hbox (1,4,8) true [((-1),[4, 11]), ((1),[1, 11]), ((1),[10]), ((-1),[1])] (487080031/10000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds8 : List SFact := (Bracket.fact (3,5,7) true) :: holds7

theorem infer8 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds7) :
    SFact.Holds W (Bracket.fact (3,5,7) true) := by
  apply box_sign S hbox (3,5,7) true [((1),[9]), ((1),[5, 8]), ((-1),[5]), ((-1),[3, 8])] (-339197/1000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds9 : List SFact := (Bracket.fact (3,5,8) true) :: holds8

theorem infer9 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds8) :
    SFact.Holds W (Bracket.fact (3,5,8) true) := by
  apply box_sign S hbox (3,5,8) true [((1),[11]), ((1),[5, 10]), ((-1),[5]), ((-1),[3, 10])] (-9947/100000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds10 : List SFact := (Bracket.fact (5,8,9) false) :: holds9

theorem infer10 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds9) :
    SFact.Holds W (Bracket.fact (5,8,9) false) := by
  apply box_sign S hbox (5,8,9) false [((1),[10, 13]), ((-1),[5, 10]), ((-1),[11, 12]), ((1),[5, 12])] (8328759897/500000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds11 : List SFact := (Bracket.fact (5,9,7) false) :: holds10

theorem infer11 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds10) :
    SFact.Holds W (Bracket.fact (5,9,7) false) := by
  have hOut : ¬ InTriangle (W 7) (W 4) (W 5) (W 9) :=
    by
      intro hi
      have hp : ∀ j ∈ ([8, 7] : List ℕ), InsideTriangle (W j) (W 4) (W 5) (W 9) := by
        simp only [List.forall_mem_cons]
        exact ⟨Or.inl ⟨(Bracket.read_sound hs (b := (4,5,8)) (sg := true) (by decide +kernel)), (Bracket.read_sound hs (b := (5,9,8)) (sg := true) (by decide +kernel)), (Bracket.read_sound hs (b := (9,4,8)) (sg := true) (by decide +kernel))⟩, Or.inl hi, List.forall_mem_nil _⟩
      have hc := S.domain.triangle_cost (a := 4) (b := 5) (c := 9)
        (by decide) (by simp) (by decide) hp
      rw [abs_of_pos (inTri_pos hi)] at hc
      have hu := box_seed hbox hs (4,5,9) true false
          [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (692155645949/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
          (by
            norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
            all_goals ring)
          (by decide +kernel)
      simp [Endpoint.Holds] at hu
      rw [← signed_areaVars_index (4,5,9) true hs
        (by decide) (by decide +kernel)] at hu
      norm_num [triangleCost,OneCorner.Pentagon.σ,sgArea,Bracket.eval,pointAt,cloud,sarea] at hc hu
      linarith only [hc,hu]
  have hne := S.domain.nonzero (a := 5) (b := 9) (c := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply Bracket.fact_intro (5,9,7) false
  change sarea (W 5) (W 9) (W 7) < 0
  apply lt_of_le_of_ne _ hne
  apply le_of_not_gt
  intro hp
  exact hOut ⟨(Bracket.read_sound hs (b := (4,5,7)) (sg := true) (by decide +kernel)), hp, (Bracket.read_sound hs (b := (9,4,7)) (sg := true) (by decide +kernel))⟩

theorem signs_hold (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V')
    (hbox : box.Holds (physical a h b c e f X)) (ht0 : AllHold (SFact.Holds W) holds0) :
    AllHold (SFact.Holds W) facts := by
  have ht1 := add_fact (infer1 S hc ht0) ht0
  have ht2 := add_fact (infer2 S hc ht1) ht1
  have ht3 := add_fact (infer3 S hc ht2) ht2
  have ht4 := add_fact (infer4 S hc ht3) ht3
  have ht5 := add_fact (infer5 S hc ht4) ht4
  have ht6 := add_fact (infer6 S hbox ht5) ht5
  have ht7 := add_fact (infer7 S hbox ht6) ht6
  have ht8 := add_fact (infer8 S hbox ht7) ht7
  have ht9 := add_fact (infer9 S hbox ht8) ht8
  have ht10 := add_fact (infer10 S hbox ht9) ht9
  have ht11 := add_fact (infer11 S hbox ht10) ht10
  have hall : facts.all (holds11.contains) = true := by decide +kernel
  intro f hf
  exact ht11 f (List.contains_iff_mem.mp (List.all_eq_true.mp hall f hf))

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmmpmmStage1.Signs
