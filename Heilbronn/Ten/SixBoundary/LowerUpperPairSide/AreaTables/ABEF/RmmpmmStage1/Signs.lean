module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmmpmmStage1
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.RegionFacts
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ArcCapacity
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.Extrema
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.InitialSigns

/-! The sign deductions for AB_EF/rmmpmm-1 in the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmmpmmStage1.Signs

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

def holds0 : List SFact := baseSigns ++ signsABEF ++ [Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (0,7,9) false]

theorem add_fact {P : ℕ → Point} {tb : List SFact} {fact : SFact}
    (hf : SFact.Holds P fact) (ht : AllHold (SFact.Holds P) tb) :
    AllHold (SFact.Holds P) (fact::tb) := by
  intro f h
  rcases List.mem_cons.mp h with rfl | h
  · exact hf
  · exact ht f h


def holds1 : List SFact := (Bracket.fact (0,2,7) true) :: holds0

theorem infer1 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds0) :
    SFact.Holds W (Bracket.fact (0,2,7) true) := by
  apply box_sign S hbox (0,2,7) true [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (65958719/25000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds2 : List SFact := (Bracket.fact (0,2,8) true) :: holds1

theorem infer2 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds1) :
    SFact.Holds W (Bracket.fact (0,2,8) true) := by
  apply box_sign S hbox (0,2,8) true [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (-310413243081/1000000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds3 : List SFact := (Bracket.fact (0,8,9) false) :: holds2

theorem infer3 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds2) :
    SFact.Holds W (Bracket.fact (0,8,9) false) := by
  apply box_sign S hbox (0,8,9) false [((1),[10, 13]), ((-1),[0, 10]), ((-1),[11, 12]), ((1),[0, 12])] (-19337369187/100000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds4 : List SFact := (Bracket.fact (1,4,8) false) :: holds3

theorem infer4 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds3) :
    SFact.Holds W (Bracket.fact (1,4,8) false) := by
  apply box_sign S hbox (1,4,8) false [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1])] (-1178188709/50000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds5 : List SFact := (Bracket.fact (1,5,7) false) :: holds4

theorem infer5 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds4) :
    SFact.Holds W (Bracket.fact (1,5,7) false) := by
  apply box_sign S hbox (1,5,7) false [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (-19896538301/125000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds6 : List SFact := (Bracket.fact (1,5,8) false) :: holds5

theorem infer6 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds5) :
    SFact.Holds W (Bracket.fact (1,5,8) false) := by
  apply box_sign S hbox (1,5,8) false [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (-388306127497/1000000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds7 : List SFact := (Bracket.fact (3,5,7) true) :: holds6

theorem infer7 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds6) :
    SFact.Holds W (Bracket.fact (3,5,7) true) := by
  apply box_sign S hbox (3,5,7) true [((1),[9]), ((1),[5, 8]), ((-1),[5]), ((-1),[3, 8])] (-338459/1000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds8 : List SFact := (Bracket.fact (3,5,8) true) :: holds7

theorem infer8 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds7) :
    SFact.Holds W (Bracket.fact (3,5,8) true) := by
  apply box_sign S hbox (3,5,8) true [((1),[11]), ((1),[5, 10]), ((-1),[5]), ((-1),[3, 10])] (-46873/500000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds9 : List SFact := (Bracket.fact (4,7,9) true) :: holds8

theorem infer9 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds8) :
    SFact.Holds W (Bracket.fact (4,7,9) true) := by
  apply box_sign S hbox (4,7,9) true [((-1),[8, 13]), ((1),[8]), ((1),[4, 13]), ((1),[9, 12]), ((-1),[4, 9]), ((-1),[12])] (-17880124449/200000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds10 : List SFact := (Bracket.fact (5,7,9) true) :: holds9

theorem infer10 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds9) :
    SFact.Holds W (Bracket.fact (5,7,9) true) := by
  apply box_sign S hbox (5,7,9) true [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (18010802089/250000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds11 : List SFact := (Bracket.fact (5,8,9) false) :: holds10

theorem infer11 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds10) :
    SFact.Holds W (Bracket.fact (5,8,9) false) := by
  apply box_sign S hbox (5,8,9) false [((1),[10, 13]), ((-1),[5, 10]), ((-1),[11, 12]), ((1),[5, 12])] (-9182546887/100000000000)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def holds12 : List SFact := (Bracket.fact (4,9,8) true) :: holds11

theorem infer12 (S : Setting a h b c e f X) (hbox : box.Holds (physical a h b c e f X)) (hs : AllHold (SFact.Holds W) holds11) :
    SFact.Holds W (Bracket.fact (4,9,8) true) := by
  have hOut : ¬ InTriangle (W 8) (W 0) (W 9) (W 4) :=
    by
      intro hi
      have hp : ∀ j ∈ ([7, 8] : List ℕ), InsideTriangle (W j) (W 0) (W 9) (W 4) := by
        simp only [List.forall_mem_cons]
        exact ⟨Or.inl ⟨(Bracket.read_sound hs (b := (0,9,7)) (sg := true) (by decide +kernel)), (Bracket.read_sound hs (b := (9,4,7)) (sg := true) (by decide +kernel)), (Bracket.read_sound hs (b := (4,0,7)) (sg := true) (by decide +kernel))⟩, Or.inl hi, List.forall_mem_nil _⟩
      have hc := S.domain.triangle_cost (a := 0) (b := 9) (c := 4)
        (by decide) (by simp) (by decide) hp
      rw [abs_of_pos (inTri_pos hi)] at hc
      have hu := box_seed hbox hs (0,4,9) false false
          [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (679906331657/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
          (by
            norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
            all_goals ring)
          (by decide +kernel)
      simp [Endpoint.Holds] at hu
      rw [← signed_areaVars_index (0,4,9) false hs
        (by decide) (by decide +kernel)] at hu
      norm_num [triangleCost,OneCorner.Pentagon.σ,sgArea,Bracket.eval,pointAt,cloud,sarea] at hc hu
      linarith only [hc,hu]
  have hne := S.domain.nonzero (a := 9) (b := 4) (c := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply Bracket.fact_intro (9,4,8) false
  change sarea (W 9) (W 4) (W 8) < 0
  apply lt_of_le_of_ne _ hne
  apply le_of_not_gt
  intro hp
  exact hOut ⟨(Bracket.read_sound hs (b := (0,9,8)) (sg := true) (by decide +kernel)), hp, (Bracket.read_sound hs (b := (4,0,8)) (sg := true) (by decide +kernel))⟩

theorem signs_hold (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) U V')
    (hbox : box.Holds (physical a h b c e f X)) (ht0 : AllHold (SFact.Holds W) holds0) :
    AllHold (SFact.Holds W) facts := by
  have ht1 := add_fact (infer1 S hbox ht0) ht0
  have ht2 := add_fact (infer2 S hbox ht1) ht1
  have ht3 := add_fact (infer3 S hbox ht2) ht2
  have ht4 := add_fact (infer4 S hbox ht3) ht3
  have ht5 := add_fact (infer5 S hbox ht4) ht4
  have ht6 := add_fact (infer6 S hbox ht5) ht5
  have ht7 := add_fact (infer7 S hbox ht6) ht6
  have ht8 := add_fact (infer8 S hbox ht7) ht7
  have ht9 := add_fact (infer9 S hbox ht8) ht8
  have ht10 := add_fact (infer10 S hbox ht9) ht9
  have ht11 := add_fact (infer11 S hbox ht10) ht10
  have ht12 := add_fact (infer12 S hbox ht11) ht11
  have hall : facts.all (holds12.contains) = true := by decide +kernel
  intro f hf
  exact ht12 f (List.contains_iff_mem.mp (List.all_eq_true.mp hall f hf))

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmmpmmStage1.Signs
