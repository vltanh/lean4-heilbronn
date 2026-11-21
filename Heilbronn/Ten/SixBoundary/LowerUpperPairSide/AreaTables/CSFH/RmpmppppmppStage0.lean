module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmppppmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmppppmppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(721/1000)), ((21139/200000),(589857/1000000)), ((54087/125000),(881577/1000000)), ((83193/200000),(907/1000)), ((54087/125000),(881577/1000000)), ((417877/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((290493/1000000),(788577/1000000)), ((119863/1000000),(304341/500000)), ((21133/200000),(145027/250000)), ((323531/1000000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(654497/1000000))]

def facts : List SFact :=
  [Bracket.fact (0,1,2) true, Bracket.fact (0,1,9) true, Bracket.fact (0,1,3) true,
   Bracket.fact (0,1,4) true, Bracket.fact (0,1,5) true, Bracket.fact (0,2,9) true,
   Bracket.fact (0,2,3) true, Bracket.fact (0,2,4) true, Bracket.fact (0,2,5) true,
   Bracket.fact (0,3,9) false, Bracket.fact (0,4,9) false, Bracket.fact (0,5,9) false,
   Bracket.fact (0,3,4) true, Bracket.fact (0,3,5) true, Bracket.fact (0,4,5) true,
   Bracket.fact (1,2,9) true, Bracket.fact (1,2,3) true, Bracket.fact (1,2,4) true,
   Bracket.fact (1,2,5) true, Bracket.fact (1,3,9) false, Bracket.fact (1,4,9) false,
   Bracket.fact (1,5,9) false, Bracket.fact (1,3,4) true, Bracket.fact (1,3,5) true,
   Bracket.fact (1,4,5) true, Bracket.fact (2,3,9) false, Bracket.fact (2,4,9) false,
   Bracket.fact (2,5,9) false, Bracket.fact (2,3,4) true, Bracket.fact (2,3,5) true,
   Bracket.fact (2,4,5) true, Bracket.fact (3,4,9) true, Bracket.fact (3,5,9) true,
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,7) true,
   Bracket.fact (1,2,7) true, Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true,
   Bracket.fact (3,4,7) true, Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false,
   Bracket.fact (2,5,7) false, Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true,
   Bracket.fact (1,2,8) true, Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true,
   Bracket.fact (3,4,8) true, Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false,
   Bracket.fact (2,5,8) false, Bracket.fact (2,3,8) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) true,
   Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (2,4,8) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(106312779239/125000000000)⟩, ⟨areaIndex (2,4,9),false,(70913/125000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(119969909/125000000)⟩, ⟨areaIndex (2,3,4),false,(70913/125000)⟩, ⟨areaIndex (1,5,9),false,(192696412083/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(47000928063/62500000000)⟩, ⟨areaIndex (0,2,9),false,(86528052239/125000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(442486661/500000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (106312779239/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (70913/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (119969909/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (70913/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (192696412083/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (47000928063/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (86528052239/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (442486661/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,5,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (2,5,9) 8

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,2,3,4,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,5,7,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨5,1,2,7,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨5,1,7,8,9⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 0 2 4 5 7 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 0 4 2 5 7 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 7 2 3 5 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 0 8 2 3 5 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 1 3 2 5 7 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 1 5 2 7 8 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 1 7 2 3 5 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 2 8 1 5 7 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 2 9 1 3 5 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 5 7 0 2 4 8

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 5 9 1 2 3 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 5 9 1 3 4 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,1,3,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,2,7,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (0,3,4,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (1,3,4,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (2,3,7,8)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (2,7,8,9)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (4,5,7,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def terms38 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation44 : Relation := .fan (0,2,9) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (0,3,4) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (2,3,8) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (2,8,9) 7

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (5,7,9) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨3,2,4,8,9⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨8,0,2,3,9⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨8,0,2,4,9⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 0 4 2 3 5 9

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 0 8 2 3 4 5

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 0 8 2 3 4 9

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 0 9 2 4 7 8

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 2 7 0 4 8 9

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 2 7 3 4 5 9

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 3 4 0 2 7 9

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 4 8 2 3 5 9

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 5 8 2 3 4 9

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 5 9 0 2 3 4

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 7 8 0 2 5 9

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 7 8 3 4 5 9

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (0,2,4,7)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (0,2,7,8)

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (0,3,5,8)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (0,4,7,8)

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (0,4,7,9)

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .affine (0,4,8,9)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (2,3,5,9)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (2,4,7,8)

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (3,4,5,9)

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .affine (3,5,7,8)

def clause78 : Clause := [(relation78.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   clause38_holds S hbox hs,
   clause39_holds S hbox hs,
   clause40_holds S hbox hs,
   clause41_holds S hbox hs,
   clause42_holds S hs,
   clause43_holds S hs,
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 56, 32],⟨areaIndex (0,4,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[13, 52, 32],⟨areaIndex (0,2,8),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[14, 57, 53],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 2,[5, 35, 33],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[4, 34, 30],⟨areaIndex (5,7,9),false,(664503/1000000)⟩⟩, .regular ⟨.polynomial 4,[5, 34, 20],⟨areaIndex (2,8,9),false,(664503/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[65, 57, 64, 59, 16],⟨areaIndex (0,2,8),true,(15041/125000)⟩⟩, .regular ⟨.polynomial 6,[69, 35, 64, 50, 18],⟨areaIndex (1,2,5),true,(105733/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[66, 35, 1, 40, 5],⟨areaIndex (0,2,7),true,(108877/1000000)⟩⟩, .regular ⟨.polynomial 8,[46, 37, 43, 42, 12],⟨areaIndex (2,4,9),true,(152879/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[39, 36, 38, 37, 4],⟨areaIndex (2,5,7),true,(110143/1000000)⟩⟩, .regular ⟨.polynomial 10,[47, 35, 45, 36, 15],⟨areaIndex (3,5,9),true,(25803/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(25803/200000)⟩, ⟨areaIndex (2,5,7),true,(110143/1000000)⟩, ⟨areaIndex (2,4,9),true,(152879/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(108877/1000000)⟩, ⟨areaIndex (1,2,5),true,(105733/1000000)⟩, ⟨areaIndex (0,2,8),true,(15041/125000)⟩,
   ⟨areaIndex (2,8,9),false,(664503/1000000)⟩, ⟨areaIndex (5,7,9),false,(664503/1000000)⟩, ⟨areaIndex (4,5,7),false,(695577/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (0,2,8),false,(509577/1000000)⟩, ⟨areaIndex (0,4,7),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[70, 36, 66, 2, 20],⟨areaIndex (2,3,4),true,(121793/1000000)⟩⟩, .regular ⟨.polynomial 12,[65, 44, 64, 46, 25],⟨areaIndex (4,5,8),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 13,[75, 42, 62, 6, 19],⟨areaIndex (0,2,5),true,(19521/200000)⟩⟩, .regular ⟨.polynomial 14,[7, 31, 53, 4, 15],⟨areaIndex (1,5,7),true,(1557/12500)⟩⟩,
   .regular ⟨.polynomial 15,[0, 31, 54, 33, 11],⟨areaIndex (1,5,8),true,(358/3125)⟩⟩, .regular ⟨.polynomial 16,[50, 5, 45, 42, 20],⟨areaIndex (4,5,9),true,(80269/500000)⟩⟩,
   .regular ⟨.polynomial 17,[71, 49, 69, 53, 16],⟨areaIndex (3,4,8),true,(101837/1000000)⟩⟩, .regular ⟨.polynomial 18,[53, 1, 47, 43, 20],⟨areaIndex (3,5,9),true,(140087/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[37, 78, 38, 5, 6, 11, 16],⟨areaIndex (0,2,8),true,(24381/200000)⟩⟩, .regular ⟨.polynomial 20,[10, 72, 38, 79, 48, 73, 20],⟨areaIndex (2,5,8),true,(119949/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[58, 69, 2, 13, 56, 72, 22],⟨areaIndex (0,3,7),true,(103989/1000000)⟩⟩, .regular ⟨.polynomial 22,[3, 2, 51, 76, 57, 72, 26],⟨areaIndex (0,8,9),true,(94053/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(94053/1000000)⟩, ⟨areaIndex (0,3,7),true,(103989/1000000)⟩, ⟨areaIndex (2,5,8),true,(119949/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(24381/200000)⟩, ⟨areaIndex (3,5,9),true,(140087/1000000)⟩, ⟨areaIndex (3,4,8),true,(101837/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(80269/500000)⟩, ⟨areaIndex (1,5,8),true,(358/3125)⟩, ⟨areaIndex (1,5,7),true,(1557/12500)⟩,
   ⟨areaIndex (0,2,5),true,(19521/200000)⟩, ⟨areaIndex (4,5,8),true,(25661/250000)⟩, ⟨areaIndex (2,3,4),true,(121793/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[13, 64, 40, 70, 52, 65, 30],⟨areaIndex (2,7,9),true,(25433/250000)⟩⟩, .regular ⟨.polynomial 24,[52, 63, 39, 17, 0, 8, 19],⟨areaIndex (1,5,7),true,(16183/125000)⟩⟩,
   .regular ⟨.polynomial 25,[6, 71, 54, 67, 60, 0, 29],⟨areaIndex (1,7,9),true,(93367/1000000)⟩⟩, .regular ⟨.polynomial 26,[43, 71, 0, 5, 65, 54, 21],⟨areaIndex (1,5,7),true,(153029/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[51, 71, 0, 62, 69, 56, 34],⟨areaIndex (2,7,9),true,(661/6250)⟩⟩, .regular ⟨.polynomial 28,[87, 46, 60, 79, 80, 18, 25],⟨areaIndex (0,2,8),true,(72409/500000)⟩⟩,
   .regular ⟨.polynomial 29,[76, 46, 71, 58, 75, 10, 35],⟨areaIndex (2,3,7),true,(1343/12500)⟩⟩, .regular ⟨.polynomial 30,[73, 47, 70, 11, 72, 13, 36],⟨areaIndex (3,4,7),true,(109809/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[92, 9, 73],⟨areaIndex (0,1,3),true,(289989/1000000)⟩⟩, .regular ⟨.polynomial 32,[24, 80, 4],⟨areaIndex (0,2,9),true,(307637/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[87, 85, 15],⟨areaIndex (0,3,4),true,(287837/1000000)⟩⟩, .regular ⟨.polynomial 34,[76, 74, 3],⟨areaIndex (1,3,4),true,(295809/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(295809/1000000)⟩, ⟨areaIndex (0,3,4),true,(287837/1000000)⟩, ⟨areaIndex (0,2,9),true,(307637/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(289989/1000000)⟩, ⟨areaIndex (3,4,7),true,(109809/1000000)⟩, ⟨areaIndex (2,3,7),true,(1343/12500)⟩,
   ⟨areaIndex (0,2,8),true,(72409/500000)⟩, ⟨areaIndex (2,7,9),true,(661/6250)⟩, ⟨areaIndex (1,5,7),true,(153029/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93367/1000000)⟩, ⟨areaIndex (1,5,7),true,(16183/125000)⟩, ⟨areaIndex (2,7,9),true,(25433/250000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[5, 63, 57],⟨areaIndex (2,3,8),true,(917/3125)⟩⟩, .regular ⟨.polynomial 36,[64, 8, 51],⟨areaIndex (2,8,9),true,(3647/12500)⟩⟩,
   .regular ⟨.polynomial 37,[24, 56, 55],⟨areaIndex (4,5,7),true,(72161/250000)⟩⟩, .regular ⟨.polynomial 38,[4],⟨areaIndex (0,1,3),false,(712163/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[7],⟨areaIndex (0,3,4),false,(710011/1000000)⟩⟩, .regular ⟨.polynomial 39,[5],⟨areaIndex (0,1,4),false,(704191/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[75],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 40,[33],⟨areaIndex (2,4,5),false,(847121/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[26],⟨areaIndex (2,5,9),false,(419731/500000)⟩⟩, .regular ⟨.polynomial 41,[73],⟨areaIndex (4,5,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 42,[71],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 42,[83],⟨areaIndex (3,4,5),false,(153/500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (4,5,9),false,(153/500)⟩,
   ⟨areaIndex (2,5,9),false,(419731/500000)⟩, ⟨areaIndex (2,4,5),false,(847121/1000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩,
   ⟨areaIndex (0,1,4),false,(704191/1000000)⟩, ⟨areaIndex (0,3,4),false,(710011/1000000)⟩, ⟨areaIndex (0,1,3),false,(712163/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(72161/250000)⟩, ⟨areaIndex (2,8,9),true,(3647/12500)⟩, ⟨areaIndex (2,3,8),true,(917/3125)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 43,[81],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[9, 90, 26, 109, 15, 92, 83],⟨areaIndex (2,7,9),true,(121029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[62, 81, 101, 20, 61, 7],⟨areaIndex (2,8,9),false,(111151/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[63, 82, 102, 21, 16, 38],⟨areaIndex (3,4,8),true,(51971/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[63, 2, 99, 43, 105, 15, 71],⟨areaIndex (3,7,8),true,(119929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, true⟩,[12, 1, 104, 106, 66, 4],⟨areaIndex (2,3,8),false,(34661/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[63, 76, 103, 107, 101, 74, 70],⟨areaIndex (7,8,9),true,(112653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[62, 70, 31, 104, 20, 80, 79],⟨areaIndex (3,4,8),true,(113587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[62, 79, 28, 97, 99, 90, 84],⟨areaIndex (2,7,9),true,(149447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[10, 79, 35, 20, 14, 81, 11],⟨areaIndex (4,8,9),false,(126617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[4, 5, 85, 27, 94, 36],⟨areaIndex (2,5,7),true,(22339/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[15, 20, 0, 91, 12, 84],⟨areaIndex (3,5,7),false,(337787/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(337787/500000)⟩, ⟨areaIndex (2,5,7),true,(22339/200000)⟩, ⟨areaIndex (4,8,9),false,(126617/500000)⟩,
   ⟨areaIndex (2,7,9),true,(149447/1000000)⟩, ⟨areaIndex (3,4,8),true,(113587/1000000)⟩, ⟨areaIndex (7,8,9),true,(112653/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(34661/50000)⟩, ⟨areaIndex (3,7,8),true,(119929/1000000)⟩, ⟨areaIndex (3,4,8),true,(51971/500000)⟩,
   ⟨areaIndex (2,8,9),false,(111151/200000)⟩, ⟨areaIndex (2,7,9),true,(121029/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[16, 46, 38, 91, 16],⟨areaIndex (2,4,8),false,(39033/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[17, 47, 39, 92, 12, 13],⟨areaIndex (3,4,8),false,(16417/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[1, 80, 89, 94, 120, 32],⟨areaIndex (0,2,7),true,(12491/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[2, 81, 90, 95, 96, 41],⟨areaIndex (2,5,7),true,(121207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[3, 82, 91, 96, 15, 2],⟨areaIndex (3,4,7),false,(253981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,5, true⟩,[20, 81, 8, 1, 21, 19],⟨areaIndex (4,5,7),false,(30909/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,5,9, false⟩,[21, 82, 9, 2, 21],⟨areaIndex (5,7,9),false,(71101/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[22, 82, 29, 45, 20, 101],⟨areaIndex (2,3,8),false,(66363/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[23, 83, 30, 46, 104, 48],⟨areaIndex (3,5,8),true,(96901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,3, true⟩,[18, 14, 12, 96, 1, 103],⟨areaIndex (2,3,7),false,(402497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[19, 15, 13, 97, 48, 98],⟨areaIndex (2,5,7),true,(148389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, false⟩,[20, 16, 14, 98, 28, 13],⟨areaIndex (4,7,9),false,(48121/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(48121/200000)⟩, ⟨areaIndex (2,5,7),true,(148389/1000000)⟩, ⟨areaIndex (2,3,7),false,(402497/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(96901/1000000)⟩, ⟨areaIndex (2,3,8),false,(66363/100000)⟩, ⟨areaIndex (5,7,9),false,(71101/125000)⟩,
   ⟨areaIndex (4,5,7),false,(30909/50000)⟩, ⟨areaIndex (3,4,7),false,(253981/1000000)⟩, ⟨areaIndex (2,5,7),true,(121207/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(12491/100000)⟩, ⟨areaIndex (3,4,8),false,(16417/62500)⟩, ⟨areaIndex (2,4,8),false,(39033/62500)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,4,9, false⟩,[12, 89, 19, 3, 96, 26, 0],⟨areaIndex (4,8,9),false,(120847/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[7, 90, 91, 59, 25, 8],⟨areaIndex (3,4,8),false,(3927/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,3, true⟩,[7, 19, 89, 91, 27, 4, 108],⟨areaIndex (2,3,8),false,(132203/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[8, 20, 90, 92, 4, 103],⟨areaIndex (2,5,8),true,(13773/100000)⟩⟩,
   .regular ⟨.polynomial 44,[13, 123, 19],⟨areaIndex (0,2,9),true,(367357/1000000)⟩⟩, .regular ⟨.polynomial 44,[88, 124, 20],⟨areaIndex (0,2,7),false,(224889/500000)⟩⟩,
   .regular ⟨.polynomial 45,[131, 129, 22],⟨areaIndex (0,3,4),true,(299587/1000000)⟩⟩, .regular ⟨.polynomial 46,[48, 106, 26],⟨areaIndex (2,3,8),true,(320369/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[35, 9, 23],⟨areaIndex (5,7,9),false,(270813/500000)⟩⟩, .regular ⟨.polynomial 47,[108, 24, 26],⟨areaIndex (2,8,9),true,(3551/10000)⟩⟩,
   .regular ⟨.polynomial 48,[99, 97, 27],⟨areaIndex (5,7,9),true,(298653/1000000)⟩⟩, .regular ⟨.polynomial 49,[145, 135, 144, 141, 41],⟨areaIndex (0,2,5),true,(1624/15625)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(1624/15625)⟩, ⟨areaIndex (5,7,9),true,(298653/1000000)⟩, ⟨areaIndex (2,8,9),true,(3551/10000)⟩,
   ⟨areaIndex (5,7,9),false,(270813/500000)⟩, ⟨areaIndex (2,3,8),true,(320369/1000000)⟩, ⟨areaIndex (0,3,4),true,(299587/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(224889/500000)⟩, ⟨areaIndex (0,2,9),true,(367357/1000000)⟩, ⟨areaIndex (2,5,8),true,(13773/100000)⟩,
   ⟨areaIndex (2,3,8),false,(132203/200000)⟩, ⟨areaIndex (3,4,8),false,(3927/15625)⟩, ⟨areaIndex (4,8,9),false,(120847/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 8,[71, 112, 118, 117, 37],⟨areaIndex (2,4,9),true,(3287/20000)⟩⟩, .regular ⟨.polynomial 9,[9, 28, 113, 112, 34],⟨areaIndex (2,5,7),true,(15317/100000)⟩⟩,
   .regular ⟨.polynomial 10,[122, 110, 120, 111, 37],⟨areaIndex (3,5,9),true,(119593/500000)⟩⟩, .regular ⟨.polynomial 50,[7, 111, 121, 31, 38],⟨areaIndex (3,8,9),true,(8243/62500)⟩⟩,
   .regular ⟨.polynomial 11,[146, 112, 9, 3, 39],⟨areaIndex (0,4,9),true,(371827/1000000)⟩⟩, .regular ⟨.polynomial 51,[122, 113, 4, 114, 43],⟨areaIndex (2,3,4),true,(260871/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[123, 114, 5, 115, 41],⟨areaIndex (4,5,9),true,(260871/1000000)⟩⟩, .regular ⟨.polynomial 16,[124, 4, 119, 116, 45],⟨areaIndex (2,3,5),true,(753389/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[45, 46, 120, 117, 125],⟨areaIndex (3,5,9),false,(306917/1000000)⟩⟩, .regular ⟨.polynomial 16,[46, 47, 126, 6, 121],⟨areaIndex (3,4,5),false,(160731/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[127, 109, 18, 3, 49],⟨areaIndex (4,5,8),true,(23937/200000)⟩⟩, .regular ⟨.polynomial 53,[9, 110, 123, 112, 14],⟨areaIndex (2,5,8),true,(145463/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(145463/1000000)⟩, ⟨areaIndex (4,5,8),true,(23937/200000)⟩, ⟨areaIndex (3,4,5),false,(160731/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(306917/1000000)⟩, ⟨areaIndex (2,3,5),true,(753389/1000000)⟩, ⟨areaIndex (4,5,9),true,(260871/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(260871/1000000)⟩, ⟨areaIndex (0,4,9),true,(371827/1000000)⟩, ⟨areaIndex (3,8,9),true,(8243/62500)⟩,
   ⟨areaIndex (3,5,9),true,(119593/500000)⟩, ⟨areaIndex (2,5,7),true,(15317/100000)⟩, ⟨areaIndex (2,4,9),true,(3287/20000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 17,[149, 127, 147, 16, 22],⟨areaIndex (0,2,8),true,(221787/1000000)⟩⟩, .regular ⟨.polynomial 54,[0, 9, 150, 15, 22],⟨areaIndex (0,8,9),true,(94211/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[149, 16, 0, 129, 25],⟨areaIndex (0,2,8),true,(245389/1000000)⟩⟩, .regular ⟨.polynomial 56,[22, 123, 10, 133, 56],⟨areaIndex (0,3,9),true,(224653/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[134, 9, 128, 124, 7],⟨areaIndex (2,4,9),true,(144669/500000)⟩⟩, .regular ⟨.polynomial 18,[135, 10, 129, 125, 58],⟨areaIndex (3,5,9),true,(58041/200000)⟩⟩,
   .regular ⟨.polynomial 18,[59, 9, 130, 126, 11],⟨areaIndex (2,3,9),false,(112603/1000000)⟩⟩, .regular ⟨.polynomial 18,[60, 10, 137, 12, 127],⟨areaIndex (2,5,9),false,(149797/200000)⟩⟩,
   .regular ⟨.polynomial 18,[61, 11, 138, 13, 132],⟨areaIndex (3,4,9),false,(100369/1000000)⟩⟩, .regular ⟨.polynomial 57,[3, 163, 133, 26, 139, 157, 58],⟨areaIndex (0,4,9),true,(460821/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[139, 159, 14, 157, 12, 104, 57],⟨areaIndex (0,5,8),true,(172229/1000000)⟩⟩, .regular ⟨.polynomial 59,[131, 8, 6, 160, 141, 158, 58],⟨areaIndex (0,8,9),true,(190779/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(190779/1000000)⟩, ⟨areaIndex (0,5,8),true,(172229/1000000)⟩, ⟨areaIndex (0,4,9),true,(460821/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(100369/1000000)⟩, ⟨areaIndex (2,5,9),false,(149797/200000)⟩, ⟨areaIndex (2,3,9),false,(112603/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(58041/200000)⟩, ⟨areaIndex (2,4,9),true,(144669/500000)⟩, ⟨areaIndex (0,3,9),true,(224653/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(245389/1000000)⟩, ⟨areaIndex (0,8,9),true,(94211/1000000)⟩, ⟨areaIndex (0,2,8),true,(221787/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 60,[140, 0, 135, 2, 139, 155, 119],⟨areaIndex (4,7,8),true,(5001/40000)⟩⟩, .regular ⟨.polynomial 61,[160, 52, 1, 141, 3, 136, 36],⟨areaIndex (0,2,7),true,(30823/100000)⟩⟩,
   .regular ⟨.polynomial 61,[37, 32, 161, 53, 2, 142, 4],⟨areaIndex (2,7,8),false,(4181/25000)⟩⟩, .regular ⟨.polynomial 62,[136, 54, 9, 143, 135, 25, 65],⟨areaIndex (2,3,7),true,(180171/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[2, 136, 55, 33, 159, 22, 47],⟨areaIndex (0,2,9),true,(384669/1000000)⟩⟩, .regular ⟨.polynomial 64,[11, 144, 141, 57, 147, 18, 66],⟨areaIndex (4,8,9),true,(188453/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[24, 129, 138, 18, 148, 19, 71],⟨areaIndex (3,5,8),true,(39967/250000)⟩⟩, .regular ⟨.polynomial 66,[36, 143, 173, 13, 128, 69, 66],⟨areaIndex (0,5,9),true,(452659/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[32, 61, 0, 143, 3, 133, 12],⟨areaIndex (0,7,8),true,(59801/500000)⟩⟩, .regular ⟨.polynomial 68,[142, 62, 15, 8, 141, 134, 71],⟨areaIndex (3,7,8),true,(181073/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[130, 8, 150],⟨areaIndex (0,4,7),false,(480347/1000000)⟩⟩, .regular ⟨.polynomial 70,[9, 2, 8],⟨areaIndex (0,2,8),true,(16287/62500)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(16287/62500)⟩, ⟨areaIndex (0,4,7),false,(480347/1000000)⟩, ⟨areaIndex (3,7,8),true,(181073/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(59801/500000)⟩, ⟨areaIndex (0,5,9),true,(452659/1000000)⟩, ⟨areaIndex (3,5,8),true,(39967/250000)⟩,
   ⟨areaIndex (4,8,9),true,(188453/1000000)⟩, ⟨areaIndex (0,2,9),true,(384669/1000000)⟩, ⟨areaIndex (2,3,7),true,(180171/1000000)⟩,
   ⟨areaIndex (2,7,8),false,(4181/25000)⟩, ⟨areaIndex (0,2,7),true,(30823/100000)⟩, ⟨areaIndex (4,7,8),true,(5001/40000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 71,[173, 13, 5],⟨areaIndex (0,3,5),true,(425097/1000000)⟩⟩, .regular ⟨.polynomial 72,[172, 4, 12],⟨areaIndex (0,4,7),true,(337627/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[3, 169, 50],⟨areaIndex (0,4,9),false,(39247/62500)⟩⟩, .regular ⟨.polynomial 74,[174, 15, 9],⟨areaIndex (0,4,9),true,(59029/125000)⟩⟩,
   .regular ⟨.polynomial 75,[21, 152, 22],⟨areaIndex (2,3,5),true,(435801/500000)⟩⟩, .regular ⟨.polynomial 35,[13, 152, 7],⟨areaIndex (2,3,8),true,(113561/250000)⟩⟩,
   .regular ⟨.polynomial 76,[158, 153, 17],⟨areaIndex (2,4,8),true,(12441/40000)⟩⟩, .regular ⟨.polynomial 77,[22, 25, 81],⟨areaIndex (3,4,5),false,(29041/250000)⟩⟩,
   .regular ⟨.polynomial 78,[13, 10, 145],⟨areaIndex (3,5,7),true,(433941/1000000)⟩⟩, .regular ⟨.polynomial 40,[28],⟨areaIndex (2,4,5),false,(355331/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[142, 162, 8, 20, 30, 164, 154],⟨areaIndex (3,7,9),true,(13361/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,5, false⟩,[143, 4, 182, 11, 10, 6, 3],⟨areaIndex (3,5,8),true,(178997/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(178997/1000000)⟩, ⟨areaIndex (3,7,9),true,(13361/125000)⟩, ⟨areaIndex (2,4,5),false,(355331/500000)⟩,
   ⟨areaIndex (3,5,7),true,(433941/1000000)⟩, ⟨areaIndex (3,4,5),false,(29041/250000)⟩, ⟨areaIndex (2,4,8),true,(12441/40000)⟩,
   ⟨areaIndex (2,3,8),true,(113561/250000)⟩, ⟨areaIndex (2,3,5),true,(435801/500000)⟩, ⟨areaIndex (0,4,9),true,(59029/125000)⟩,
   ⟨areaIndex (0,4,9),false,(39247/62500)⟩, ⟨areaIndex (0,4,7),true,(337627/1000000)⟩, ⟨areaIndex (0,3,5),true,(425097/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[144, 5, 183, 12, 8, 31],⟨areaIndex (4,8,9),true,(24641/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[142, 1, 26, 186, 180, 2, 50],⟨areaIndex (7,8,9),true,(14681/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,3, true⟩,[11, 1, 26, 185, 147, 85, 168],⟨areaIndex (2,3,8),false,(564237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[12, 2, 27, 186, 146, 92],⟨areaIndex (2,8,9),false,(472367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[89, 7, 50, 24, 169, 161],⟨areaIndex (4,5,7),true,(347739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[90, 5, 41, 11, 170, 162],⟨areaIndex (4,5,8),true,(37969/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[3, 20, 165, 26, 13, 42],⟨areaIndex (2,5,7),true,(19011/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[9, 2, 0, 171, 38, 167],⟨areaIndex (2,7,9),true,(8411/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[10, 2, 44, 13, 10],⟨areaIndex (2,5,8),false,(247761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,8, false⟩,[5, 7, 1, 168, 0, 156],⟨areaIndex (5,7,8),false,(92439/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (5,7,8),false,(92439/1000000)⟩, ⟨areaIndex (2,5,8),false,(247761/1000000)⟩, ⟨areaIndex (2,7,9),true,(8411/50000)⟩,
   ⟨areaIndex (2,5,7),true,(19011/100000)⟩, ⟨areaIndex (4,5,8),true,(37969/250000)⟩, ⟨areaIndex (4,5,7),true,(347739/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(472367/1000000)⟩, ⟨areaIndex (2,3,8),false,(564237/1000000)⟩, ⟨areaIndex (7,8,9),true,(14681/125000)⟩,
   ⟨areaIndex (4,8,9),true,(24641/125000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  have hb6 := replayFast_sound hs hx hr hb5 steps5_checked
  have hb7 := replayFast_sound hs hx hr hb6 steps6_checked
  have hb8 := replayFast_sound hs hx hr hb7 steps7_checked
  have hb9 := replayFast_sound hs hx hr hb8 steps8_checked
  have hb10 := replayFast_sound hs hx hr hb9 steps9_checked
  have hb11 := replayFast_sound hs hx hr hb10 steps10_checked
  have hb12 := replayFast_sound hs hx hr hb11 steps11_checked
  exact false_of_endpoints (l := 159) (u := 0)
    (index := areaIndex (5,7,8)) (low := (93/1000))
    (high := (92439/1000000)) hb12
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmppppmppStage0
