module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmppppmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmppppmpmStage0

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
   Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false, Bracket.fact (2,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(106312779239/125000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(119969909/125000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(47000928063/62500000000)⟩,
   ⟨areaIndex (0,2,9),false,(86528052239/125000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(442486661/500000000)⟩,
   ⟨areaIndex (0,1,9),false,(142794193083/200000000000)⟩, ⟨areaIndex (0,1,3),false,(415356701/500000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (142794193083/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (415356701/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (2,4,5) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,2,3,4,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 4 2 5 8 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 7 2 3 5 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 3 2 5 7 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 8 1 3 5 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 3 9 2 4 5 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 4 8 2 3 5 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 5 7 0 2 4 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 5 8 0 2 3 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 7 9 0 1 3 5

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 7 9 0 2 3 4

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,1,3,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,2,7,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,3,4,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,5,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (3,5,8,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (4,5,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (4,5,8,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def terms28 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .fan (0,2,9) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,3,4) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,4,7) 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (1,3,4) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (1,3,8) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (2,3,8) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,5,9) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (2,8,9) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (3,5,9) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (4,5,7) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 0 4 2 3 5 9

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 1 3 0 4 7 9

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 1 3 0 5 7 9

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 1 7 2 3 5 9

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 2 7 0 3 4 8

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 5 8 1 3 4 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 5 9 2 3 7 8

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 5 9 2 4 7 8

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 7 8 1 2 3 5

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .affine (0,1,4,8)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (0,1,7,9)

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (0,2,4,8)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (0,4,7,8)

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (1,5,7,9)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (2,3,7,8)

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (2,4,7,8)

def clause73 : Clause := [(relation73.index facts false).getD []]

def terms74 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause74 : Clause := [(terms74.index facts).getD []]

theorem clause74_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause74).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms74 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms74,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation75 : Relation := .fan (0,1,4) 8

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .fan (4,5,9) 8

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .plucker ⟨9,0,2,3,5⟩

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .six 0 7 2 3 4 9

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .six 5 9 0 2 4 8

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .six 5 9 1 2 7 8

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .affine (0,2,4,9)

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨0,1,3,5,9⟩

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨7,1,3,4,9⟩

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .six 0 9 1 3 4 7

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .six 2 7 3 4 8 9

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .six 3 8 0 1 5 9

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .six 5 9 3 4 7 8

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .affine (0,2,3,4)

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .affine (0,3,7,9)

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .affine (1,3,5,7)

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .affine (1,4,7,9)

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .fan (0,2,3) 7

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .fan (1,3,5) 7

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .plucker ⟨7,0,1,3,9⟩

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .plucker ⟨7,0,1,4,9⟩

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .plucker ⟨7,0,2,4,8⟩

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .plucker ⟨7,1,2,4,9⟩

def clause104 : Clause := [(relation104.index facts false).getD []]

def relation105 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .plucker ⟨7,2,4,5,8⟩

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .plucker ⟨8,0,4,5,7⟩

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .plucker ⟨8,2,4,5,9⟩

def clause109 : Clause := [(relation109.index facts false).getD []]

def relation110 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause110 : Clause := [(relation110.index facts false).getD []]

def relation111 : Relation := .six 0 7 1 3 5 9

def clause111 : Clause := [(relation111.index facts false).getD []]

def relation112 : Relation := .six 0 8 3 4 7 9

def clause112 : Clause := [(relation112.index facts false).getD []]

def relation113 : Relation := .six 1 7 2 3 4 9

def clause113 : Clause := [(relation113.index facts false).getD []]

def relation114 : Relation := .six 2 4 3 5 8 9

def clause114 : Clause := [(relation114.index facts true).getD []]

def relation115 : Relation := .six 2 7 0 4 5 8

def clause115 : Clause := [(relation115.index facts false).getD []]

def relation116 : Relation := .six 2 7 0 4 8 9

def clause116 : Clause := [(relation116.index facts false).getD []]

def relation117 : Relation := .six 5 8 0 4 7 9

def clause117 : Clause := [(relation117.index facts false).getD []]

def relation118 : Relation := .six 5 9 2 3 4 8

def clause118 : Clause := [(relation118.index facts false).getD []]

def relation119 : Relation := .affine (1,3,5,8)

def clause119 : Clause := [(relation119.index facts true).getD []]

def relation120 : Relation := .affine (1,3,7,8)

def clause120 : Clause := [(relation120.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   clause28_holds S hbox hs,
   clause29_holds S hbox hs,
   clause30_holds S hbox hs,
   clause31_holds S hbox hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   clause74_holds S hs,
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 50, 27],⟨areaIndex (0,2,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 0,[8, 58, 51],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 38, 19],⟨areaIndex (1,3,8),false,(804171/1000000)⟩⟩, .regular ⟨.polynomial 2,[5, 28, 20],⟨areaIndex (2,3,8),false,(2418/3125)⟩⟩,
   .regular ⟨.polynomial 3,[5, 32, 30],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 4,[6, 32, 19],⟨areaIndex (2,5,8),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[66, 56, 65, 59, 11],⟨areaIndex (0,2,8),true,(15041/125000)⟩⟩, .regular ⟨.polynomial 6,[71, 36, 65, 52, 14],⟨areaIndex (1,2,5),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 7,[67, 31, 1, 36, 6],⟨areaIndex (0,2,7),true,(108877/1000000)⟩⟩, .regular ⟨.polynomial 8,[61, 36, 59, 38, 16],⟨areaIndex (4,5,8),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 9,[72, 42, 64, 2, 13],⟨areaIndex (0,2,5),true,(11763/125000)⟩⟩, .regular ⟨.polynomial 10,[64, 38, 61, 42, 10],⟨areaIndex (3,4,8),true,(101837/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(101837/1000000)⟩, ⟨areaIndex (0,2,5),true,(11763/125000)⟩, ⟨areaIndex (4,5,8),true,(25661/250000)⟩,
   ⟨areaIndex (0,2,7),true,(108877/1000000)⟩, ⟨areaIndex (1,2,5),true,(25661/250000)⟩, ⟨areaIndex (0,2,8),true,(15041/125000)⟩,
   ⟨areaIndex (2,5,8),false,(509577/1000000)⟩, ⟨areaIndex (4,5,7),false,(695577/1000000)⟩, ⟨areaIndex (2,3,8),false,(2418/3125)⟩,
   ⟨areaIndex (1,3,8),false,(804171/1000000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (0,2,8),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[23, 71, 33, 64, 36, 62, 16],⟨areaIndex (2,5,8),true,(132293/1000000)⟩⟩, .regular ⟨.polynomial 12,[45, 60, 29, 4, 43, 62, 13],⟨areaIndex (0,3,7),true,(30443/250000)⟩⟩,
   .regular ⟨.polynomial 13,[26, 60, 37, 54, 1, 53, 11],⟨areaIndex (2,5,7),true,(106313/1000000)⟩⟩, .regular ⟨.polynomial 14,[55, 38, 33, 58, 54, 2, 11],⟨areaIndex (1,5,7),true,(132847/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 46, 3, 35, 43, 32, 17],⟨areaIndex (3,8,9),true,(113081/1000000)⟩⟩, .regular ⟨.polynomial 16,[33, 44, 41, 5, 47, 7, 19],⟨areaIndex (4,8,9),true,(60327/500000)⟩⟩,
   .regular ⟨.polynomial 17,[77, 30, 45, 67, 68, 3, 13],⟨areaIndex (0,2,8),true,(72153/500000)⟩⟩, .regular ⟨.polynomial 18,[79, 30, 49, 67, 75, 36, 13],⟨areaIndex (0,3,9),true,(11881/100000)⟩⟩,
   .regular ⟨.polynomial 19,[60, 67, 74, 54, 82, 35, 30],⟨areaIndex (5,7,9),true,(5967/50000)⟩⟩, .regular ⟨.polynomial 20,[54, 68, 76, 43, 80, 36, 29],⟨areaIndex (4,7,9),true,(22939/200000)⟩⟩,
   .regular ⟨.polynomial 21,[83, 8, 61],⟨areaIndex (0,1,3),true,(76943/250000)⟩⟩, .regular ⟨.polynomial 22,[14, 70, 45],⟨areaIndex (0,2,9),true,(294877/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(294877/1000000)⟩, ⟨areaIndex (0,1,3),true,(76943/250000)⟩, ⟨areaIndex (4,7,9),true,(22939/200000)⟩,
   ⟨areaIndex (5,7,9),true,(5967/50000)⟩, ⟨areaIndex (0,3,9),true,(11881/100000)⟩, ⟨areaIndex (0,2,8),true,(72153/500000)⟩,
   ⟨areaIndex (4,8,9),true,(60327/500000)⟩, ⟨areaIndex (3,8,9),true,(113081/1000000)⟩, ⟨areaIndex (1,5,7),true,(132847/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(106313/1000000)⟩, ⟨areaIndex (0,3,7),true,(30443/250000)⟩, ⟨areaIndex (2,5,8),true,(132293/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[77, 74, 12],⟨areaIndex (0,3,4),true,(287837/1000000)⟩⟩, .regular ⟨.polynomial 24,[10, 47, 4],⟨areaIndex (2,5,9),true,(318653/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[43, 9, 37],⟨areaIndex (3,5,9),true,(299081/1000000)⟩⟩, .regular ⟨.polynomial 26,[17, 40, 39],⟨areaIndex (4,5,7),true,(72161/250000)⟩⟩,
   .regular ⟨.polynomial 27,[18, 10, 39],⟨areaIndex (4,5,9),true,(158149/500000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (0,1,3),false,(712163/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[7],⟨areaIndex (0,3,4),false,(173057/250000)⟩⟩, .regular ⟨.polynomial 29,[72],⟨areaIndex (0,1,4),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 29,[95],⟨areaIndex (1,3,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 30,[62],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 31,[5],⟨areaIndex (2,5,9),false,(341851/500000)⟩⟩, .regular ⟨.polynomial 31,[9],⟨areaIndex (4,5,9),false,(681347/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(681347/1000000)⟩, ⟨areaIndex (2,5,9),false,(341851/500000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩,
   ⟨areaIndex (1,3,4),false,(721/1000)⟩, ⟨areaIndex (0,1,4),false,(721/1000)⟩, ⟨areaIndex (0,3,4),false,(173057/250000)⟩,
   ⟨areaIndex (0,1,3),false,(712163/1000000)⟩, ⟨areaIndex (4,5,9),true,(158149/500000)⟩, ⟨areaIndex (4,5,7),true,(72161/250000)⟩,
   ⟨areaIndex (3,5,9),true,(299081/1000000)⟩, ⟨areaIndex (2,5,9),true,(318653/1000000)⟩, ⟨areaIndex (0,3,4),true,(287837/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 32,[56],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 32,[69],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 33,[67],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[9, 78, 25, 100, 15, 81, 69],⟨areaIndex (2,7,9),true,(59681/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[49, 74, 87, 101, 15, 81, 59],⟨areaIndex (3,4,7),true,(71303/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[48, 69, 92, 32, 21, 71, 60],⟨areaIndex (3,7,9),true,(47861/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[49, 69, 92, 23, 17, 75],⟨areaIndex (3,4,8),true,(51793/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[49, 3, 90, 34, 97, 75, 16],⟨areaIndex (3,5,7),true,(337913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[50, 4, 91, 35, 97, 75, 27],⟨areaIndex (3,7,8),true,(121147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[51, 5, 92, 36, 93, 32, 56],⟨areaIndex (5,7,8),true,(49139/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[15, 3, 96, 99, 16, 13],⟨areaIndex (1,3,8),false,(622813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, true⟩,[16, 4, 97, 100, 54, 80],⟨areaIndex (2,4,8),false,(62879/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(62879/100000)⟩, ⟨areaIndex (1,3,8),false,(622813/1000000)⟩, ⟨areaIndex (5,7,8),true,(49139/500000)⟩,
   ⟨areaIndex (3,7,8),true,(121147/1000000)⟩, ⟨areaIndex (3,5,7),true,(337913/1000000)⟩, ⟨areaIndex (3,4,8),true,(51793/500000)⟩,
   ⟨areaIndex (3,7,9),true,(47861/500000)⟩, ⟨areaIndex (3,4,7),true,(71303/500000)⟩, ⟨areaIndex (2,7,9),true,(59681/500000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[17, 5, 98, 101, 95, 6, 26],⟨areaIndex (7,8,9),true,(2407/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[52, 5, 33, 88, 95, 81],⟨areaIndex (2,3,7),true,(2423/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[3, 5, 85, 89, 112, 104, 98],⟨areaIndex (0,5,7),true,(120773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 6, 86, 90, 93, 81, 72],⟨areaIndex (2,7,9),true,(120773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[15, 69, 39, 83, 15],⟨areaIndex (2,3,8),false,(681707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[0, 8, 76, 3, 85, 40],⟨areaIndex (2,5,7),true,(22697/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[55, 26, 0, 82, 84, 73, 27],⟨areaIndex (3,7,9),true,(5737/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[56, 27, 1, 83, 56],⟨areaIndex (4,5,7),false,(168773/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[57, 46, 43, 83, 17, 18],⟨areaIndex (3,4,8),false,(260081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[58, 47, 44, 84, 87, 76, 30],⟨areaIndex (3,8,9),true,(7911/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[10, 71, 81, 86, 117, 39],⟨areaIndex (0,2,7),true,(30997/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[11, 72, 82, 87, 88, 46],⟨areaIndex (2,5,7),true,(122211/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(122211/1000000)⟩, ⟨areaIndex (0,2,7),true,(30997/250000)⟩, ⟨areaIndex (3,8,9),true,(7911/50000)⟩,
   ⟨areaIndex (3,4,8),false,(260081/1000000)⟩, ⟨areaIndex (4,5,7),false,(168773/250000)⟩, ⟨areaIndex (3,7,9),true,(5737/50000)⟩,
   ⟨areaIndex (2,5,7),true,(22697/200000)⟩, ⟨areaIndex (2,3,8),false,(681707/1000000)⟩, ⟨areaIndex (2,7,9),true,(120773/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(120773/1000000)⟩, ⟨areaIndex (2,3,7),true,(2423/25000)⟩, ⟨areaIndex (7,8,9),true,(2407/25000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[12, 73, 83, 88, 21, 3],⟨areaIndex (3,4,7),false,(253951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[5, 15, 74, 51, 23, 0],⟨areaIndex (3,4,8),false,(12677/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[26, 73, 44, 52, 121, 51, 38],⟨areaIndex (0,2,8),true,(25779/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[27, 74, 45, 53, 114, 12, 110],⟨areaIndex (0,7,8),true,(61653/500000)⟩⟩,
   .regular ⟨.polynomial 34,[0, 87],⟨areaIndex (0,2,4),true,(180789/250000)⟩⟩, .regular ⟨.polynomial 35,[100, 19],⟨areaIndex (1,3,5),true,(43633/62500)⟩⟩,
   .regular ⟨.polynomial 36,[89, 20],⟨areaIndex (2,3,5),true,(43633/62500)⟩⟩, .regular ⟨.polynomial 37,[90, 21],⟨areaIndex (2,4,5),true,(43633/62500)⟩⟩,
   .regular ⟨.polynomial 0,[75, 5, 118],⟨areaIndex (2,4,8),false,(116469/200000)⟩⟩, .regular ⟨.polynomial 38,[10, 116, 17],⟨areaIndex (0,2,9),true,(337761/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[123, 120, 27],⟨areaIndex (0,3,4),true,(144793/500000)⟩⟩, .regular ⟨.polynomial 40,[121, 7, 84],⟨areaIndex (0,4,7),true,(154653/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(154653/500000)⟩, ⟨areaIndex (0,3,4),true,(144793/500000)⟩, ⟨areaIndex (0,2,9),true,(337761/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(116469/200000)⟩, ⟨areaIndex (2,4,5),true,(43633/62500)⟩, ⟨areaIndex (2,3,5),true,(43633/62500)⟩,
   ⟨areaIndex (1,3,5),true,(43633/62500)⟩, ⟨areaIndex (0,2,4),true,(180789/250000)⟩, ⟨areaIndex (0,7,8),true,(61653/500000)⟩,
   ⟨areaIndex (0,2,8),true,(25779/125000)⟩, ⟨areaIndex (3,4,8),false,(12677/50000)⟩, ⟨areaIndex (3,4,7),false,(253951/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 41,[111, 110, 31],⟨areaIndex (1,3,4),true,(164303/500000)⟩⟩, .regular ⟨.polynomial 42,[112, 108, 28],⟨areaIndex (1,3,8),true,(307147/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[24, 97, 29],⟨areaIndex (2,3,8),true,(311067/1000000)⟩⟩, .regular ⟨.polynomial 44,[15, 23, 54],⟨areaIndex (2,5,9),true,(90581/250000)⟩⟩,
   .regular ⟨.polynomial 45,[99, 24, 27],⟨areaIndex (2,8,9),true,(310053/1000000)⟩⟩, .regular ⟨.polynomial 46,[94, 19, 88],⟨areaIndex (3,5,9),true,(17211/50000)⟩⟩,
   .regular ⟨.polynomial 47,[68, 91, 32],⟨areaIndex (4,5,7),true,(146961/500000)⟩⟩, .regular ⟨.polynomial 48,[143, 131, 141, 14, 47],⟨areaIndex (0,2,5),true,(105273/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[144, 12, 0, 125, 87],⟨areaIndex (1,2,5),true,(26741/250000)⟩⟩, .regular ⟨.polynomial 49,[16, 111, 11, 114, 89],⟨areaIndex (2,4,9),true,(15149/125000)⟩⟩,
   .regular ⟨.polynomial 7,[17, 105, 19, 110, 13],⟨areaIndex (0,2,7),true,(74211/500000)⟩⟩, .regular ⟨.polynomial 50,[128, 113, 125, 116, 49],⟨areaIndex (1,2,3),true,(24157/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(24157/200000)⟩, ⟨areaIndex (0,2,7),true,(74211/500000)⟩, ⟨areaIndex (2,4,9),true,(15149/125000)⟩,
   ⟨areaIndex (1,2,5),true,(26741/250000)⟩, ⟨areaIndex (0,2,5),true,(105273/1000000)⟩, ⟨areaIndex (4,5,7),true,(146961/500000)⟩,
   ⟨areaIndex (3,5,9),true,(17211/50000)⟩, ⟨areaIndex (2,8,9),true,(310053/1000000)⟩, ⟨areaIndex (2,5,9),true,(90581/250000)⟩,
   ⟨areaIndex (2,3,8),true,(311067/1000000)⟩, ⟨areaIndex (1,3,8),true,(307147/1000000)⟩, ⟨areaIndex (1,3,4),true,(164303/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 51,[0, 103, 11, 114, 45],⟨areaIndex (1,3,9),true,(136579/1000000)⟩⟩, .regular ⟨.polynomial 52,[1, 41, 124, 18, 88],⟨areaIndex (2,3,7),true,(10679/100000)⟩⟩,
   .regular ⟨.polynomial 8,[138, 113, 136, 18, 93],⟨areaIndex (4,5,8),true,(103079/1000000)⟩⟩, .regular ⟨.polynomial 53,[7, 9, 141, 11, 50],⟨areaIndex (0,5,9),true,(75703/500000)⟩⟩,
   .regular ⟨.polynomial 54,[20, 99, 12, 1, 52],⟨areaIndex (2,5,8),true,(30021/200000)⟩⟩, .regular ⟨.polynomial 55,[75, 127, 17, 128, 28],⟨areaIndex (0,1,7),true,(78933/500000)⟩⟩,
   .regular ⟨.polynomial 56,[129, 11, 128, 46, 29],⟨areaIndex (1,5,7),true,(46277/200000)⟩⟩, .regular ⟨.polynomial 57,[144, 128, 141, 17, 29],⟨areaIndex (0,1,8),true,(18347/125000)⟩⟩,
   .regular ⟨.polynomial 10,[145, 119, 142, 17, 30],⟨areaIndex (0,2,8),true,(5411/25000)⟩⟩, .regular ⟨.polynomial 10,[146, 120, 143, 18, 92],⟨areaIndex (3,4,8),true,(107689/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[16, 29, 18, 23, 124, 146, 57],⟨areaIndex (0,4,9),true,(199833/500000)⟩⟩, .regular ⟨.polynomial 12,[28, 142, 17, 12, 125, 44, 60],⟨areaIndex (0,3,7),true,(37223/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(37223/200000)⟩, ⟨areaIndex (0,4,9),true,(199833/500000)⟩, ⟨areaIndex (3,4,8),true,(107689/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(5411/25000)⟩, ⟨areaIndex (0,1,8),true,(18347/125000)⟩, ⟨areaIndex (1,5,7),true,(46277/200000)⟩,
   ⟨areaIndex (0,1,7),true,(78933/500000)⟩, ⟨areaIndex (2,5,8),true,(30021/200000)⟩, ⟨areaIndex (0,5,9),true,(75703/500000)⟩,
   ⟨areaIndex (4,5,8),true,(103079/1000000)⟩, ⟨areaIndex (2,3,7),true,(10679/100000)⟩, ⟨areaIndex (1,3,9),true,(136579/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 59,[24, 11, 143, 23, 1, 135, 66],⟨areaIndex (4,7,9),true,(77211/500000)⟩⟩, .regular ⟨.polynomial 60,[46, 12, 144, 31, 9, 136, 67],⟨areaIndex (5,7,9),true,(1341/10000)⟩⟩,
   .regular ⟨.polynomial 13,[52, 14, 121, 32, 9, 137, 51],⟨areaIndex (2,5,7),true,(145719/1000000)⟩⟩, .regular ⟨.polynomial 61,[21, 143, 23, 138, 129, 8, 62],⟨areaIndex (1,7,9),true,(96171/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[29, 123, 150, 14, 153, 128, 38],⟨areaIndex (0,2,7),true,(89753/500000)⟩⟩, .regular ⟨.polynomial 16,[23, 128, 25, 7, 131, 14, 64],⟨areaIndex (4,8,9),true,(159473/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[29, 56, 140, 119, 141, 15, 41],⟨areaIndex (1,5,8),true,(7959/40000)⟩⟩, .regular ⟨.polynomial 64,[17, 114, 126, 25, 28, 5, 68],⟨areaIndex (3,7,8),true,(3059/25000)⟩⟩,
   .regular ⟨.polynomial 65,[132, 115, 127, 75, 131, 6, 69],⟨areaIndex (4,7,8),true,(27599/250000)⟩⟩, .regular ⟨.polynomial 66,[21, 59, 39, 128, 24, 1, 68],⟨areaIndex (1,7,8),true,(991/10000)⟩⟩,
   .regular ⟨.polynomial 19,[40, 153, 160, 6, 168, 51, 76],⟨areaIndex (5,7,9),true,(143827/1000000)⟩⟩, .regular ⟨.polynomial 21,[17, 11, 146],⟨areaIndex (0,1,3),true,(436981/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(436981/1000000)⟩, ⟨areaIndex (5,7,9),true,(143827/1000000)⟩, ⟨areaIndex (1,7,8),true,(991/10000)⟩,
   ⟨areaIndex (4,7,8),true,(27599/250000)⟩, ⟨areaIndex (3,7,8),true,(3059/25000)⟩, ⟨areaIndex (1,5,8),true,(7959/40000)⟩,
   ⟨areaIndex (4,8,9),true,(159473/1000000)⟩, ⟨areaIndex (0,2,7),true,(89753/500000)⟩, ⟨areaIndex (1,7,9),true,(96171/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(145719/1000000)⟩, ⟨areaIndex (5,7,9),true,(1341/10000)⟩, ⟨areaIndex (4,7,9),true,(77211/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 67,[16, 158, 145],⟨areaIndex (0,1,4),true,(41597/125000)⟩⟩, .regular ⟨.polynomial 68,[19, 156, 9],⟨areaIndex (0,1,9),true,(347037/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[117, 17, 160],⟨areaIndex (2,4,8),false,(572137/1000000)⟩⟩, .regular ⟨.polynomial 22,[10, 158, 59],⟨areaIndex (0,2,9),true,(393279/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[165, 162, 18],⟨areaIndex (0,3,4),true,(293689/1000000)⟩⟩, .regular ⟨.polynomial 70,[163, 49, 8],⟨areaIndex (0,4,7),true,(163351/500000)⟩⟩,
   .regular ⟨.polynomial 71,[23, 14, 7],⟨areaIndex (1,5,9),true,(471383/1000000)⟩⟩, .regular ⟨.polynomial 72,[29, 138, 11],⟨areaIndex (2,3,8),true,(6443/20000)⟩⟩,
   .regular ⟨.polynomial 73,[144, 139, 11],⟨areaIndex (2,4,8),true,(74099/250000)⟩⟩, .regular ⟨.polynomial 24,[18, 65, 10],⟨areaIndex (2,5,9),true,(410319/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[31, 13, 72],⟨areaIndex (4,5,7),true,(311753/1000000)⟩⟩, .regular ⟨.polynomial 27,[32, 17, 130],⟨areaIndex (4,5,9),true,(11111/31250)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(11111/31250)⟩, ⟨areaIndex (4,5,7),true,(311753/1000000)⟩, ⟨areaIndex (2,5,9),true,(410319/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(74099/250000)⟩, ⟨areaIndex (2,3,8),true,(6443/20000)⟩, ⟨areaIndex (1,5,9),true,(471383/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(163351/500000)⟩, ⟨areaIndex (0,3,4),true,(293689/1000000)⟩, ⟨areaIndex (0,2,9),true,(393279/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(572137/1000000)⟩, ⟨areaIndex (0,1,9),true,(347037/1000000)⟩, ⟨areaIndex (0,1,4),true,(41597/125000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 28,[7],⟨areaIndex (0,1,3),false,(706311/1000000)⟩⟩, .regular ⟨.polynomial 28,[13],⟨areaIndex (0,3,4),false,(563019/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[49],⟨areaIndex (0,1,4),false,(335697/500000)⟩⟩, .regular ⟨.polynomial 29,[14],⟨areaIndex (1,3,4),false,(83403/125000)⟩⟩,
   .regular ⟨.polynomial 30,[56],⟨areaIndex (2,4,9),false,(18867/62500)⟩⟩, .regular ⟨.polynomial 30,[43],⟨areaIndex (2,4,5),false,(109851/125000)⟩⟩,
   .regular ⟨.polynomial 31,[6],⟨areaIndex (2,5,9),false,(20139/31250)⟩⟩, .regular ⟨.polynomial 31,[9],⟨areaIndex (4,5,9),false,(589681/1000000)⟩⟩,
   .support 74 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [51, 17] ⟨areaIndex (2,4,9),true,(17081/125000)⟩, .regular ⟨.polynomial 32,[62],⟨areaIndex (3,4,5),false,(18867/62500)⟩⟩,
   .regular ⟨.polynomial 33,[62],⟨areaIndex (2,3,4),false,(18867/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[10, 170, 35, 41, 8, 9],⟨areaIndex (0,4,7),false,(558769/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(558769/1000000)⟩, ⟨areaIndex (2,3,4),false,(18867/62500)⟩, ⟨areaIndex (3,4,5),false,(18867/62500)⟩,
   ⟨areaIndex (2,4,9),true,(17081/125000)⟩, ⟨areaIndex (4,5,9),false,(589681/1000000)⟩, ⟨areaIndex (2,5,9),false,(20139/31250)⟩,
   ⟨areaIndex (2,4,5),false,(109851/125000)⟩, ⟨areaIndex (2,4,9),false,(18867/62500)⟩, ⟨areaIndex (1,3,4),false,(83403/125000)⟩,
   ⟨areaIndex (0,1,4),false,(335697/500000)⟩, ⟨areaIndex (0,3,4),false,(563019/1000000)⟩, ⟨areaIndex (0,1,3),false,(706311/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[11, 171, 36, 42, 20, 174, 162],⟨areaIndex (2,7,9),true,(132537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[142, 33, 180, 43, 20, 60, 152],⟨areaIndex (3,4,7),true,(150721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[143, 34, 181, 44, 182, 31, 145],⟨areaIndex (5,7,8),true,(26701/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[142, 18, 185, 42, 142],⟨areaIndex (0,2,8),false,(492181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[143, 19, 186, 43, 23, 169],⟨areaIndex (3,4,8),true,(55617/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[144, 20, 187, 44, 189, 69],⟨areaIndex (4,5,8),true,(20983/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[144, 5, 185, 37, 192, 71, 60],⟨areaIndex (3,5,7),true,(176111/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[145, 6, 186, 38, 192, 23, 81],⟨areaIndex (3,7,8),true,(70349/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[18, 3, 190, 193, 19, 16],⟨areaIndex (1,3,8),false,(291593/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, true⟩,[19, 4, 191, 194, 148, 174],⟨areaIndex (2,4,8),false,(570777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[20, 5, 192, 195, 189, 87, 45],⟨areaIndex (7,8,9),true,(6671/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[11, 38, 79, 193, 207, 188, 187],⟨areaIndex (1,2,8),true,(26809/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(26809/200000)⟩, ⟨areaIndex (7,8,9),true,(6671/62500)⟩, ⟨areaIndex (2,4,8),false,(570777/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(291593/500000)⟩, ⟨areaIndex (3,7,8),true,(70349/500000)⟩, ⟨areaIndex (3,5,7),true,(176111/500000)⟩,
   ⟨areaIndex (4,5,8),true,(20983/200000)⟩, ⟨areaIndex (3,4,8),true,(55617/500000)⟩, ⟨areaIndex (0,2,8),false,(492181/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(26701/250000)⟩, ⟨areaIndex (3,4,7),true,(150721/1000000)⟩, ⟨areaIndex (2,7,9),true,(132537/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[147, 5, 53, 183, 60, 77],⟨areaIndex (2,3,7),true,(21707/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[4, 5, 39, 184, 207, 199, 193],⟨areaIndex (0,5,7),true,(62303/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[20, 27, 47, 174, 176, 165, 68],⟨areaIndex (3,7,9),true,(23917/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[21, 9, 58, 30, 16, 17],⟨areaIndex (3,4,8),false,(250311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[22, 10, 59, 31, 178, 167, 70],⟨areaIndex (3,8,9),true,(177729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[7, 44, 172, 177, 18, 1],⟨areaIndex (3,4,7),false,(122143/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,5, true⟩,[23, 43, 17, 51, 24, 22],⟨areaIndex (4,5,7),false,(632697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[0, 16, 46, 13, 21, 1],⟨areaIndex (3,4,8),false,(48273/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[24, 163, 50, 14, 43, 214, 42],⟨areaIndex (0,1,8),true,(176013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[25, 164, 51, 15, 39, 7, 200],⟨areaIndex (0,7,8),true,(27681/200000)⟩⟩,
   .regular ⟨.polynomial 34,[0, 177],⟨areaIndex (0,2,4),true,(147651/200000)⟩⟩, .regular ⟨.polynomial 35,[49, 20],⟨areaIndex (1,3,5),true,(356377/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(356377/500000)⟩, ⟨areaIndex (0,2,4),true,(147651/200000)⟩, ⟨areaIndex (0,7,8),true,(27681/200000)⟩,
   ⟨areaIndex (0,1,8),true,(176013/1000000)⟩, ⟨areaIndex (3,4,8),false,(48273/200000)⟩, ⟨areaIndex (4,5,7),false,(632697/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(122143/500000)⟩, ⟨areaIndex (3,8,9),true,(177729/1000000)⟩, ⟨areaIndex (3,4,8),false,(250311/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(23917/200000)⟩, ⟨areaIndex (0,5,7),true,(62303/500000)⟩, ⟨areaIndex (2,3,7),true,(21707/200000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 36,[179, 21],⟨areaIndex (2,3,5),true,(353327/500000)⟩⟩, .regular ⟨.polynomial 37,[180, 22],⟨areaIndex (2,4,5),true,(353327/500000)⟩⟩,
   .regular ⟨.polynomial 75,[5, 208, 195],⟨areaIndex (0,1,4),true,(362013/1000000)⟩⟩, .regular ⟨.polynomial 38,[58, 206, 26],⟨areaIndex (0,2,9),true,(405043/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[213, 210, 23],⟨areaIndex (0,3,4),true,(148617/500000)⟩⟩, .regular ⟨.polynomial 40,[211, 7, 56],⟨areaIndex (0,4,7),true,(341801/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[201, 200, 28],⟨areaIndex (1,3,4),true,(336721/1000000)⟩⟩, .regular ⟨.polynomial 43,[18, 186, 23],⟨areaIndex (2,3,8),true,(342233/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[65, 31, 57],⟨areaIndex (2,5,9),true,(422083/1000000)⟩⟩, .regular ⟨.polynomial 45,[188, 32, 22],⟨areaIndex (2,8,9),true,(332273/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[183, 17, 177],⟨areaIndex (3,5,9),true,(363729/1000000)⟩⟩, .regular ⟨.polynomial 47,[29, 62, 32],⟨areaIndex (4,5,7),true,(64423/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(64423/200000)⟩, ⟨areaIndex (3,5,9),true,(363729/1000000)⟩, ⟨areaIndex (2,8,9),true,(332273/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(422083/1000000)⟩, ⟨areaIndex (2,3,8),true,(342233/1000000)⟩, ⟨areaIndex (1,3,4),true,(336721/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(341801/1000000)⟩, ⟨areaIndex (0,3,4),true,(148617/500000)⟩, ⟨areaIndex (0,2,9),true,(405043/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(362013/1000000)⟩, ⟨areaIndex (2,4,5),true,(353327/500000)⟩, ⟨areaIndex (2,3,5),true,(353327/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 76,[30, 66, 179],⟨areaIndex (4,5,9),true,(89347/250000)⟩⟩, .regular ⟨.polynomial 48,[233, 221, 231, 14, 46],⟨areaIndex (0,2,5),true,(115143/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[215, 200, 212, 203, 45],⟨areaIndex (1,2,3),true,(122437/1000000)⟩⟩, .regular ⟨.polynomial 77,[50, 21, 10, 210, 8],⟨areaIndex (0,3,7),false,(107581/250000)⟩⟩,
   .regular ⟨.polynomial 51,[1, 191, 9, 202, 41],⟨areaIndex (1,3,9),true,(8841/62500)⟩⟩, .regular ⟨.polynomial 52,[2, 34, 212, 16, 176],⟨areaIndex (2,3,7),true,(27481/250000)⟩⟩,
   .regular ⟨.polynomial 8,[226, 57, 224, 16, 181],⟨areaIndex (4,5,8),true,(52907/500000)⟩⟩, .regular ⟨.polynomial 78,[17, 194, 46, 195, 47],⟨areaIndex (2,3,4),true,(132999/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[6, 9, 230, 11, 139],⟨areaIndex (0,5,9),true,(176011/1000000)⟩⟩, .regular ⟨.polynomial 54,[19, 188, 12, 2, 49],⟨areaIndex (2,5,8),true,(187187/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[82, 216, 16, 217, 28],⟨areaIndex (0,1,7),true,(100489/500000)⟩⟩, .regular ⟨.polynomial 56,[218, 11, 217, 40, 29],⟨areaIndex (1,5,7),true,(3209/12500)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(3209/12500)⟩, ⟨areaIndex (0,1,7),true,(100489/500000)⟩, ⟨areaIndex (2,5,8),true,(187187/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(176011/1000000)⟩, ⟨areaIndex (2,3,4),true,(132999/1000000)⟩, ⟨areaIndex (4,5,8),true,(52907/500000)⟩,
   ⟨areaIndex (2,3,7),true,(27481/250000)⟩, ⟨areaIndex (1,3,9),true,(8841/62500)⟩, ⟨areaIndex (0,3,7),false,(107581/250000)⟩,
   ⟨areaIndex (1,2,3),true,(122437/1000000)⟩, ⟨areaIndex (0,2,5),true,(115143/1000000)⟩, ⟨areaIndex (4,5,9),true,(89347/250000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 10,[233, 63, 230, 16, 44],⟨areaIndex (3,4,8),true,(3771/31250)⟩⟩, .regular ⟨.polynomial 79,[21, 14, 4, 211, 54],⟨areaIndex (0,3,9),true,(254007/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[15, 27, 17, 21, 212, 234, 145],⟨areaIndex (0,4,9),true,(88783/200000)⟩⟩, .regular ⟨.polynomial 80,[7, 230, 202, 82, 213, 21, 11],⟨areaIndex (2,4,9),true,(70703/500000)⟩⟩,
   .regular ⟨.polynomial 12,[27, 231, 17, 83, 214, 38, 57],⟨areaIndex (0,3,7),true,(27659/125000)⟩⟩, .regular ⟨.polynomial 59,[23, 12, 232, 22, 2, 224, 64],⟨areaIndex (4,7,9),true,(4281/25000)⟩⟩,
   .regular ⟨.polynomial 13,[51, 15, 209, 30, 8, 225, 45],⟨areaIndex (2,5,7),true,(33187/200000)⟩⟩, .regular ⟨.polynomial 61,[20, 231, 22, 226, 217, 7, 150],⟨areaIndex (1,7,9),true,(6681/62500)⟩⟩,
   .regular ⟨.polynomial 62,[27, 211, 238, 14, 241, 216, 36],⟨areaIndex (0,2,7),true,(38543/200000)⟩⟩, .regular ⟨.polynomial 16,[22, 72, 24, 8, 219, 14, 152],⟨areaIndex (4,8,9),true,(185867/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[27, 55, 228, 207, 229, 15, 40],⟨areaIndex (1,5,8),true,(111453/500000)⟩⟩, .regular ⟨.polynomial 81,[36, 202, 74, 14, 241, 26, 63],⟨areaIndex (0,2,8),true,(271469/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(271469/1000000)⟩, ⟨areaIndex (1,5,8),true,(111453/500000)⟩, ⟨areaIndex (4,8,9),true,(185867/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(38543/200000)⟩, ⟨areaIndex (1,7,9),true,(6681/62500)⟩, ⟨areaIndex (2,5,7),true,(33187/200000)⟩,
   ⟨areaIndex (4,7,9),true,(4281/25000)⟩, ⟨areaIndex (0,3,7),true,(27659/125000)⟩, ⟨areaIndex (2,4,9),true,(70703/500000)⟩,
   ⟨areaIndex (0,4,9),true,(88783/200000)⟩, ⟨areaIndex (0,3,9),true,(254007/1000000)⟩, ⟨areaIndex (3,4,8),true,(3771/31250)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 82,[236, 203, 215, 77, 48, 85, 65],⟨areaIndex (1,7,8),true,(111361/1000000)⟩⟩, .regular ⟨.polynomial 64,[19, 204, 216, 26, 29, 86, 66],⟨areaIndex (3,7,8),true,(144731/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[222, 205, 217, 25, 77, 87, 67],⟨areaIndex (4,7,8),true,(16393/125000)⟩⟩, .regular ⟨.polynomial 19,[39, 242, 249, 7, 257, 48, 74],⟨areaIndex (5,7,9),true,(151819/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[17, 11, 235],⟨areaIndex (0,1,3),true,(2061/4000)⟩⟩, .regular ⟨.polynomial 68,[18, 244, 9],⟨areaIndex (0,1,9),true,(200437/500000)⟩⟩,
   .regular ⟨.polynomial 69,[205, 6, 248],⟨areaIndex (2,4,8),false,(129277/250000)⟩⟩, .regular ⟨.polynomial 83,[206, 39, 74],⟨areaIndex (0,4,9),false,(389203/500000)⟩⟩,
   .regular ⟨.polynomial 22,[11, 247, 67],⟨areaIndex (0,2,9),true,(104563/250000)⟩⟩, .regular ⟨.polynomial 23,[254, 251, 20],⟨areaIndex (0,3,4),true,(19167/62500)⟩⟩,
   .regular ⟨.polynomial 70,[252, 48, 7],⟨areaIndex (0,4,7),true,(362549/1000000)⟩⟩, .regular ⟨.polynomial 71,[23, 15, 7],⟨areaIndex (1,5,9),true,(103087/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(103087/200000)⟩, ⟨areaIndex (0,4,7),true,(362549/1000000)⟩, ⟨areaIndex (0,3,4),true,(19167/62500)⟩,
   ⟨areaIndex (0,2,9),true,(104563/250000)⟩, ⟨areaIndex (0,4,9),false,(389203/500000)⟩, ⟨areaIndex (2,4,8),false,(129277/250000)⟩,
   ⟨areaIndex (0,1,9),true,(200437/500000)⟩, ⟨areaIndex (0,1,3),true,(2061/4000)⟩, ⟨areaIndex (5,7,9),true,(151819/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(16393/125000)⟩, ⟨areaIndex (3,7,8),true,(144731/1000000)⟩, ⟨areaIndex (1,7,8),true,(111361/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 72,[30, 227, 10],⟨areaIndex (2,3,8),true,(69531/200000)⟩⟩, .regular ⟨.polynomial 73,[233, 228, 10],⟨areaIndex (2,4,8),true,(39643/125000)⟩⟩,
   .regular ⟨.polynomial 24,[19, 73, 10],⟨areaIndex (2,5,9),true,(450291/1000000)⟩⟩, .regular ⟨.polynomial 26,[32, 12, 72],⟨areaIndex (4,5,7),true,(171881/500000)⟩⟩,
   .regular ⟨.polynomial 27,[33, 18, 219],⟨areaIndex (4,5,9),true,(384681/1000000)⟩⟩, .regular ⟨.polynomial 28,[7],⟨areaIndex (0,1,3),false,(43333/62500)⟩⟩,
   .regular ⟨.polynomial 28,[13],⟨areaIndex (0,3,4),false,(1939/4000)⟩⟩, .regular ⟨.polynomial 29,[48],⟨areaIndex (0,1,4),false,(663279/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[53],⟨areaIndex (1,3,4),false,(637987/1000000)⟩⟩, .regular ⟨.polynomial 30,[55],⟨areaIndex (2,4,9),false,(146673/500000)⟩⟩,
   .regular ⟨.polynomial 30,[30],⟨areaIndex (2,4,5),false,(429297/500000)⟩⟩, .regular ⟨.polynomial 31,[6],⟨areaIndex (2,5,9),false,(615319/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(615319/1000000)⟩, ⟨areaIndex (2,4,5),false,(429297/500000)⟩, ⟨areaIndex (2,4,9),false,(146673/500000)⟩,
   ⟨areaIndex (1,3,4),false,(637987/1000000)⟩, ⟨areaIndex (0,1,4),false,(663279/1000000)⟩, ⟨areaIndex (0,3,4),false,(1939/4000)⟩,
   ⟨areaIndex (0,1,3),false,(43333/62500)⟩, ⟨areaIndex (4,5,9),true,(384681/1000000)⟩, ⟨areaIndex (4,5,7),true,(171881/500000)⟩,
   ⟨areaIndex (2,5,9),true,(450291/1000000)⟩, ⟨areaIndex (2,4,8),true,(39643/125000)⟩, ⟨areaIndex (2,3,8),true,(69531/200000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 31,[9],⟨areaIndex (4,5,9),false,(549709/1000000)⟩⟩, .support 74 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [51, 18] ⟨areaIndex (2,4,9),true,(32863/200000)⟩,
   .regular ⟨.polynomial 32,[61],⟨areaIndex (3,4,5),false,(146673/500000)⟩⟩, .regular ⟨.polynomial 33,[61],⟨areaIndex (2,3,4),false,(146673/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[10, 259, 35, 41, 8, 9],⟨areaIndex (0,4,7),false,(522559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[11, 260, 36, 42, 20, 263, 251],⟨areaIndex (2,7,9),true,(136627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[231, 34, 269, 43, 20, 59, 241],⟨areaIndex (3,4,7),true,(156737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[232, 35, 270, 44, 271, 32, 234],⟨areaIndex (5,7,8),true,(109921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[231, 18, 274, 32, 231],⟨areaIndex (0,2,8),false,(471433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[232, 19, 275, 33, 23, 49],⟨areaIndex (3,4,8),true,(62177/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[233, 20, 276, 34, 278, 68],⟨areaIndex (4,5,8),true,(108003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[233, 5, 274, 38, 281, 70, 60],⟨areaIndex (3,5,7),true,(360043/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(360043/1000000)⟩, ⟨areaIndex (4,5,8),true,(108003/1000000)⟩, ⟨areaIndex (3,4,8),true,(62177/500000)⟩,
   ⟨areaIndex (0,2,8),false,(471433/1000000)⟩, ⟨areaIndex (5,7,8),true,(109921/1000000)⟩, ⟨areaIndex (3,4,7),true,(156737/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(136627/1000000)⟩, ⟨areaIndex (0,4,7),false,(522559/1000000)⟩, ⟨areaIndex (2,3,4),false,(146673/500000)⟩,
   ⟨areaIndex (3,4,5),false,(146673/500000)⟩, ⟨areaIndex (2,4,9),true,(32863/200000)⟩, ⟨areaIndex (4,5,9),false,(549709/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[234, 6, 275, 39, 281, 23, 79],⟨areaIndex (3,7,8),true,(150801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[18, 3, 279, 282, 19, 16],⟨areaIndex (1,3,8),false,(109939/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[19, 4, 280, 283, 277, 83, 44],⟨areaIndex (7,8,9),true,(11311/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[10, 36, 77, 281, 295, 276, 275],⟨areaIndex (1,2,8),true,(142263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[235, 4, 52, 271, 61, 75],⟨areaIndex (2,3,7),true,(110891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[3, 4, 40, 272, 295, 287, 281],⟨areaIndex (0,5,7),true,(130681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[197, 251, 56, 29, 20, 253, 17],⟨areaIndex (4,8,9),false,(390781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[20, 27, 48, 263, 265, 254, 68],⟨areaIndex (3,7,9),true,(30581/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[21, 9, 58, 30, 22, 20],⟨areaIndex (2,8,9),false,(467723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[22, 10, 59, 31, 17, 18],⟨areaIndex (3,4,8),false,(14337/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[23, 11, 60, 32, 268, 257, 71],⟨areaIndex (3,8,9),true,(193/1000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[40, 44, 262, 267, 19, 1],⟨areaIndex (3,4,7),false,(229087/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(229087/1000000)⟩, ⟨areaIndex (3,8,9),true,(193/1000)⟩, ⟨areaIndex (3,4,8),false,(14337/62500)⟩,
   ⟨areaIndex (2,8,9),false,(467723/1000000)⟩, ⟨areaIndex (3,7,9),true,(30581/250000)⟩, ⟨areaIndex (4,8,9),false,(390781/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(130681/1000000)⟩, ⟨areaIndex (2,3,7),true,(110891/1000000)⟩, ⟨areaIndex (1,2,8),true,(142263/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(11311/100000)⟩, ⟨areaIndex (1,3,8),false,(109939/200000)⟩, ⟨areaIndex (3,7,8),true,(150801/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,4,5, true⟩,[24, 44, 18, 53, 25, 23],⟨areaIndex (4,5,7),false,(146163/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, false⟩,[4, 10, 19, 264, 27, 6],⟨areaIndex (4,7,9),false,(289517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[1, 18, 47, 15, 23, 2],⟨areaIndex (3,4,8),false,(56581/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[26, 254, 53, 16, 40, 9, 290],⟨areaIndex (0,7,8),true,(151343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[27, 255, 54, 17, 27],⟨areaIndex (4,8,9),false,(174353/500000)⟩⟩, .regular ⟨.polynomial 34,[1, 268],⟨areaIndex (0,2,4),true,(751193/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[53, 22],⟨areaIndex (1,3,5),true,(182033/250000)⟩⟩, .regular ⟨.polynomial 36,[270, 23],⟨areaIndex (2,3,5),true,(709771/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[271, 24],⟨areaIndex (2,4,5),true,(709771/1000000)⟩⟩, .regular ⟨.polynomial 38,[60, 296, 27],⟨areaIndex (0,2,9),true,(211171/500000)⟩⟩,
   .regular ⟨.polynomial 39,[303, 300, 24],⟨areaIndex (0,3,4),true,(155177/500000)⟩⟩, .regular ⟨.polynomial 40,[301, 7, 56],⟨areaIndex (0,4,7),true,(375487/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(375487/1000000)⟩, ⟨areaIndex (0,3,4),true,(155177/500000)⟩, ⟨areaIndex (0,2,9),true,(211171/500000)⟩,
   ⟨areaIndex (2,4,5),true,(709771/1000000)⟩, ⟨areaIndex (2,3,5),true,(709771/1000000)⟩, ⟨areaIndex (1,3,5),true,(182033/250000)⟩,
   ⟨areaIndex (0,2,4),true,(751193/1000000)⟩, ⟨areaIndex (4,8,9),false,(174353/500000)⟩, ⟨areaIndex (0,7,8),true,(151343/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(56581/250000)⟩, ⟨areaIndex (4,7,9),false,(289517/1000000)⟩, ⟨areaIndex (4,5,7),false,(146163/250000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 41,[291, 290, 29],⟨areaIndex (1,3,4),true,(342737/1000000)⟩⟩, .regular ⟨.polynomial 43,[20, 276, 24],⟨areaIndex (2,3,8),true,(88673/250000)⟩⟩,
   .regular ⟨.polynomial 44,[67, 32, 58],⟨areaIndex (2,5,9),true,(454381/1000000)⟩⟩, .regular ⟨.polynomial 45,[278, 33, 24],⟨areaIndex (2,8,9),true,(342737/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[273, 17, 267],⟨areaIndex (3,5,9),true,(379/1000)⟩⟩, .regular ⟨.polynomial 47,[30, 62, 33],⟨areaIndex (4,5,7),true,(87267/250000)⟩⟩,
   .regular ⟨.polynomial 76,[31, 68, 269],⟨areaIndex (4,5,9),true,(38687/100000)⟩⟩, .regular ⟨.polynomial 84,[321, 77, 61, 313, 49],⟨areaIndex (0,5,9),true,(39077/200000)⟩⟩,
   .regular ⟨.polynomial 50,[305, 290, 302, 84, 46],⟨areaIndex (1,2,3),true,(16327/125000)⟩⟩, .regular ⟨.polynomial 77,[51, 21, 10, 300, 8],⟨areaIndex (0,3,7),false,(379211/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[52, 22, 11, 301, 77],⟨areaIndex (1,3,4),false,(4699/8000)⟩⟩, .regular ⟨.polynomial 51,[2, 282, 10, 293, 43],⟨areaIndex (1,3,9),true,(150067/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(150067/1000000)⟩, ⟨areaIndex (1,3,4),false,(4699/8000)⟩, ⟨areaIndex (0,3,7),false,(379211/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(16327/125000)⟩, ⟨areaIndex (0,5,9),true,(39077/200000)⟩, ⟨areaIndex (4,5,9),true,(38687/100000)⟩,
   ⟨areaIndex (4,5,7),true,(87267/250000)⟩, ⟨areaIndex (3,5,9),true,(379/1000)⟩, ⟨areaIndex (2,8,9),true,(342737/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(454381/1000000)⟩, ⟨areaIndex (2,3,8),true,(88673/250000)⟩, ⟨areaIndex (1,3,4),true,(342737/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 52,[3, 36, 303, 16, 267],⟨areaIndex (2,3,7),true,(57079/500000)⟩⟩, .regular ⟨.polynomial 85,[19, 284, 14, 47, 65],⟨areaIndex (2,3,4),true,(155261/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[318, 60, 316, 17, 273],⟨areaIndex (4,5,8),true,(27083/250000)⟩⟩, .regular ⟨.polynomial 54,[18, 278, 12, 0, 50],⟨areaIndex (2,5,8),true,(26203/125000)⟩⟩,
   .regular ⟨.polynomial 55,[83, 306, 16, 307, 28],⟨areaIndex (0,1,7),true,(242259/1000000)⟩⟩, .regular ⟨.polynomial 86,[7, 27, 316, 46, 17],⟨areaIndex (3,7,9),false,(253569/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[309, 12, 308, 42, 30],⟨areaIndex (1,5,7),true,(28787/100000)⟩⟩, .regular ⟨.polynomial 87,[310, 85, 309, 35, 31],⟨areaIndex (1,7,9),true,(4767/40000)⟩⟩,
   .regular ⟨.polynomial 10,[325, 66, 322, 18, 47],⟨areaIndex (3,4,8),true,(132533/1000000)⟩⟩, .regular ⟨.polynomial 79,[23, 16, 13, 303, 57],⟨areaIndex (0,3,9),true,(72417/250000)⟩⟩,
   .regular ⟨.polynomial 58,[17, 28, 19, 23, 304, 326, 237],⟨areaIndex (0,4,9),true,(119727/250000)⟩⟩, .regular ⟨.polynomial 80,[9, 322, 294, 86, 305, 23, 13],⟨areaIndex (2,4,9),true,(88713/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(88713/500000)⟩, ⟨areaIndex (0,4,9),true,(119727/250000)⟩, ⟨areaIndex (0,3,9),true,(72417/250000)⟩,
   ⟨areaIndex (3,4,8),true,(132533/1000000)⟩, ⟨areaIndex (1,7,9),true,(4767/40000)⟩, ⟨areaIndex (1,5,7),true,(28787/100000)⟩,
   ⟨areaIndex (3,7,9),false,(253569/1000000)⟩, ⟨areaIndex (0,1,7),true,(242259/1000000)⟩, ⟨areaIndex (2,5,8),true,(26203/125000)⟩,
   ⟨areaIndex (4,5,8),true,(27083/250000)⟩, ⟨areaIndex (2,3,4),true,(155261/1000000)⟩, ⟨areaIndex (2,3,7),true,(57079/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 12,[28, 323, 19, 87, 306, 42, 60],⟨areaIndex (0,3,7),true,(245727/1000000)⟩⟩, .regular ⟨.polynomial 88,[24, 324, 315, 3, 316, 2, 37],⟨areaIndex (0,1,9),true,(451147/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[26, 14, 325, 25, 3, 317, 68],⟨areaIndex (4,7,9),true,(191483/1000000)⟩⟩, .regular ⟨.polynomial 60,[45, 15, 326, 32, 19, 318, 69],⟨areaIndex (5,7,9),true,(152161/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[56, 19, 303, 33, 12, 319, 50],⟨areaIndex (2,5,7),true,(46193/250000)⟩⟩, .regular ⟨.polynomial 62,[30, 304, 331, 16, 334, 309, 38],⟨areaIndex (0,2,7),true,(212653/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[9, 60, 43, 310, 301, 305, 37],⟨areaIndex (2,3,7),true,(32051/250000)⟩⟩, .regular ⟨.polynomial 90,[345, 44, 79, 336, 5, 300, 53],⟨areaIndex (0,5,9),true,(196183/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[27, 78, 29, 11, 314, 17, 247],⟨areaIndex (4,8,9),true,(8401/40000)⟩⟩, .regular ⟨.polynomial 63,[32, 61, 323, 302, 324, 18, 45],⟨areaIndex (1,5,8),true,(49237/200000)⟩⟩,
   .regular ⟨.polynomial 81,[40, 297, 80, 2, 336, 31, 69],⟨areaIndex (0,2,8),true,(317143/1000000)⟩⟩, .regular ⟨.polynomial 82,[331, 298, 310, 83, 55, 7, 71],⟨areaIndex (1,7,8),true,(127139/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(127139/1000000)⟩, ⟨areaIndex (0,2,8),true,(317143/1000000)⟩, ⟨areaIndex (1,5,8),true,(49237/200000)⟩,
   ⟨areaIndex (4,8,9),true,(8401/40000)⟩, ⟨areaIndex (0,5,9),true,(196183/1000000)⟩, ⟨areaIndex (2,3,7),true,(32051/250000)⟩,
   ⟨areaIndex (0,2,7),true,(212653/1000000)⟩, ⟨areaIndex (2,5,7),true,(46193/250000)⟩, ⟨areaIndex (5,7,9),true,(152161/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(191483/1000000)⟩, ⟨areaIndex (0,1,9),true,(451147/1000000)⟩, ⟨areaIndex (0,3,7),true,(245727/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 65,[316, 299, 311, 29, 82, 8, 72],⟨areaIndex (4,7,8),true,(150953/1000000)⟩⟩, .regular ⟨.polynomial 91,[66, 300, 0, 32, 16, 9, 72],⟨areaIndex (3,7,8),true,(167277/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[43, 337, 344, 18, 352, 54, 80],⟨areaIndex (5,7,9),true,(162033/1000000)⟩⟩, .regular ⟨.polynomial 21,[22, 14, 330],⟨areaIndex (0,1,3),true,(290493/500000)⟩⟩,
   .regular ⟨.polynomial 21,[82, 23, 331],⟨areaIndex (0,3,7),false,(358069/1000000)⟩⟩, .regular ⟨.polynomial 68,[24, 340, 21],⟨areaIndex (0,1,9),true,(227217/500000)⟩⟩,
   .regular ⟨.polynomial 92,[301, 43, 74],⟨areaIndex (0,2,3),false,(864569/1000000)⟩⟩, .regular ⟨.polynomial 69,[302, 8, 345],⟨areaIndex (2,4,8),false,(235717/500000)⟩⟩,
   .regular ⟨.polynomial 22,[14, 343, 74],⟨areaIndex (0,2,9),true,(11057/25000)⟩⟩, .regular ⟨.polynomial 23,[350, 347, 24],⟨areaIndex (0,3,4),true,(318533/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[5, 345, 28],⟨areaIndex (0,3,9),false,(259319/500000)⟩⟩, .regular ⟨.polynomial 70,[349, 55, 10],⟨areaIndex (0,4,7),true,(12353/31250)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(12353/31250)⟩, ⟨areaIndex (0,3,9),false,(259319/500000)⟩, ⟨areaIndex (0,3,4),true,(318533/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(11057/25000)⟩, ⟨areaIndex (2,4,8),false,(235717/500000)⟩, ⟨areaIndex (0,2,3),false,(864569/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(227217/500000)⟩, ⟨areaIndex (0,3,7),false,(358069/1000000)⟩, ⟨areaIndex (0,1,3),true,(290493/500000)⟩,
   ⟨areaIndex (5,7,9),true,(162033/1000000)⟩, ⟨areaIndex (3,7,8),true,(167277/1000000)⟩, ⟨areaIndex (4,7,8),true,(150953/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 94,[339, 29, 72],⟨areaIndex (1,3,5),true,(740913/1000000)⟩⟩, .regular ⟨.polynomial 95,[339, 29, 22],⟨areaIndex (1,4,9),true,(201829/500000)⟩⟩,
   .regular ⟨.polynomial 73,[330, 325, 13],⟨areaIndex (2,4,8),true,(336953/1000000)⟩⟩, .regular ⟨.polynomial 24,[22, 81, 12],⟨areaIndex (2,5,9),true,(60429/125000)⟩⟩,
   .regular ⟨.polynomial 26,[37, 15, 80],⟨areaIndex (4,5,7),true,(184603/500000)⟩⟩, .regular ⟨.polynomial 27,[38, 88, 316],⟨areaIndex (4,8,9),false,(348377/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[39, 21, 317],⟨areaIndex (4,5,9),true,(411357/1000000)⟩⟩, .regular ⟨.polynomial 28,[9],⟨areaIndex (0,1,3),false,(681467/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[16],⟨areaIndex (0,3,4),false,(209507/500000)⟩⟩, .regular ⟨.polynomial 29,[56],⟨areaIndex (0,1,4),false,(657263/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[61],⟨areaIndex (2,4,9),false,(290229/1000000)⟩⟩, .regular ⟨.polynomial 30,[35],⟨areaIndex (2,4,5),false,(411287/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(411287/500000)⟩, ⟨areaIndex (2,4,9),false,(290229/1000000)⟩, ⟨areaIndex (0,1,4),false,(657263/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(209507/500000)⟩, ⟨areaIndex (0,1,3),false,(681467/1000000)⟩, ⟨areaIndex (4,5,9),true,(411357/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(348377/1000000)⟩, ⟨areaIndex (4,5,7),true,(184603/500000)⟩, ⟨areaIndex (2,5,9),true,(60429/125000)⟩,
   ⟨areaIndex (2,4,8),true,(336953/1000000)⟩, ⟨areaIndex (1,4,9),true,(201829/500000)⟩, ⟨areaIndex (1,3,5),true,(740913/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 31,[5],⟨areaIndex (2,5,9),false,(588643/1000000)⟩⟩, .regular ⟨.polynomial 31,[9],⟨areaIndex (4,5,9),false,(64571/125000)⟩⟩,
   .support 74 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [58, 18] ⟨areaIndex (2,4,9),true,(184791/1000000)⟩, .regular ⟨.polynomial 32,[67],⟨areaIndex (3,4,5),false,(290229/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[67],⟨areaIndex (2,3,4),false,(290229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[9, 356, 40, 48, 9],⟨areaIndex (0,1,7),false,(17137/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,3, false⟩,[10, 357, 41, 49, 10],⟨areaIndex (0,3,7),false,(10819/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[11, 358, 42, 50, 9, 10],⟨areaIndex (0,4,7),false,(48287/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[12, 359, 43, 51, 23, 362, 350],⟨areaIndex (2,7,9),true,(70333/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[13, 360, 44, 52, 23, 68],⟨areaIndex (3,4,7),true,(10441/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[331, 50, 369, 53, 376, 21, 65],⟨areaIndex (3,5,7),true,(186549/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[332, 51, 370, 54, 371, 37, 334],⟨areaIndex (5,7,8),true,(112953/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(112953/1000000)⟩, ⟨areaIndex (3,5,7),true,(186549/500000)⟩, ⟨areaIndex (3,4,7),true,(10441/62500)⟩,
   ⟨areaIndex (2,7,9),true,(70333/500000)⟩, ⟨areaIndex (0,4,7),false,(48287/100000)⟩, ⟨areaIndex (0,3,7),false,(10819/31250)⟩,
   ⟨areaIndex (0,1,7),false,(17137/50000)⟩, ⟨areaIndex (2,3,4),false,(290229/1000000)⟩, ⟨areaIndex (3,4,5),false,(290229/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(184791/1000000)⟩, ⟨areaIndex (4,5,9),false,(64571/125000)⟩, ⟨areaIndex (2,5,9),false,(588643/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,0,7, true⟩,[331, 21, 374, 37, 42, 4],⟨areaIndex (0,7,8),false,(224937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[332, 22, 375, 38, 27, 59],⟨areaIndex (3,4,8),true,(138127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[333, 23, 376, 39, 378, 77],⟨areaIndex (4,5,8),true,(110421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[18, 1, 377, 380, 19, 64],⟨areaIndex (1,3,8),false,(127333/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, true⟩,[19, 2, 378, 381, 18, 75],⟨areaIndex (1,4,8),false,(57887/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, true⟩,[20, 3, 379, 382, 34, 12],⟨areaIndex (2,3,8),false,(136301/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, true⟩,[21, 4, 380, 383, 337, 64],⟨areaIndex (2,4,8),false,(227893/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[22, 5, 381, 384, 378, 95, 52],⟨areaIndex (7,8,9),true,(60683/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[12, 43, 88, 382, 396, 377, 376],⟨areaIndex (1,2,8),true,(2364/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,7, false⟩,[13, 44, 89, 383, 14, 93],⟨areaIndex (3,7,8),false,(242821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[6, 44, 46, 373, 396, 388, 382],⟨areaIndex (0,5,7),true,(139429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,4,8, true⟩,[7, 45, 47, 374, 6, 92],⟨areaIndex (4,7,8),false,(220833/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,7,8),false,(220833/1000000)⟩, ⟨areaIndex (0,5,7),true,(139429/1000000)⟩, ⟨areaIndex (3,7,8),false,(242821/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(2364/15625)⟩, ⟨areaIndex (7,8,9),true,(60683/500000)⟩, ⟨areaIndex (2,4,8),false,(227893/500000)⟩,
   ⟨areaIndex (2,3,8),false,(136301/250000)⟩, ⟨areaIndex (1,4,8),false,(57887/200000)⟩, ⟨areaIndex (1,3,8),false,(127333/250000)⟩,
   ⟨areaIndex (4,5,8),true,(110421/1000000)⟩, ⟨areaIndex (3,4,8),true,(138127/1000000)⟩, ⟨areaIndex (0,7,8),false,(224937/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,4,9, false⟩,[6, 46, 359, 53, 25, 355, 30],⟨areaIndex (4,7,9),false,(255247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[25, 32, 56, 365, 367, 356, 80],⟨areaIndex (3,7,9),true,(25067/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[26, 11, 70, 35, 21, 22],⟨areaIndex (3,4,8),false,(54067/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[27, 12, 71, 36, 369, 358, 82],⟨areaIndex (3,8,9),true,(105077/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[9, 51, 363, 368, 94, 53],⟨areaIndex (0,2,7),true,(108993/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[10, 52, 364, 369, 92, 73],⟨areaIndex (2,5,7),true,(46899/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[11, 53, 365, 370, 25, 3],⟨areaIndex (3,4,7),false,(215919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,2,5, false⟩,[30, 52, 22, 1, 30],⟨areaIndex (2,5,7),false,(35743/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[30, 355, 59, 17, 44, 9, 391],⟨areaIndex (0,7,8),true,(1663/10000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[31, 356, 60, 18, 31],⟨areaIndex (4,8,9),false,(313147/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[1, 369],⟨areaIndex (0,2,4),true,(15323/20000)⟩⟩, .regular ⟨.polynomial 36,[370, 23],⟨areaIndex (2,3,5),true,(712803/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(712803/1000000)⟩, ⟨areaIndex (0,2,4),true,(15323/20000)⟩, ⟨areaIndex (4,8,9),false,(313147/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(1663/10000)⟩, ⟨areaIndex (2,5,7),false,(35743/125000)⟩, ⟨areaIndex (3,4,7),false,(215919/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(46899/250000)⟩, ⟨areaIndex (0,2,7),true,(108993/500000)⟩, ⟨areaIndex (3,8,9),true,(105077/500000)⟩,
   ⟨areaIndex (3,4,8),false,(54067/250000)⟩, ⟨areaIndex (3,7,9),true,(25067/200000)⟩, ⟨areaIndex (4,7,9),false,(255247/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 96,[7, 71, 65],⟨areaIndex (0,2,3),true,(591917/1000000)⟩⟩, .regular ⟨.polynomial 39,[402, 399, 23],⟨areaIndex (0,3,4),true,(324127/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[400, 5, 61],⟨areaIndex (0,4,7),true,(410253/1000000)⟩⟩, .regular ⟨.polynomial 41,[390, 389, 29],⟨areaIndex (1,3,4),true,(11033/31250)⟩⟩,
   .regular ⟨.polynomial 97,[391, 81, 29],⟨areaIndex (1,3,5),true,(47123/62500)⟩⟩, .regular ⟨.polynomial 44,[11, 32, 62],⟨areaIndex (2,5,9),true,(98059/200000)⟩⟩,
   .regular ⟨.polynomial 45,[377, 33, 22],⟨areaIndex (2,8,9),true,(44379/125000)⟩⟩, .regular ⟨.polynomial 46,[372, 15, 366],⟨areaIndex (3,5,9),true,(198077/500000)⟩⟩,
   .regular ⟨.polynomial 47,[29, 67, 32],⟨areaIndex (4,5,7),true,(374327/1000000)⟩⟩, .regular ⟨.polynomial 84,[419, 83, 63, 411, 49],⟨areaIndex (0,5,9),true,(225581/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[403, 388, 400, 92, 47],⟨areaIndex (1,2,3),true,(139153/1000000)⟩⟩, .regular ⟨.polynomial 77,[51, 16, 9, 398, 7],⟨areaIndex (0,3,7),false,(331387/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(331387/1000000)⟩, ⟨areaIndex (1,2,3),true,(139153/1000000)⟩, ⟨areaIndex (0,5,9),true,(225581/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(374327/1000000)⟩, ⟨areaIndex (3,5,9),true,(198077/500000)⟩, ⟨areaIndex (2,8,9),true,(44379/125000)⟩,
   ⟨areaIndex (2,5,9),true,(98059/200000)⟩, ⟨areaIndex (1,3,5),true,(47123/62500)⟩, ⟨areaIndex (1,3,4),true,(11033/31250)⟩,
   ⟨areaIndex (0,4,7),true,(410253/1000000)⟩, ⟨areaIndex (0,3,4),true,(324127/1000000)⟩, ⟨areaIndex (0,2,3),true,(591917/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 98,[11, 379, 10, 390, 61],⟨areaIndex (2,3,4),true,(164261/1000000)⟩⟩, .regular ⟨.polynomial 99,[11, 58, 411, 0, 368],⟨areaIndex (3,4,8),true,(70607/500000)⟩⟩,
   .regular ⟨.polynomial 100,[59, 381, 47, 0, 16],⟨areaIndex (2,3,4),true,(183401/1000000)⟩⟩, .regular ⟨.polynomial 55,[86, 401, 12, 402, 20],⟨areaIndex (0,1,7),true,(282541/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[87, 402, 13, 403, 46],⟨areaIndex (3,4,7),true,(35599/200000)⟩⟩, .regular ⟨.polynomial 101,[1, 27, 412, 404, 5],⟨areaIndex (1,7,9),true,(831/6250)⟩⟩,
   .regular ⟨.polynomial 102,[48, 29, 413, 404, 15],⟨areaIndex (1,7,9),false,(192161/1000000)⟩⟩, .regular ⟨.polynomial 103,[16, 390, 22, 395, 31],⟨areaIndex (0,2,7),true,(48561/200000)⟩⟩,
   .regular ⟨.polynomial 86,[17, 30, 415, 3, 8],⟨areaIndex (4,7,9),true,(41023/200000)⟩⟩, .regular ⟨.polynomial 104,[407, 48, 3, 397, 32],⟨areaIndex (1,2,7),true,(6231/62500)⟩⟩,
   .regular ⟨.polynomial 87,[409, 1, 408, 32, 27],⟨areaIndex (1,7,9),true,(14233/100000)⟩⟩, .regular ⟨.polynomial 105,[399, 81, 394, 6, 35],⟨areaIndex (2,3,7),true,(29081/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(29081/200000)⟩, ⟨areaIndex (1,7,9),true,(14233/100000)⟩, ⟨areaIndex (1,2,7),true,(6231/62500)⟩,
   ⟨areaIndex (4,7,9),true,(41023/200000)⟩, ⟨areaIndex (0,2,7),true,(48561/200000)⟩, ⟨areaIndex (1,7,9),false,(192161/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(831/6250)⟩, ⟨areaIndex (3,4,7),true,(35599/200000)⟩, ⟨areaIndex (0,1,7),true,(282541/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(183401/1000000)⟩, ⟨areaIndex (3,4,8),true,(70607/500000)⟩, ⟨areaIndex (2,3,4),true,(164261/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 106,[400, 48, 395, 15, 28],⟨areaIndex (4,7,8),true,(79241/500000)⟩⟩, .regular ⟨.polynomial 107,[426, 49, 28, 390, 39],⟨areaIndex (0,5,8),true,(106953/1000000)⟩⟩,
   .regular ⟨.polynomial 108,[424, 50, 0, 1, 49],⟨areaIndex (4,5,8),true,(24411/200000)⟩⟩, .regular ⟨.polynomial 109,[72, 386, 20, 0, 29],⟨areaIndex (2,5,8),true,(4769/20000)⟩⟩,
   .regular ⟨.polynomial 110,[418, 395, 74, 406, 65],⟨areaIndex (1,3,9),true,(159147/1000000)⟩⟩, .regular ⟨.polynomial 58,[21, 30, 23, 27, 407, 429, 340],⟨areaIndex (0,4,9),true,(259691/500000)⟩⟩,
   .regular ⟨.polynomial 111,[25, 425, 22, 14, 1, 43, 18],⟨areaIndex (1,5,9),true,(308157/500000)⟩⟩, .regular ⟨.polynomial 80,[16, 426, 398, 11, 409, 28, 19],⟨areaIndex (2,4,9),true,(117371/500000)⟩⟩,
   .regular ⟨.polynomial 12,[67, 20, 32, 427, 410, 45, 24],⟨areaIndex (0,2,7),false,(292339/1000000)⟩⟩, .regular ⟨.polynomial 12,[33, 428, 25, 13, 411, 46, 21],⟨areaIndex (2,5,9),true,(132357/250000)⟩⟩,
   .regular ⟨.polynomial 112,[13, 435, 44, 432, 401, 37, 39],⟨areaIndex (0,8,9),true,(106979/500000)⟩⟩, .regular ⟨.polynomial 59,[32, 6, 430, 31, 5, 422, 75],⟨areaIndex (4,7,9),true,(21487/100000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(21487/100000)⟩, ⟨areaIndex (0,8,9),true,(106979/500000)⟩, ⟨areaIndex (2,5,9),true,(132357/250000)⟩,
   ⟨areaIndex (0,2,7),false,(292339/1000000)⟩, ⟨areaIndex (2,4,9),true,(117371/500000)⟩, ⟨areaIndex (1,5,9),true,(308157/500000)⟩,
   ⟨areaIndex (0,4,9),true,(259691/500000)⟩, ⟨areaIndex (1,3,9),true,(159147/1000000)⟩, ⟨areaIndex (2,5,8),true,(4769/20000)⟩,
   ⟨areaIndex (4,5,8),true,(24411/200000)⟩, ⟨areaIndex (0,5,8),true,(106953/1000000)⟩, ⟨areaIndex (4,7,8),true,(79241/500000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 60,[49, 7, 431, 31, 26, 423, 76],⟨areaIndex (5,7,9),true,(166241/1000000)⟩⟩, .regular ⟨.polynomial 13,[61, 26, 408, 32, 9, 424, 57],⟨areaIndex (2,5,7),true,(212067/1000000)⟩⟩,
   .regular ⟨.polynomial 113,[405, 16, 6, 425, 416, 424, 19],⟨areaIndex (2,3,4),true,(103433/500000)⟩⟩, .regular ⟨.polynomial 114,[404, 7, 398, 0, 31, 84, 75],⟨areaIndex (3,8,9),true,(42441/200000)⟩⟩,
   .regular ⟨.polynomial 62,[38, 411, 438, 16, 441, 416, 7],⟨areaIndex (3,4,8),true,(89477/500000)⟩⟩, .regular ⟨.polynomial 115,[441, 412, 15, 417, 439, 3, 8],⟨areaIndex (4,5,8),true,(131073/1000000)⟩⟩,
   .regular ⟨.polynomial 116,[44, 9, 440, 69, 7, 418, 413],⟨areaIndex (0,4,9),false,(157433/250000)⟩⟩, .regular ⟨.polynomial 89,[2, 70, 3, 419, 410, 414, 45],⟨areaIndex (2,3,7),true,(171027/1000000)⟩⟩,
   .regular ⟨.polynomial 117,[41, 403, 8, 18, 439, 2, 1],⟨areaIndex (5,7,8),true,(116437/1000000)⟩⟩, .regular ⟨.polynomial 63,[41, 0, 431, 410, 432, 3, 50],⟨areaIndex (1,5,8),true,(286901/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[24, 405, 417, 15, 61, 9, 81],⟨areaIndex (1,7,8),true,(3117/20000)⟩⟩, .regular ⟨.polynomial 118,[8, 406, 6, 13, 92, 39, 81],⟨areaIndex (2,3,8),true,(23953/50000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(23953/50000)⟩, ⟨areaIndex (1,7,8),true,(3117/20000)⟩, ⟨areaIndex (1,5,8),true,(286901/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(116437/1000000)⟩, ⟨areaIndex (2,3,7),true,(171027/1000000)⟩, ⟨areaIndex (0,4,9),false,(157433/250000)⟩,
   ⟨areaIndex (4,5,8),true,(131073/1000000)⟩, ⟨areaIndex (3,4,8),true,(89477/500000)⟩, ⟨areaIndex (3,8,9),true,(42441/200000)⟩,
   ⟨areaIndex (2,3,4),true,(103433/500000)⟩, ⟨areaIndex (2,5,7),true,(212067/1000000)⟩, ⟨areaIndex (5,7,9),true,(166241/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 118,[9, 407, 7, 14, 93, 40, 66],⟨areaIndex (4,5,9),true,(226949/500000)⟩⟩, .regular ⟨.polynomial 64,[63, 84, 5, 408, 420, 41, 1],⟨areaIndex (5,7,9),false,(188259/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[426, 409, 421, 1, 95, 13, 85],⟨areaIndex (4,7,8),true,(45391/250000)⟩⟩, .regular ⟨.polynomial 91,[34, 410, 0, 43, 10, 14, 85],⟨areaIndex (3,7,8),true,(57219/250000)⟩⟩,
   .regular ⟨.polynomial 19,[92, 2, 454, 29, 462, 62, 447],⟨areaIndex (1,3,5),false,(827163/1000000)⟩⟩, .regular ⟨.polynomial 119,[0, 7, 418],⟨areaIndex (1,3,8),false,(223631/500000)⟩⟩,
   .regular ⟨.polynomial 120,[0, 7, 2],⟨areaIndex (1,3,7),false,(7817/125000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(7817/125000)⟩, ⟨areaIndex (1,3,8),false,(223631/500000)⟩, ⟨areaIndex (1,3,5),false,(827163/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(57219/250000)⟩, ⟨areaIndex (4,7,8),true,(45391/250000)⟩, ⟨areaIndex (5,7,9),false,(188259/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(226949/500000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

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
  have hb13 := replayFast_sound hs hx hr hb12 steps12_checked
  have hb14 := replayFast_sound hs hx hr hb13 steps13_checked
  have hb15 := replayFast_sound hs hx hr hb14 steps14_checked
  have hb16 := replayFast_sound hs hx hr hb15 steps15_checked
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hb18 := replayFast_sound hs hx hr hb17 steps17_checked
  have hb19 := replayFast_sound hs hx hr hb18 steps18_checked
  have hb20 := replayFast_sound hs hx hr hb19 steps19_checked
  have hb21 := replayFast_sound hs hx hr hb20 steps20_checked
  have hb22 := replayFast_sound hs hx hr hb21 steps21_checked
  have hb23 := replayFast_sound hs hx hr hb22 steps22_checked
  have hb24 := replayFast_sound hs hx hr hb23 steps23_checked
  have hb25 := replayFast_sound hs hx hr hb24 steps24_checked
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  have hb27 := replayFast_sound hs hx hr hb26 steps26_checked
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  have hb29 := replayFast_sound hs hx hr hb28 steps28_checked
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  exact false_of_endpoints (l := 442) (u := 0)
    (index := areaIndex (1,3,7)) (low := (93/1000))
    (high := (7817/125000)) hb34
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmppppmpmStage0
