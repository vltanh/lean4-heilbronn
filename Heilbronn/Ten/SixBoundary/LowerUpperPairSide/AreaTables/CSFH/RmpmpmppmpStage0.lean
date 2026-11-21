module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmpmppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmppmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(721/1000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((28043/100000),(907/1000)), ((120139/1000000),(138613/200000)), ((21133/200000),(788577/1000000)), ((398863/1000000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(157/250))]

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
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true, Bracket.fact (1,4,7) false,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(173907727/200000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(171601/250000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,9),false,(142234073/200000000)⟩, ⟨areaIndex (0,1,4),false,(10002339/12500000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (173907727/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (171601/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (142234073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (10002339/12500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (2,3,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨8,0,1,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨8,0,2,4,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 3 2 4 5 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 7 0 1 4 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 3 5 1 2 4 7

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,1,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,2,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,3,4,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,4,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,4,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,4,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,4,7,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def terms22 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation29 : Relation := .fan (0,1,3) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,1,4) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,2,4) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (1,4,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (1,8,9) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (2,3,4) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (2,4,5) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (2,8,9) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 4 7 1 2 3 5

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (2,3,5,7)

def clause40 : Clause := [(relation40.index facts true).getD []]

def terms41 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(0,2,9)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation42 : Relation := .six 2 4 3 5 7 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (1,3,7,8)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (3,5,7,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def terms45 : SignedPoly := [((-1),[(0,4,9),(0,1,4)]), ((20164/15625),[(0,4,9)]), ((-20164/15625),[(1,4,9)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 1)
        (c := 2) (d := 9) (e := 4) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (38/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation46 : Relation := .six 2 4 0 7 8 9

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 2 7 0 1 3 4

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (0,7,8,9)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (0,4,7,8)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 4 7 0 1 2 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (2,4,9) 7

def clause51 : Clause := [(relation51.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   clause22_holds S hbox hs,
   clause23_holds S hbox hs,
   clause24_holds S hbox hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   clause45_holds S hs,
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 54, 14],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 0,[7, 55, 50],⟨areaIndex (4,8,9),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[2, 35, 29],⟨areaIndex (3,5,7),false,(194851/250000)⟩⟩, .regular ⟨.polynomial 2,[67, 56, 65, 62, 12],⟨areaIndex (0,1,9),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 3,[38, 34, 37, 35, 5],⟨areaIndex (2,5,7),true,(20813/200000)⟩⟩, .regular ⟨.polynomial 4,[59, 43, 58, 44, 16],⟨areaIndex (4,8,9),true,(28271/250000)⟩⟩,
   .regular ⟨.polynomial 5,[52, 26, 48, 1, 6],⟨areaIndex (1,5,7),true,(50843/500000)⟩⟩, .regular ⟨.polynomial 6,[49, 20, 0, 26, 4],⟨areaIndex (1,5,8),true,(47471/500000)⟩⟩,
   .regular ⟨.polynomial 7,[42, 21, 3, 27, 5],⟨areaIndex (2,5,8),true,(47613/500000)⟩⟩, .regular ⟨.polynomial 8,[63, 44, 58, 48, 7],⟨areaIndex (0,1,8),true,(51063/500000)⟩⟩,
   .regular ⟨.polynomial 9,[64, 35, 59, 39, 8],⟨areaIndex (0,2,8),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 10,[7, 39, 64, 54, 13],⟨areaIndex (0,2,9),true,(1628/15625)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(1628/15625)⟩, ⟨areaIndex (0,2,8),true,(51063/500000)⟩, ⟨areaIndex (0,1,8),true,(51063/500000)⟩,
   ⟨areaIndex (2,5,8),true,(47613/500000)⟩, ⟨areaIndex (1,5,8),true,(47471/500000)⟩, ⟨areaIndex (1,5,7),true,(50843/500000)⟩,
   ⟨areaIndex (4,8,9),true,(28271/250000)⟩, ⟨areaIndex (2,5,7),true,(20813/200000)⟩, ⟨areaIndex (0,1,9),true,(25661/250000)⟩,
   ⟨areaIndex (3,5,7),false,(194851/250000)⟩, ⟨areaIndex (4,8,9),false,(508137/1000000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[65, 24, 62, 6, 11],⟨areaIndex (4,7,9),true,(27033/250000)⟩⟩, .regular ⟨.polynomial 12,[44, 54, 30, 61, 43, 55, 18],⟨areaIndex (2,5,7),true,(130197/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[76, 40, 67, 59, 10, 44, 16],⟨areaIndex (0,2,7),true,(111857/1000000)⟩⟩, .regular ⟨.polynomial 14,[62, 35, 45, 57, 60, 39, 15],⟨areaIndex (1,4,7),true,(10269/100000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 70, 55],⟨areaIndex (0,1,4),true,(144063/500000)⟩⟩, .regular ⟨.polynomial 16,[6, 71, 46],⟨areaIndex (0,2,4),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 17,[59, 2, 41],⟨areaIndex (1,3,4),true,(28869/100000)⟩⟩, .regular ⟨.polynomial 18,[58, 11, 35],⟨areaIndex (1,4,5),true,(140471/500000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 56, 7],⟨areaIndex (1,4,9),true,(151911/500000)⟩⟩, .regular ⟨.polynomial 20,[50, 12, 37],⟨areaIndex (2,4,5),true,(140613/500000)⟩⟩,
   .regular ⟨.polynomial 21,[52, 48, 9],⟨areaIndex (2,4,9),true,(73533/250000)⟩⟩, .regular ⟨.polynomial 22,[81],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (2,4,9),true,(73533/250000)⟩, ⟨areaIndex (2,4,5),true,(140613/500000)⟩,
   ⟨areaIndex (1,4,9),true,(151911/500000)⟩, ⟨areaIndex (1,4,5),true,(140471/500000)⟩, ⟨areaIndex (1,3,4),true,(28869/100000)⟩,
   ⟨areaIndex (0,2,4),true,(144063/500000)⟩, ⟨areaIndex (0,1,4),true,(144063/500000)⟩, ⟨areaIndex (1,4,7),true,(10269/100000)⟩,
   ⟨areaIndex (0,2,7),true,(111857/1000000)⟩, ⟨areaIndex (2,5,7),true,(130197/1000000)⟩, ⟨areaIndex (4,7,9),true,(27033/250000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[5],⟨areaIndex (0,1,4),false,(71131/100000)⟩⟩, .regular ⟨.polynomial 23,[8],⟨areaIndex (1,3,4),false,(355937/500000)⟩⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (2,4,5),false,(176467/250000)⟩⟩, .regular ⟨.polynomial 25,[51],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 25,[62],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 26,[7],⟨areaIndex (2,3,4),false,(359387/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[5, 69, 84, 20, 26, 36],⟨areaIndex (0,8,9),false,(636571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[6, 70, 85, 21, 7, 5],⟨areaIndex (1,3,8),false,(625423/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[7, 71, 86, 22, 85, 11],⟨areaIndex (4,8,9),true,(130459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[2, 45, 83, 84, 91, 55, 54],⟨areaIndex (3,4,7),true,(120173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[3, 46, 84, 85, 87, 1],⟨areaIndex (4,7,9),true,(120449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[3, 53, 72, 76, 78, 67, 60],⟨areaIndex (2,7,9),true,(60329/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(60329/500000)⟩, ⟨areaIndex (4,7,9),true,(120449/1000000)⟩, ⟨areaIndex (3,4,7),true,(120173/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(130459/1000000)⟩, ⟨areaIndex (1,3,8),false,(625423/1000000)⟩, ⟨areaIndex (0,8,9),false,(636571/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(359387/500000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,4,5),false,(176467/250000)⟩, ⟨areaIndex (1,3,4),false,(355937/500000)⟩, ⟨areaIndex (0,1,4),false,(71131/100000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[39, 52, 28, 75, 81, 66, 22],⟨areaIndex (2,7,8),true,(24231/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 3, 67, 70, 101, 100, 20],⟨areaIndex (0,1,7),true,(17789/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 4, 68, 71, 84, 80, 18],⟨areaIndex (1,5,7),true,(97539/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 5, 69, 72, 83, 79, 78],⟨areaIndex (1,7,8),true,(23413/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 6, 70, 73, 12, 64],⟨areaIndex (3,5,7),false,(33013/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 7, 71, 74, 14, 12],⟨areaIndex (4,5,7),false,(562801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 55, 60, 61, 76, 28],⟨areaIndex (2,5,8),true,(116091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[1, 56, 58, 59, 26, 104, 5],⟨areaIndex (0,1,8),true,(8337/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 57, 59, 60, 26, 104, 29],⟨areaIndex (0,2,8),true,(128359/1000000)⟩⟩, .regular ⟨.polynomial 27,[5, 58],⟨areaIndex (1,3,5),true,(143383/200000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 59],⟨areaIndex (2,3,5),true,(348387/500000)⟩⟩, .regular ⟨.polynomial 29,[9, 103, 88],⟨areaIndex (0,1,3),true,(41039/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(41039/125000)⟩, ⟨areaIndex (2,3,5),true,(348387/500000)⟩, ⟨areaIndex (1,3,5),true,(143383/200000)⟩,
   ⟨areaIndex (0,2,8),true,(128359/1000000)⟩, ⟨areaIndex (0,1,8),true,(8337/62500)⟩, ⟨areaIndex (2,5,8),true,(116091/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(562801/1000000)⟩, ⟨areaIndex (3,5,7),false,(33013/50000)⟩, ⟨areaIndex (1,7,8),true,(23413/200000)⟩,
   ⟨areaIndex (1,5,7),true,(97539/500000)⟩, ⟨areaIndex (0,1,7),true,(17789/125000)⟩, ⟨areaIndex (2,7,8),true,(24231/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[4, 102, 87],⟨areaIndex (0,1,4),true,(9981/31250)⟩⟩, .regular ⟨.polynomial 31,[4, 103, 78],⟨areaIndex (0,2,4),true,(314359/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[34, 86, 15],⟨areaIndex (1,4,9),true,(316139/1000000)⟩⟩, .regular ⟨.polynomial 33,[11, 87, 63],⟨areaIndex (1,8,9),true,(60613/200000)⟩⟩,
   .regular ⟨.polynomial 34,[85, 82, 18],⟨areaIndex (2,3,4),true,(306173/1000000)⟩⟩, .regular ⟨.polynomial 35,[82, 10, 69],⟨areaIndex (2,4,5),true,(302091/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[17, 18, 66],⟨areaIndex (2,8,9),true,(155291/500000)⟩⟩, .regular ⟨.polynomial 2,[119, 108, 6, 43, 64],⟨areaIndex (0,1,9),true,(1387/12500)⟩⟩,
   .regular ⟨.polynomial 37,[120, 10, 117, 104, 32],⟨areaIndex (1,2,5),true,(26117/250000)⟩⟩, .regular ⟨.polynomial 4,[111, 6, 110, 96, 32],⟨areaIndex (4,8,9),true,(13207/100000)⟩⟩,
   .regular ⟨.polynomial 38,[119, 11, 115, 1, 62],⟨areaIndex (0,2,5),true,(94879/1000000)⟩⟩, .regular ⟨.polynomial 6,[13, 72, 20, 78, 18],⟨areaIndex (1,5,8),true,(128457/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(128457/1000000)⟩, ⟨areaIndex (0,2,5),true,(94879/1000000)⟩, ⟨areaIndex (4,8,9),true,(13207/100000)⟩,
   ⟨areaIndex (1,2,5),true,(26117/250000)⟩, ⟨areaIndex (0,1,9),true,(1387/12500)⟩, ⟨areaIndex (2,8,9),true,(155291/500000)⟩,
   ⟨areaIndex (2,4,5),true,(302091/1000000)⟩, ⟨areaIndex (2,3,4),true,(306173/1000000)⟩, ⟨areaIndex (1,8,9),true,(60613/200000)⟩,
   ⟨areaIndex (1,4,9),true,(316139/1000000)⟩, ⟨areaIndex (0,2,4),true,(314359/1000000)⟩, ⟨areaIndex (0,1,4),true,(9981/31250)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 7,[13, 73, 46, 79, 19],⟨areaIndex (2,5,8),true,(116481/1000000)⟩⟩, .regular ⟨.polynomial 11,[114, 73, 111, 3, 30],⟨areaIndex (4,7,9),true,(30171/250000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 103, 79, 110, 92, 16, 36],⟨areaIndex (2,5,7),true,(42393/250000)⟩⟩, .regular ⟨.polynomial 13,[14, 27, 116, 108, 7, 93, 65],⟨areaIndex (0,2,7),true,(317/2500)⟩⟩,
   .regular ⟨.polynomial 39,[112, 81, 18, 94, 7, 30, 36],⟨areaIndex (1,4,7),true,(57979/500000)⟩⟩, .regular ⟨.polynomial 17,[106, 0, 31],⟨areaIndex (1,3,4),true,(329131/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[105, 6, 82],⟨areaIndex (1,4,5),true,(314457/1000000)⟩⟩, .regular ⟨.polynomial 19,[2, 103, 5],⟨areaIndex (1,4,9),true,(164821/500000)⟩⟩,
   .regular ⟨.polynomial 40,[40, 101, 5],⟨areaIndex (3,5,7),false,(161107/250000)⟩⟩, .regular ⟨.polynomial 20,[98, 8, 85],⟨areaIndex (2,4,5),true,(302481/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[100, 34, 8],⟨areaIndex (2,4,9),true,(167171/500000)⟩⟩, .regular ⟨.polynomial 23,[5],⟨areaIndex (0,1,4),false,(670869/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(670869/1000000)⟩, ⟨areaIndex (2,4,9),true,(167171/500000)⟩, ⟨areaIndex (2,4,5),true,(302481/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(161107/250000)⟩, ⟨areaIndex (1,4,9),true,(164821/500000)⟩, ⟨areaIndex (1,4,5),true,(314457/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(329131/1000000)⟩, ⟨areaIndex (1,4,7),true,(57979/500000)⟩, ⟨areaIndex (0,2,7),true,(317/2500)⟩,
   ⟨areaIndex (2,5,7),true,(42393/250000)⟩, ⟨areaIndex (4,7,9),true,(30171/250000)⟩, ⟨areaIndex (2,5,8),true,(116481/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 23,[23],⟨areaIndex (1,3,4),false,(21269/31250)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,4,9),false,(697519/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (2,4,5),false,(332829/500000)⟩⟩, .support 41 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [20, 44] ⟨areaIndex (0,2,9),true,(117319/1000000)⟩,
   .regular ⟨.polynomial 25,[29],⟨areaIndex (3,4,5),false,(151613/500000)⟩⟩, .regular ⟨.polynomial 26,[7],⟨areaIndex (2,3,4),false,(697519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[6, 117, 132, 34, 22, 84],⟨areaIndex (0,8,9),false,(124147/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[7, 118, 133, 35, 55, 6],⟨areaIndex (1,3,8),false,(30651/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,9, true⟩,[8, 119, 134, 36, 90, 82],⟨areaIndex (1,8,9),false,(46559/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[9, 120, 135, 37, 134, 13],⟨areaIndex (4,8,9),true,(141903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[89, 101, 134, 137, 146, 130, 25],⟨areaIndex (1,2,8),true,(94211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[89, 1, 132, 137, 91, 9],⟨areaIndex (2,8,9),false,(77753/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(77753/125000)⟩, ⟨areaIndex (1,2,8),true,(94211/1000000)⟩, ⟨areaIndex (4,8,9),true,(141903/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(46559/62500)⟩, ⟨areaIndex (1,3,8),false,(30651/50000)⟩, ⟨areaIndex (0,8,9),false,(124147/200000)⟩,
   ⟨areaIndex (2,3,4),false,(697519/1000000)⟩, ⟨areaIndex (3,4,5),false,(151613/500000)⟩, ⟨areaIndex (0,2,9),true,(117319/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(332829/500000)⟩, ⟨areaIndex (2,4,9),false,(697519/1000000)⟩, ⟨areaIndex (1,3,4),false,(21269/31250)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[5, 96, 134, 135, 148, 1, 127],⟨areaIndex (1,2,7),true,(93181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[6, 97, 135, 136, 138, 3],⟨areaIndex (4,7,9),true,(31309/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[6, 104, 46, 127, 129, 118, 31],⟨areaIndex (2,7,9),true,(15751/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[90, 103, 27, 126, 2, 117, 24],⟨areaIndex (2,7,8),true,(12637/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[7, 100, 124, 48, 22, 110, 109],⟨areaIndex (3,4,7),true,(61239/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[11, 0, 119, 122, 153, 41, 40],⟨areaIndex (0,1,7),true,(77279/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[12, 1, 120, 123, 33, 44, 23],⟨areaIndex (1,5,7),true,(214123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[13, 2, 121, 124, 16, 14],⟨areaIndex (4,5,7),false,(66073/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[18, 6, 5, 122, 9, 131, 40],⟨areaIndex (1,7,8),true,(4849/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 105, 6, 5, 40, 115, 114],⟨areaIndex (3,4,7),true,(124871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[25, 107, 112, 113, 47, 31],⟨areaIndex (2,5,8),true,(5001/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 108, 110, 111, 46, 156, 5],⟨areaIndex (0,1,8),true,(71831/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(71831/500000)⟩, ⟨areaIndex (2,5,8),true,(5001/40000)⟩, ⟨areaIndex (3,4,7),true,(124871/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(4849/40000)⟩, ⟨areaIndex (4,5,7),false,(66073/125000)⟩, ⟨areaIndex (1,5,7),true,(214123/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(77279/500000)⟩, ⟨areaIndex (3,4,7),true,(61239/500000)⟩, ⟨areaIndex (2,7,8),true,(12637/125000)⟩,
   ⟨areaIndex (2,7,9),true,(15751/125000)⟩, ⟨areaIndex (4,7,9),true,(31309/250000)⟩, ⟨areaIndex (1,2,7),true,(93181/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 109, 111, 112, 46, 37, 32],⟨areaIndex (0,2,8),true,(13911/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 110, 112, 113, 144, 40, 12],⟨areaIndex (1,2,8),true,(95049/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 111],⟨areaIndex (1,3,5),true,(28843/40000)⟩⟩, .regular ⟨.polynomial 28,[11, 112],⟨areaIndex (2,3,5),true,(350473/500000)⟩⟩,
   .regular ⟨.polynomial 29,[10, 156, 141],⟨areaIndex (0,1,3),true,(170279/500000)⟩⟩, .regular ⟨.polynomial 30,[5, 155, 140],⟨areaIndex (0,1,4),true,(164831/500000)⟩⟩,
   .regular ⟨.polynomial 31,[5, 156, 131],⟨areaIndex (0,2,4),true,(32511/100000)⟩⟩, .regular ⟨.polynomial 32,[38, 139, 17],⟨areaIndex (1,4,9),true,(167097/500000)⟩⟩,
   .regular ⟨.polynomial 34,[137, 134, 10],⟨areaIndex (2,3,4),true,(310871/1000000)⟩⟩, .regular ⟨.polynomial 35,[134, 10, 121],⟨areaIndex (2,4,5),true,(12441/40000)⟩⟩,
   .regular ⟨.polynomial 36,[18, 19, 118],⟨areaIndex (2,8,9),true,(40013/125000)⟩⟩, .regular ⟨.polynomial 2,[171, 160, 5, 31, 116],⟨areaIndex (0,1,9),true,(58541/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(58541/500000)⟩, ⟨areaIndex (2,8,9),true,(40013/125000)⟩, ⟨areaIndex (2,4,5),true,(12441/40000)⟩,
   ⟨areaIndex (2,3,4),true,(310871/1000000)⟩, ⟨areaIndex (1,4,9),true,(167097/500000)⟩, ⟨areaIndex (0,2,4),true,(32511/100000)⟩,
   ⟨areaIndex (0,1,4),true,(164831/500000)⟩, ⟨areaIndex (0,1,3),true,(170279/500000)⟩, ⟨areaIndex (2,3,5),true,(350473/500000)⟩,
   ⟨areaIndex (1,3,5),true,(28843/40000)⟩, ⟨areaIndex (1,2,8),true,(95049/1000000)⟩, ⟨areaIndex (0,2,8),true,(13911/100000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 37,[172, 9, 169, 156, 84],⟨areaIndex (1,2,5),true,(21001/200000)⟩⟩, .regular ⟨.polynomial 4,[163, 5, 162, 148, 37],⟨areaIndex (4,8,9),true,(71267/500000)⟩⟩,
   .regular ⟨.polynomial 38,[171, 10, 167, 1, 114],⟨areaIndex (0,2,5),true,(47711/500000)⟩⟩, .regular ⟨.polynomial 6,[12, 124, 20, 130, 42],⟨areaIndex (1,5,8),true,(67481/500000)⟩⟩,
   .regular ⟨.polynomial 7,[12, 125, 49, 131, 43],⟨areaIndex (2,5,8),true,(125627/1000000)⟩⟩, .regular ⟨.polynomial 11,[166, 125, 163, 3, 34],⟨areaIndex (4,7,9),true,(125331/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 155, 131, 162, 144, 15, 41],⟨areaIndex (2,5,7),true,(11197/62500)⟩⟩, .regular ⟨.polynomial 42,[135, 144, 128, 10, 134, 145, 40],⟨areaIndex (3,7,8),true,(23851/250000)⟩⟩,
   .regular ⟨.polynomial 13,[14, 29, 169, 31, 8, 146, 118],⟨areaIndex (0,2,7),true,(26187/200000)⟩⟩, .regular ⟨.polynomial 39,[165, 134, 18, 147, 8, 23, 89],⟨areaIndex (1,4,7),true,(117/1000)⟩⟩,
   .regular ⟨.polynomial 17,[159, 0, 24],⟨areaIndex (1,3,4),true,(334871/1000000)⟩⟩, .regular ⟨.polynomial 43,[160, 26, 3],⟨areaIndex (1,3,8),true,(309629/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(309629/1000000)⟩, ⟨areaIndex (1,3,4),true,(334871/1000000)⟩, ⟨areaIndex (1,4,7),true,(117/1000)⟩,
   ⟨areaIndex (0,2,7),true,(26187/200000)⟩, ⟨areaIndex (3,7,8),true,(23851/250000)⟩, ⟨areaIndex (2,5,7),true,(11197/62500)⟩,
   ⟨areaIndex (4,7,9),true,(125331/1000000)⟩, ⟨areaIndex (2,5,8),true,(125627/1000000)⟩, ⟨areaIndex (1,5,8),true,(67481/500000)⟩,
   ⟨areaIndex (0,2,5),true,(47711/500000)⟩, ⟨areaIndex (4,8,9),true,(71267/500000)⟩, ⟨areaIndex (1,2,5),true,(21001/200000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 18,[159, 8, 136],⟨areaIndex (1,4,5),true,(160481/500000)⟩⟩, .regular ⟨.polynomial 19,[3, 157, 7],⟨areaIndex (1,4,9),true,(335331/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[94, 155, 7],⟨areaIndex (3,5,7),false,(19839/31250)⟩⟩, .regular ⟨.polynomial 20,[152, 10, 139],⟨areaIndex (2,4,5),true,(311627/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[154, 37, 10],⟨areaIndex (2,4,9),true,(344339/1000000)⟩⟩, .regular ⟨.polynomial 44,[144, 9, 138],⟨areaIndex (3,5,7),true,(70351/250000)⟩⟩,
   .regular ⟨.polynomial 23,[7],⟨areaIndex (0,1,4),false,(665129/1000000)⟩⟩, .regular ⟨.polynomial 23,[25],⟨areaIndex (1,3,4),false,(335169/500000)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,9),false,(688373/1000000)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,5),false,(655661/1000000)⟩⟩,
   .support 41 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [23, 51] ⟨areaIndex (0,2,9),true,(125871/1000000)⟩, .regular ⟨.polynomial 25,[31],⟨areaIndex (3,4,5),false,(149527/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(149527/500000)⟩, ⟨areaIndex (0,2,9),true,(125871/1000000)⟩, ⟨areaIndex (2,4,5),false,(655661/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(688373/1000000)⟩, ⟨areaIndex (1,3,4),false,(335169/500000)⟩, ⟨areaIndex (0,1,4),false,(665129/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(70351/250000)⟩, ⟨areaIndex (2,4,9),true,(344339/1000000)⟩, ⟨areaIndex (2,4,5),true,(311627/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(19839/31250)⟩, ⟨areaIndex (1,4,9),true,(335331/1000000)⟩, ⟨areaIndex (1,4,5),true,(160481/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 26,[8],⟨areaIndex (2,3,4),false,(688373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[6, 172, 187, 37, 25, 139],⟨areaIndex (0,8,9),false,(617641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[7, 173, 188, 38, 187, 12],⟨areaIndex (4,8,9),true,(143923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[141, 0, 184, 189, 143, 6],⟨areaIndex (2,8,9),false,(307657/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[2, 148, 186, 187, 200, 38, 179],⟨areaIndex (1,2,7),true,(23327/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[9, 43, 19, 178, 180, 169, 12],⟨areaIndex (2,7,9),true,(127869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[141, 154, 26, 177, 1, 168, 23],⟨areaIndex (2,7,8),true,(2553/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 45, 169, 172, 203, 38, 37],⟨areaIndex (0,1,7),true,(79209/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 46, 170, 173, 31, 41, 19],⟨areaIndex (1,5,7),true,(54353/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[8, 47, 171, 174, 43, 21, 180],⟨areaIndex (1,7,8),true,(61319/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[114, 16, 27, 175, 12, 10],⟨areaIndex (4,5,7),false,(103599/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[7, 155, 5, 4, 38, 165, 164],⟨areaIndex (3,4,7),true,(125929/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(125929/1000000)⟩, ⟨areaIndex (4,5,7),false,(103599/200000)⟩, ⟨areaIndex (1,7,8),true,(61319/500000)⟩,
   ⟨areaIndex (1,5,7),true,(54353/250000)⟩, ⟨areaIndex (0,1,7),true,(79209/500000)⟩, ⟨areaIndex (2,7,8),true,(2553/25000)⟩,
   ⟨areaIndex (2,7,9),true,(127869/1000000)⟩, ⟨areaIndex (1,2,7),true,(23327/250000)⟩, ⟨areaIndex (2,8,9),false,(307657/500000)⟩,
   ⟨areaIndex (4,8,9),true,(143923/1000000)⟩, ⟨areaIndex (0,8,9),false,(617641/1000000)⟩, ⟨areaIndex (2,3,4),false,(688373/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[21, 157, 28, 163, 44, 29],⟨areaIndex (2,5,8),true,(128927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[2, 158, 160, 161, 43, 206, 5],⟨areaIndex (0,1,8),true,(73617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 159, 161, 162, 43, 35, 29],⟨areaIndex (0,2,8),true,(28607/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 160, 162, 163, 194, 38, 10],⟨areaIndex (1,2,8),true,(9521/100000)⟩⟩,
   .support 45 ⟨areaIndex (0,4,9), areaIndex (0,1,4), areaIndex (1,4,9), (20164/15625)⟩ [201, 21] ⟨areaIndex (1,4,9),true,(84077/250000)⟩, .regular ⟨.polynomial 27,[7, 162],⟨areaIndex (1,3,5),true,(90311/125000)⟩⟩,
   .regular ⟨.polynomial 28,[11, 163],⟨areaIndex (2,3,5),true,(70197/100000)⟩⟩, .regular ⟨.polynomial 29,[11, 207, 192],⟨areaIndex (0,1,3),true,(172209/500000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 206, 191],⟨areaIndex (0,1,4),true,(166617/500000)⟩⟩, .regular ⟨.polynomial 31,[6, 207, 182],⟨areaIndex (0,2,4),true,(65807/200000)⟩⟩,
   .regular ⟨.polynomial 34,[187, 184, 10],⟨areaIndex (2,3,4),true,(311929/1000000)⟩⟩, .regular ⟨.polynomial 35,[184, 10, 171],⟨areaIndex (2,4,5),true,(314927/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(314927/1000000)⟩, ⟨areaIndex (2,3,4),true,(311929/1000000)⟩, ⟨areaIndex (0,2,4),true,(65807/200000)⟩,
   ⟨areaIndex (0,1,4),true,(166617/500000)⟩, ⟨areaIndex (0,1,3),true,(172209/500000)⟩, ⟨areaIndex (2,3,5),true,(70197/100000)⟩,
   ⟨areaIndex (1,3,5),true,(90311/125000)⟩, ⟨areaIndex (1,4,9),true,(84077/250000)⟩, ⟨areaIndex (1,2,8),true,(9521/100000)⟩,
   ⟨areaIndex (0,2,8),true,(28607/200000)⟩, ⟨areaIndex (0,1,8),true,(73617/500000)⟩, ⟨areaIndex (2,5,8),true,(128927/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 36,[17, 18, 168],⟨areaIndex (2,8,9),true,(322989/1000000)⟩⟩, .regular ⟨.polynomial 2,[221, 210, 4, 26, 166],⟨areaIndex (0,1,9),true,(12079/100000)⟩⟩,
   .regular ⟨.polynomial 37,[222, 8, 219, 206, 134],⟨areaIndex (1,2,5),true,(105187/1000000)⟩⟩, .regular ⟨.polynomial 4,[213, 10, 212, 198, 32],⟨areaIndex (4,8,9),true,(7203/50000)⟩⟩,
   .regular ⟨.polynomial 38,[221, 9, 217, 1, 164],⟨areaIndex (0,2,5),true,(95569/1000000)⟩⟩, .regular ⟨.polynomial 6,[11, 174, 20, 180, 38],⟨areaIndex (1,5,8),true,(137687/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[11, 175, 47, 181, 39],⟨areaIndex (2,5,8),true,(129077/1000000)⟩⟩, .regular ⟨.polynomial 11,[216, 175, 213, 3, 29],⟨areaIndex (4,7,9),true,(126189/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 205, 181, 212, 194, 14, 36],⟨areaIndex (2,5,7),true,(91317/500000)⟩⟩, .regular ⟨.polynomial 46,[177, 11, 214, 195, 215, 194, 36],⟨areaIndex (0,7,8),true,(9471/100000)⟩⟩,
   .regular ⟨.polynomial 42,[40, 195, 179, 11, 185, 196, 36],⟨areaIndex (3,7,8),true,(1947/20000)⟩⟩, .regular ⟨.polynomial 47,[15, 197, 225, 30, 14, 200, 39],⟨areaIndex (0,2,7),true,(2657/20000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(2657/20000)⟩, ⟨areaIndex (3,7,8),true,(1947/20000)⟩, ⟨areaIndex (0,7,8),true,(9471/100000)⟩,
   ⟨areaIndex (2,5,7),true,(91317/500000)⟩, ⟨areaIndex (4,7,9),true,(126189/1000000)⟩, ⟨areaIndex (2,5,8),true,(129077/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(137687/1000000)⟩, ⟨areaIndex (0,2,5),true,(95569/1000000)⟩, ⟨areaIndex (4,8,9),true,(7203/50000)⟩,
   ⟨areaIndex (1,2,5),true,(105187/1000000)⟩, ⟨areaIndex (0,1,9),true,(12079/100000)⟩, ⟨areaIndex (2,8,9),true,(322989/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 39,[216, 185, 18, 198, 9, 24, 140],⟨areaIndex (1,4,7),true,(29323/250000)⟩⟩, .regular ⟨.polynomial 48,[3, 219, 181],⟨areaIndex (0,8,9),true,(28071/100000)⟩⟩,
   .regular ⟨.polynomial 17,[211, 1, 26],⟨areaIndex (1,3,4),true,(336221/1000000)⟩⟩, .regular ⟨.polynomial 43,[212, 29, 4],⟨areaIndex (1,3,8),true,(78247/250000)⟩⟩,
   .regular ⟨.polynomial 18,[211, 10, 188],⟨areaIndex (1,4,5),true,(323687/1000000)⟩⟩, .regular ⟨.polynomial 19,[4, 209, 9],⟨areaIndex (1,4,9),true,(336481/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[146, 207, 9],⟨areaIndex (3,5,7),false,(315683/500000)⟩⟩, .regular ⟨.polynomial 20,[204, 12, 191],⟨areaIndex (2,4,5),true,(315077/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[206, 38, 12],⟨areaIndex (2,4,9),true,(173529/500000)⟩⟩, .regular ⟨.polynomial 44,[196, 10, 190],⟨areaIndex (3,5,7),true,(5667/20000)⟩⟩,
   .regular ⟨.polynomial 23,[7],⟨areaIndex (0,1,4),false,(663779/1000000)⟩⟩, .regular ⟨.polynomial 23,[26],⟨areaIndex (1,3,4),false,(333383/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(333383/500000)⟩, ⟨areaIndex (0,1,4),false,(663779/1000000)⟩, ⟨areaIndex (3,5,7),true,(5667/20000)⟩,
   ⟨areaIndex (2,4,9),true,(173529/500000)⟩, ⟨areaIndex (2,4,5),true,(315077/1000000)⟩, ⟨areaIndex (3,5,7),false,(315683/500000)⟩,
   ⟨areaIndex (1,4,9),true,(336481/1000000)⟩, ⟨areaIndex (1,4,5),true,(323687/1000000)⟩, ⟨areaIndex (1,3,8),true,(78247/250000)⟩,
   ⟨areaIndex (1,3,4),true,(336221/1000000)⟩, ⟨areaIndex (0,8,9),true,(28071/100000)⟩, ⟨areaIndex (1,4,7),true,(29323/250000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,9),false,(684923/1000000)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,5),false,(326471/500000)⟩⟩,
   .support 41 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [25, 48] ⟨areaIndex (0,2,9),true,(63991/500000)⟩, .regular ⟨.polynomial 25,[32],⟨areaIndex (3,4,5),false,(29803/100000)⟩⟩,
   .regular ⟨.polynomial 26,[8],⟨areaIndex (2,3,4),false,(684923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[6, 224, 239, 39, 27, 191],⟨areaIndex (0,8,9),false,(154147/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[7, 225, 240, 40, 239, 12],⟨areaIndex (4,8,9),true,(144377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[193, 0, 17, 241, 195, 6],⟨areaIndex (2,8,9),false,(613403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[2, 200, 238, 22, 252, 40, 231],⟨areaIndex (1,2,7),true,(93333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[9, 45, 20, 230, 232, 221, 12],⟨areaIndex (2,7,9),true,(25687/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[193, 206, 28, 229, 1, 220, 25],⟨areaIndex (2,7,8),true,(10249/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 47, 221, 224, 255, 39, 38],⟨areaIndex (0,1,7),true,(159757/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(159757/1000000)⟩, ⟨areaIndex (2,7,8),true,(10249/100000)⟩, ⟨areaIndex (2,7,9),true,(25687/200000)⟩,
   ⟨areaIndex (1,2,7),true,(93333/1000000)⟩, ⟨areaIndex (2,8,9),false,(613403/1000000)⟩, ⟨areaIndex (4,8,9),true,(144377/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(154147/250000)⟩, ⟨areaIndex (2,3,4),false,(684923/1000000)⟩, ⟨areaIndex (3,4,5),false,(29803/100000)⟩,
   ⟨areaIndex (0,2,9),true,(63991/500000)⟩, ⟨areaIndex (2,4,5),false,(326471/500000)⟩, ⟨areaIndex (2,4,9),false,(684923/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 48, 222, 225, 33, 42, 19],⟨areaIndex (1,5,7),true,(218673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[8, 49, 223, 226, 45, 21, 232],⟨areaIndex (1,7,8),true,(30819/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[166, 16, 29, 227, 12, 10],⟨areaIndex (4,5,7),false,(514527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[7, 207, 5, 4, 40, 217, 216],⟨areaIndex (3,4,7),true,(7887/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[21, 209, 29, 215, 45, 31],⟨areaIndex (2,5,8),true,(130301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[2, 210, 212, 213, 44, 258, 5],⟨areaIndex (0,1,8),true,(18561/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 211, 213, 214, 44, 37, 30],⟨areaIndex (0,2,8),true,(72253/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 212, 214, 215, 246, 40, 10],⟨areaIndex (1,2,8),true,(47631/500000)⟩⟩,
   .support 45 ⟨areaIndex (0,4,9), areaIndex (0,1,4), areaIndex (1,4,9), (20164/15625)⟩ [253, 21] ⟨areaIndex (1,4,9),true,(168517/500000)⟩, .regular ⟨.polynomial 27,[7, 214],⟨areaIndex (1,3,5),true,(361563/500000)⟩⟩,
   .regular ⟨.polynomial 28,[11, 215],⟨areaIndex (2,3,5),true,(35117/50000)⟩⟩, .regular ⟨.polynomial 29,[11, 259, 244],⟨areaIndex (0,1,3),true,(345757/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(345757/1000000)⟩, ⟨areaIndex (2,3,5),true,(35117/50000)⟩, ⟨areaIndex (1,3,5),true,(361563/500000)⟩,
   ⟨areaIndex (1,4,9),true,(168517/500000)⟩, ⟨areaIndex (1,2,8),true,(47631/500000)⟩, ⟨areaIndex (0,2,8),true,(72253/500000)⟩,
   ⟨areaIndex (0,1,8),true,(18561/125000)⟩, ⟨areaIndex (2,5,8),true,(130301/1000000)⟩, ⟨areaIndex (3,4,7),true,(7887/62500)⟩,
   ⟨areaIndex (4,5,7),false,(514527/1000000)⟩, ⟨areaIndex (1,7,8),true,(30819/250000)⟩, ⟨areaIndex (1,5,7),true,(218673/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 30,[6, 258, 243],⟨areaIndex (0,1,4),true,(41811/125000)⟩⟩, .regular ⟨.polynomial 31,[6, 259, 234],⟨areaIndex (0,2,4),true,(165253/500000)⟩⟩,
   .regular ⟨.polynomial 34,[239, 236, 10],⟨areaIndex (2,3,4),true,(4878/15625)⟩⟩, .regular ⟨.polynomial 35,[236, 10, 223],⟨areaIndex (2,4,5),true,(316301/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[17, 18, 220],⟨areaIndex (2,8,9),true,(12957/40000)⟩⟩, .regular ⟨.polynomial 2,[273, 262, 4, 26, 218],⟨areaIndex (0,1,9),true,(12177/100000)⟩⟩,
   .regular ⟨.polynomial 37,[274, 8, 271, 258, 186],⟨areaIndex (1,2,5),true,(10527/100000)⟩⟩, .regular ⟨.polynomial 4,[265, 10, 264, 250, 32],⟨areaIndex (4,8,9),true,(72227/500000)⟩⟩,
   .regular ⟨.polynomial 38,[273, 9, 269, 1, 216],⟨areaIndex (0,2,5),true,(95627/1000000)⟩⟩, .regular ⟨.polynomial 6,[11, 226, 20, 232, 38],⟨areaIndex (1,5,8),true,(69363/500000)⟩⟩,
   .regular ⟨.polynomial 7,[11, 227, 49, 233, 39],⟨areaIndex (2,5,8),true,(32589/250000)⟩⟩, .regular ⟨.polynomial 11,[268, 227, 265, 3, 29],⟨areaIndex (4,7,9),true,(1976/15625)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(1976/15625)⟩, ⟨areaIndex (2,5,8),true,(32589/250000)⟩, ⟨areaIndex (1,5,8),true,(69363/500000)⟩,
   ⟨areaIndex (0,2,5),true,(95627/1000000)⟩, ⟨areaIndex (4,8,9),true,(72227/500000)⟩, ⟨areaIndex (1,2,5),true,(10527/100000)⟩,
   ⟨areaIndex (0,1,9),true,(12177/100000)⟩, ⟨areaIndex (2,8,9),true,(12957/40000)⟩, ⟨areaIndex (2,4,5),true,(316301/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(4878/15625)⟩, ⟨areaIndex (0,2,4),true,(165253/500000)⟩, ⟨areaIndex (0,1,4),true,(41811/125000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 12,[8, 257, 233, 264, 246, 14, 36],⟨areaIndex (2,5,7),true,(183893/1000000)⟩⟩, .regular ⟨.polynomial 46,[229, 11, 47, 247, 267, 246, 36],⟨areaIndex (0,7,8),true,(95619/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[40, 247, 231, 11, 237, 248, 36],⟨areaIndex (3,7,8),true,(9807/100000)⟩⟩, .regular ⟨.polynomial 47,[15, 249, 277, 30, 14, 252, 39],⟨areaIndex (0,2,7),true,(66967/500000)⟩⟩,
   .regular ⟨.polynomial 39,[268, 237, 18, 250, 9, 24, 192],⟨areaIndex (1,4,7),true,(587/5000)⟩⟩, .regular ⟨.polynomial 49,[275, 3, 236],⟨areaIndex (0,4,7),true,(281619/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[4, 272, 234],⟨areaIndex (0,8,9),true,(281619/1000000)⟩⟩, .regular ⟨.polynomial 17,[264, 2, 27],⟨areaIndex (1,3,4),true,(21037/62500)⟩⟩,
   .regular ⟨.polynomial 43,[265, 30, 5],⟨areaIndex (1,3,8),true,(157173/500000)⟩⟩, .regular ⟨.polynomial 18,[264, 11, 241],⟨areaIndex (1,4,5),true,(162363/500000)⟩⟩,
   .regular ⟨.polynomial 40,[198, 259, 9],⟨areaIndex (3,5,7),false,(630107/1000000)⟩⟩, .regular ⟨.polynomial 20,[256, 12, 243],⟨areaIndex (2,4,5),true,(79089/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(79089/250000)⟩, ⟨areaIndex (3,5,7),false,(630107/1000000)⟩, ⟨areaIndex (1,4,5),true,(162363/500000)⟩,
   ⟨areaIndex (1,3,8),true,(157173/500000)⟩, ⟨areaIndex (1,3,4),true,(21037/62500)⟩, ⟨areaIndex (0,8,9),true,(281619/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(281619/1000000)⟩, ⟨areaIndex (1,4,7),true,(587/5000)⟩, ⟨areaIndex (0,2,7),true,(66967/500000)⟩,
   ⟨areaIndex (3,7,8),true,(9807/100000)⟩, ⟨areaIndex (0,7,8),true,(95619/1000000)⟩, ⟨areaIndex (2,5,7),true,(183893/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 21,[258, 38, 12],⟨areaIndex (2,4,9),true,(347899/1000000)⟩⟩, .regular ⟨.polynomial 44,[248, 10, 242],⟨areaIndex (3,5,7),true,(28407/100000)⟩⟩,
   .regular ⟨.polynomial 23,[6],⟨areaIndex (0,1,4),false,(41463/62500)⟩⟩, .regular ⟨.polynomial 23,[26],⟨areaIndex (1,3,4),false,(83189/125000)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,9),false,(170911/250000)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,5),false,(652101/1000000)⟩⟩,
   .support 41 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [25, 48] ⟨areaIndex (0,2,9),true,(128687/1000000)⟩, .regular ⟨.polynomial 25,[32],⟨areaIndex (3,4,5),false,(14883/50000)⟩⟩,
   .regular ⟨.polynomial 26,[8],⟨areaIndex (2,3,4),false,(170911/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[6, 276, 291, 39, 27, 243],⟨areaIndex (0,8,9),false,(616303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[7, 277, 292, 40, 291, 37],⟨areaIndex (4,8,9),true,(28907/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[245, 0, 16, 293, 247, 6],⟨areaIndex (2,8,9),false,(9578/15625)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(9578/15625)⟩, ⟨areaIndex (4,8,9),true,(28907/200000)⟩, ⟨areaIndex (0,8,9),false,(616303/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(170911/250000)⟩, ⟨areaIndex (3,4,5),false,(14883/50000)⟩, ⟨areaIndex (0,2,9),true,(128687/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(652101/1000000)⟩, ⟨areaIndex (2,4,9),false,(170911/250000)⟩, ⟨areaIndex (1,3,4),false,(83189/125000)⟩,
   ⟨areaIndex (0,1,4),false,(41463/62500)⟩, ⟨areaIndex (3,5,7),true,(28407/100000)⟩, ⟨areaIndex (2,4,9),true,(347899/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[2, 252, 290, 22, 304, 40, 283],⟨areaIndex (1,2,7),true,(93341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[9, 45, 20, 282, 284, 273, 12],⟨areaIndex (2,7,9),true,(6431/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[246, 12, 49, 283, 10, 16],⟨areaIndex (1,4,7),false,(381577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[246, 259, 29, 282, 2, 273, 26],⟨areaIndex (2,7,8),true,(3207/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 48, 274, 277, 308, 40, 39],⟨areaIndex (0,1,7),true,(80117/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 49, 275, 278, 34, 43, 19],⟨areaIndex (1,5,7),true,(109587/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 50, 276, 279, 46, 21, 285],⟨areaIndex (1,7,8),true,(15441/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[219, 17, 30, 280, 13, 11],⟨areaIndex (4,5,7),false,(4107/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[8, 260, 6, 4, 41, 270, 269],⟨areaIndex (3,4,7),true,(63127/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[22, 262, 30, 268, 46, 32],⟨areaIndex (2,5,8),true,(65401/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[2, 263, 265, 266, 45, 311, 5],⟨areaIndex (0,1,8),true,(74463/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 264, 266, 267, 45, 38, 31],⟨areaIndex (0,2,8),true,(29023/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(29023/200000)⟩, ⟨areaIndex (0,1,8),true,(74463/500000)⟩, ⟨areaIndex (2,5,8),true,(65401/500000)⟩,
   ⟨areaIndex (3,4,7),true,(63127/500000)⟩, ⟨areaIndex (4,5,7),false,(4107/8000)⟩, ⟨areaIndex (1,7,8),true,(15441/125000)⟩,
   ⟨areaIndex (1,5,7),true,(109587/500000)⟩, ⟨areaIndex (0,1,7),true,(80117/500000)⟩, ⟨areaIndex (2,7,8),true,(3207/31250)⟩,
   ⟨areaIndex (1,4,7),false,(381577/1000000)⟩, ⟨areaIndex (2,7,9),true,(6431/50000)⟩, ⟨areaIndex (1,2,7),true,(93341/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 265, 267, 268, 299, 41, 11],⟨areaIndex (1,2,8),true,(23821/250000)⟩⟩, .support 45 ⟨areaIndex (0,4,9), areaIndex (0,1,4), areaIndex (1,4,9), (20164/15625)⟩ [306, 22] ⟨areaIndex (1,4,9),true,(337233/1000000)⟩,
   .regular ⟨.polynomial 27,[7, 267],⟨areaIndex (1,3,5),true,(361689/500000)⟩⟩, .regular ⟨.polynomial 28,[11, 268],⟨areaIndex (2,3,5),true,(351237/500000)⟩⟩,
   .regular ⟨.polynomial 29,[11, 312, 297],⟨areaIndex (0,1,3),true,(173117/500000)⟩⟩, .regular ⟨.polynomial 30,[6, 311, 296],⟨areaIndex (0,1,4),true,(167463/500000)⟩⟩,
   .regular ⟨.polynomial 31,[6, 312, 287],⟨areaIndex (0,2,4),true,(66223/200000)⟩⟩, .regular ⟨.polynomial 34,[292, 289, 10],⟨areaIndex (2,3,4),true,(156127/500000)⟩⟩,
   .regular ⟨.polynomial 35,[289, 10, 276],⟨areaIndex (2,4,5),true,(158401/500000)⟩⟩, .regular ⟨.polynomial 2,[325, 314, 3, 26, 270],⟨areaIndex (0,1,9),true,(61051/500000)⟩⟩,
   .regular ⟨.polynomial 37,[326, 7, 323, 310, 238],⟨areaIndex (1,2,5),true,(52651/500000)⟩⟩, .regular ⟨.polynomial 4,[317, 9, 316, 302, 32],⟨areaIndex (4,8,9),true,(144563/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(144563/1000000)⟩, ⟨areaIndex (1,2,5),true,(52651/500000)⟩, ⟨areaIndex (0,1,9),true,(61051/500000)⟩,
   ⟨areaIndex (2,4,5),true,(158401/500000)⟩, ⟨areaIndex (2,3,4),true,(156127/500000)⟩, ⟨areaIndex (0,2,4),true,(66223/200000)⟩,
   ⟨areaIndex (0,1,4),true,(167463/500000)⟩, ⟨areaIndex (0,1,3),true,(173117/500000)⟩, ⟨areaIndex (2,3,5),true,(351237/500000)⟩,
   ⟨areaIndex (1,3,5),true,(361689/500000)⟩, ⟨areaIndex (1,4,9),true,(337233/1000000)⟩, ⟨areaIndex (1,2,8),true,(23821/250000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 38,[325, 8, 321, 1, 268],⟨areaIndex (0,2,5),true,(95649/1000000)⟩⟩, .regular ⟨.polynomial 6,[10, 278, 19, 284, 38],⟨areaIndex (1,5,8),true,(27823/200000)⟩⟩,
   .regular ⟨.polynomial 7,[10, 279, 49, 285, 39],⟨areaIndex (2,5,8),true,(65411/500000)⟩⟩, .regular ⟨.polynomial 11,[320, 279, 317, 3, 29],⟨areaIndex (4,7,9),true,(63269/500000)⟩⟩,
   .regular ⟨.polynomial 12,[7, 309, 285, 316, 298, 13, 36],⟨areaIndex (2,5,7),true,(23043/125000)⟩⟩, .regular ⟨.polynomial 46,[281, 10, 46, 299, 319, 298, 36],⟨areaIndex (0,7,8),true,(19201/200000)⟩⟩,
   .regular ⟨.polynomial 42,[40, 299, 283, 10, 289, 300, 36],⟨areaIndex (3,7,8),true,(24577/250000)⟩⟩, .regular ⟨.polynomial 47,[14, 301, 329, 30, 13, 304, 39],⟨areaIndex (0,2,7),true,(134317/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[336, 4, 315, 50, 10, 302, 29],⟨areaIndex (0,2,9),true,(129237/1000000)⟩⟩, .regular ⟨.polynomial 39,[321, 290, 18, 303, 10, 24, 245],⟨areaIndex (1,4,7),true,(117437/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[328, 4, 289],⟨areaIndex (0,4,7),true,(56401/200000)⟩⟩, .regular ⟨.polynomial 48,[5, 325, 287],⟨areaIndex (0,8,9),true,(56401/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(56401/200000)⟩, ⟨areaIndex (0,4,7),true,(56401/200000)⟩, ⟨areaIndex (1,4,7),true,(117437/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(129237/1000000)⟩, ⟨areaIndex (0,2,7),true,(134317/1000000)⟩, ⟨areaIndex (3,7,8),true,(24577/250000)⟩,
   ⟨areaIndex (0,7,8),true,(19201/200000)⟩, ⟨areaIndex (2,5,7),true,(23043/125000)⟩, ⟨areaIndex (4,7,9),true,(63269/500000)⟩,
   ⟨areaIndex (2,5,8),true,(65411/500000)⟩, ⟨areaIndex (1,5,8),true,(27823/200000)⟩, ⟨areaIndex (0,2,5),true,(95649/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 17,[317, 2, 27],⟨areaIndex (1,3,4),true,(336691/1000000)⟩⟩, .regular ⟨.polynomial 43,[318, 30, 6],⟨areaIndex (1,3,8),true,(78709/250000)⟩⟩,
   .regular ⟨.polynomial 18,[317, 12, 294],⟨areaIndex (1,4,5),true,(65023/200000)⟩⟩, .regular ⟨.polynomial 40,[251, 312, 10],⟨areaIndex (3,5,7),false,(78707/125000)⟩⟩,
   .regular ⟨.polynomial 20,[309, 13, 296],⟨areaIndex (2,4,5),true,(158411/500000)⟩⟩, .regular ⟨.polynomial 21,[311, 39, 13],⟨areaIndex (2,4,9),true,(174079/500000)⟩⟩,
   .regular ⟨.polynomial 44,[301, 11, 295],⟨areaIndex (3,5,7),true,(71077/250000)⟩⟩, .regular ⟨.polynomial 23,[6],⟨areaIndex (0,1,4),false,(663309/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[26],⟨areaIndex (1,3,4),false,(332537/500000)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,9),false,(341589/500000)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,5),false,(325921/500000)⟩⟩, .regular ⟨.polynomial 25,[31],⟨areaIndex (3,4,5),false,(148763/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(148763/500000)⟩, ⟨areaIndex (2,4,5),false,(325921/500000)⟩, ⟨areaIndex (2,4,9),false,(341589/500000)⟩,
   ⟨areaIndex (1,3,4),false,(332537/500000)⟩, ⟨areaIndex (0,1,4),false,(663309/1000000)⟩, ⟨areaIndex (3,5,7),true,(71077/250000)⟩,
   ⟨areaIndex (2,4,9),true,(174079/500000)⟩, ⟨areaIndex (2,4,5),true,(158411/500000)⟩, ⟨areaIndex (3,5,7),false,(78707/125000)⟩,
   ⟨areaIndex (1,4,5),true,(65023/200000)⟩, ⟨areaIndex (1,3,8),true,(78709/250000)⟩, ⟨areaIndex (1,3,4),true,(336691/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 26,[7],⟨areaIndex (2,3,4),false,(341589/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[5, 328, 343, 38, 27, 295],⟨areaIndex (0,8,9),false,(616217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[6, 329, 344, 39, 343, 36],⟨areaIndex (4,8,9),true,(28917/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[297, 0, 15, 345, 299, 5],⟨areaIndex (2,8,9),false,(306421/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[2, 304, 342, 22, 356, 39, 335],⟨areaIndex (1,2,7),true,(2917/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[8, 44, 19, 334, 336, 325, 11],⟨areaIndex (2,7,9),true,(128679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[298, 11, 48, 335, 9, 15],⟨areaIndex (1,4,7),false,(38111/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[298, 311, 29, 334, 2, 325, 26],⟨areaIndex (2,7,8),true,(6417/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 47, 326, 329, 360, 39, 38],⟨areaIndex (0,1,7),true,(32081/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 48, 327, 330, 34, 42, 18],⟨areaIndex (1,5,7),true,(109681/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 49, 328, 331, 45, 20, 337],⟨areaIndex (1,7,8),true,(6181/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[271, 16, 30, 332, 12, 11],⟨areaIndex (4,5,7),false,(16031/31250)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(16031/31250)⟩, ⟨areaIndex (1,7,8),true,(6181/50000)⟩, ⟨areaIndex (1,5,7),true,(109681/500000)⟩,
   ⟨areaIndex (0,1,7),true,(32081/200000)⟩, ⟨areaIndex (2,7,8),true,(6417/62500)⟩, ⟨areaIndex (1,4,7),false,(38111/100000)⟩,
   ⟨areaIndex (2,7,9),true,(128679/1000000)⟩, ⟨areaIndex (1,2,7),true,(2917/31250)⟩, ⟨areaIndex (2,8,9),false,(306421/500000)⟩,
   ⟨areaIndex (4,8,9),true,(28917/200000)⟩, ⟨areaIndex (0,8,9),false,(616217/1000000)⟩, ⟨areaIndex (2,3,4),false,(341589/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[8, 312, 6, 4, 40, 322, 321],⟨areaIndex (3,4,7),true,(1973/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[21, 314, 30, 320, 45, 32],⟨areaIndex (2,5,8),true,(65491/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[2, 315, 317, 318, 44, 363, 5],⟨areaIndex (0,1,8),true,(74539/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 316, 318, 319, 44, 38, 31],⟨areaIndex (0,2,8),true,(72673/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 317, 319, 320, 351, 41, 11],⟨areaIndex (1,2,8),true,(23823/250000)⟩⟩, .support 45 ⟨areaIndex (0,4,9), areaIndex (0,1,4), areaIndex (1,4,9), (20164/15625)⟩ [358, 21] ⟨areaIndex (1,4,9),true,(337287/1000000)⟩,
   .regular ⟨.polynomial 27,[7, 319],⟨areaIndex (1,3,5),true,(72347/100000)⟩⟩, .regular ⟨.polynomial 28,[11, 320],⟨areaIndex (2,3,5),true,(351261/500000)⟩⟩,
   .regular ⟨.polynomial 29,[11, 364, 349],⟨areaIndex (0,1,3),true,(69281/200000)⟩⟩, .regular ⟨.polynomial 30,[6, 363, 348],⟨areaIndex (0,1,4),true,(167539/500000)⟩⟩,
   .regular ⟨.polynomial 31,[6, 364, 339],⟨areaIndex (0,2,4),true,(165673/500000)⟩⟩, .regular ⟨.polynomial 34,[344, 341, 10],⟨areaIndex (2,3,4),true,(19517/62500)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(19517/62500)⟩, ⟨areaIndex (0,2,4),true,(165673/500000)⟩, ⟨areaIndex (0,1,4),true,(167539/500000)⟩,
   ⟨areaIndex (0,1,3),true,(69281/200000)⟩, ⟨areaIndex (2,3,5),true,(351261/500000)⟩, ⟨areaIndex (1,3,5),true,(72347/100000)⟩,
   ⟨areaIndex (1,4,9),true,(337287/1000000)⟩, ⟨areaIndex (1,2,8),true,(23823/250000)⟩, ⟨areaIndex (0,2,8),true,(72673/500000)⟩,
   ⟨areaIndex (0,1,8),true,(74539/500000)⟩, ⟨areaIndex (2,5,8),true,(65491/500000)⟩, ⟨areaIndex (3,4,7),true,(1973/15625)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 35,[341, 10, 328],⟨areaIndex (2,4,5),true,(158491/500000)⟩⟩, .regular ⟨.polynomial 2,[377, 366, 3, 40, 322],⟨areaIndex (0,1,9),true,(122333/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[378, 7, 375, 362, 290],⟨areaIndex (1,2,5),true,(52657/500000)⟩⟩, .regular ⟨.polynomial 4,[369, 9, 368, 354, 31],⟨areaIndex (4,8,9),true,(9037/62500)⟩⟩,
   .regular ⟨.polynomial 38,[377, 8, 373, 1, 320],⟨areaIndex (0,2,5),true,(95657/1000000)⟩⟩, .regular ⟨.polynomial 6,[10, 330, 19, 336, 37],⟨areaIndex (1,5,8),true,(17407/125000)⟩⟩,
   .regular ⟨.polynomial 7,[10, 331, 49, 337, 38],⟨areaIndex (2,5,8),true,(130989/1000000)⟩⟩, .regular ⟨.polynomial 11,[372, 331, 369, 3, 29],⟨areaIndex (4,7,9),true,(126561/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[7, 361, 337, 368, 350, 13, 35],⟨areaIndex (2,5,7),true,(23063/125000)⟩⟩, .regular ⟨.polynomial 46,[333, 10, 45, 351, 371, 350, 35],⟨areaIndex (0,7,8),true,(48077/500000)⟩⟩,
   .regular ⟨.polynomial 42,[39, 351, 335, 10, 341, 352, 35],⟨areaIndex (3,7,8),true,(6149/62500)⟩⟩, .regular ⟨.polynomial 47,[14, 353, 381, 30, 13, 356, 38],⟨areaIndex (0,2,7),true,(33613/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(33613/250000)⟩, ⟨areaIndex (3,7,8),true,(6149/62500)⟩, ⟨areaIndex (0,7,8),true,(48077/500000)⟩,
   ⟨areaIndex (2,5,7),true,(23063/125000)⟩, ⟨areaIndex (4,7,9),true,(126561/1000000)⟩, ⟨areaIndex (2,5,8),true,(130989/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(17407/125000)⟩, ⟨areaIndex (0,2,5),true,(95657/1000000)⟩, ⟨areaIndex (4,8,9),true,(9037/62500)⟩,
   ⟨areaIndex (1,2,5),true,(52657/500000)⟩, ⟨areaIndex (0,1,9),true,(122333/1000000)⟩, ⟨areaIndex (2,4,5),true,(158491/500000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 50,[388, 4, 367, 49, 10, 354, 29],⟨areaIndex (0,2,9),true,(8097/62500)⟩⟩, .regular ⟨.polynomial 39,[373, 342, 18, 355, 10, 24, 297],⟨areaIndex (1,4,7),true,(2349/20000)⟩⟩,
   .regular ⟨.polynomial 48,[4, 376, 338],⟨areaIndex (0,8,9),true,(141077/500000)⟩⟩, .regular ⟨.polynomial 17,[368, 1, 26],⟨areaIndex (1,3,4),true,(168361/500000)⟩⟩,
   .regular ⟨.polynomial 43,[369, 29, 5],⟨areaIndex (1,3,8),true,(78751/250000)⟩⟩, .regular ⟨.polynomial 18,[368, 11, 345],⟨areaIndex (1,4,5),true,(40657/125000)⟩⟩,
   .regular ⟨.polynomial 40,[302, 363, 9],⟨areaIndex (3,5,7),false,(78687/125000)⟩⟩, .regular ⟨.polynomial 20,[360, 12, 347],⟨areaIndex (2,4,5),true,(316989/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[362, 38, 12],⟨areaIndex (2,4,9),true,(4353/12500)⟩⟩, .regular ⟨.polynomial 44,[352, 10, 346],⟨areaIndex (3,5,7),true,(8887/31250)⟩⟩,
   .regular ⟨.polynomial 23,[6],⟨areaIndex (0,1,4),false,(331639/500000)⟩⟩, .regular ⟨.polynomial 23,[25],⟨areaIndex (1,3,4),false,(332461/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(332461/500000)⟩, ⟨areaIndex (0,1,4),false,(331639/500000)⟩, ⟨areaIndex (3,5,7),true,(8887/31250)⟩,
   ⟨areaIndex (2,4,9),true,(4353/12500)⟩, ⟨areaIndex (2,4,5),true,(316989/1000000)⟩, ⟨areaIndex (3,5,7),false,(78687/125000)⟩,
   ⟨areaIndex (1,4,5),true,(40657/125000)⟩, ⟨areaIndex (1,3,8),true,(78751/250000)⟩, ⟨areaIndex (1,3,4),true,(168361/500000)⟩,
   ⟨areaIndex (0,8,9),true,(141077/500000)⟩, ⟨areaIndex (1,4,7),true,(2349/20000)⟩, ⟨areaIndex (0,2,9),true,(8097/62500)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,9),false,(683011/1000000)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,5),false,(8147/12500)⟩⟩,
   .regular ⟨.polynomial 25,[30],⟨areaIndex (3,4,5),false,(148739/500000)⟩⟩, .regular ⟨.polynomial 26,[7],⟨areaIndex (2,3,4),false,(683011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[5, 379, 394, 37, 26, 346],⟨areaIndex (0,8,9),false,(154043/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[6, 380, 395, 38, 394, 35],⟨areaIndex (4,8,9),true,(144599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[348, 0, 15, 396, 350, 5],⟨areaIndex (2,8,9),false,(153197/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[2, 355, 393, 21, 407, 38, 386],⟨areaIndex (1,2,7),true,(18669/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[3, 356, 394, 22, 397, 2],⟨areaIndex (4,7,9),true,(126571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[9, 44, 19, 386, 388, 377, 12],⟨areaIndex (2,7,9),true,(128699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[349, 362, 28, 385, 2, 376, 25],⟨areaIndex (2,7,8),true,(102689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 46, 377, 380, 411, 38, 37],⟨areaIndex (0,1,7),true,(32093/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(32093/200000)⟩, ⟨areaIndex (2,7,8),true,(102689/1000000)⟩, ⟨areaIndex (2,7,9),true,(128699/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(126571/1000000)⟩, ⟨areaIndex (1,2,7),true,(18669/200000)⟩, ⟨areaIndex (2,8,9),false,(153197/250000)⟩,
   ⟨areaIndex (4,8,9),true,(144599/1000000)⟩, ⟨areaIndex (0,8,9),false,(154043/250000)⟩, ⟨areaIndex (2,3,4),false,(683011/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(148739/500000)⟩, ⟨areaIndex (2,4,5),false,(8147/12500)⟩, ⟨areaIndex (2,4,9),false,(683011/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 47, 378, 381, 33, 41, 18],⟨areaIndex (1,5,7),true,(21943/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 48, 379, 382, 44, 20, 388],⟨areaIndex (1,7,8),true,(30913/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[322, 16, 29, 383, 12, 11],⟨areaIndex (4,5,7),false,(512863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[8, 363, 5, 4, 39, 373, 372],⟨areaIndex (3,4,7),true,(126277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[21, 365, 29, 371, 44, 31],⟨areaIndex (2,5,8),true,(65523/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[2, 366, 368, 369, 43, 414, 5],⟨areaIndex (0,1,8),true,(14913/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 367, 369, 370, 43, 37, 30],⟨areaIndex (0,2,8),true,(14543/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 368, 370, 371, 402, 40, 11],⟨areaIndex (1,2,8),true,(19059/200000)⟩⟩,
   .support 45 ⟨areaIndex (0,4,9), areaIndex (0,1,4), areaIndex (1,4,9), (20164/15625)⟩ [409, 21] ⟨areaIndex (1,4,9),true,(337303/1000000)⟩, .regular ⟨.polynomial 27,[7, 370],⟨areaIndex (1,3,5),true,(361751/500000)⟩⟩,
   .regular ⟨.polynomial 28,[11, 371],⟨areaIndex (2,3,5),true,(702539/1000000)⟩⟩, .regular ⟨.polynomial 29,[11, 415, 400],⟨areaIndex (0,1,3),true,(69293/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(69293/200000)⟩, ⟨areaIndex (2,3,5),true,(702539/1000000)⟩, ⟨areaIndex (1,3,5),true,(361751/500000)⟩,
   ⟨areaIndex (1,4,9),true,(337303/1000000)⟩, ⟨areaIndex (1,2,8),true,(19059/200000)⟩, ⟨areaIndex (0,2,8),true,(14543/100000)⟩,
   ⟨areaIndex (0,1,8),true,(14913/100000)⟩, ⟨areaIndex (2,5,8),true,(65523/500000)⟩, ⟨areaIndex (3,4,7),true,(126277/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(512863/1000000)⟩, ⟨areaIndex (1,7,8),true,(30913/250000)⟩, ⟨areaIndex (1,5,7),true,(21943/100000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 30,[6, 414, 399],⟨areaIndex (0,1,4),true,(33513/100000)⟩⟩, .regular ⟨.polynomial 31,[6, 415, 390],⟨areaIndex (0,2,4),true,(33143/100000)⟩⟩,
   .regular ⟨.polynomial 34,[395, 392, 10],⟨areaIndex (2,3,4),true,(312277/1000000)⟩⟩, .regular ⟨.polynomial 35,[392, 10, 379],⟨areaIndex (2,4,5),true,(158523/500000)⟩⟩,
   .regular ⟨.polynomial 51,[394, 18, 19],⟨areaIndex (2,4,9),true,(34827/100000)⟩⟩, .regular ⟨.polynomial 2,[429, 418, 4, 40, 374],⟨areaIndex (0,1,9),true,(6123/50000)⟩⟩,
   .regular ⟨.polynomial 37,[430, 8, 427, 414, 342],⟨areaIndex (1,2,5),true,(52659/500000)⟩⟩, .regular ⟨.polynomial 38,[428, 8, 424, 0, 371],⟨areaIndex (0,2,5),true,(4783/50000)⟩⟩,
   .regular ⟨.polynomial 6,[10, 381, 19, 387, 37],⟨areaIndex (1,5,8),true,(69653/500000)⟩⟩, .regular ⟨.polynomial 7,[10, 382, 48, 388, 38],⟨areaIndex (2,5,8),true,(131049/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 411, 387, 418, 400, 12, 34],⟨areaIndex (2,5,7),true,(184559/1000000)⟩⟩, .regular ⟨.polynomial 46,[383, 9, 44, 401, 421, 400, 34],⟨areaIndex (0,7,8),true,(96209/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(96209/1000000)⟩, ⟨areaIndex (2,5,7),true,(184559/1000000)⟩, ⟨areaIndex (2,5,8),true,(131049/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(69653/500000)⟩, ⟨areaIndex (0,2,5),true,(4783/50000)⟩, ⟨areaIndex (1,2,5),true,(52659/500000)⟩,
   ⟨areaIndex (0,1,9),true,(6123/50000)⟩, ⟨areaIndex (2,4,9),true,(34827/100000)⟩, ⟨areaIndex (2,4,5),true,(158523/500000)⟩,
   ⟨areaIndex (2,3,4),true,(312277/1000000)⟩, ⟨areaIndex (0,2,4),true,(33143/100000)⟩, ⟨areaIndex (0,1,4),true,(33513/100000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 42,[38, 401, 385, 9, 391, 402, 34],⟨areaIndex (3,7,8),true,(12301/125000)⟩⟩, .regular ⟨.polynomial 47,[13, 403, 431, 29, 12, 406, 37],⟨areaIndex (0,2,7),true,(134499/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[422, 391, 16, 404, 7, 22, 346],⟨areaIndex (1,4,7),true,(23491/200000)⟩⟩, .regular ⟨.polynomial 48,[3, 425, 387],⟨areaIndex (0,8,9),true,(282209/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[417, 1, 24],⟨areaIndex (1,3,4),true,(84183/250000)⟩⟩, .regular ⟨.polynomial 43,[418, 27, 4],⟨areaIndex (1,3,8),true,(15753/50000)⟩⟩,
   .regular ⟨.polynomial 18,[417, 9, 394],⟨areaIndex (1,4,5),true,(162653/500000)⟩⟩, .regular ⟨.polynomial 40,[351, 412, 8],⟨areaIndex (3,5,7),false,(629441/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[409, 10, 396],⟨areaIndex (2,4,5),true,(317049/1000000)⟩⟩, .regular ⟨.polynomial 44,[400, 8, 394],⟨areaIndex (3,5,7),true,(35551/125000)⟩⟩,
   .regular ⟨.polynomial 23,[5],⟨areaIndex (0,1,4),false,(165817/250000)⟩⟩, .regular ⟨.polynomial 23,[22],⟨areaIndex (1,3,4),false,(66487/100000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(66487/100000)⟩, ⟨areaIndex (0,1,4),false,(165817/250000)⟩, ⟨areaIndex (3,5,7),true,(35551/125000)⟩,
   ⟨areaIndex (2,4,5),true,(317049/1000000)⟩, ⟨areaIndex (3,5,7),false,(629441/1000000)⟩, ⟨areaIndex (1,4,5),true,(162653/500000)⟩,
   ⟨areaIndex (1,3,8),true,(15753/50000)⟩, ⟨areaIndex (1,3,4),true,(84183/250000)⟩, ⟨areaIndex (0,8,9),true,(282209/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(23491/200000)⟩, ⟨areaIndex (0,2,7),true,(134499/1000000)⟩, ⟨areaIndex (3,7,8),true,(12301/125000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 24,[3],⟨areaIndex (2,4,9),false,(682951/1000000)⟩⟩, .regular ⟨.polynomial 24,[20],⟨areaIndex (2,4,5),false,(65173/100000)⟩⟩,
   .regular ⟨.polynomial 25,[27],⟨areaIndex (3,4,5),false,(297461/1000000)⟩⟩, .regular ⟨.polynomial 26,[6],⟨areaIndex (2,3,4),false,(682951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[5, 427, 442, 34, 22, 394],⟨areaIndex (0,8,9),false,(12323/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[6, 428, 443, 35, 442, 32],⟨areaIndex (4,8,9),true,(144603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[396, 0, 14, 444, 398, 5],⟨areaIndex (2,8,9),false,(19149/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[2, 403, 441, 19, 455, 35, 434],⟨areaIndex (1,2,7),true,(46673/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[3, 404, 442, 20, 445, 2],⟨areaIndex (4,7,9),true,(7911/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[9, 41, 18, 434, 436, 425, 28],⟨areaIndex (2,7,9),true,(64353/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[397, 410, 25, 433, 2, 424, 23],⟨areaIndex (2,7,8),true,(20539/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 43, 425, 428, 459, 35, 34],⟨areaIndex (0,1,7),true,(160487/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(160487/1000000)⟩, ⟨areaIndex (2,7,8),true,(20539/200000)⟩, ⟨areaIndex (2,7,9),true,(64353/500000)⟩,
   ⟨areaIndex (4,7,9),true,(7911/62500)⟩, ⟨areaIndex (1,2,7),true,(46673/500000)⟩, ⟨areaIndex (2,8,9),false,(19149/31250)⟩,
   ⟨areaIndex (4,8,9),true,(144603/1000000)⟩, ⟨areaIndex (0,8,9),false,(12323/20000)⟩, ⟨areaIndex (2,3,4),false,(682951/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(297461/1000000)⟩, ⟨areaIndex (2,4,5),false,(65173/100000)⟩, ⟨areaIndex (2,4,9),false,(682951/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 44, 426, 429, 29, 38, 17],⟨areaIndex (1,5,7),true,(43891/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 45, 427, 430, 41, 19, 436],⟨areaIndex (1,7,8),true,(123663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[370, 16, 27, 431, 12, 11],⟨areaIndex (4,5,7),false,(512817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[8, 411, 5, 4, 36, 421, 420],⟨areaIndex (3,4,7),true,(126279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[20, 413, 27, 419, 41, 29],⟨areaIndex (2,5,8),true,(32767/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[2, 414, 416, 417, 40, 462, 5],⟨areaIndex (0,1,8),true,(149149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 415, 417, 418, 40, 34, 28],⟨areaIndex (0,2,8),true,(7273/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 416, 418, 419, 450, 36, 11],⟨areaIndex (1,2,8),true,(1489/15625)⟩⟩,
   .support 45 ⟨areaIndex (0,4,9), areaIndex (0,1,4), areaIndex (1,4,9), (20164/15625)⟩ [457, 21] ⟨areaIndex (1,4,9),true,(337309/1000000)⟩, .regular ⟨.polynomial 27,[7, 418],⟨areaIndex (1,3,5),true,(723513/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[11, 419],⟨areaIndex (2,3,5),true,(140509/200000)⟩⟩, .regular ⟨.polynomial 29,[11, 463, 448],⟨areaIndex (0,1,3),true,(346487/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(346487/1000000)⟩, ⟨areaIndex (2,3,5),true,(140509/200000)⟩, ⟨areaIndex (1,3,5),true,(723513/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(337309/1000000)⟩, ⟨areaIndex (1,2,8),true,(1489/15625)⟩, ⟨areaIndex (0,2,8),true,(7273/50000)⟩,
   ⟨areaIndex (0,1,8),true,(149149/1000000)⟩, ⟨areaIndex (2,5,8),true,(32767/250000)⟩, ⟨areaIndex (3,4,7),true,(126279/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(512817/1000000)⟩, ⟨areaIndex (1,7,8),true,(123663/1000000)⟩, ⟨areaIndex (1,5,7),true,(43891/200000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 30,[6, 462, 447],⟨areaIndex (0,1,4),true,(335149/1000000)⟩⟩, .regular ⟨.polynomial 31,[6, 463, 438],⟨areaIndex (0,2,4),true,(16573/50000)⟩⟩,
   .regular ⟨.polynomial 34,[443, 440, 10],⟨areaIndex (2,3,4),true,(312279/1000000)⟩⟩, .regular ⟨.polynomial 35,[440, 10, 427],⟨areaIndex (2,4,5),true,(79267/250000)⟩⟩,
   .regular ⟨.polynomial 51,[442, 18, 19],⟨areaIndex (2,4,9),true,(174141/500000)⟩⟩, .regular ⟨.polynomial 37,[477, 7, 474, 461, 389],⟨areaIndex (1,2,5),true,(105319/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[8, 427, 17, 433, 34],⟨areaIndex (1,5,8),true,(139323/1000000)⟩⟩, .regular ⟨.polynomial 7,[8, 428, 44, 434, 35],⟨areaIndex (2,5,8),true,(131069/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[4, 457, 433, 464, 446, 10, 32],⟨areaIndex (2,5,7),true,(92289/500000)⟩⟩, .regular ⟨.polynomial 46,[429, 7, 41, 447, 467, 446, 32],⟨areaIndex (0,7,8),true,(96229/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[36, 447, 431, 7, 437, 448, 32],⟨areaIndex (3,7,8),true,(6151/62500)⟩⟩, .regular ⟨.polynomial 47,[11, 449, 477, 27, 10, 452, 35],⟨areaIndex (0,2,7),true,(33629/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(33629/250000)⟩, ⟨areaIndex (3,7,8),true,(6151/62500)⟩, ⟨areaIndex (0,7,8),true,(96229/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(92289/500000)⟩, ⟨areaIndex (2,5,8),true,(131069/1000000)⟩, ⟨areaIndex (1,5,8),true,(139323/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(105319/1000000)⟩, ⟨areaIndex (2,4,9),true,(174141/500000)⟩, ⟨areaIndex (2,4,5),true,(79267/250000)⟩,
   ⟨areaIndex (2,3,4),true,(312279/1000000)⟩, ⟨areaIndex (0,2,4),true,(16573/50000)⟩, ⟨areaIndex (0,1,4),true,(335149/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 39,[468, 437, 14, 450, 6, 20, 392],⟨areaIndex (1,4,7),true,(7341/62500)⟩⟩, .regular ⟨.polynomial 48,[3, 471, 433],⟨areaIndex (0,8,9),true,(282229/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[463, 1, 22],⟨areaIndex (1,3,4),true,(67347/200000)⟩⟩, .regular ⟨.polynomial 43,[464, 25, 4],⟨areaIndex (1,3,8),true,(315079/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[453, 8, 440],⟨areaIndex (2,4,5),true,(317069/1000000)⟩⟩, .regular ⟨.polynomial 44,[444, 6, 438],⟨areaIndex (3,5,7),true,(4444/15625)⟩⟩,
   .regular ⟨.polynomial 23,[3],⟨areaIndex (0,1,4),false,(132653/200000)⟩⟩, .regular ⟨.polynomial 23,[18],⟨areaIndex (1,3,4),false,(664851/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (2,4,9),false,(682931/1000000)⟩⟩, .regular ⟨.polynomial 24,[16],⟨areaIndex (2,4,5),false,(325859/500000)⟩⟩,
   .regular ⟨.polynomial 25,[23],⟨areaIndex (3,4,5),false,(59491/200000)⟩⟩, .regular ⟨.polynomial 26,[6],⟨areaIndex (2,3,4),false,(682931/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(682931/1000000)⟩, ⟨areaIndex (3,4,5),false,(59491/200000)⟩, ⟨areaIndex (2,4,5),false,(325859/500000)⟩,
   ⟨areaIndex (2,4,9),false,(682931/1000000)⟩, ⟨areaIndex (1,3,4),false,(664851/1000000)⟩, ⟨areaIndex (0,1,4),false,(132653/200000)⟩,
   ⟨areaIndex (3,5,7),true,(4444/15625)⟩, ⟨areaIndex (2,4,5),true,(317069/1000000)⟩, ⟨areaIndex (1,3,8),true,(315079/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(67347/200000)⟩, ⟨areaIndex (0,8,9),true,(282229/1000000)⟩, ⟨areaIndex (1,4,7),true,(7341/62500)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[5, 471, 486, 30, 485, 27],⟨areaIndex (4,8,9),true,(28921/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[439, 0, 11, 487, 441, 4],⟨areaIndex (2,8,9),false,(306381/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[6, 34, 13, 475, 477, 466, 21],⟨areaIndex (2,7,9),true,(128709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[438, 451, 20, 474, 43, 465, 18],⟨areaIndex (2,7,8),true,(102697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[4, 36, 466, 469, 32, 12, 475],⟨areaIndex (1,7,8),true,(61833/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[409, 11, 20, 470, 7, 6],⟨areaIndex (4,5,7),false,(641/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[4, 450, 3, 2, 27, 460, 459],⟨areaIndex (3,4,7),true,(3157/25000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[1, 452, 454, 455, 29, 71, 19],⟨areaIndex (0,2,8),true,(14547/100000)⟩⟩,
   .regular ⟨.polynomial 27,[3, 453],⟨areaIndex (1,3,5),true,(180879/250000)⟩⟩, .regular ⟨.polynomial 31,[1, 495, 470],⟨areaIndex (0,2,4),true,(33147/100000)⟩⟩,
   .regular ⟨.polynomial 34,[475, 472, 3],⟨areaIndex (2,3,4),true,(7807/25000)⟩⟩, .regular ⟨.polynomial 46,[455, 1, 21, 473, 493, 472, 14],⟨areaIndex (0,7,8),true,(24059/250000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(24059/250000)⟩, ⟨areaIndex (2,3,4),true,(7807/25000)⟩, ⟨areaIndex (0,2,4),true,(33147/100000)⟩,
   ⟨areaIndex (1,3,5),true,(180879/250000)⟩, ⟨areaIndex (0,2,8),true,(14547/100000)⟩, ⟨areaIndex (3,4,7),true,(3157/25000)⟩,
   ⟨areaIndex (4,5,7),false,(641/1250)⟩, ⟨areaIndex (1,7,8),true,(61833/500000)⟩, ⟨areaIndex (2,7,8),true,(102697/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(128709/1000000)⟩, ⟨areaIndex (2,8,9),false,(306381/500000)⟩, ⟨areaIndex (4,8,9),true,(28921/200000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 42,[18, 473, 457, 1, 463, 474, 14],⟨areaIndex (3,7,8),true,(98419/1000000)⟩⟩, .regular ⟨.polynomial 48,[1, 495, 457],⟨areaIndex (0,8,9),true,(70559/250000)⟩⟩,
   .regular ⟨.polynomial 44,[465, 1, 459],⟨areaIndex (3,5,7),true,(284419/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(284419/1000000)⟩, ⟨areaIndex (0,8,9),true,(70559/250000)⟩, ⟨areaIndex (3,7,8),true,(98419/1000000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(70559/250000)⟩, ⟨areaIndex (1,2,7),true,(46673/500000)⟩, ⟨areaIndex (1,3,5),true,(180879/250000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(284419/1000000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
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
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hb37 := replayFast_sound hs hx hr hb36 steps36_checked
  have hb38 := replayFast_sound hs hx hr hb37 steps37_checked
  have hsub : exported.all (state37.contains) = true := by decide +kernel
  intro e he
  exact hb38 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmppmpStage0
