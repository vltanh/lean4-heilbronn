module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpmpppmpm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmpppmpmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(174193/250000)), ((21139/200000),(518777/1000000)), ((132229/250000),(881577/1000000)), ((123331/250000),(907/1000)), ((132229/250000),(881577/1000000)), ((531891/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((283413/1000000),(364887/500000)), ((76043/500000),(145069/250000)), ((73657/500000),(366467/500000)), ((391813/1000000),(8933/10000)), ((71/100),(1)), ((119863/1000000),(613859/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,7) false,
   Bracket.fact (1,4,8) true, Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(198940961711/250000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(237702703/250000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(171379980849/250000000000)⟩, ⟨areaIndex (0,3,4),false,(170651875431/250000000000)⟩,
   ⟨areaIndex (0,2,9),false,(163229496923/250000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(220526042389/250000000000)⟩,
   ⟨areaIndex (0,1,9),false,(137601702093/200000000000)⟩, ⟨areaIndex (0,1,4),false,(120557169/156250000)⟩, ⟨areaIndex (0,1,3),false,(201458362789/250000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(79348124569/250000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (198940961711/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (237702703/250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (171379980849/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (170651875431/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (163229496923/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (220526042389/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (137601702093/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (120557169/156250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (201458362789/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (79348124569/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 1 2 3 5 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 4 2 3 5 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 7 2 3 5 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 9 1 3 4 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 7 1 3 5 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 7 8 2 3 4 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 9 0 1 3 5

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,2,4,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,3,4,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,3,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (2,5,7,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (4,5,7,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def terms23 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[(1,2,4),(1,3,4)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,3)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation32 : Relation := .fan (0,2,8) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,2,9) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,3,5) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,4,7) 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (1,2,4) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,3,4) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,3,8) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (2,5,8) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (2,5,9) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (3,5,9) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 0 7 2 3 4 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 1 7 2 3 4 9

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 7 9 0 2 3 4

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (0,1,3,7)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,3,5,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (1,3,5,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (1,4,7,9)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (2,3,5,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def terms56 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation57 : Relation := .fan (2,4,5) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨7,1,3,4,9⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (1,2,7,8)

def clause59 : Clause := [(relation59.index facts false).getD []]

def terms60 : SignedPoly := [((-1),[(1,2,8),(2,5,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,5)])]

def clause60 : Clause := [(terms60.index facts).getD []]

theorem clause60_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause60).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms60 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms60,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation61 : Relation := .fan (0,1,4) 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 2 7 0 1 3 5

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (0,2,7,9)

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 7 9 0 1 3 4

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .fan (4,5,7) 8

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   clause23_holds S hbox hs,
   clause24_holds S hbox hs,
   clause25_holds S hbox hs,
   clause26_holds S hbox hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   clause56_holds S hs,
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   clause60_holds S hs,
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 47, 27],⟨areaIndex (0,2,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 37, 19],⟨areaIndex (1,5,8),false,(618171/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[62, 51, 60, 57, 12],⟨areaIndex (0,2,5),true,(4743/50000)⟩⟩, .regular ⟨.polynomial 3,[63, 31, 0, 45, 10],⟨areaIndex (1,2,5),true,(103233/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[59, 27, 58, 31, 3],⟨areaIndex (2,4,7),true,(105223/1000000)⟩⟩, .regular ⟨.polynomial 5,[1, 34, 45, 35, 5],⟨areaIndex (1,2,3),true,(93171/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[62, 23, 57, 35, 8],⟨areaIndex (0,3,9),true,(120423/1000000)⟩⟩, .regular ⟨.polynomial 7,[1, 25, 43, 37, 10],⟨areaIndex (2,3,8),true,(204299/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 25, 46, 37, 10],⟨areaIndex (1,3,9),true,(4761/50000)⟩⟩, .regular ⟨.polynomial 9,[5, 27, 47, 34, 11],⟨areaIndex (1,5,8),true,(10687/50000)⟩⟩,
   .regular ⟨.polynomial 10,[38, 28, 35, 31, 12],⟨areaIndex (4,5,8),true,(9517/100000)⟩⟩, .regular ⟨.polynomial 11,[29, 71, 36, 70, 3, 69, 13],⟨areaIndex (0,1,8),true,(110947/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(110947/1000000)⟩, ⟨areaIndex (4,5,8),true,(9517/100000)⟩, ⟨areaIndex (1,5,8),true,(10687/50000)⟩,
   ⟨areaIndex (1,3,9),true,(4761/50000)⟩, ⟨areaIndex (2,3,8),true,(204299/1000000)⟩, ⟨areaIndex (0,3,9),true,(120423/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(93171/1000000)⟩, ⟨areaIndex (2,4,7),true,(105223/1000000)⟩, ⟨areaIndex (1,2,5),true,(103233/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(4743/50000)⟩, ⟨areaIndex (1,5,8),false,(618171/1000000)⟩, ⟨areaIndex (0,2,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[29, 67, 36, 64, 41, 61, 14],⟨areaIndex (0,4,9),true,(294607/1000000)⟩⟩, .regular ⟨.polynomial 13,[43, 56, 30, 67, 42, 59, 13],⟨areaIndex (0,3,7),true,(62291/500000)⟩⟩,
   .regular ⟨.polynomial 14,[53, 57, 49, 7, 51, 1, 23],⟨areaIndex (3,4,7),true,(93813/1000000)⟩⟩, .regular ⟨.polynomial 15,[53, 38, 33, 56, 51, 41, 13],⟨areaIndex (2,3,7),true,(160373/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[47, 29, 37, 39, 46, 31, 17],⟨areaIndex (3,7,8),true,(19103/200000)⟩⟩, .regular ⟨.polynomial 17,[55, 60, 68, 49, 75, 33, 28],⟨areaIndex (5,7,9),true,(4921/40000)⟩⟩,
   .regular ⟨.polynomial 18,[59, 53, 13],⟨areaIndex (1,2,4),true,(291223/1000000)⟩⟩, .regular ⟨.polynomial 19,[56, 54, 4],⟨areaIndex (1,3,4),true,(279813/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[57, 53, 3],⟨areaIndex (1,3,8),true,(56303/200000)⟩⟩, .regular ⟨.polynomial 21,[47, 43, 3],⟨areaIndex (2,5,9),true,(12361/40000)⟩⟩,
   .regular ⟨.polynomial 22,[11, 37, 35],⟨areaIndex (4,5,7),true,(28117/100000)⟩⟩, .regular ⟨.polynomial 23,[75],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (4,5,7),true,(28117/100000)⟩, ⟨areaIndex (2,5,9),true,(12361/40000)⟩,
   ⟨areaIndex (1,3,8),true,(56303/200000)⟩, ⟨areaIndex (1,3,4),true,(279813/1000000)⟩, ⟨areaIndex (1,2,4),true,(291223/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(4921/40000)⟩, ⟨areaIndex (3,7,8),true,(19103/200000)⟩, ⟨areaIndex (2,3,7),true,(160373/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(93813/1000000)⟩, ⟨areaIndex (0,3,7),true,(62291/500000)⟩, ⟨areaIndex (0,4,9),true,(294607/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[4],⟨areaIndex (0,1,4),false,(720187/1000000)⟩⟩, .regular ⟨.polynomial 25,[53],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (4,5,9),false,(27639/40000)⟩⟩, .support 27 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [8, 31] ⟨areaIndex (1,2,3),true,(12009/125000)⟩,
   .regular ⟨.polynomial 28,[49],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 28,[59],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 29,[58],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[7, 68, 17, 88, 84, 71, 60],⟨areaIndex (2,7,9),true,(116991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[7, 66, 79, 20, 92, 39],⟨areaIndex (0,2,8),false,(641887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[8, 67, 80, 21, 88, 14],⟨areaIndex (2,4,8),true,(15903/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[9, 68, 81, 22, 27, 25, 53],⟨areaIndex (3,8,9),true,(96827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[44, 67, 78, 92, 87, 15, 54],⟨areaIndex (3,4,7),true,(71697/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(71697/500000)⟩, ⟨areaIndex (3,8,9),true,(96827/1000000)⟩, ⟨areaIndex (2,4,8),true,(15903/125000)⟩,
   ⟨areaIndex (0,2,8),false,(641887/1000000)⟩, ⟨areaIndex (2,7,9),true,(116991/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,3),true,(12009/125000)⟩,
   ⟨areaIndex (4,5,9),false,(27639/40000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (0,1,4),false,(720187/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[45, 68, 79, 93, 86, 15, 1],⟨areaIndex (3,7,8),true,(118999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,2,4, false⟩,[4, 60, 81, 91, 92, 3],⟨areaIndex (2,4,7),true,(118983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[44, 6, 81, 92, 83, 63, 50],⟨areaIndex (5,7,8),true,(119493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[44, 59, 86, 89, 15, 43],⟨areaIndex (1,3,8),false,(38621/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[43, 58, 30, 19, 43],⟨areaIndex (1,5,8),false,(76957/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[44, 59, 31, 20, 13, 71],⟨areaIndex (2,3,8),true,(103167/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[45, 60, 32, 21, 38, 13],⟨areaIndex (2,5,8),false,(554247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[3, 6, 76, 80, 101, 94, 88],⟨areaIndex (0,5,7),true,(120993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[15, 62, 69, 2, 41, 95],⟨areaIndex (0,5,8),true,(95549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[16, 63, 70, 3, 17, 48],⟨areaIndex (1,3,8),false,(8972/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[17, 64, 71, 4, 17],⟨areaIndex (2,3,8),false,(107/200)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[18, 65, 72, 5, 75, 68],⟨areaIndex (4,5,8),true,(99767/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(99767/1000000)⟩, ⟨areaIndex (2,3,8),false,(107/200)⟩, ⟨areaIndex (1,3,8),false,(8972/15625)⟩,
   ⟨areaIndex (0,5,8),true,(95549/1000000)⟩, ⟨areaIndex (0,5,7),true,(120993/1000000)⟩, ⟨areaIndex (2,5,8),false,(554247/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(103167/500000)⟩, ⟨areaIndex (1,5,8),false,(76957/125000)⟩, ⟨areaIndex (1,3,8),false,(38621/62500)⟩,
   ⟨areaIndex (5,7,8),true,(119493/1000000)⟩, ⟨areaIndex (2,4,7),true,(118983/1000000)⟩, ⟨areaIndex (3,7,8),true,(118999/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[49, 25, 74, 10, 17, 18],⟨areaIndex (3,4,7),false,(6843/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[50, 1, 74, 15, 18, 19],⟨areaIndex (3,4,8),false,(104579/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[51, 2, 75, 16, 79, 69, 67],⟨areaIndex (3,8,9),true,(59921/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[52, 3, 76, 17, 52],⟨areaIndex (4,5,8),false,(475353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 13, 75, 78, 80, 18],⟨areaIndex (2,4,7),true,(137797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[10, 14, 76, 79, 82, 70, 2],⟨areaIndex (3,7,9),true,(128713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[11, 15, 77, 80, 55, 2],⟨areaIndex (4,5,7),false,(665491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[0, 16, 70, 7, 74, 72, 1],⟨areaIndex (3,8,9),true,(62173/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[29, 68, 70, 8, 104, 12, 99],⟨areaIndex (0,7,8),true,(121801/1000000)⟩⟩, .regular ⟨.polynomial 30,[90, 18],⟨areaIndex (1,3,5),true,(719343/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[81, 21],⟨areaIndex (2,3,5),true,(718849/1000000)⟩⟩, .regular ⟨.polynomial 32,[113, 2, 82],⟨areaIndex (0,2,8),true,(307801/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(307801/1000000)⟩, ⟨areaIndex (2,3,5),true,(718849/1000000)⟩, ⟨areaIndex (1,3,5),true,(719343/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(121801/1000000)⟩, ⟨areaIndex (3,8,9),true,(62173/500000)⟩, ⟨areaIndex (4,5,7),false,(665491/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(128713/1000000)⟩, ⟨areaIndex (2,4,7),true,(137797/1000000)⟩, ⟨areaIndex (4,5,8),false,(475353/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(59921/500000)⟩, ⟨areaIndex (3,4,8),false,(104579/500000)⟩, ⟨areaIndex (3,4,7),false,(6843/25000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 33,[114, 103, 28],⟨areaIndex (0,2,9),true,(302991/1000000)⟩⟩, .regular ⟨.polynomial 34,[111, 16, 79],⟨areaIndex (0,3,5),true,(281549/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[109, 5, 77],⟨areaIndex (0,4,7),true,(307801/1000000)⟩⟩, .regular ⟨.polynomial 36,[104, 98, 10],⟨areaIndex (1,2,4),true,(323797/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[101, 99, 28],⟨areaIndex (1,3,4),true,(164697/500000)⟩⟩, .regular ⟨.polynomial 38,[102, 98, 28],⟨areaIndex (1,3,8),true,(304999/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[92, 89, 27],⟨areaIndex (2,5,8),true,(305493/1000000)⟩⟩, .regular ⟨.polynomial 40,[93, 35, 49],⟨areaIndex (2,5,9),true,(41627/125000)⟩⟩,
   .regular ⟨.polynomial 41,[86, 12, 80],⟨areaIndex (3,5,9),true,(155173/500000)⟩⟩, .regular ⟨.polynomial 2,[129, 118, 127, 124, 44],⟨areaIndex (0,2,5),true,(101627/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[130, 98, 0, 6, 77],⟨areaIndex (1,2,5),true,(55269/500000)⟩⟩, .regular ⟨.polynomial 42,[7, 100, 111, 102, 45],⟨areaIndex (1,2,3),true,(84/625)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(84/625)⟩, ⟨areaIndex (1,2,5),true,(55269/500000)⟩, ⟨areaIndex (0,2,5),true,(101627/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(155173/500000)⟩, ⟨areaIndex (2,5,9),true,(41627/125000)⟩, ⟨areaIndex (2,5,8),true,(305493/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(304999/1000000)⟩, ⟨areaIndex (1,3,4),true,(164697/500000)⟩, ⟨areaIndex (1,2,4),true,(323797/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(307801/1000000)⟩, ⟨areaIndex (0,3,5),true,(281549/1000000)⟩, ⟨areaIndex (0,2,9),true,(302991/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 43,[103, 4, 101, 100, 43],⟨areaIndex (2,4,9),true,(1433/12500)⟩⟩, .regular ⟨.polynomial 7,[1, 91, 7, 14, 76],⟨areaIndex (2,3,8),true,(3657/15625)⟩⟩,
   .regular ⟨.polynomial 9,[3, 92, 16, 7, 45],⟨areaIndex (1,5,8),true,(253621/1000000)⟩⟩, .regular ⟨.polynomial 10,[103, 93, 8, 96, 46],⟨areaIndex (4,5,8),true,(102483/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[62, 111, 13, 113, 27],⟨areaIndex (0,1,7),true,(146907/1000000)⟩⟩, .regular ⟨.polynomial 45,[114, 24, 112, 61, 28],⟨areaIndex (1,2,7),true,(101307/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[128, 112, 125, 12, 28],⟨areaIndex (0,1,8),true,(88483/500000)⟩⟩, .regular ⟨.polynomial 47,[19, 97, 129, 12, 32],⟨areaIndex (0,5,8),true,(106609/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[11, 135, 12, 132, 109, 129, 51],⟨areaIndex (0,4,9),true,(174719/500000)⟩⟩, .regular ⟨.polynomial 48,[112, 124, 100, 135, 110, 18, 55],⟨areaIndex (0,3,7),true,(157803/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[101, 4, 9, 119, 111, 117, 51],⟨areaIndex (1,7,9),true,(18779/200000)⟩⟩, .regular ⟨.polynomial 15,[25, 106, 101, 5, 17, 109, 42],⟨areaIndex (2,3,7),true,(85019/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(85019/500000)⟩, ⟨areaIndex (1,7,9),true,(18779/200000)⟩, ⟨areaIndex (0,3,7),true,(157803/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(174719/500000)⟩, ⟨areaIndex (0,5,8),true,(106609/1000000)⟩, ⟨areaIndex (0,1,8),true,(88483/500000)⟩,
   ⟨areaIndex (1,2,7),true,(101307/1000000)⟩, ⟨areaIndex (0,1,7),true,(146907/1000000)⟩, ⟨areaIndex (4,5,8),true,(102483/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(253621/1000000)⟩, ⟨areaIndex (2,3,8),true,(3657/15625)⟩, ⟨areaIndex (2,4,9),true,(1433/12500)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 17,[26, 127, 22, 1, 142, 30, 60],⟨areaIndex (5,7,9),true,(73027/500000)⟩⟩, .regular ⟨.polynomial 50,[116, 128, 137, 53, 140, 31, 93],⟨areaIndex (4,7,9),true,(150753/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[9, 4, 123],⟨areaIndex (0,1,3),true,(39771/100000)⟩⟩, .regular ⟨.polynomial 52,[137, 7, 105],⟨areaIndex (0,3,5),true,(292609/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 123, 35],⟨areaIndex (1,2,4),true,(41513/125000)⟩⟩, .regular ⟨.polynomial 53,[92, 23, 107],⟨areaIndex (1,5,8),false,(148043/250000)⟩⟩,
   .regular ⟨.polynomial 54,[125, 7, 4],⟨areaIndex (1,4,9),true,(21103/62500)⟩⟩, .regular ⟨.polynomial 55,[62, 24, 109],⟨areaIndex (2,3,8),false,(508507/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[118, 60, 7],⟨areaIndex (2,5,9),true,(71209/200000)⟩⟩, .regular ⟨.polynomial 22,[17, 108, 54],⟨areaIndex (4,5,7),true,(9843/31250)⟩⟩,
   .regular ⟨.polynomial 24,[29],⟨areaIndex (0,1,4),false,(335303/500000)⟩⟩, .regular ⟨.polynomial 26,[2],⟨areaIndex (4,5,9),false,(128791/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(128791/200000)⟩, ⟨areaIndex (0,1,4),false,(335303/500000)⟩, ⟨areaIndex (4,5,7),true,(9843/31250)⟩,
   ⟨areaIndex (2,5,9),true,(71209/200000)⟩, ⟨areaIndex (2,3,8),false,(508507/1000000)⟩, ⟨areaIndex (1,4,9),true,(21103/62500)⟩,
   ⟨areaIndex (1,5,8),false,(148043/250000)⟩, ⟨areaIndex (1,2,4),true,(41513/125000)⟩, ⟨areaIndex (0,3,5),true,(292609/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(39771/100000)⟩, ⟨areaIndex (4,7,9),true,(150753/1000000)⟩, ⟨areaIndex (5,7,9),true,(73027/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 56,[24],⟨areaIndex (1,2,5),true,(84/625)⟩⟩, .regular ⟨.polynomial 28,[38],⟨areaIndex (3,4,5),false,(281151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[74, 135, 16, 21, 37, 138, 127],⟨areaIndex (2,7,9),true,(60043/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[4, 133, 146, 20, 154, 10],⟨areaIndex (2,4,8),true,(1423/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[5, 134, 147, 21, 19, 9],⟨areaIndex (4,8,9),true,(19057/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[110, 18, 144, 24, 153, 36, 120],⟨areaIndex (3,4,7),true,(75169/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[111, 19, 145, 25, 152, 36, 46],⟨areaIndex (3,7,8),true,(128349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[109, 4, 146, 157, 23, 36, 115],⟨areaIndex (5,7,8),true,(125769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[107, 122, 29, 38, 7, 75],⟨areaIndex (2,5,8),false,(529809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[59, 2, 138, 142, 163, 17, 25],⟨areaIndex (0,5,7),true,(127533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[77, 124, 39, 32, 166, 19, 164],⟨areaIndex (0,1,8),true,(195631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[78, 125, 40, 33, 37, 19],⟨areaIndex (0,5,8),true,(6811/62500)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(6811/62500)⟩, ⟨areaIndex (0,1,8),true,(195631/1000000)⟩, ⟨areaIndex (0,5,7),true,(127533/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(529809/1000000)⟩, ⟨areaIndex (5,7,8),true,(125769/1000000)⟩, ⟨areaIndex (3,7,8),true,(128349/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(75169/500000)⟩, ⟨areaIndex (4,8,9),true,(19057/200000)⟩, ⟨areaIndex (2,4,8),true,(1423/10000)⟩,
   ⟨areaIndex (2,7,9),true,(60043/500000)⟩, ⟨areaIndex (3,4,5),false,(281151/1000000)⟩, ⟨areaIndex (1,2,5),true,(84/625)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[79, 126, 41, 34, 36, 111],⟨areaIndex (1,3,8),false,(135339/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[110, 15, 135, 56, 78, 11],⟨areaIndex (3,4,7),false,(67459/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[111, 34, 43, 10, 139, 129, 41],⟨areaIndex (3,8,9),true,(64041/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[112, 35, 44, 11, 112],⟨areaIndex (4,5,8),false,(54223/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 8, 135, 138, 140, 12],⟨areaIndex (2,4,7),true,(146799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 9, 136, 139, 142, 44, 2],⟨areaIndex (3,7,9),true,(137309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[9, 10, 137, 140, 115, 2],⟨areaIndex (4,5,7),false,(648227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[0, 11, 130, 39, 134, 46, 1],⟨areaIndex (3,8,9),true,(131187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[20, 128, 15, 40, 53, 10, 159],⟨areaIndex (0,7,8),true,(129131/1000000)⟩⟩, .regular ⟨.polynomial 30,[150, 13],⟨areaIndex (1,3,5),true,(725619/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[141, 15],⟨areaIndex (2,3,5),true,(728199/1000000)⟩⟩, .regular ⟨.polynomial 32,[173, 2, 142],⟨areaIndex (0,2,8),true,(315131/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(315131/1000000)⟩, ⟨areaIndex (2,3,5),true,(728199/1000000)⟩, ⟨areaIndex (1,3,5),true,(725619/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(129131/1000000)⟩, ⟨areaIndex (3,8,9),true,(131187/1000000)⟩, ⟨areaIndex (4,5,7),false,(648227/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(137309/1000000)⟩, ⟨areaIndex (2,4,7),true,(146799/1000000)⟩, ⟨areaIndex (4,5,8),false,(54223/125000)⟩,
   ⟨areaIndex (3,8,9),true,(64041/500000)⟩, ⟨areaIndex (3,4,7),false,(67459/250000)⟩, ⟨areaIndex (1,3,8),false,(135339/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 33,[174, 163, 21],⟨areaIndex (0,2,9),true,(153043/500000)⟩⟩, .regular ⟨.polynomial 34,[171, 13, 139],⟨areaIndex (0,3,5),true,(4609/15625)⟩⟩,
   .regular ⟨.polynomial 35,[169, 5, 137],⟨areaIndex (0,4,7),true,(315131/1000000)⟩⟩, .regular ⟨.polynomial 36,[45, 158, 10],⟨areaIndex (1,2,4),true,(170553/500000)⟩⟩,
   .regular ⟨.polynomial 37,[161, 159, 22],⟨areaIndex (1,3,4),true,(168169/500000)⟩⟩, .regular ⟨.polynomial 38,[162, 158, 22],⟨areaIndex (1,3,8),true,(314349/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[127, 13, 152],⟨areaIndex (4,5,7),false,(320889/500000)⟩⟩, .regular ⟨.polynomial 39,[153, 150, 23],⟨areaIndex (2,5,8),true,(311769/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[154, 29, 43],⟨areaIndex (2,5,9),true,(17957/50000)⟩⟩, .regular ⟨.polynomial 41,[147, 13, 141],⟨areaIndex (3,5,9),true,(317187/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[6, 159, 170, 161, 104],⟨areaIndex (1,2,3),true,(6983/50000)⟩⟩, .regular ⟨.polynomial 7,[0, 149, 5, 12, 134],⟨areaIndex (2,3,8),true,(122149/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(122149/500000)⟩, ⟨areaIndex (1,2,3),true,(6983/50000)⟩, ⟨areaIndex (3,5,9),true,(317187/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(17957/50000)⟩, ⟨areaIndex (2,5,8),true,(311769/1000000)⟩, ⟨areaIndex (4,5,7),false,(320889/500000)⟩,
   ⟨areaIndex (1,3,8),true,(314349/1000000)⟩, ⟨areaIndex (1,3,4),true,(168169/500000)⟩, ⟨areaIndex (1,2,4),true,(170553/500000)⟩,
   ⟨areaIndex (0,4,7),true,(315131/1000000)⟩, ⟨areaIndex (0,3,5),true,(4609/15625)⟩, ⟨areaIndex (0,2,9),true,(153043/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 9,[35, 150, 14, 4, 103],⟨areaIndex (1,5,8),true,(131601/500000)⟩⟩, .regular ⟨.polynomial 10,[161, 151, 5, 154, 104],⟨areaIndex (4,5,8),true,(103127/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[52, 169, 11, 171, 24],⟨areaIndex (0,1,7),true,(81499/500000)⟩⟩, .regular ⟨.polynomial 45,[172, 22, 170, 51, 25],⟨areaIndex (1,2,7),true,(109199/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[173, 50, 171, 22, 26],⟨areaIndex (1,7,9),true,(99281/1000000)⟩⟩, .regular ⟨.polynomial 47,[17, 155, 187, 9, 45],⟨areaIndex (0,5,8),true,(28663/250000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 193, 9, 190, 167, 187, 109],⟨areaIndex (0,4,9),true,(90677/250000)⟩⟩, .regular ⟨.polynomial 48,[170, 182, 158, 193, 168, 16, 113],⟨areaIndex (0,3,7),true,(160031/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[22, 163, 158, 4, 14, 166, 50],⟨areaIndex (2,3,7),true,(7219/40000)⟩⟩, .regular ⟨.polynomial 17,[23, 184, 19, 4, 199, 27, 117],⟨areaIndex (5,7,9),true,(37981/250000)⟩⟩,
   .regular ⟨.polynomial 50,[173, 185, 194, 43, 197, 28, 150],⟨areaIndex (4,7,9),true,(31699/200000)⟩⟩, .regular ⟨.polynomial 51,[8, 3, 180],⟨areaIndex (0,1,3),true,(416029/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(416029/1000000)⟩, ⟨areaIndex (4,7,9),true,(31699/200000)⟩, ⟨areaIndex (5,7,9),true,(37981/250000)⟩,
   ⟨areaIndex (2,3,7),true,(7219/40000)⟩, ⟨areaIndex (0,3,7),true,(160031/1000000)⟩, ⟨areaIndex (0,4,9),true,(90677/250000)⟩,
   ⟨areaIndex (0,5,8),true,(28663/250000)⟩, ⟨areaIndex (1,7,9),true,(99281/1000000)⟩, ⟨areaIndex (1,2,7),true,(109199/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(81499/500000)⟩, ⟨areaIndex (4,5,8),true,(103127/1000000)⟩, ⟨areaIndex (1,5,8),true,(131601/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 52,[194, 6, 162],⟨areaIndex (0,3,5),true,(75163/250000)⟩⟩, .regular ⟨.polynomial 18,[9, 180, 32],⟨areaIndex (1,2,4),true,(174499/500000)⟩⟩,
   .regular ⟨.polynomial 59,[10, 179, 169],⟨areaIndex (1,2,8),true,(295199/1000000)⟩⟩, .regular ⟨.polynomial 53,[150, 21, 165],⟨areaIndex (1,5,8),false,(291411/500000)⟩⟩,
   .regular ⟨.polynomial 54,[183, 11, 5],⟨areaIndex (1,4,9),true,(43847/125000)⟩⟩, .regular ⟨.polynomial 55,[120, 21, 167],⟨areaIndex (2,3,8),false,(502231/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[176, 51, 8],⟨areaIndex (2,5,9),true,(36501/100000)⟩⟩, .regular ⟨.polynomial 24,[26],⟨areaIndex (0,1,4),false,(331831/500000)⟩⟩,
   .regular ⟨.polynomial 26,[1],⟨areaIndex (4,5,9),false,(63499/100000)⟩⟩, .support 60 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [6, 48] ⟨areaIndex (1,2,5),true,(35579/250000)⟩,
   .regular ⟨.polynomial 28,[35],⟨areaIndex (3,4,5),false,(271801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[131, 192, 15, 20, 34, 195, 184],⟨areaIndex (2,7,9),true,(24097/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(24097/200000)⟩, ⟨areaIndex (3,4,5),false,(271801/1000000)⟩, ⟨areaIndex (1,2,5),true,(35579/250000)⟩,
   ⟨areaIndex (4,5,9),false,(63499/100000)⟩, ⟨areaIndex (0,1,4),false,(331831/500000)⟩, ⟨areaIndex (2,5,9),true,(36501/100000)⟩,
   ⟨areaIndex (2,3,8),false,(502231/1000000)⟩, ⟨areaIndex (1,4,9),true,(43847/125000)⟩, ⟨areaIndex (1,5,8),false,(291411/500000)⟩,
   ⟨areaIndex (1,2,8),true,(295199/1000000)⟩, ⟨areaIndex (1,2,4),true,(174499/500000)⟩, ⟨areaIndex (0,3,5),true,(75163/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[4, 190, 203, 49, 211, 10],⟨areaIndex (2,4,8),true,(36539/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[5, 191, 204, 50, 18, 8],⟨areaIndex (4,8,9),true,(99981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[167, 21, 201, 23, 210, 33, 177],⟨areaIndex (3,4,7),true,(38183/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[168, 22, 202, 24, 209, 33, 43],⟨areaIndex (3,7,8),true,(131967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[166, 4, 203, 214, 15, 41, 30],⟨areaIndex (3,5,7),true,(72781/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[167, 5, 204, 215, 23, 33, 173],⟨areaIndex (5,7,8),true,(32039/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[165, 180, 29, 36, 8, 133],⟨areaIndex (2,5,8),false,(1041/2000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[54, 3, 196, 200, 221, 18, 25],⟨areaIndex (0,5,7),true,(16549/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[135, 3, 190, 23, 133, 9],⟨areaIndex (3,4,7),false,(13391/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[136, 183, 37, 33, 225, 21, 223],⟨areaIndex (0,1,8),true,(51009/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[137, 184, 38, 34, 35, 169],⟨areaIndex (1,3,8),false,(106793/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[4, 5, 190, 193, 195, 10],⟨areaIndex (2,4,7),true,(75057/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(75057/500000)⟩, ⟨areaIndex (1,3,8),false,(106793/200000)⟩, ⟨areaIndex (0,1,8),true,(51009/250000)⟩,
   ⟨areaIndex (3,4,7),false,(13391/50000)⟩, ⟨areaIndex (0,5,7),true,(16549/125000)⟩, ⟨areaIndex (2,5,8),false,(1041/2000)⟩,
   ⟨areaIndex (5,7,8),true,(32039/250000)⟩, ⟨areaIndex (3,5,7),true,(72781/200000)⟩, ⟨areaIndex (3,7,8),true,(131967/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(38183/250000)⟩, ⟨areaIndex (4,8,9),true,(99981/1000000)⟩, ⟨areaIndex (2,4,8),true,(36539/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[5, 6, 191, 194, 197, 38, 52],⟨areaIndex (3,7,9),true,(139879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[42, 7, 184, 35, 188, 39, 0],⟨areaIndex (3,8,9),true,(133019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[17, 182, 12, 36, 47, 6, 213],⟨areaIndex (0,7,8),true,(26347/200000)⟩⟩, .regular ⟨.polynomial 30,[204, 9],⟨areaIndex (1,3,5),true,(364003/500000)⟩⟩,
   .regular ⟨.polynomial 31,[195, 12],⟨areaIndex (2,3,5),true,(731817/1000000)⟩⟩, .regular ⟨.polynomial 61,[7, 220, 207],⟨areaIndex (0,1,4),true,(97509/250000)⟩⟩,
   .regular ⟨.polynomial 32,[228, 3, 197],⟨areaIndex (0,2,8),true,(63547/200000)⟩⟩, .regular ⟨.polynomial 33,[229, 218, 19],⟨areaIndex (0,2,9),true,(61297/200000)⟩⟩,
   .regular ⟨.polynomial 35,[223, 5, 191],⟨areaIndex (0,4,7),true,(63547/200000)⟩⟩, .regular ⟨.polynomial 37,[214, 212, 18],⟨areaIndex (1,3,4),true,(84683/250000)⟩⟩,
   .regular ⟨.polynomial 38,[215, 211, 18],⟨areaIndex (1,3,8),true,(317967/1000000)⟩⟩, .regular ⟨.polynomial 39,[205, 202, 17],⟨areaIndex (2,5,8),true,(78539/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(78539/250000)⟩, ⟨areaIndex (1,3,8),true,(317967/1000000)⟩, ⟨areaIndex (1,3,4),true,(84683/250000)⟩,
   ⟨areaIndex (0,4,7),true,(63547/200000)⟩, ⟨areaIndex (0,2,9),true,(61297/200000)⟩, ⟨areaIndex (0,2,8),true,(63547/200000)⟩,
   ⟨areaIndex (0,1,4),true,(97509/250000)⟩, ⟨areaIndex (2,3,5),true,(731817/1000000)⟩, ⟨areaIndex (1,3,5),true,(364003/500000)⟩,
   ⟨areaIndex (0,7,8),true,(26347/200000)⟩, ⟨areaIndex (3,8,9),true,(133019/1000000)⟩, ⟨areaIndex (3,7,9),true,(139879/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 40,[206, 24, 38],⟨areaIndex (2,5,9),true,(365409/1000000)⟩⟩, .regular ⟨.polynomial 41,[199, 11, 193],⟨areaIndex (3,5,9),true,(319019/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[213, 1, 211, 210, 153],⟨areaIndex (2,4,9),true,(118869/1000000)⟩⟩, .regular ⟨.polynomial 62,[211, 202, 0, 204, 30],⟨areaIndex (2,3,4),true,(119051/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[30, 202, 12, 4, 155],⟨areaIndex (1,5,8),true,(1067/4000)⟩⟩, .regular ⟨.polynomial 10,[213, 203, 5, 206, 156],⟨areaIndex (4,5,8),true,(25843/250000)⟩⟩,
   .regular ⟨.polynomial 44,[46, 221, 9, 223, 21],⟨areaIndex (0,1,7),true,(165903/1000000)⟩⟩, .regular ⟨.polynomial 45,[224, 19, 222, 46, 22],⟨areaIndex (1,2,7),true,(28699/250000)⟩⟩,
   .regular ⟨.polynomial 58,[225, 45, 223, 19, 23],⟨areaIndex (1,7,9),true,(103609/1000000)⟩⟩, .regular ⟨.polynomial 47,[14, 207, 239, 9, 39],⟨areaIndex (0,5,8),true,(117009/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 245, 9, 242, 219, 239, 161],⟨areaIndex (0,4,9),true,(183019/500000)⟩⟩, .regular ⟨.polynomial 48,[7, 234, 210, 245, 220, 14, 165],⟨areaIndex (0,3,7),true,(161013/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(161013/1000000)⟩, ⟨areaIndex (0,4,9),true,(183019/500000)⟩, ⟨areaIndex (0,5,8),true,(117009/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(103609/1000000)⟩, ⟨areaIndex (1,2,7),true,(28699/250000)⟩, ⟨areaIndex (0,1,7),true,(165903/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(25843/250000)⟩, ⟨areaIndex (1,5,8),true,(1067/4000)⟩, ⟨areaIndex (2,3,4),true,(119051/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(118869/1000000)⟩, ⟨areaIndex (3,5,9),true,(319019/1000000)⟩, ⟨areaIndex (2,5,9),true,(365409/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 15,[20, 215, 210, 4, 13, 218, 44],⟨areaIndex (2,3,7),true,(92611/500000)⟩⟩, .regular ⟨.polynomial 17,[21, 236, 48, 4, 251, 24, 169],⟨areaIndex (5,7,9),true,(3103/20000)⟩⟩,
   .regular ⟨.polynomial 50,[10, 237, 246, 38, 249, 25, 202],⟨areaIndex (4,7,9),true,(16071/100000)⟩⟩, .regular ⟨.polynomial 51,[8, 3, 232],⟨areaIndex (0,1,3),true,(104979/250000)⟩⟩,
   .regular ⟨.polynomial 52,[246, 6, 214],⟨areaIndex (0,3,5),true,(303009/1000000)⟩⟩, .regular ⟨.polynomial 18,[9, 232, 29],⟨areaIndex (1,2,4),true,(35791/100000)⟩⟩,
   .regular ⟨.polynomial 59,[10, 231, 221],⟨areaIndex (1,2,8),true,(75199/250000)⟩⟩, .regular ⟨.polynomial 53,[202, 20, 217],⟨areaIndex (1,5,8),false,(144801/250000)⟩⟩,
   .regular ⟨.polynomial 54,[235, 11, 5],⟨areaIndex (1,4,9),true,(357319/1000000)⟩⟩, .regular ⟨.polynomial 55,[172, 21, 219],⟨areaIndex (2,3,8),false,(124961/250000)⟩⟩,
   .regular ⟨.polynomial 21,[228, 46, 8],⟨areaIndex (2,5,9),true,(73727/200000)⟩⟩, .regular ⟨.polynomial 22,[17, 218, 41],⟨areaIndex (4,5,7),true,(20283/62500)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(20283/62500)⟩, ⟨areaIndex (2,5,9),true,(73727/200000)⟩, ⟨areaIndex (2,3,8),false,(124961/250000)⟩,
   ⟨areaIndex (1,4,9),true,(357319/1000000)⟩, ⟨areaIndex (1,5,8),false,(144801/250000)⟩, ⟨areaIndex (1,2,8),true,(75199/250000)⟩,
   ⟨areaIndex (1,2,4),true,(35791/100000)⟩, ⟨areaIndex (0,3,5),true,(303009/1000000)⟩, ⟨areaIndex (0,1,3),true,(104979/250000)⟩,
   ⟨areaIndex (4,7,9),true,(16071/100000)⟩, ⟨areaIndex (5,7,9),true,(3103/20000)⟩, ⟨areaIndex (2,3,7),true,(92611/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 24,[26],⟨areaIndex (0,1,4),false,(165317/250000)⟩⟩, .regular ⟨.polynomial 24,[31],⟨areaIndex (1,3,4),false,(152491/250000)⟩⟩,
   .regular ⟨.polynomial 26,[3],⟨areaIndex (4,5,9),false,(126273/200000)⟩⟩, .support 60 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [8, 44] ⟨areaIndex (1,2,5),true,(147751/1000000)⟩,
   .support 27 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [10, 2] ⟨areaIndex (1,2,3),true,(72253/500000)⟩, .regular ⟨.polynomial 28,[36],⟨areaIndex (3,4,5),false,(268183/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[26],⟨areaIndex (2,4,5),false,(880949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[187, 248, 19, 24, 35, 251, 240],⟨areaIndex (2,7,9),true,(15067/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[7, 246, 259, 46, 267, 14],⟨areaIndex (2,4,8),true,(147939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[8, 247, 260, 47, 22, 12],⟨areaIndex (4,8,9),true,(25433/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[223, 25, 257, 27, 266, 36, 233],⟨areaIndex (3,4,7),true,(77113/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[224, 26, 258, 28, 265, 36, 45],⟨areaIndex (3,7,8),true,(133059/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(133059/1000000)⟩, ⟨areaIndex (3,4,7),true,(77113/500000)⟩, ⟨areaIndex (4,8,9),true,(25433/250000)⟩,
   ⟨areaIndex (2,4,8),true,(147939/1000000)⟩, ⟨areaIndex (2,7,9),true,(15067/125000)⟩, ⟨areaIndex (2,4,5),false,(880949/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(268183/1000000)⟩, ⟨areaIndex (1,2,3),true,(72253/500000)⟩, ⟨areaIndex (1,2,5),true,(147751/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(126273/200000)⟩, ⟨areaIndex (1,3,4),false,(152491/250000)⟩, ⟨areaIndex (0,1,4),false,(165317/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[222, 4, 259, 270, 19, 43, 34],⟨areaIndex (3,5,7),true,(366367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[223, 5, 260, 271, 27, 37, 229],⟨areaIndex (5,7,8),true,(128933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[221, 236, 33, 39, 9, 45],⟨areaIndex (2,3,8),true,(3884/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[222, 237, 34, 40, 11, 190],⟨areaIndex (2,5,8),false,(129169/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[53, 4, 253, 257, 278, 23, 30],⟨areaIndex (0,5,7),true,(66879/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[192, 4, 247, 28, 190, 11],⟨areaIndex (3,4,7),false,(133451/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[193, 240, 42, 3, 282, 26, 280],⟨areaIndex (0,1,8),true,(206233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[194, 241, 43, 4, 14, 226],⟨areaIndex (1,3,8),false,(265431/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[13, 20, 250, 56, 13],⟨areaIndex (4,5,7),false,(127567/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 7, 248, 251, 253, 12],⟨areaIndex (2,4,7),true,(75773/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 8, 249, 252, 255, 44, 56],⟨areaIndex (3,7,9),true,(28177/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[2, 9, 242, 41, 246, 45, 0],⟨areaIndex (3,8,9),true,(26743/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(26743/200000)⟩, ⟨areaIndex (3,7,9),true,(28177/200000)⟩, ⟨areaIndex (2,4,7),true,(75773/500000)⟩,
   ⟨areaIndex (4,5,7),false,(127567/200000)⟩, ⟨areaIndex (1,3,8),false,(265431/500000)⟩, ⟨areaIndex (0,1,8),true,(206233/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(133451/500000)⟩, ⟨areaIndex (0,5,7),true,(66879/500000)⟩, ⟨areaIndex (2,5,8),false,(129169/250000)⟩,
   ⟨areaIndex (2,3,8),true,(3884/15625)⟩, ⟨areaIndex (5,7,8),true,(128933/1000000)⟩, ⟨areaIndex (3,5,7),true,(366367/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[21, 240, 14, 42, 51, 7, 271],⟨areaIndex (0,7,8),true,(13267/100000)⟩⟩, .regular ⟨.polynomial 30,[262, 11],⟨areaIndex (1,3,5),true,(728783/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[253, 14],⟨areaIndex (2,3,5),true,(732909/1000000)⟩⟩, .regular ⟨.polynomial 61,[8, 278, 265],⟨areaIndex (0,1,4),true,(392233/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[286, 3, 255],⟨areaIndex (0,2,8),true,(31867/100000)⟩⟩, .regular ⟨.polynomial 33,[287, 276, 21],⟨areaIndex (0,2,9),true,(38317/125000)⟩⟩,
   .regular ⟨.polynomial 35,[281, 5, 249],⟨areaIndex (0,4,7),true,(31867/100000)⟩⟩, .regular ⟨.polynomial 37,[272, 270, 20],⟨areaIndex (1,3,4),true,(170113/500000)⟩⟩,
   .regular ⟨.polynomial 38,[273, 269, 20],⟨areaIndex (1,3,8),true,(319059/1000000)⟩⟩, .regular ⟨.polynomial 39,[263, 260, 19],⟨areaIndex (2,5,8),true,(314933/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[264, 26, 44],⟨areaIndex (2,5,9),true,(184343/500000)⟩⟩, .regular ⟨.polynomial 41,[257, 11, 251],⟨areaIndex (3,5,9),true,(63943/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(63943/200000)⟩, ⟨areaIndex (2,5,9),true,(184343/500000)⟩, ⟨areaIndex (2,5,8),true,(314933/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(319059/1000000)⟩, ⟨areaIndex (1,3,4),true,(170113/500000)⟩, ⟨areaIndex (0,4,7),true,(31867/100000)⟩,
   ⟨areaIndex (0,2,9),true,(38317/125000)⟩, ⟨areaIndex (0,2,8),true,(31867/100000)⟩, ⟨areaIndex (0,1,4),true,(392233/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(732909/1000000)⟩, ⟨areaIndex (1,3,5),true,(728783/1000000)⟩, ⟨areaIndex (0,7,8),true,(13267/100000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 43,[56, 1, 269, 268, 211],⟨areaIndex (2,4,9),true,(1868/15625)⟩⟩, .regular ⟨.polynomial 62,[269, 260, 0, 262, 34],⟨areaIndex (2,3,4),true,(29959/250000)⟩⟩,
   .regular ⟨.polynomial 63,[300, 11, 45, 34, 245],⟨areaIndex (0,2,5),true,(114051/1000000)⟩⟩, .regular ⟨.polynomial 9,[35, 261, 13, 5, 214],⟨areaIndex (1,5,8),true,(268201/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[272, 262, 6, 265, 215],⟨areaIndex (4,5,8),true,(103451/1000000)⟩⟩, .regular ⟨.polynomial 44,[53, 280, 10, 282, 23],⟨areaIndex (0,1,7),true,(167141/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[283, 20, 281, 53, 24],⟨areaIndex (1,2,7),true,(3667/31250)⟩⟩, .regular ⟨.polynomial 58,[284, 52, 282, 20, 25],⟨areaIndex (1,7,9),true,(1642/15625)⟩⟩,
   .regular ⟨.polynomial 47,[15, 266, 298, 10, 46],⟨areaIndex (0,5,8),true,(58943/500000)⟩⟩, .regular ⟨.polynomial 12,[9, 304, 10, 301, 278, 298, 220],⟨areaIndex (0,4,9),true,(367579/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[8, 293, 269, 304, 279, 15, 224],⟨areaIndex (0,3,7),true,(2524/15625)⟩⟩, .regular ⟨.polynomial 15,[21, 274, 269, 4, 14, 277, 51],⟨areaIndex (2,3,7),true,(11693/62500)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(11693/62500)⟩, ⟨areaIndex (0,3,7),true,(2524/15625)⟩, ⟨areaIndex (0,4,9),true,(367579/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(58943/500000)⟩, ⟨areaIndex (1,7,9),true,(1642/15625)⟩, ⟨areaIndex (1,2,7),true,(3667/31250)⟩,
   ⟨areaIndex (0,1,7),true,(167141/1000000)⟩, ⟨areaIndex (4,5,8),true,(103451/1000000)⟩, ⟨areaIndex (1,5,8),true,(268201/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(114051/1000000)⟩, ⟨areaIndex (2,3,4),true,(29959/250000)⟩, ⟨areaIndex (2,4,9),true,(1868/15625)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 17,[22, 295, 55, 4, 310, 25, 228],⟨areaIndex (5,7,9),true,(7817/50000)⟩⟩, .regular ⟨.polynomial 50,[11, 296, 305, 41, 308, 26, 261],⟨areaIndex (4,7,9),true,(101/625)⟩⟩,
   .regular ⟨.polynomial 51,[8, 3, 291],⟨areaIndex (0,1,3),true,(421677/1000000)⟩⟩, .regular ⟨.polynomial 52,[305, 6, 273],⟨areaIndex (0,3,5),true,(151943/500000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 291, 30],⟨areaIndex (1,2,4),true,(36189/100000)⟩⟩, .regular ⟨.polynomial 59,[10, 290, 280],⟨areaIndex (1,2,8),true,(18959/62500)⟩⟩,
   .regular ⟨.polynomial 53,[261, 21, 276],⟨areaIndex (1,5,8),false,(9033/15625)⟩⟩, .regular ⟨.polynomial 54,[294, 11, 5],⟨areaIndex (1,4,9),true,(44961/125000)⟩⟩,
   .regular ⟨.polynomial 55,[231, 22, 278],⟨areaIndex (2,3,8),false,(499067/1000000)⟩⟩, .regular ⟨.polynomial 21,[287, 49, 8],⟨areaIndex (2,5,9),true,(92469/250000)⟩⟩,
   .regular ⟨.polynomial 22,[17, 277, 44],⟨areaIndex (4,5,7),true,(40673/125000)⟩⟩, .regular ⟨.polynomial 24,[27],⟨areaIndex (0,1,4),false,(329887/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(329887/500000)⟩, ⟨areaIndex (4,5,7),true,(40673/125000)⟩, ⟨areaIndex (2,5,9),true,(92469/250000)⟩,
   ⟨areaIndex (2,3,8),false,(499067/1000000)⟩, ⟨areaIndex (1,4,9),true,(44961/125000)⟩, ⟨areaIndex (1,5,8),false,(9033/15625)⟩,
   ⟨areaIndex (1,2,8),true,(18959/62500)⟩, ⟨areaIndex (1,2,4),true,(36189/100000)⟩, ⟨areaIndex (0,3,5),true,(151943/500000)⟩,
   ⟨areaIndex (0,1,3),true,(421677/1000000)⟩, ⟨areaIndex (4,7,9),true,(101/625)⟩, ⟨areaIndex (5,7,9),true,(7817/50000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 24,[32],⟨areaIndex (1,3,4),false,(607767/1000000)⟩⟩, .regular ⟨.polynomial 26,[3],⟨areaIndex (4,5,9),false,(157531/250000)⟩⟩,
   .support 60 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [8, 46] ⟨areaIndex (1,2,5),true,(150137/1000000)⟩, .support 27 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [10, 2] ⟨areaIndex (1,2,3),true,(14689/100000)⟩,
   .regular ⟨.polynomial 28,[37],⟨areaIndex (3,4,5),false,(267091/1000000)⟩⟩, .regular ⟨.polynomial 29,[27],⟨areaIndex (2,4,5),false,(220041/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[246, 307, 19, 24, 36, 310, 299],⟨areaIndex (2,7,9),true,(120543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[7, 305, 318, 48, 326, 14],⟨areaIndex (2,4,8),true,(29767/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[8, 306, 319, 49, 22, 12],⟨areaIndex (4,8,9),true,(102513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[282, 25, 316, 27, 325, 37, 292],⟨areaIndex (3,4,7),true,(38707/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[283, 26, 317, 28, 324, 37, 46],⟨areaIndex (3,7,8),true,(16681/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[281, 4, 318, 329, 19, 44, 35],⟨areaIndex (3,5,7),true,(367249/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(367249/1000000)⟩, ⟨areaIndex (3,7,8),true,(16681/125000)⟩, ⟨areaIndex (3,4,7),true,(38707/250000)⟩,
   ⟨areaIndex (4,8,9),true,(102513/1000000)⟩, ⟨areaIndex (2,4,8),true,(29767/200000)⟩, ⟨areaIndex (2,7,9),true,(120543/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(220041/250000)⟩, ⟨areaIndex (3,4,5),false,(267091/1000000)⟩, ⟨areaIndex (1,2,3),true,(14689/100000)⟩,
   ⟨areaIndex (1,2,5),true,(150137/1000000)⟩, ⟨areaIndex (4,5,9),false,(157531/250000)⟩, ⟨areaIndex (1,3,4),false,(607767/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[282, 5, 319, 330, 27, 38, 288],⟨areaIndex (5,7,8),true,(64603/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[280, 295, 33, 40, 9, 46],⟨areaIndex (2,3,8),true,(124979/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[281, 296, 34, 41, 11, 249],⟨areaIndex (2,5,8),false,(515451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[55, 4, 312, 316, 337, 23, 30],⟨areaIndex (0,5,7),true,(4197/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[251, 4, 306, 28, 249, 11],⟨areaIndex (3,4,7),false,(266599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[252, 299, 43, 3, 341, 26, 339],⟨areaIndex (0,1,8),true,(51781/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[253, 300, 44, 4, 14, 285],⟨areaIndex (1,3,8),false,(52977/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[13, 20, 309, 57, 13],⟨areaIndex (4,5,7),false,(317809/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 7, 307, 310, 312, 12],⟨areaIndex (2,4,7),true,(38017/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 8, 308, 311, 314, 45, 57],⟨areaIndex (3,7,9),true,(113/800)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[2, 9, 301, 41, 305, 46, 0],⟨areaIndex (3,8,9),true,(16753/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[21, 299, 14, 42, 52, 7, 330],⟨areaIndex (0,7,8),true,(66513/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(66513/500000)⟩, ⟨areaIndex (3,8,9),true,(16753/125000)⟩, ⟨areaIndex (3,7,9),true,(113/800)⟩,
   ⟨areaIndex (2,4,7),true,(38017/250000)⟩, ⟨areaIndex (4,5,7),false,(317809/500000)⟩, ⟨areaIndex (1,3,8),false,(52977/100000)⟩,
   ⟨areaIndex (0,1,8),true,(51781/250000)⟩, ⟨areaIndex (3,4,7),false,(266599/1000000)⟩, ⟨areaIndex (0,5,7),true,(4197/31250)⟩,
   ⟨areaIndex (2,5,8),false,(515451/1000000)⟩, ⟨areaIndex (2,3,8),true,(124979/500000)⟩, ⟨areaIndex (5,7,8),true,(64603/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 30,[321, 11],⟨areaIndex (1,3,5),true,(22783/31250)⟩⟩, .regular ⟨.polynomial 31,[312, 14],⟨areaIndex (2,3,5),true,(366649/500000)⟩⟩,
   .regular ⟨.polynomial 61,[8, 337, 324],⟨areaIndex (0,1,4),true,(98281/250000)⟩⟩, .regular ⟨.polynomial 32,[345, 3, 314],⟨areaIndex (0,2,8),true,(159513/500000)⟩⟩,
   .regular ⟨.polynomial 35,[339, 4, 307],⟨areaIndex (0,4,7),true,(159513/500000)⟩⟩, .regular ⟨.polynomial 37,[330, 328, 19],⟨areaIndex (1,3,4),true,(85207/250000)⟩⟩,
   .regular ⟨.polynomial 38,[331, 327, 19],⟨areaIndex (1,3,8),true,(39931/125000)⟩⟩, .regular ⟨.polynomial 39,[321, 318, 18],⟨areaIndex (2,5,8),true,(157603/500000)⟩⟩,
   .regular ⟨.polynomial 40,[322, 25, 43],⟨areaIndex (2,5,9),true,(369883/1000000)⟩⟩, .regular ⟨.polynomial 41,[315, 10, 309],⟨areaIndex (3,5,9),true,(40003/125000)⟩⟩,
   .regular ⟨.polynomial 64,[353, 324, 55, 13, 28],⟨areaIndex (0,2,7),true,(46517/500000)⟩⟩, .regular ⟨.polynomial 43,[57, 2, 328, 327, 270],⟨areaIndex (2,4,9),true,(12003/100000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(12003/100000)⟩, ⟨areaIndex (0,2,7),true,(46517/500000)⟩, ⟨areaIndex (3,5,9),true,(40003/125000)⟩,
   ⟨areaIndex (2,5,9),true,(369883/1000000)⟩, ⟨areaIndex (2,5,8),true,(157603/500000)⟩, ⟨areaIndex (1,3,8),true,(39931/125000)⟩,
   ⟨areaIndex (1,3,4),true,(85207/250000)⟩, ⟨areaIndex (0,4,7),true,(159513/500000)⟩, ⟨areaIndex (0,2,8),true,(159513/500000)⟩,
   ⟨areaIndex (0,1,4),true,(98281/250000)⟩, ⟨areaIndex (2,3,5),true,(366649/500000)⟩, ⟨areaIndex (1,3,5),true,(22783/31250)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 62,[328, 319, 0, 321, 34],⟨areaIndex (2,3,4),true,(60071/500000)⟩⟩, .regular ⟨.polynomial 9,[34, 319, 12, 5, 272],⟨areaIndex (1,5,8),true,(6719/25000)⟩⟩,
   .regular ⟨.polynomial 10,[330, 320, 6, 323, 273],⟨areaIndex (4,5,8),true,(103479/1000000)⟩⟩, .regular ⟨.polynomial 44,[52, 338, 10, 340, 22],⟨areaIndex (0,1,7),true,(83819/500000)⟩⟩,
   .regular ⟨.polynomial 45,[341, 19, 339, 52, 23],⟨areaIndex (1,2,7),true,(11831/100000)⟩⟩, .regular ⟨.polynomial 58,[342, 51, 340, 19, 24],⟨areaIndex (1,7,9),true,(21129/200000)⟩⟩,
   .regular ⟨.polynomial 47,[14, 324, 356, 10, 45],⟨areaIndex (0,5,8),true,(118187/1000000)⟩⟩, .regular ⟨.polynomial 12,[9, 362, 10, 359, 336, 356, 278],⟨areaIndex (0,4,9),true,(46023/125000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 351, 327, 9, 337, 15, 282],⟨areaIndex (0,3,7),true,(161747/1000000)⟩⟩, .regular ⟨.polynomial 65,[54, 335, 53, 4, 367, 57, 312],⟨areaIndex (0,2,7),true,(46743/500000)⟩⟩,
   .regular ⟨.polynomial 15,[21, 333, 328, 5, 15, 336, 51],⟨areaIndex (2,3,7),true,(187703/1000000)⟩⟩, .regular ⟨.polynomial 17,[22, 354, 55, 5, 369, 25, 287],⟨areaIndex (5,7,9),true,(31357/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(31357/200000)⟩, ⟨areaIndex (2,3,7),true,(187703/1000000)⟩, ⟨areaIndex (0,2,7),true,(46743/500000)⟩,
   ⟨areaIndex (0,3,7),true,(161747/1000000)⟩, ⟨areaIndex (0,4,9),true,(46023/125000)⟩, ⟨areaIndex (0,5,8),true,(118187/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(21129/200000)⟩, ⟨areaIndex (1,2,7),true,(11831/100000)⟩, ⟨areaIndex (0,1,7),true,(83819/500000)⟩,
   ⟨areaIndex (4,5,8),true,(103479/1000000)⟩, ⟨areaIndex (1,5,8),true,(6719/25000)⟩, ⟨areaIndex (2,3,4),true,(60071/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 50,[11, 355, 364, 41, 367, 26, 320],⟨areaIndex (4,7,9),true,(80961/500000)⟩⟩, .regular ⟨.polynomial 51,[9, 4, 350],⟨areaIndex (0,1,3),true,(84477/200000)⟩⟩,
   .regular ⟨.polynomial 66,[4, 357, 43],⟨areaIndex (0,2,9),true,(307029/1000000)⟩⟩, .regular ⟨.polynomial 52,[365, 8, 333],⟨areaIndex (0,3,5),true,(304187/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 351, 31],⟨areaIndex (1,2,4),true,(181689/500000)⟩⟩, .regular ⟨.polynomial 59,[12, 350, 340],⟨areaIndex (1,2,8),true,(30431/100000)⟩⟩,
   .regular ⟨.polynomial 53,[321, 23, 336],⟨areaIndex (1,5,8),false,(577723/1000000)⟩⟩, .regular ⟨.polynomial 54,[354, 13, 6],⟨areaIndex (1,4,9),true,(360567/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[291, 24, 338],⟨areaIndex (2,3,8),false,(249397/500000)⟩⟩, .regular ⟨.polynomial 21,[347, 50, 9],⟨areaIndex (2,5,9),true,(46291/125000)⟩⟩,
   .regular ⟨.polynomial 22,[19, 337, 45],⟨areaIndex (4,5,7),true,(65137/200000)⟩⟩, .regular ⟨.polynomial 24,[29],⟨areaIndex (0,1,4),false,(164793/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(164793/250000)⟩, ⟨areaIndex (4,5,7),true,(65137/200000)⟩, ⟨areaIndex (2,5,9),true,(46291/125000)⟩,
   ⟨areaIndex (2,3,8),false,(249397/500000)⟩, ⟨areaIndex (1,4,9),true,(360567/1000000)⟩, ⟨areaIndex (1,5,8),false,(577723/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(30431/100000)⟩, ⟨areaIndex (1,2,4),true,(181689/500000)⟩, ⟨areaIndex (0,3,5),true,(304187/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(307029/1000000)⟩, ⟨areaIndex (0,1,3),true,(84477/200000)⟩, ⟨areaIndex (4,7,9),true,(80961/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 24,[33],⟨areaIndex (1,3,4),false,(151719/250000)⟩⟩, .regular ⟨.polynomial 26,[3],⟨areaIndex (4,5,9),false,(78709/125000)⟩⟩,
   .support 60 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [8, 47] ⟨areaIndex (1,2,5),true,(150979/1000000)⟩, .support 27 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [10, 2] ⟨areaIndex (1,2,3),true,(14781/100000)⟩,
   .regular ⟨.polynomial 28,[38],⟨areaIndex (3,4,5),false,(133351/500000)⟩⟩, .regular ⟨.polynomial 29,[28],⟨areaIndex (2,4,5),false,(439929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[306, 367, 21, 26, 15, 370, 359],⟨areaIndex (2,7,9),true,(120607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[7, 365, 378, 49, 386, 14],⟨areaIndex (2,4,8),true,(149181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[8, 366, 379, 50, 24, 12],⟨areaIndex (4,8,9),true,(3213/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[342, 27, 376, 29, 385, 39, 352],⟨areaIndex (3,4,7),true,(7753/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[343, 28, 377, 30, 384, 39, 47],⟨areaIndex (3,7,8),true,(26721/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[341, 4, 378, 25, 19, 45, 37],⟨areaIndex (3,5,7),true,(45947/125000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(45947/125000)⟩, ⟨areaIndex (3,7,8),true,(26721/200000)⟩, ⟨areaIndex (3,4,7),true,(7753/50000)⟩,
   ⟨areaIndex (4,8,9),true,(3213/31250)⟩, ⟨areaIndex (2,4,8),true,(149181/1000000)⟩, ⟨areaIndex (2,7,9),true,(120607/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(439929/500000)⟩, ⟨areaIndex (3,4,5),false,(133351/500000)⟩, ⟨areaIndex (1,2,3),true,(14781/100000)⟩,
   ⟨areaIndex (1,2,5),true,(150979/1000000)⟩, ⟨areaIndex (4,5,9),false,(78709/125000)⟩, ⟨areaIndex (1,3,4),false,(151719/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[342, 5, 379, 26, 29, 40, 348],⟨areaIndex (5,7,8),true,(129303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[340, 355, 35, 42, 9, 47],⟨areaIndex (2,3,8),true,(125229/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[341, 356, 36, 43, 11, 309],⟨areaIndex (2,5,8),false,(64377/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[56, 4, 372, 376, 397, 23, 32],⟨areaIndex (0,5,7),true,(67247/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[311, 4, 366, 29, 309, 11],⟨areaIndex (3,4,7),false,(66623/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[312, 359, 45, 3, 401, 27, 399],⟨areaIndex (0,1,8),true,(207469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[313, 360, 46, 4, 14, 345],⟨areaIndex (1,3,8),false,(529377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[13, 20, 369, 58, 13],⟨areaIndex (4,5,7),false,(63479/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 7, 367, 370, 372, 12],⟨areaIndex (2,4,7),true,(152259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 8, 368, 371, 374, 47, 58],⟨areaIndex (3,7,9),true,(141403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[2, 9, 361, 43, 365, 48, 0],⟨areaIndex (3,8,9),true,(2683/20000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[21, 359, 14, 44, 54, 7, 390],⟨areaIndex (0,7,8),true,(66579/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(66579/500000)⟩, ⟨areaIndex (3,8,9),true,(2683/20000)⟩, ⟨areaIndex (3,7,9),true,(141403/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(152259/1000000)⟩, ⟨areaIndex (4,5,7),false,(63479/100000)⟩, ⟨areaIndex (1,3,8),false,(529377/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(207469/1000000)⟩, ⟨areaIndex (3,4,7),false,(66623/250000)⟩, ⟨areaIndex (0,5,7),true,(67247/500000)⟩,
   ⟨areaIndex (2,5,8),false,(64377/125000)⟩, ⟨areaIndex (2,3,8),true,(125229/500000)⟩, ⟨areaIndex (5,7,8),true,(129303/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 30,[381, 11],⟨areaIndex (1,3,5),true,(729153/1000000)⟩⟩, .regular ⟨.polynomial 31,[372, 14],⟨areaIndex (2,3,5),true,(146691/200000)⟩⟩,
   .regular ⟨.polynomial 61,[8, 397, 384],⟨areaIndex (0,1,4),true,(393469/1000000)⟩⟩, .regular ⟨.polynomial 32,[41, 3, 374],⟨areaIndex (0,2,8),true,(79911/250000)⟩⟩,
   .regular ⟨.polynomial 35,[399, 4, 367],⟨areaIndex (0,4,7),true,(159579/500000)⟩⟩, .regular ⟨.polynomial 37,[390, 388, 19],⟨areaIndex (1,3,4),true,(17053/50000)⟩⟩,
   .regular ⟨.polynomial 38,[391, 387, 19],⟨areaIndex (1,3,8),true,(63921/200000)⟩⟩, .regular ⟨.polynomial 39,[381, 378, 18],⟨areaIndex (2,5,8),true,(315303/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[382, 25, 44],⟨areaIndex (2,5,9),true,(46299/125000)⟩⟩, .regular ⟨.polynomial 41,[375, 10, 369],⟨areaIndex (3,5,9),true,(6403/20000)⟩⟩,
   .regular ⟨.polynomial 43,[57, 1, 387, 386, 329],⟨areaIndex (2,4,9),true,(60111/500000)⟩⟩, .regular ⟨.polynomial 62,[387, 378, 0, 380, 33],⟨areaIndex (2,3,4),true,(120257/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(120257/1000000)⟩, ⟨areaIndex (2,4,9),true,(60111/500000)⟩, ⟨areaIndex (3,5,9),true,(6403/20000)⟩,
   ⟨areaIndex (2,5,9),true,(46299/125000)⟩, ⟨areaIndex (2,5,8),true,(315303/1000000)⟩, ⟨areaIndex (1,3,8),true,(63921/200000)⟩,
   ⟨areaIndex (1,3,4),true,(17053/50000)⟩, ⟨areaIndex (0,4,7),true,(159579/500000)⟩, ⟨areaIndex (0,2,8),true,(79911/250000)⟩,
   ⟨areaIndex (0,1,4),true,(393469/1000000)⟩, ⟨areaIndex (2,3,5),true,(146691/200000)⟩, ⟨areaIndex (1,3,5),true,(729153/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 9,[33, 378, 11, 4, 331],⟨areaIndex (1,5,8),true,(134479/500000)⟩⟩, .regular ⟨.polynomial 10,[389, 379, 5, 382, 332],⟨areaIndex (4,5,8),true,(103489/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[53, 397, 9, 399, 21],⟨areaIndex (0,1,7),true,(6713/40000)⟩⟩, .regular ⟨.polynomial 45,[400, 18, 398, 52, 22],⟨areaIndex (1,2,7),true,(118639/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[401, 51, 399, 18, 23],⟨areaIndex (1,7,9),true,(105853/1000000)⟩⟩, .regular ⟨.polynomial 47,[13, 383, 415, 9, 44],⟨areaIndex (0,5,8),true,(23677/200000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 421, 9, 418, 395, 415, 337],⟨areaIndex (0,4,9),true,(368437/1000000)⟩⟩, .regular ⟨.polynomial 48,[7, 410, 386, 57, 396, 14, 341],⟨areaIndex (0,3,7),true,(4049/25000)⟩⟩,
   .regular ⟨.polynomial 65,[54, 394, 52, 4, 426, 57, 371],⟨areaIndex (0,2,7),true,(23437/250000)⟩⟩, .regular ⟨.polynomial 15,[20, 392, 387, 5, 14, 395, 50],⟨areaIndex (2,3,7),true,(187923/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[16, 413, 422, 5, 19, 24, 346],⟨areaIndex (4,7,9),true,(162121/1000000)⟩⟩, .regular ⟨.polynomial 17,[22, 414, 55, 6, 429, 25, 347],⟨areaIndex (5,7,9),true,(156949/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(156949/1000000)⟩, ⟨areaIndex (4,7,9),true,(162121/1000000)⟩, ⟨areaIndex (2,3,7),true,(187923/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(23437/250000)⟩, ⟨areaIndex (0,3,7),true,(4049/25000)⟩, ⟨areaIndex (0,4,9),true,(368437/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(23677/200000)⟩, ⟨areaIndex (1,7,9),true,(105853/1000000)⟩, ⟨areaIndex (1,2,7),true,(118639/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(6713/40000)⟩, ⟨areaIndex (4,5,8),true,(103489/1000000)⟩, ⟨areaIndex (1,5,8),true,(134479/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 51,[9, 4, 409],⟨areaIndex (0,1,3),true,(84557/200000)⟩⟩, .regular ⟨.polynomial 66,[4, 416, 42],⟨areaIndex (0,2,9),true,(61471/200000)⟩⟩,
   .regular ⟨.polynomial 52,[424, 8, 392],⟨areaIndex (0,3,5),true,(60877/200000)⟩⟩, .regular ⟨.polynomial 18,[11, 410, 30],⟨areaIndex (1,2,4),true,(181949/500000)⟩⟩,
   .regular ⟨.polynomial 59,[12, 409, 399],⟨areaIndex (1,2,8),true,(304639/1000000)⟩⟩, .regular ⟨.polynomial 53,[380, 22, 395],⟨areaIndex (1,5,8),false,(288783/500000)⟩⟩,
   .regular ⟨.polynomial 54,[413, 13, 7],⟨areaIndex (1,4,9),true,(180487/500000)⟩⟩, .regular ⟨.polynomial 55,[350, 23, 397],⟨areaIndex (2,3,8),false,(498697/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[406, 49, 8],⟨areaIndex (2,5,9),true,(92639/250000)⟩⟩, .regular ⟨.polynomial 22,[19, 396, 44],⟨areaIndex (4,5,7),true,(10181/31250)⟩⟩,
   .regular ⟨.polynomial 24,[28],⟨areaIndex (0,1,4),false,(32947/50000)⟩⟩, .regular ⟨.polynomial 24,[32],⟨areaIndex (1,3,4),false,(606531/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(606531/1000000)⟩, ⟨areaIndex (0,1,4),false,(32947/50000)⟩, ⟨areaIndex (4,5,7),true,(10181/31250)⟩,
   ⟨areaIndex (2,5,9),true,(92639/250000)⟩, ⟨areaIndex (2,3,8),false,(498697/1000000)⟩, ⟨areaIndex (1,4,9),true,(180487/500000)⟩,
   ⟨areaIndex (1,5,8),false,(288783/500000)⟩, ⟨areaIndex (1,2,8),true,(304639/1000000)⟩, ⟨areaIndex (1,2,4),true,(181949/500000)⟩,
   ⟨areaIndex (0,3,5),true,(60877/200000)⟩, ⟨areaIndex (0,2,9),true,(61471/200000)⟩, ⟨areaIndex (0,1,3),true,(84557/200000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 26,[3],⟨areaIndex (4,5,9),false,(157361/250000)⟩⟩, .support 60 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [8, 46] ⟨areaIndex (1,2,5),true,(18909/125000)⟩,
   .support 27 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [10, 2] ⟨areaIndex (1,2,3),true,(9259/62500)⟩, .regular ⟨.polynomial 28,[37],⟨areaIndex (3,4,5),false,(53309/200000)⟩⟩,
   .regular ⟨.polynomial 29,[28],⟨areaIndex (2,4,5),false,(879743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[365, 426, 21, 26, 15, 429, 418],⟨areaIndex (2,7,9),true,(120649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[7, 424, 437, 48, 445, 14],⟨areaIndex (2,4,8),true,(149307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[8, 425, 438, 49, 24, 12],⟨areaIndex (4,8,9),true,(20589/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[401, 27, 435, 29, 444, 38, 411],⟨areaIndex (3,4,7),true,(155147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[402, 28, 436, 30, 443, 38, 46],⟨areaIndex (3,7,8),true,(33417/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[400, 4, 437, 25, 19, 44, 36],⟨areaIndex (3,5,7),true,(91941/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[401, 5, 438, 26, 29, 39, 407],⟨areaIndex (5,7,8),true,(25871/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(25871/200000)⟩, ⟨areaIndex (3,5,7),true,(91941/250000)⟩, ⟨areaIndex (3,7,8),true,(33417/250000)⟩,
   ⟨areaIndex (3,4,7),true,(155147/1000000)⟩, ⟨areaIndex (4,8,9),true,(20589/200000)⟩, ⟨areaIndex (2,4,8),true,(149307/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(120649/1000000)⟩, ⟨areaIndex (2,4,5),false,(879743/1000000)⟩, ⟨areaIndex (3,4,5),false,(53309/200000)⟩,
   ⟨areaIndex (1,2,3),true,(9259/62500)⟩, ⟨areaIndex (1,2,5),true,(18909/125000)⟩, ⟨areaIndex (4,5,9),false,(157361/250000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[399, 414, 35, 41, 9, 46],⟨areaIndex (2,3,8),true,(250657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[400, 415, 36, 42, 11, 368],⟨areaIndex (2,5,8),false,(102969/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[55, 4, 431, 435, 456, 23, 32],⟨areaIndex (0,5,7),true,(26919/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[370, 4, 425, 29, 368, 11],⟨areaIndex (3,4,7),false,(5329/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[371, 418, 44, 3, 460, 27, 458],⟨areaIndex (0,1,8),true,(51911/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[372, 419, 45, 4, 14, 404],⟨areaIndex (1,3,8),false,(529237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[13, 20, 428, 57, 13],⟨areaIndex (4,5,7),false,(158621/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 7, 426, 429, 431, 12],⟨areaIndex (2,4,7),true,(38083/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 8, 427, 430, 433, 46, 57],⟨areaIndex (3,7,9),true,(17683/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[2, 9, 420, 43, 424, 47, 0],⟨areaIndex (3,8,9),true,(134199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[21, 418, 14, 44, 53, 7, 449],⟨areaIndex (0,7,8),true,(133217/1000000)⟩⟩, .regular ⟨.polynomial 30,[440, 11],⟨areaIndex (1,3,5),true,(145841/200000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(145841/200000)⟩, ⟨areaIndex (0,7,8),true,(133217/1000000)⟩, ⟨areaIndex (3,8,9),true,(134199/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(17683/125000)⟩, ⟨areaIndex (2,4,7),true,(38083/250000)⟩, ⟨areaIndex (4,5,7),false,(158621/250000)⟩,
   ⟨areaIndex (1,3,8),false,(529237/1000000)⟩, ⟨areaIndex (0,1,8),true,(51911/250000)⟩, ⟨areaIndex (3,4,7),false,(5329/20000)⟩,
   ⟨areaIndex (0,5,7),true,(26919/200000)⟩, ⟨areaIndex (2,5,8),false,(102969/200000)⟩, ⟨areaIndex (2,3,8),true,(250657/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 31,[431, 14],⟨areaIndex (2,3,5),true,(366759/500000)⟩⟩, .regular ⟨.polynomial 61,[8, 456, 443],⟨areaIndex (0,1,4),true,(98411/250000)⟩⟩,
   .regular ⟨.polynomial 32,[41, 3, 433],⟨areaIndex (0,2,8),true,(63993/200000)⟩⟩, .regular ⟨.polynomial 35,[458, 4, 426],⟨areaIndex (0,4,7),true,(319217/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[449, 447, 19],⟨areaIndex (1,3,4),true,(341147/1000000)⟩⟩, .regular ⟨.polynomial 38,[450, 446, 19],⟨areaIndex (1,3,8),true,(79917/250000)⟩⟩,
   .regular ⟨.polynomial 39,[440, 437, 18],⟨areaIndex (2,5,8),true,(63071/200000)⟩⟩, .regular ⟨.polynomial 40,[441, 25, 43],⟨areaIndex (2,5,9),true,(185299/500000)⟩⟩,
   .regular ⟨.polynomial 41,[434, 10, 428],⟨areaIndex (3,5,9),true,(320199/1000000)⟩⟩, .regular ⟨.polynomial 43,[57, 1, 446, 445, 388],⟨areaIndex (2,4,9),true,(15037/125000)⟩⟩,
   .regular ⟨.polynomial 62,[446, 437, 0, 439, 33],⟨areaIndex (2,3,4),true,(120311/1000000)⟩⟩, .regular ⟨.polynomial 9,[33, 437, 11, 4, 390],⟨areaIndex (1,5,8),true,(33631/125000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(33631/125000)⟩, ⟨areaIndex (2,3,4),true,(120311/1000000)⟩, ⟨areaIndex (2,4,9),true,(15037/125000)⟩,
   ⟨areaIndex (3,5,9),true,(320199/1000000)⟩, ⟨areaIndex (2,5,9),true,(185299/500000)⟩, ⟨areaIndex (2,5,8),true,(63071/200000)⟩,
   ⟨areaIndex (1,3,8),true,(79917/250000)⟩, ⟨areaIndex (1,3,4),true,(341147/1000000)⟩, ⟨areaIndex (0,4,7),true,(319217/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(63993/200000)⟩, ⟨areaIndex (0,1,4),true,(98411/250000)⟩, ⟨areaIndex (2,3,5),true,(366759/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 10,[448, 438, 5, 441, 391],⟨areaIndex (4,5,8),true,(20699/200000)⟩⟩, .regular ⟨.polynomial 44,[53, 456, 9, 458, 21],⟨areaIndex (0,1,7),true,(83973/500000)⟩⟩,
   .regular ⟨.polynomial 45,[459, 18, 457, 52, 22],⟨areaIndex (1,2,7),true,(2969/25000)⟩⟩, .regular ⟨.polynomial 58,[460, 52, 458, 18, 23],⟨areaIndex (1,7,9),true,(105961/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[13, 442, 474, 9, 44],⟨areaIndex (0,5,8),true,(59239/500000)⟩⟩, .regular ⟨.polynomial 12,[8, 480, 9, 477, 454, 474, 396],⟨areaIndex (0,4,9),true,(368537/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 469, 445, 57, 455, 14, 400],⟨areaIndex (0,3,7),true,(81037/500000)⟩⟩, .regular ⟨.polynomial 65,[54, 453, 52, 4, 485, 57, 430],⟨areaIndex (0,2,7),true,(93867/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[20, 451, 446, 5, 14, 454, 50],⟨areaIndex (2,3,7),true,(47003/250000)⟩⟩, .regular ⟨.polynomial 67,[16, 472, 481, 5, 19, 24, 405],⟨areaIndex (4,7,9),true,(162241/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[22, 473, 55, 6, 488, 25, 406],⟨areaIndex (5,7,9),true,(157039/1000000)⟩⟩, .regular ⟨.polynomial 51,[9, 4, 468],⟨areaIndex (0,1,3),true,(21151/50000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(21151/50000)⟩, ⟨areaIndex (5,7,9),true,(157039/1000000)⟩, ⟨areaIndex (4,7,9),true,(162241/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(47003/250000)⟩, ⟨areaIndex (0,2,7),true,(93867/1000000)⟩, ⟨areaIndex (0,3,7),true,(81037/500000)⟩,
   ⟨areaIndex (0,4,9),true,(368537/1000000)⟩, ⟨areaIndex (0,5,8),true,(59239/500000)⟩, ⟨areaIndex (1,7,9),true,(105961/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(2969/25000)⟩, ⟨areaIndex (0,1,7),true,(83973/500000)⟩, ⟨areaIndex (4,5,8),true,(20699/200000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 66,[4, 475, 42],⟨areaIndex (0,2,9),true,(76879/250000)⟩⟩, .regular ⟨.polynomial 52,[483, 8, 451],⟨areaIndex (0,3,5),true,(152239/500000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 469, 30],⟨areaIndex (1,2,4),true,(91023/250000)⟩⟩, .regular ⟨.polynomial 59,[12, 468, 458],⟨areaIndex (1,2,8),true,(7619/25000)⟩⟩,
   .regular ⟨.polynomial 53,[439, 22, 454],⟨areaIndex (1,5,8),false,(577503/1000000)⟩⟩, .regular ⟨.polynomial 54,[472, 13, 7],⟨areaIndex (1,4,9),true,(180601/500000)⟩⟩,
   .regular ⟨.polynomial 55,[409, 23, 456],⟨areaIndex (2,3,8),false,(99729/200000)⟩⟩, .regular ⟨.polynomial 21,[465, 49, 8],⟨areaIndex (2,5,9),true,(5792/15625)⟩⟩,
   .regular ⟨.polynomial 22,[19, 455, 44],⟨areaIndex (4,5,7),true,(6517/20000)⟩⟩, .regular ⟨.polynomial 24,[28],⟨areaIndex (0,1,4),false,(658853/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[32],⟨areaIndex (1,3,4),false,(151589/250000)⟩⟩, .regular ⟨.polynomial 26,[3],⟨areaIndex (4,5,9),false,(9833/15625)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(9833/15625)⟩, ⟨areaIndex (1,3,4),false,(151589/250000)⟩, ⟨areaIndex (0,1,4),false,(658853/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(6517/20000)⟩, ⟨areaIndex (2,5,9),true,(5792/15625)⟩, ⟨areaIndex (2,3,8),false,(99729/200000)⟩,
   ⟨areaIndex (1,4,9),true,(180601/500000)⟩, ⟨areaIndex (1,5,8),false,(577503/1000000)⟩, ⟨areaIndex (1,2,8),true,(7619/25000)⟩,
   ⟨areaIndex (1,2,4),true,(91023/250000)⟩, ⟨areaIndex (0,3,5),true,(152239/500000)⟩, ⟨areaIndex (0,2,9),true,(76879/250000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.support 60 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [8, 46] ⟨areaIndex (1,2,5),true,(151383/1000000)⟩, .support 27 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [10, 2] ⟨areaIndex (1,2,3),true,(74143/500000)⟩,
   .regular ⟨.polynomial 28,[37],⟨areaIndex (3,4,5),false,(133241/500000)⟩⟩, .regular ⟨.polynomial 29,[28],⟨areaIndex (2,4,5),false,(879689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[424, 485, 21, 26, 15, 488, 477],⟨areaIndex (2,7,9),true,(120669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[7, 483, 496, 48, 504, 14],⟨areaIndex (2,4,8),true,(74677/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[8, 484, 497, 49, 24, 12],⟨areaIndex (4,8,9),true,(20601/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[460, 27, 494, 29, 503, 38, 470],⟨areaIndex (3,4,7),true,(38797/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[461, 28, 495, 30, 502, 38, 46],⟨areaIndex (3,7,8),true,(2089/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[459, 4, 496, 25, 19, 44, 36],⟨areaIndex (3,5,7),true,(367849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[460, 5, 497, 26, 29, 39, 466],⟨areaIndex (5,7,8),true,(6469/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[458, 473, 35, 41, 9, 46],⟨areaIndex (2,3,8),true,(250737/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(250737/1000000)⟩, ⟨areaIndex (5,7,8),true,(6469/50000)⟩, ⟨areaIndex (3,5,7),true,(367849/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(2089/15625)⟩, ⟨areaIndex (3,4,7),true,(38797/250000)⟩, ⟨areaIndex (4,8,9),true,(20601/200000)⟩,
   ⟨areaIndex (2,4,8),true,(74677/500000)⟩, ⟨areaIndex (2,7,9),true,(120669/1000000)⟩, ⟨areaIndex (2,4,5),false,(879689/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(133241/500000)⟩, ⟨areaIndex (1,2,3),true,(74143/500000)⟩, ⟨areaIndex (1,2,5),true,(151383/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[459, 474, 36, 42, 11, 427],⟨areaIndex (2,5,8),false,(514777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[55, 4, 490, 494, 515, 23, 32],⟨areaIndex (0,5,7),true,(134639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[429, 4, 484, 29, 427, 11],⟨areaIndex (3,4,7),false,(266433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[430, 477, 44, 3, 519, 27, 517],⟨areaIndex (0,1,8),true,(3246/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[431, 478, 45, 4, 14, 463],⟨areaIndex (1,3,8),false,(264583/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[13, 20, 487, 57, 13],⟨areaIndex (4,5,7),false,(634357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 7, 485, 488, 490, 12],⟨areaIndex (2,4,7),true,(3809/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 8, 486, 489, 492, 46, 57],⟨areaIndex (3,7,9),true,(8843/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[2, 9, 479, 43, 483, 47, 0],⟨areaIndex (3,8,9),true,(134219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[21, 477, 14, 44, 53, 7, 508],⟨areaIndex (0,7,8),true,(26649/200000)⟩⟩,
   .regular ⟨.polynomial 30,[499, 11],⟨areaIndex (1,3,5),true,(72923/100000)⟩⟩, .regular ⟨.polynomial 31,[490, 14],⟨areaIndex (2,3,5),true,(366773/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(366773/500000)⟩, ⟨areaIndex (1,3,5),true,(72923/100000)⟩, ⟨areaIndex (0,7,8),true,(26649/200000)⟩,
   ⟨areaIndex (3,8,9),true,(134219/1000000)⟩, ⟨areaIndex (3,7,9),true,(8843/62500)⟩, ⟨areaIndex (2,4,7),true,(3809/25000)⟩,
   ⟨areaIndex (4,5,7),false,(634357/1000000)⟩, ⟨areaIndex (1,3,8),false,(264583/500000)⟩, ⟨areaIndex (0,1,8),true,(3246/15625)⟩,
   ⟨areaIndex (3,4,7),false,(266433/1000000)⟩, ⟨areaIndex (0,5,7),true,(134639/1000000)⟩, ⟨areaIndex (2,5,8),false,(514777/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 61,[8, 515, 502],⟨areaIndex (0,1,4),true,(24609/62500)⟩⟩, .regular ⟨.polynomial 32,[41, 3, 492],⟨areaIndex (0,2,8),true,(20007/62500)⟩⟩,
   .regular ⟨.polynomial 35,[517, 4, 485],⟨areaIndex (0,4,7),true,(63849/200000)⟩⟩, .regular ⟨.polynomial 37,[508, 506, 19],⟨areaIndex (1,3,4),true,(85297/250000)⟩⟩,
   .regular ⟨.polynomial 38,[509, 505, 19],⟨areaIndex (1,3,8),true,(19981/62500)⟩⟩, .regular ⟨.polynomial 39,[499, 496, 18],⟨areaIndex (2,5,8),true,(15769/50000)⟩⟩,
   .regular ⟨.polynomial 40,[500, 25, 43],⟨areaIndex (2,5,9),true,(92677/250000)⟩⟩, .regular ⟨.polynomial 41,[493, 10, 487],⟨areaIndex (3,5,9),true,(320219/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[57, 1, 505, 504, 447],⟨areaIndex (2,4,9),true,(120333/1000000)⟩⟩, .regular ⟨.polynomial 62,[505, 496, 0, 498, 33],⟨areaIndex (2,3,4),true,(60171/500000)⟩⟩,
   .regular ⟨.polynomial 9,[33, 496, 11, 4, 449],⟨areaIndex (1,5,8),true,(8409/31250)⟩⟩, .regular ⟨.polynomial 10,[507, 497, 5, 500, 450],⟨areaIndex (4,5,8),true,(103497/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(103497/1000000)⟩, ⟨areaIndex (1,5,8),true,(8409/31250)⟩, ⟨areaIndex (2,3,4),true,(60171/500000)⟩,
   ⟨areaIndex (2,4,9),true,(120333/1000000)⟩, ⟨areaIndex (3,5,9),true,(320219/1000000)⟩, ⟨areaIndex (2,5,9),true,(92677/250000)⟩,
   ⟨areaIndex (2,5,8),true,(15769/50000)⟩, ⟨areaIndex (1,3,8),true,(19981/62500)⟩, ⟨areaIndex (1,3,4),true,(85297/250000)⟩,
   ⟨areaIndex (0,4,7),true,(63849/200000)⟩, ⟨areaIndex (0,2,8),true,(20007/62500)⟩, ⟨areaIndex (0,1,4),true,(24609/62500)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 44,[53, 515, 9, 517, 21],⟨areaIndex (0,1,7),true,(168007/1000000)⟩⟩, .regular ⟨.polynomial 45,[518, 18, 516, 52, 22],⟨areaIndex (1,2,7),true,(14851/125000)⟩⟩,
   .regular ⟨.polynomial 58,[519, 52, 517, 18, 23],⟨areaIndex (1,7,9),true,(53009/500000)⟩⟩, .regular ⟨.polynomial 47,[13, 501, 533, 9, 44],⟨areaIndex (0,5,8),true,(59261/500000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 539, 9, 536, 513, 533, 455],⟨areaIndex (0,4,9),true,(368587/1000000)⟩⟩, .regular ⟨.polynomial 48,[7, 528, 504, 57, 514, 14, 459],⟨areaIndex (0,3,7),true,(10133/62500)⟩⟩,
   .regular ⟨.polynomial 65,[54, 512, 52, 4, 544, 57, 489],⟨areaIndex (0,2,7),true,(93923/1000000)⟩⟩, .regular ⟨.polynomial 15,[20, 510, 505, 5, 14, 513, 50],⟨areaIndex (2,3,7),true,(188049/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[16, 531, 540, 5, 19, 24, 464],⟨areaIndex (4,7,9),true,(162301/1000000)⟩⟩, .regular ⟨.polynomial 17,[22, 532, 55, 6, 547, 25, 465],⟨areaIndex (5,7,9),true,(157083/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[9, 4, 527],⟨areaIndex (0,1,3),true,(84627/200000)⟩⟩, .regular ⟨.polynomial 66,[4, 534, 42],⟨areaIndex (0,2,9),true,(38449/125000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(38449/125000)⟩, ⟨areaIndex (0,1,3),true,(84627/200000)⟩, ⟨areaIndex (5,7,9),true,(157083/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(162301/1000000)⟩, ⟨areaIndex (2,3,7),true,(188049/1000000)⟩, ⟨areaIndex (0,2,7),true,(93923/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(10133/62500)⟩, ⟨areaIndex (0,4,9),true,(368587/1000000)⟩, ⟨areaIndex (0,5,8),true,(59261/500000)⟩,
   ⟨areaIndex (1,7,9),true,(53009/500000)⟩, ⟨areaIndex (1,2,7),true,(14851/125000)⟩, ⟨areaIndex (0,1,7),true,(168007/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 52,[542, 8, 510],⟨areaIndex (0,3,5),true,(152261/500000)⟩⟩, .regular ⟨.polynomial 18,[11, 528, 30],⟨areaIndex (1,2,4),true,(45521/125000)⟩⟩,
   .regular ⟨.polynomial 59,[12, 527, 517],⟨areaIndex (1,2,8),true,(38101/125000)⟩⟩, .regular ⟨.polynomial 54,[530, 12, 6],⟨areaIndex (1,4,9),true,(361319/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[467, 22, 514],⟨areaIndex (2,3,8),false,(24931/50000)⟩⟩, .regular ⟨.polynomial 21,[523, 48, 7],⟨areaIndex (2,5,9),true,(5793/15625)⟩⟩,
   .regular ⟨.polynomial 22,[18, 513, 43],⟨areaIndex (4,5,7),true,(325877/1000000)⟩⟩, .regular ⟨.polynomial 24,[27],⟨areaIndex (0,1,4),false,(164703/250000)⟩⟩,
   .regular ⟨.polynomial 24,[31],⟨areaIndex (1,3,4),false,(37891/62500)⟩⟩, .regular ⟨.polynomial 26,[3],⟨areaIndex (4,5,9),false,(9832/15625)⟩⟩,
   .support 60 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [7, 45] ⟨areaIndex (1,2,5),true,(151427/1000000)⟩, .support 27 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [9, 2] ⟨areaIndex (1,2,3),true,(2318/15625)⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(2318/15625)⟩, ⟨areaIndex (1,2,5),true,(151427/1000000)⟩, ⟨areaIndex (4,5,9),false,(9832/15625)⟩,
   ⟨areaIndex (1,3,4),false,(37891/62500)⟩, ⟨areaIndex (0,1,4),false,(164703/250000)⟩, ⟨areaIndex (4,5,7),true,(325877/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(5793/15625)⟩, ⟨areaIndex (2,3,8),false,(24931/50000)⟩, ⟨areaIndex (1,4,9),true,(361319/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(38101/125000)⟩, ⟨areaIndex (1,2,4),true,(45521/125000)⟩, ⟨areaIndex (0,3,5),true,(152261/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 28,[36],⟨areaIndex (3,4,5),false,(133227/500000)⟩⟩, .regular ⟨.polynomial 29,[27],⟨areaIndex (2,4,5),false,(439829/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[482, 543, 20, 25, 14, 546, 535],⟨areaIndex (2,7,9),true,(120679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[7, 541, 554, 47, 562, 13],⟨areaIndex (2,4,8),true,(74687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[8, 542, 555, 48, 23, 12],⟨areaIndex (4,8,9),true,(20607/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[518, 26, 552, 28, 561, 37, 528],⟨areaIndex (3,4,7),true,(155209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[519, 27, 553, 29, 560, 37, 45],⟨areaIndex (3,7,8),true,(33427/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[517, 4, 554, 24, 18, 43, 35],⟨areaIndex (3,5,7),true,(367889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[518, 5, 555, 25, 28, 38, 524],⟨areaIndex (5,7,8),true,(8087/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[516, 531, 34, 40, 9, 45],⟨areaIndex (2,3,8),true,(250773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[517, 532, 35, 41, 11, 485],⟨areaIndex (2,5,8),false,(514747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[54, 4, 548, 552, 573, 22, 31],⟨areaIndex (0,5,7),true,(6733/50000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(6733/50000)⟩, ⟨areaIndex (2,5,8),false,(514747/1000000)⟩, ⟨areaIndex (2,3,8),true,(250773/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(8087/62500)⟩, ⟨areaIndex (3,5,7),true,(367889/1000000)⟩, ⟨areaIndex (3,7,8),true,(33427/250000)⟩,
   ⟨areaIndex (3,4,7),true,(155209/1000000)⟩, ⟨areaIndex (4,8,9),true,(20607/200000)⟩, ⟨areaIndex (2,4,8),true,(74687/500000)⟩,
   ⟨areaIndex (2,7,9),true,(120679/1000000)⟩, ⟨areaIndex (2,4,5),false,(439829/500000)⟩, ⟨areaIndex (3,4,5),false,(133227/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[487, 4, 542, 28, 485, 11],⟨areaIndex (3,4,7),false,(10657/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[488, 535, 43, 3, 577, 26, 575],⟨areaIndex (0,1,8),true,(207793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[12, 19, 544, 55, 12],⟨areaIndex (4,5,7),false,(317149/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[4, 6, 542, 545, 547, 11],⟨areaIndex (2,4,7),true,(152373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[5, 7, 543, 546, 549, 44, 55],⟨areaIndex (3,7,9),true,(141499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[2, 8, 536, 41, 540, 45, 0],⟨areaIndex (3,8,9),true,(33557/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[20, 534, 13, 42, 51, 6, 565],⟨areaIndex (0,7,8),true,(133259/1000000)⟩⟩, .regular ⟨.polynomial 30,[556, 10],⟨areaIndex (1,3,5),true,(364621/500000)⟩⟩,
   .regular ⟨.polynomial 31,[547, 13],⟨areaIndex (2,3,5),true,(366779/500000)⟩⟩, .regular ⟨.polynomial 61,[7, 572, 559],⟨areaIndex (0,1,4),true,(393793/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[39, 3, 549],⟨areaIndex (0,2,8),true,(160091/500000)⟩⟩, .regular ⟨.polynomial 35,[574, 4, 542],⟨areaIndex (0,4,7),true,(319259/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(319259/1000000)⟩, ⟨areaIndex (0,2,8),true,(160091/500000)⟩, ⟨areaIndex (0,1,4),true,(393793/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(366779/500000)⟩, ⟨areaIndex (1,3,5),true,(364621/500000)⟩, ⟨areaIndex (0,7,8),true,(133259/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(33557/250000)⟩, ⟨areaIndex (3,7,9),true,(141499/1000000)⟩, ⟨areaIndex (2,4,7),true,(152373/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(317149/500000)⟩, ⟨areaIndex (0,1,8),true,(207793/1000000)⟩, ⟨areaIndex (3,4,7),false,(10657/40000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 37,[565, 563, 18],⟨areaIndex (1,3,4),true,(341209/1000000)⟩⟩, .regular ⟨.polynomial 38,[566, 562, 18],⟨areaIndex (1,3,8),true,(79927/250000)⟩⟩,
   .regular ⟨.polynomial 39,[556, 553, 17],⟨areaIndex (2,5,8),true,(4928/15625)⟩⟩, .regular ⟨.polynomial 40,[557, 24, 41],⟨areaIndex (2,5,9),true,(185381/500000)⟩⟩,
   .regular ⟨.polynomial 41,[550, 10, 544],⟨areaIndex (3,5,9),true,(80057/250000)⟩⟩, .regular ⟨.polynomial 68,[53, 548, 20],⟨areaIndex (4,5,7),true,(325889/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[56, 2, 563, 562, 505],⟨areaIndex (2,4,9),true,(120353/1000000)⟩⟩, .regular ⟨.polynomial 62,[563, 554, 0, 556, 33],⟨areaIndex (2,3,4),true,(120357/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[33, 554, 12, 5, 507],⟨areaIndex (1,5,8),true,(134553/500000)⟩⟩, .regular ⟨.polynomial 44,[51, 572, 9, 574, 20],⟨areaIndex (0,1,7),true,(33607/200000)⟩⟩,
   .regular ⟨.polynomial 45,[575, 18, 573, 50, 21],⟨areaIndex (1,2,7),true,(118829/1000000)⟩⟩, .regular ⟨.polynomial 69,[576, 5, 574, 27, 22],⟨areaIndex (1,5,7),true,(121087/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(121087/500000)⟩, ⟨areaIndex (1,2,7),true,(118829/1000000)⟩, ⟨areaIndex (0,1,7),true,(33607/200000)⟩,
   ⟨areaIndex (1,5,8),true,(134553/500000)⟩, ⟨areaIndex (2,3,4),true,(120357/1000000)⟩, ⟨areaIndex (2,4,9),true,(120353/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(325889/1000000)⟩, ⟨areaIndex (3,5,9),true,(80057/250000)⟩, ⟨areaIndex (2,5,9),true,(185381/500000)⟩,
   ⟨areaIndex (2,5,8),true,(4928/15625)⟩, ⟨areaIndex (1,3,8),true,(79927/250000)⟩, ⟨areaIndex (1,3,4),true,(341209/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 47,[13, 558, 590, 9, 43],⟨areaIndex (0,5,8),true,(118543/1000000)⟩⟩, .regular ⟨.polynomial 48,[5, 584, 560, 54, 570, 13, 515],⟨areaIndex (0,3,7),true,(81077/500000)⟩⟩,
   .regular ⟨.polynomial 65,[51, 568, 49, 3, 600, 54, 545],⟨areaIndex (0,2,7),true,(93949/1000000)⟩⟩, .regular ⟨.polynomial 66,[0, 586, 36],⟨areaIndex (0,2,9),true,(76907/250000)⟩⟩,
   .regular ⟨.polynomial 52,[594, 3, 562],⟨areaIndex (0,3,5),true,(304543/1000000)⟩⟩, .regular ⟨.polynomial 18,[6, 580, 25],⟨areaIndex (1,2,4),true,(182101/500000)⟩⟩,
   .regular ⟨.polynomial 59,[7, 579, 569],⟨areaIndex (1,2,8),true,(304829/1000000)⟩⟩, .regular ⟨.polynomial 24,[18],⟨areaIndex (0,1,4),false,(658791/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[22],⟨areaIndex (1,3,4),false,(606207/1000000)⟩⟩, .support 60 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [2, 34] ⟨areaIndex (1,2,5),true,(75723/500000)⟩,
   .support 27 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [4, 1] ⟨areaIndex (1,2,3),true,(4637/31250)⟩, .regular ⟨.polynomial 28,[26],⟨areaIndex (3,4,5),false,(133221/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(133221/500000)⟩, ⟨areaIndex (1,2,3),true,(4637/31250)⟩, ⟨areaIndex (1,2,5),true,(75723/500000)⟩,
   ⟨areaIndex (1,3,4),false,(606207/1000000)⟩, ⟨areaIndex (0,1,4),false,(658791/1000000)⟩, ⟨areaIndex (1,2,8),true,(304829/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(182101/500000)⟩, ⟨areaIndex (0,3,5),true,(304543/1000000)⟩, ⟨areaIndex (0,2,9),true,(76907/250000)⟩,
   ⟨areaIndex (0,2,7),true,(93949/1000000)⟩, ⟨areaIndex (0,3,7),true,(81077/500000)⟩, ⟨areaIndex (0,5,8),true,(118543/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[528, 589, 10, 14, 8, 592, 581],⟨areaIndex (2,7,9),true,(30171/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[5, 587, 600, 35, 608, 7],⟨areaIndex (2,4,8),true,(149383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[560, 1, 597, 11, 13, 23, 566],⟨areaIndex (5,7,8),true,(64699/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[558, 573, 18, 25, 4, 30],⟨areaIndex (2,3,8),true,(250789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[559, 574, 19, 26, 6, 527],⟨areaIndex (2,5,8),false,(257367/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[528, 575, 26, 1, 7, 33],⟨areaIndex (1,5,8),true,(67277/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 3, 581, 584, 586, 4],⟨areaIndex (2,4,7),true,(76189/500000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(76189/500000)⟩, ⟨areaIndex (1,5,8),true,(67277/250000)⟩, ⟨areaIndex (2,5,8),false,(257367/500000)⟩,
   ⟨areaIndex (2,3,8),true,(250789/1000000)⟩, ⟨areaIndex (5,7,8),true,(64699/500000)⟩, ⟨areaIndex (2,4,8),true,(149383/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(30171/250000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(304543/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(182101/500000)⟩,
   ⟨areaIndex (1,2,7),true,(118829/1000000)⟩, ⟨areaIndex (1,2,8),true,(304829/1000000)⟩, ⟨areaIndex (1,3,5),true,(364621/500000)⟩,
   ⟨areaIndex (1,5,7),true,(121087/500000)⟩, ⟨areaIndex (1,5,8),true,(67277/250000)⟩, ⟨areaIndex (2,3,5),true,(366779/500000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,7),true,(76189/500000)⟩, ⟨areaIndex (2,4,8),true,(149383/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(133221/500000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(80057/250000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replay_sound hs hx hr hb0 steps0_checked
  have hb2 := replay_sound hs hx hr hb1 steps1_checked
  have hb3 := replay_sound hs hx hr hb2 steps2_checked
  have hb4 := replay_sound hs hx hr hb3 steps3_checked
  have hb5 := replay_sound hs hx hr hb4 steps4_checked
  have hb6 := replay_sound hs hx hr hb5 steps5_checked
  have hb7 := replay_sound hs hx hr hb6 steps6_checked
  have hb8 := replay_sound hs hx hr hb7 steps7_checked
  have hb9 := replay_sound hs hx hr hb8 steps8_checked
  have hb10 := replay_sound hs hx hr hb9 steps9_checked
  have hb11 := replay_sound hs hx hr hb10 steps10_checked
  have hb12 := replay_sound hs hx hr hb11 steps11_checked
  have hb13 := replay_sound hs hx hr hb12 steps12_checked
  have hb14 := replay_sound hs hx hr hb13 steps13_checked
  have hb15 := replay_sound hs hx hr hb14 steps14_checked
  have hb16 := replay_sound hs hx hr hb15 steps15_checked
  have hb17 := replay_sound hs hx hr hb16 steps16_checked
  have hb18 := replay_sound hs hx hr hb17 steps17_checked
  have hb19 := replay_sound hs hx hr hb18 steps18_checked
  have hb20 := replay_sound hs hx hr hb19 steps19_checked
  have hb21 := replay_sound hs hx hr hb20 steps20_checked
  have hb22 := replay_sound hs hx hr hb21 steps21_checked
  have hb23 := replay_sound hs hx hr hb22 steps22_checked
  have hb24 := replay_sound hs hx hr hb23 steps23_checked
  have hb25 := replay_sound hs hx hr hb24 steps24_checked
  have hb26 := replay_sound hs hx hr hb25 steps25_checked
  have hb27 := replay_sound hs hx hr hb26 steps26_checked
  have hb28 := replay_sound hs hx hr hb27 steps27_checked
  have hb29 := replay_sound hs hx hr hb28 steps28_checked
  have hb30 := replay_sound hs hx hr hb29 steps29_checked
  have hb31 := replay_sound hs hx hr hb30 steps30_checked
  have hb32 := replay_sound hs hx hr hb31 steps31_checked
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hb39 := replay_sound hs hx hr hb38 steps38_checked
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hsub : exported.all (state46.contains) = true := by decide +kernel
  intro e he
  exact hb47 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmpppmpmStage1
