module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rppmpmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmpmpppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(73253/250000)), ((105659/1000000),(282237/500000)), ((105763/250000),(881867/1000000)), ((415943/1000000),(907/1000)), ((105659/1000000),(628737/1000000)), ((415943/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((77917/500000),(723317/1000000)), ((129479/500000),(170863/200000)), ((14261/62500),(907/1000)), ((508943/1000000),(907/1000)), ((601801/1000000),(1)), ((119813/1000000),(745807/1000000))]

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
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (0,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) false, Bracket.fact (1,4,7) true,
   Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true,
   Bracket.fact (0,7,9) false, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(584057/1000000)⟩, ⟨areaIndex (2,4,9),false,(813661921151/1000000000000)⟩, ⟨areaIndex (2,3,4),false,(864823451/1000000000)⟩,
   ⟨areaIndex (1,4,9),false,(894341/1000000)⟩, ⟨areaIndex (0,4,9),false,(440094394341/500000000000)⟩, ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩,
   ⟨areaIndex (0,2,4),false,(85153924157/100000000000)⟩, ⟨areaIndex (0,1,9),false,(54860300483/100000000000)⟩, ⟨areaIndex (0,1,8),false,(76542768289/125000000000)⟩,
   ⟨areaIndex (0,1,4),false,(145825957539/250000000000)⟩, ⟨areaIndex (0,1,3),false,(79949032789/125000000000)⟩, ⟨areaIndex (0,1,2),false,(3553722789/15625000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(415943/1000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(377239459/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(82513010571/250000000000)⟩, ⟨areaIndex (0,2,3),true,(15318139679/62500000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (584057/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (813661921151/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (864823451/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (894341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (440094394341/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (212224997253/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (85153924157/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (54860300483/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (76542768289/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (145825957539/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (79949032789/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (3553722789/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (415943/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (377239459/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (82513010571/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (15318139679/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,3,4,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 3 2 4 8 9

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 4 0 3 7 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 4 0 7 8 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 7 0 2 3 4

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 4 9 0 2 3 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,1,4,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,3,4,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,3,7,8)

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,7,8,9)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (2,3,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,4,8,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (3,4,7,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (4,7,8,9)

def clause19 : Clause := [(relation19.index facts false).getD []]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[(0,3,4),(0,1,4)]), ((-20164/15625),[(0,3,4)]), ((20164/15625),[(1,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 1)
        (c := 2) (d := 3) (e := 4) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (38/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms22 : SignedPoly := [((-1),[(0,4,9),(0,1,4)]), ((20164/15625),[(0,4,9)]), ((-20164/15625),[(1,4,9)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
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
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (38/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation23 : Relation := .fan (0,1,4) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (0,2,8) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,8,9) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (1,4,5) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,4,9) 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 0 8 1 2 4 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 2 5 1 3 4 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,4,5,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def terms32 : SignedPoly := [((1),[(0,1,7),(0,1,2)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,2,7)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 7) (c := 3) (d := 2) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation33 : Relation := .fan (1,4,9) 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (4,7,9) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨0,3,4,7,9⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 4 7 0 1 2 9

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (0,2,4,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,2,4) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 5 7 0 3 4 9

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (0,3,5,7)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,5,7,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 47, 19],⟨areaIndex (0,3,8),false,(6629/10000)⟩⟩, .regular ⟨.polynomial 1,[61, 47, 60, 53, 7],⟨areaIndex (0,1,9),true,(21253/200000)⟩⟩,
   .regular ⟨.polynomial 2,[53, 46, 52, 49, 1],⟨areaIndex (0,4,7),true,(11041/100000)⟩⟩, .regular ⟨.polynomial 3,[63, 39, 62, 44, 13],⟨areaIndex (1,2,4),true,(4771/50000)⟩⟩,
   .regular ⟨.polynomial 4,[60, 22, 55, 30, 6],⟨areaIndex (0,3,9),true,(50493/500000)⟩⟩, .regular ⟨.polynomial 5,[60, 18, 51, 28, 6],⟨areaIndex (0,4,8),true,(117047/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[4, 28, 52, 43, 9],⟨areaIndex (0,2,9),true,(105317/1000000)⟩⟩, .regular ⟨.polynomial 7,[30, 2, 20, 63, 29, 56, 12],⟨areaIndex (2,8,9),true,(12961/100000)⟩⟩,
   .regular ⟨.polynomial 8,[58, 40, 52, 44, 57, 41, 17],⟨areaIndex (3,7,8),true,(3733/31250)⟩⟩, .regular ⟨.polynomial 9,[53, 40, 51, 42, 52, 41, 18],⟨areaIndex (7,8,9),true,(103793/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[66, 43, 38, 67, 61, 49, 16],⟨areaIndex (1,3,7),true,(16629/125000)⟩⟩, .regular ⟨.polynomial 11,[67, 24, 60, 33, 64, 29, 15],⟨areaIndex (2,3,8),true,(143811/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(143811/1000000)⟩, ⟨areaIndex (1,3,7),true,(16629/125000)⟩, ⟨areaIndex (7,8,9),true,(103793/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(3733/31250)⟩, ⟨areaIndex (2,8,9),true,(12961/100000)⟩, ⟨areaIndex (0,2,9),true,(105317/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(117047/1000000)⟩, ⟨areaIndex (0,3,9),true,(50493/500000)⟩, ⟨areaIndex (1,2,4),true,(4771/50000)⟩,
   ⟨areaIndex (0,4,7),true,(11041/100000)⟩, ⟨areaIndex (0,1,9),true,(21253/200000)⟩, ⟨areaIndex (0,3,8),false,(6629/10000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[69, 9, 45],⟨areaIndex (0,1,4),true,(29641/100000)⟩⟩, .regular ⟨.polynomial 13,[18, 7, 32],⟨areaIndex (0,3,8),false,(638853/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[64, 58, 5],⟨areaIndex (0,3,8),true,(19091/62500)⟩⟩, .regular ⟨.polynomial 15,[59, 58, 5],⟨areaIndex (0,8,9),true,(289793/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 39, 35],⟨areaIndex (2,3,4),true,(329811/1000000)⟩⟩, .regular ⟨.polynomial 17,[40, 9, 30],⟨areaIndex (2,4,9),true,(31561/100000)⟩⟩,
   .regular ⟨.polynomial 18,[37, 9, 32],⟨areaIndex (3,4,7),true,(19091/62500)⟩⟩, .regular ⟨.polynomial 19,[33, 32, 9],⟨areaIndex (4,7,9),true,(289793/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (2,4,5),false,(670189/1000000)⟩⟩, .regular ⟨.polynomial 20,[46],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[31, 55, 19, 79, 75, 60, 45],⟨areaIndex (2,7,8),true,(24531/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[32, 56, 20, 80, 18, 58, 41],⟨areaIndex (3,7,9),true,(94273/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(94273/1000000)⟩, ⟨areaIndex (2,7,8),true,(24531/200000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (2,4,5),false,(670189/1000000)⟩, ⟨areaIndex (4,7,9),true,(289793/1000000)⟩, ⟨areaIndex (3,4,7),true,(19091/62500)⟩,
   ⟨areaIndex (2,4,9),true,(31561/100000)⟩, ⟨areaIndex (2,3,4),true,(329811/1000000)⟩, ⟨areaIndex (0,8,9),true,(289793/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(19091/62500)⟩, ⟨areaIndex (0,3,8),false,(638853/1000000)⟩, ⟨areaIndex (0,1,4),true,(29641/100000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[32, 53, 68, 81, 72, 58, 39],⟨areaIndex (4,5,7),true,(3789/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[30, 6, 22, 75, 85, 66, 21],⟨areaIndex (1,2,7),true,(18653/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[31, 45, 20, 11, 86, 67, 22],⟨areaIndex (1,2,8),true,(9387/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[32, 46, 21, 12, 83, 10],⟨areaIndex (2,3,8),true,(36381/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[33, 47, 22, 13, 21, 54, 10],⟨areaIndex (2,8,9),true,(3489/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, true⟩,[15, 20, 73, 79, 80, 23],⟨areaIndex (0,4,7),true,(59033/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[34, 43, 14, 24, 39, 37],⟨areaIndex (0,1,8),false,(258529/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[9, 50, 54, 3, 87, 36],⟨areaIndex (0,3,8),false,(149573/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[10, 51, 55, 4, 87, 83],⟨areaIndex (0,4,8),true,(132089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[11, 52, 56, 5, 7, 22, 66],⟨areaIndex (1,7,8),true,(98197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[13, 9, 55, 58, 94, 21, 92],⟨areaIndex (0,1,7),true,(60613/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[35, 50, 52, 54, 11, 15, 47],⟨areaIndex (7,8,9),true,(62269/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(62269/500000)⟩, ⟨areaIndex (0,1,7),true,(60613/500000)⟩, ⟨areaIndex (1,7,8),true,(98197/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(132089/1000000)⟩, ⟨areaIndex (0,3,8),false,(149573/250000)⟩, ⟨areaIndex (0,1,8),false,(258529/500000)⟩,
   ⟨areaIndex (0,4,7),true,(59033/500000)⟩, ⟨areaIndex (2,8,9),true,(3489/20000)⟩, ⟨areaIndex (2,3,8),true,(36381/250000)⟩,
   ⟨areaIndex (1,2,8),true,(9387/100000)⟩, ⟨areaIndex (1,2,7),true,(18653/200000)⟩, ⟨areaIndex (4,5,7),true,(3789/31250)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.support 21 ⟨areaIndex (0,3,4), areaIndex (0,1,4), areaIndex (1,3,4), (20164/15625)⟩ [87, 45] ⟨areaIndex (1,3,4),true,(47539/125000)⟩, .support 22 ⟨areaIndex (0,4,9), areaIndex (0,1,4), areaIndex (1,4,9), (20164/15625)⟩ [83, 46] ⟨areaIndex (1,4,9),true,(47539/125000)⟩,
   .regular ⟨.polynomial 23,[3, 8, 71],⟨areaIndex (0,1,4),true,(83073/250000)⟩⟩, .regular ⟨.polynomial 24,[93, 83, 16],⟨areaIndex (0,2,8),true,(61731/200000)⟩⟩,
   .regular ⟨.polynomial 25,[84, 83, 4],⟨areaIndex (0,8,9),true,(155269/500000)⟩⟩, .regular ⟨.polynomial 26,[74, 71, 16],⟨areaIndex (1,4,5),true,(19203/62500)⟩⟩,
   .regular ⟨.polynomial 27,[65, 13, 55],⟨areaIndex (2,4,9),true,(7209/20000)⟩⟩, .regular ⟨.polynomial 1,[103, 89, 4, 36, 49],⟨areaIndex (0,1,9),true,(116891/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[95, 88, 94, 11, 12],⟨areaIndex (0,4,7),true,(128409/1000000)⟩⟩, .regular ⟨.polynomial 28,[105, 7, 6, 82, 52],⟨areaIndex (1,2,4),true,(120801/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[102, 64, 97, 72, 24],⟨areaIndex (0,3,9),true,(12113/100000)⟩⟩, .regular ⟨.polynomial 6,[3, 4, 93, 84, 50],⟨areaIndex (0,2,9),true,(59639/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(59639/500000)⟩, ⟨areaIndex (0,3,9),true,(12113/100000)⟩, ⟨areaIndex (1,2,4),true,(120801/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(128409/1000000)⟩, ⟨areaIndex (0,1,9),true,(116891/1000000)⟩, ⟨areaIndex (2,4,9),true,(7209/20000)⟩,
   ⟨areaIndex (1,4,5),true,(19203/62500)⟩, ⟨areaIndex (0,8,9),true,(155269/500000)⟩, ⟨areaIndex (0,2,8),true,(61731/200000)⟩,
   ⟨areaIndex (0,1,4),true,(83073/250000)⟩, ⟨areaIndex (1,4,9),true,(47539/125000)⟩, ⟨areaIndex (1,3,4),true,(47539/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[2, 92, 81, 8, 22, 15, 17],⟨areaIndex (2,4,7),true,(101069/1000000)⟩⟩, .regular ⟨.polynomial 8,[99, 81, 93, 12, 34, 82, 58],⟨areaIndex (3,7,8),true,(31041/250000)⟩⟩,
   .regular ⟨.polynomial 9,[94, 12, 9, 83, 93, 82, 59],⟨areaIndex (7,8,9),true,(62487/500000)⟩⟩, .regular ⟨.polynomial 30,[14, 72, 32, 91, 84, 78, 30],⟨areaIndex (1,3,7),true,(1911/12500)⟩⟩,
   .regular ⟨.polynomial 11,[108, 65, 37, 9, 12, 70, 56],⟨areaIndex (2,3,8),true,(45899/250000)⟩⟩, .regular ⟨.polynomial 12,[18, 8, 86],⟨areaIndex (0,1,4),true,(68527/200000)⟩⟩,
   .regular ⟨.polynomial 14,[104, 98, 4],⟨areaIndex (0,3,8),true,(77541/250000)⟩⟩, .regular ⟨.polynomial 15,[99, 98, 4],⟨areaIndex (0,8,9),true,(155487/500000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 79, 75],⟨areaIndex (2,3,4),true,(92399/250000)⟩⟩, .regular ⟨.polynomial 31,[8, 78, 32],⟨areaIndex (2,4,5),true,(315317/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[77, 8, 72],⟨areaIndex (3,4,7),true,(77541/250000)⟩⟩, .regular ⟨.polynomial 19,[73, 72, 8],⟨areaIndex (4,7,9),true,(155487/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(155487/500000)⟩, ⟨areaIndex (3,4,7),true,(77541/250000)⟩, ⟨areaIndex (2,4,5),true,(315317/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(92399/250000)⟩, ⟨areaIndex (0,8,9),true,(155487/500000)⟩, ⟨areaIndex (0,3,8),true,(77541/250000)⟩,
   ⟨areaIndex (0,1,4),true,(68527/200000)⟩, ⟨areaIndex (2,3,8),true,(45899/250000)⟩, ⟨areaIndex (1,3,7),true,(1911/12500)⟩,
   ⟨areaIndex (7,8,9),true,(62487/500000)⟩, ⟨areaIndex (3,7,8),true,(31041/250000)⟩, ⟨areaIndex (2,4,7),true,(101069/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.support 32 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [25, 71] ⟨areaIndex (0,2,7),true,(47137/500000)⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (2,4,5),false,(157601/250000)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (2,3,4),false,(684683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[72, 96, 18, 28, 23, 36, 86],⟨areaIndex (2,7,8),true,(63787/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[33, 30, 108, 29, 17, 99, 80],⟨areaIndex (3,7,9),true,(49171/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[34, 31, 109, 30, 113, 23, 80],⟨areaIndex (4,5,7),true,(26307/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[71, 7, 21, 116, 126, 107, 20],⟨areaIndex (1,2,7),true,(19209/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[72, 86, 34, 12, 127, 108, 21],⟨areaIndex (1,2,8),true,(103157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[73, 87, 35, 13, 24, 103, 30],⟨areaIndex (1,8,9),true,(200593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[74, 88, 36, 14, 21, 95, 26],⟨areaIndex (2,8,9),true,(193597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[74, 83, 14, 37, 79, 77],⟨areaIndex (0,1,8),false,(103293/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[8, 90, 94, 18, 127, 76],⟨areaIndex (0,3,8),false,(584999/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(584999/1000000)⟩, ⟨areaIndex (0,1,8),false,(103293/200000)⟩, ⟨areaIndex (2,8,9),true,(193597/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(200593/1000000)⟩, ⟨areaIndex (1,2,8),true,(103157/1000000)⟩, ⟨areaIndex (1,2,7),true,(19209/200000)⟩,
   ⟨areaIndex (4,5,7),true,(26307/200000)⟩, ⟨areaIndex (3,7,9),true,(49171/500000)⟩, ⟨areaIndex (2,7,8),true,(63787/500000)⟩,
   ⟨areaIndex (2,3,4),false,(684683/1000000)⟩, ⟨areaIndex (2,4,5),false,(157601/250000)⟩, ⟨areaIndex (0,2,7),true,(47137/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[9, 91, 95, 19, 127, 123],⟨areaIndex (0,4,8),true,(17387/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[10, 92, 96, 20, 6, 21, 106],⟨areaIndex (1,7,8),true,(101547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[12, 8, 95, 25, 134, 20, 132],⟨areaIndex (0,1,7),true,(129827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[13, 9, 96, 26, 13],⟨areaIndex (2,4,7),false,(405869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[76, 91, 93, 95, 11, 16, 88],⟨areaIndex (7,8,9),true,(64279/500000)⟩⟩, .regular ⟨.polynomial 23,[2, 32, 110],⟨areaIndex (0,1,4),true,(87809/250000)⟩⟩,
   .regular ⟨.polynomial 24,[17, 122, 14],⟨areaIndex (0,2,8),true,(9839/31250)⟩⟩, .regular ⟨.polynomial 26,[112, 109, 13],⟨areaIndex (1,4,5),true,(63507/200000)⟩⟩,
   .regular ⟨.polynomial 33,[112, 11, 93],⟨areaIndex (1,4,9),true,(386593/1000000)⟩⟩, .regular ⟨.polynomial 27,[104, 11, 94],⟨areaIndex (2,4,9),true,(379597/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[96, 95, 5],⟨areaIndex (4,7,9),true,(157279/500000)⟩⟩, .regular ⟨.polynomial 1,[143, 129, 5, 35, 89],⟨areaIndex (0,1,9),true,(124993/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(124993/1000000)⟩, ⟨areaIndex (4,7,9),true,(157279/500000)⟩, ⟨areaIndex (2,4,9),true,(379597/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(386593/1000000)⟩, ⟨areaIndex (1,4,5),true,(63507/200000)⟩, ⟨areaIndex (0,2,8),true,(9839/31250)⟩,
   ⟨areaIndex (0,1,4),true,(87809/250000)⟩, ⟨areaIndex (7,8,9),true,(64279/500000)⟩, ⟨areaIndex (2,4,7),false,(405869/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(129827/1000000)⟩, ⟨areaIndex (1,7,8),true,(101547/1000000)⟩, ⟨areaIndex (0,4,8),true,(17387/125000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 2,[135, 128, 134, 11, 12],⟨areaIndex (0,4,7),true,(132441/1000000)⟩⟩, .regular ⟨.polynomial 35,[135, 131, 38, 0, 90],⟨areaIndex (0,7,9),true,(5933/62500)⟩⟩,
   .regular ⟨.polynomial 28,[146, 5, 8, 123, 93],⟨areaIndex (1,2,4),true,(125077/1000000)⟩⟩, .regular ⟨.polynomial 4,[143, 105, 138, 113, 24],⟨areaIndex (0,3,9),true,(25511/200000)⟩⟩,
   .regular ⟨.polynomial 6,[4, 6, 134, 125, 91],⟨areaIndex (0,2,9),true,(125219/1000000)⟩⟩, .regular ⟨.polynomial 29,[2, 133, 122, 10, 22, 16, 18],⟨areaIndex (2,4,7),true,(26271/250000)⟩⟩,
   .regular ⟨.polynomial 8,[140, 122, 134, 53, 35, 123, 99],⟨areaIndex (3,7,8),true,(62457/500000)⟩⟩, .regular ⟨.polynomial 30,[54, 112, 32, 131, 124, 118, 29],⟨areaIndex (1,3,7),true,(163223/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[152, 9, 129, 7, 3, 125, 16],⟨areaIndex (0,1,9),true,(32779/250000)⟩⟩, .regular ⟨.polynomial 11,[149, 106, 38, 11, 14, 111, 97],⟨areaIndex (2,3,8),true,(96463/500000)⟩⟩,
   .regular ⟨.polynomial 12,[19, 9, 127],⟨areaIndex (0,1,4),true,(88817/250000)⟩⟩, .regular ⟨.polynomial 37,[34, 10, 5],⟨areaIndex (0,2,4),true,(331799/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(331799/1000000)⟩, ⟨areaIndex (0,1,4),true,(88817/250000)⟩, ⟨areaIndex (2,3,8),true,(96463/500000)⟩,
   ⟨areaIndex (0,1,9),true,(32779/250000)⟩, ⟨areaIndex (1,3,7),true,(163223/1000000)⟩, ⟨areaIndex (3,7,8),true,(62457/500000)⟩,
   ⟨areaIndex (2,4,7),true,(26271/250000)⟩, ⟨areaIndex (0,2,9),true,(125219/1000000)⟩, ⟨areaIndex (0,3,9),true,(25511/200000)⟩,
   ⟨areaIndex (1,2,4),true,(125077/1000000)⟩, ⟨areaIndex (0,7,9),true,(5933/62500)⟩, ⟨areaIndex (0,4,7),true,(132441/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 14,[146, 140, 5],⟨areaIndex (0,3,8),true,(155457/500000)⟩⟩, .regular ⟨.polynomial 15,[141, 11, 20],⟨areaIndex (0,8,9),true,(158243/500000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 121, 117],⟨areaIndex (2,3,4),true,(189463/500000)⟩⟩, .regular ⟨.polynomial 31,[9, 120, 33],⟨areaIndex (2,4,5),true,(329619/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[119, 9, 114],⟨areaIndex (3,4,7),true,(155457/500000)⟩⟩, .support 32 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [26, 112] ⟨areaIndex (0,2,7),true,(100963/1000000)⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (2,4,5),false,(310537/500000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (2,3,4),false,(670381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[113, 137, 19, 29, 25, 36, 127],⟨areaIndex (2,7,8),true,(32669/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[34, 31, 149, 30, 17, 140, 121],⟨areaIndex (3,7,9),true,(49897/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[35, 32, 150, 31, 154, 26, 121],⟨areaIndex (4,5,7),true,(16679/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[112, 6, 22, 157, 167, 148, 20],⟨areaIndex (1,2,7),true,(48257/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(48257/500000)⟩, ⟨areaIndex (4,5,7),true,(16679/125000)⟩, ⟨areaIndex (3,7,9),true,(49897/500000)⟩,
   ⟨areaIndex (2,7,8),true,(32669/250000)⟩, ⟨areaIndex (2,3,4),false,(670381/1000000)⟩, ⟨areaIndex (2,4,5),false,(310537/500000)⟩,
   ⟨areaIndex (0,2,7),true,(100963/1000000)⟩, ⟨areaIndex (3,4,7),true,(155457/500000)⟩, ⟨areaIndex (2,4,5),true,(329619/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(189463/500000)⟩, ⟨areaIndex (0,8,9),true,(158243/500000)⟩, ⟨areaIndex (0,3,8),true,(155457/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[113, 127, 35, 11, 168, 149, 21],⟨areaIndex (1,2,8),true,(26187/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[114, 128, 36, 12, 16, 144, 28],⟨areaIndex (1,8,9),true,(40941/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[115, 129, 37, 13, 21, 136, 28],⟨areaIndex (2,8,9),true,(201497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[115, 124, 13, 38, 120, 118],⟨areaIndex (0,1,8),false,(516189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[8, 131, 135, 18, 168, 117],⟨areaIndex (0,3,8),false,(579369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[9, 132, 136, 19, 17, 164],⟨areaIndex (0,4,8),true,(71153/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[10, 133, 137, 20, 6, 22, 147],⟨areaIndex (1,7,8),true,(103229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[12, 8, 136, 25, 175, 20, 173],⟨areaIndex (0,1,7),true,(8267/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[13, 9, 137, 26, 13],⟨areaIndex (2,4,7),false,(197321/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[117, 132, 134, 136, 11, 34, 129],⟨areaIndex (7,8,9),true,(1617/12500)⟩⟩,
   .regular ⟨.polynomial 23,[2, 33, 151],⟨areaIndex (0,1,4),true,(357713/1000000)⟩⟩, .regular ⟨.polynomial 38,[17, 34, 29],⟨areaIndex (0,2,4),true,(42311/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(42311/125000)⟩, ⟨areaIndex (0,1,4),true,(357713/1000000)⟩, ⟨areaIndex (7,8,9),true,(1617/12500)⟩,
   ⟨areaIndex (2,4,7),false,(197321/500000)⟩, ⟨areaIndex (0,1,7),true,(8267/62500)⟩, ⟨areaIndex (1,7,8),true,(103229/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(71153/500000)⟩, ⟨areaIndex (0,3,8),false,(579369/1000000)⟩, ⟨areaIndex (0,1,8),false,(516189/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(201497/1000000)⟩, ⟨areaIndex (1,8,9),true,(40941/200000)⟩, ⟨areaIndex (1,2,8),true,(26187/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 24,[18, 164, 15],⟨areaIndex (0,2,8),true,(324639/1000000)⟩⟩, .regular ⟨.polynomial 26,[154, 151, 14],⟨areaIndex (1,4,5),true,(39929/125000)⟩⟩,
   .regular ⟨.polynomial 33,[154, 12, 135],⟨areaIndex (1,4,9),true,(78141/200000)⟩⟩, .regular ⟨.polynomial 27,[146, 12, 136],⟨areaIndex (2,4,9),true,(387497/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[138, 137, 6],⟨areaIndex (4,7,9),true,(1971/6250)⟩⟩, .regular ⟨.polynomial 2,[176, 169, 175, 11, 12],⟨areaIndex (0,4,7),true,(134243/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[176, 172, 38, 0, 131],⟨areaIndex (0,7,9),true,(96201/1000000)⟩⟩, .regular ⟨.polynomial 28,[187, 4, 8, 164, 134],⟨areaIndex (1,2,4),true,(15859/125000)⟩⟩,
   .regular ⟨.polynomial 4,[184, 146, 179, 154, 24],⟨areaIndex (0,3,9),true,(130277/1000000)⟩⟩, .regular ⟨.polynomial 39,[9, 148, 180, 152, 25],⟨areaIndex (0,4,8),true,(71617/500000)⟩⟩,
   .regular ⟨.polynomial 6,[37, 6, 176, 167, 133],⟨areaIndex (0,2,9),true,(8061/62500)⟩⟩, .regular ⟨.polynomial 29,[3, 175, 164, 10, 23, 1, 19],⟨areaIndex (2,4,7),true,(3379/31250)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(3379/31250)⟩, ⟨areaIndex (0,2,9),true,(8061/62500)⟩, ⟨areaIndex (0,4,8),true,(71617/500000)⟩,
   ⟨areaIndex (0,3,9),true,(130277/1000000)⟩, ⟨areaIndex (1,2,4),true,(15859/125000)⟩, ⟨areaIndex (0,7,9),true,(96201/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(134243/1000000)⟩, ⟨areaIndex (4,7,9),true,(1971/6250)⟩, ⟨areaIndex (2,4,9),true,(387497/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(78141/200000)⟩, ⟨areaIndex (1,4,5),true,(39929/125000)⟩, ⟨areaIndex (0,2,8),true,(324639/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 8,[182, 164, 176, 95, 35, 165, 141],⟨areaIndex (3,7,8),true,(62517/500000)⟩⟩, .regular ⟨.polynomial 30,[96, 154, 32, 173, 166, 160, 30],⟨areaIndex (1,3,7),true,(41447/250000)⟩⟩,
   .regular ⟨.polynomial 36,[194, 9, 171, 8, 3, 167, 17],⟨areaIndex (0,1,9),true,(27269/200000)⟩⟩, .regular ⟨.polynomial 11,[191, 148, 38, 11, 14, 153, 139],⟨areaIndex (2,3,8),true,(98537/500000)⟩⟩,
   .regular ⟨.polynomial 12,[20, 10, 169],⟨areaIndex (0,1,4),true,(71903/200000)⟩⟩, .regular ⟨.polynomial 37,[35, 11, 5],⟨areaIndex (0,2,4),true,(171667/500000)⟩⟩,
   .regular ⟨.polynomial 14,[188, 182, 5],⟨areaIndex (0,3,8),true,(155517/500000)⟩⟩, .regular ⟨.polynomial 15,[183, 12, 21],⟨areaIndex (0,8,9),true,(318561/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 163, 159],⟨areaIndex (2,3,4),true,(191537/500000)⟩⟩, .regular ⟨.polynomial 31,[9, 162, 34],⟨areaIndex (2,4,5),true,(2091/6250)⟩⟩,
   .regular ⟨.polynomial 18,[161, 9, 156],⟨areaIndex (3,4,7),true,(155517/500000)⟩⟩, .support 32 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [27, 154] ⟨areaIndex (0,2,7),true,(6429/62500)⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(6429/62500)⟩, ⟨areaIndex (3,4,7),true,(155517/500000)⟩, ⟨areaIndex (2,4,5),true,(2091/6250)⟩,
   ⟨areaIndex (2,3,4),true,(191537/500000)⟩, ⟨areaIndex (0,8,9),true,(318561/1000000)⟩, ⟨areaIndex (0,3,8),true,(155517/500000)⟩,
   ⟨areaIndex (0,2,4),true,(171667/500000)⟩, ⟨areaIndex (0,1,4),true,(71903/200000)⟩, ⟨areaIndex (2,3,8),true,(98537/500000)⟩,
   ⟨areaIndex (0,1,9),true,(27269/200000)⟩, ⟨areaIndex (1,3,7),true,(41447/250000)⟩, ⟨areaIndex (3,7,8),true,(62517/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 20,[3],⟨areaIndex (2,4,5),false,(308463/500000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (2,3,4),false,(4159/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[155, 179, 20, 30, 25, 37, 169],⟨areaIndex (2,7,8),true,(26527/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[35, 32, 191, 31, 18, 182, 163],⟨areaIndex (3,7,9),true,(50227/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[36, 33, 192, 32, 196, 26, 163],⟨areaIndex (4,5,7),true,(26759/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,9, false⟩,[154, 6, 23, 199, 20, 195],⟨areaIndex (0,7,9),true,(96631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[155, 169, 20, 11, 210, 191, 22],⟨areaIndex (1,2,8),true,(10541/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[156, 170, 21, 12, 16, 186, 28],⟨areaIndex (1,8,9),true,(103413/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[157, 171, 22, 13, 21, 178, 28],⟨areaIndex (2,8,9),true,(204843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, true⟩,[40, 20, 197, 203, 204, 23],⟨areaIndex (0,4,7),true,(16799/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[158, 29, 4, 0, 214, 26, 191],⟨areaIndex (1,2,7),true,(48359/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[159, 168, 15, 25, 164, 162],⟨areaIndex (0,1,8),false,(258013/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(258013/500000)⟩, ⟨areaIndex (1,2,7),true,(48359/500000)⟩, ⟨areaIndex (0,4,7),true,(16799/125000)⟩,
   ⟨areaIndex (2,8,9),true,(204843/1000000)⟩, ⟨areaIndex (1,8,9),true,(103413/500000)⟩, ⟨areaIndex (1,2,8),true,(10541/100000)⟩,
   ⟨areaIndex (0,7,9),true,(96631/1000000)⟩, ⟨areaIndex (4,5,7),true,(26759/200000)⟩, ⟨areaIndex (3,7,9),true,(50227/500000)⟩,
   ⟨areaIndex (2,7,8),true,(26527/200000)⟩, ⟨areaIndex (2,3,4),false,(4159/6250)⟩, ⟨areaIndex (2,4,5),false,(308463/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[10, 175, 179, 20, 212, 161],⟨areaIndex (0,3,8),false,(72171/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[11, 176, 180, 21, 19, 208],⟨areaIndex (0,4,8),true,(72487/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[12, 177, 181, 22, 3, 24, 191],⟨areaIndex (1,7,8),true,(25923/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[14, 10, 180, 27, 219, 22, 217],⟨areaIndex (0,1,7),true,(16647/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[15, 11, 181, 28, 15],⟨areaIndex (2,4,7),false,(390131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[161, 176, 178, 180, 13, 36, 173],⟨areaIndex (7,8,9),true,(129593/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[2, 8, 195],⟨areaIndex (0,1,4),true,(45071/125000)⟩⟩, .regular ⟨.polynomial 38,[19, 9, 31],⟨areaIndex (0,2,4),true,(43173/125000)⟩⟩,
   .regular ⟨.polynomial 24,[20, 208, 17],⟨areaIndex (0,2,8),true,(328499/1000000)⟩⟩, .regular ⟨.polynomial 26,[198, 195, 16],⟨areaIndex (1,4,5),true,(63959/200000)⟩⟩,
   .regular ⟨.polynomial 33,[198, 14, 179],⟨areaIndex (1,4,9),true,(196413/500000)⟩⟩, .regular ⟨.polynomial 27,[190, 14, 180],⟨areaIndex (2,4,9),true,(390843/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(390843/1000000)⟩, ⟨areaIndex (1,4,9),true,(196413/500000)⟩, ⟨areaIndex (1,4,5),true,(63959/200000)⟩,
   ⟨areaIndex (0,2,8),true,(328499/1000000)⟩, ⟨areaIndex (0,2,4),true,(43173/125000)⟩, ⟨areaIndex (0,1,4),true,(45071/125000)⟩,
   ⟨areaIndex (7,8,9),true,(129593/1000000)⟩, ⟨areaIndex (2,4,7),false,(390131/1000000)⟩, ⟨areaIndex (0,1,7),true,(16647/125000)⟩,
   ⟨areaIndex (1,7,8),true,(25923/250000)⟩, ⟨areaIndex (0,4,8),true,(72487/500000)⟩, ⟨areaIndex (0,3,8),false,(72171/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 34,[182, 181, 6],⟨areaIndex (4,7,9),true,(315593/1000000)⟩⟩, .regular ⟨.polynomial 2,[220, 213, 219, 11, 12],⟨areaIndex (0,4,7),true,(67569/500000)⟩⟩,
   .regular ⟨.polynomial 35,[220, 216, 41, 0, 175],⟨areaIndex (0,7,9),true,(96769/1000000)⟩⟩, .regular ⟨.polynomial 28,[231, 4, 8, 208, 178],⟨areaIndex (1,2,4),true,(31929/250000)⟩⟩,
   .regular ⟨.polynomial 4,[228, 190, 223, 198, 26],⟨areaIndex (0,3,9),true,(32811/250000)⟩⟩, .regular ⟨.polynomial 39,[9, 192, 224, 196, 27],⟨areaIndex (0,4,8),true,(145261/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[39, 6, 220, 211, 177],⟨areaIndex (0,2,9),true,(16469/125000)⟩⟩, .regular ⟨.polynomial 29,[3, 219, 208, 10, 20, 1, 19],⟨areaIndex (2,4,7),true,(54723/500000)⟩⟩,
   .regular ⟨.polynomial 8,[226, 208, 220, 139, 37, 209, 185],⟨areaIndex (3,7,8),true,(125053/1000000)⟩⟩, .regular ⟨.polynomial 30,[140, 198, 34, 217, 210, 204, 32],⟨areaIndex (1,3,7),true,(4173/25000)⟩⟩,
   .regular ⟨.polynomial 36,[238, 9, 215, 8, 3, 211, 17],⟨areaIndex (0,1,9),true,(138853/1000000)⟩⟩, .regular ⟨.polynomial 11,[235, 192, 40, 11, 14, 197, 183],⟨areaIndex (2,3,8),true,(198717/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(198717/1000000)⟩, ⟨areaIndex (0,1,9),true,(138853/1000000)⟩, ⟨areaIndex (1,3,7),true,(4173/25000)⟩,
   ⟨areaIndex (3,7,8),true,(125053/1000000)⟩, ⟨areaIndex (2,4,7),true,(54723/500000)⟩, ⟨areaIndex (0,2,9),true,(16469/125000)⟩,
   ⟨areaIndex (0,4,8),true,(145261/1000000)⟩, ⟨areaIndex (0,3,9),true,(32811/250000)⟩, ⟨areaIndex (1,2,4),true,(31929/250000)⟩,
   ⟨areaIndex (0,7,9),true,(96769/1000000)⟩, ⟨areaIndex (0,4,7),true,(67569/500000)⟩, ⟨areaIndex (4,7,9),true,(315593/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 12,[20, 10, 213],⟨areaIndex (0,1,4),true,(180657/500000)⟩⟩, .regular ⟨.polynomial 37,[37, 11, 5],⟨areaIndex (0,2,4),true,(43431/125000)⟩⟩,
   .regular ⟨.polynomial 14,[232, 226, 5],⟨areaIndex (0,3,8),true,(311053/1000000)⟩⟩, .regular ⟨.polynomial 15,[227, 12, 21],⟨areaIndex (0,8,9),true,(159681/500000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 207, 203],⟨areaIndex (2,3,4),true,(384717/1000000)⟩⟩, .regular ⟨.polynomial 31,[9, 206, 36],⟨areaIndex (2,4,5),true,(336241/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[205, 9, 200],⟨areaIndex (3,4,7),true,(311053/1000000)⟩⟩, .support 32 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [27, 198] ⟨areaIndex (0,2,7),true,(103567/1000000)⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (2,4,5),false,(615283/1000000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (2,3,4),false,(663759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[199, 223, 20, 30, 25, 39, 213],⟨areaIndex (2,7,8),true,(66711/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[35, 32, 235, 31, 18, 226, 207],⟨areaIndex (3,7,9),true,(25171/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(25171/250000)⟩, ⟨areaIndex (2,7,8),true,(66711/500000)⟩, ⟨areaIndex (2,3,4),false,(663759/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(615283/1000000)⟩, ⟨areaIndex (0,2,7),true,(103567/1000000)⟩, ⟨areaIndex (3,4,7),true,(311053/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(336241/1000000)⟩, ⟨areaIndex (2,3,4),true,(384717/1000000)⟩, ⟨areaIndex (0,8,9),true,(159681/500000)⟩,
   ⟨areaIndex (0,3,8),true,(311053/1000000)⟩, ⟨areaIndex (0,2,4),true,(43431/125000)⟩, ⟨areaIndex (0,1,4),true,(180657/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[36, 33, 236, 32, 240, 26, 207],⟨areaIndex (4,5,7),true,(133873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,9, false⟩,[198, 6, 23, 243, 20, 239],⟨areaIndex (0,7,9),true,(96923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[199, 213, 20, 11, 254, 235, 22],⟨areaIndex (1,2,8),true,(2643/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[200, 214, 21, 12, 16, 230, 28],⟨areaIndex (1,8,9),true,(41577/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[201, 215, 22, 13, 21, 222, 28],⟨areaIndex (2,8,9),true,(10319/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, true⟩,[40, 20, 241, 247, 248, 23],⟨areaIndex (0,4,7),true,(8449/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[202, 29, 4, 0, 258, 26, 235],⟨areaIndex (1,2,7),true,(48411/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[203, 212, 15, 25, 208, 206],⟨areaIndex (0,1,8),false,(257973/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[10, 219, 223, 20, 256, 205],⟨areaIndex (0,3,8),false,(14417/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[11, 220, 224, 21, 19, 252],⟨areaIndex (0,4,8),true,(72959/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[12, 221, 225, 22, 3, 24, 235],⟨areaIndex (1,7,8),true,(25973/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[14, 10, 224, 27, 263, 22, 261],⟨areaIndex (0,1,7),true,(26711/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(26711/200000)⟩, ⟨areaIndex (1,7,8),true,(25973/250000)⟩, ⟨areaIndex (0,4,8),true,(72959/500000)⟩,
   ⟨areaIndex (0,3,8),false,(14417/25000)⟩, ⟨areaIndex (0,1,8),false,(257973/500000)⟩, ⟨areaIndex (1,2,7),true,(48411/500000)⟩,
   ⟨areaIndex (0,4,7),true,(8449/62500)⟩, ⟨areaIndex (2,8,9),true,(10319/50000)⟩, ⟨areaIndex (1,8,9),true,(41577/200000)⟩,
   ⟨areaIndex (1,2,8),true,(2643/25000)⟩, ⟨areaIndex (0,7,9),true,(96923/1000000)⟩, ⟨areaIndex (4,5,7),true,(133873/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[15, 11, 225, 28, 15],⟨areaIndex (2,4,7),false,(38841/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[205, 220, 222, 224, 13, 36, 217],⟨areaIndex (7,8,9),true,(129667/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[2, 8, 239],⟨areaIndex (0,1,4),true,(361739/1000000)⟩⟩, .regular ⟨.polynomial 38,[19, 9, 31],⟨areaIndex (0,2,4),true,(348197/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[20, 252, 17],⟨areaIndex (0,2,8),true,(329989/1000000)⟩⟩, .regular ⟨.polynomial 26,[242, 239, 16],⟨areaIndex (1,4,5),true,(319873/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[242, 14, 223],⟨areaIndex (1,4,9),true,(78777/200000)⟩⟩, .regular ⟨.polynomial 27,[234, 14, 224],⟨areaIndex (2,4,9),true,(19619/50000)⟩⟩,
   .regular ⟨.polynomial 34,[226, 225, 6],⟨areaIndex (4,7,9),true,(315667/1000000)⟩⟩, .regular ⟨.polynomial 2,[264, 257, 263, 11, 12],⟨areaIndex (0,4,7),true,(135451/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[264, 260, 41, 0, 219],⟨areaIndex (0,7,9),true,(96971/1000000)⟩⟩, .regular ⟨.polynomial 28,[275, 4, 8, 252, 222],⟨areaIndex (1,2,4),true,(64047/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(64047/500000)⟩, ⟨areaIndex (0,7,9),true,(96971/1000000)⟩, ⟨areaIndex (0,4,7),true,(135451/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(315667/1000000)⟩, ⟨areaIndex (2,4,9),true,(19619/50000)⟩, ⟨areaIndex (1,4,9),true,(78777/200000)⟩,
   ⟨areaIndex (1,4,5),true,(319873/1000000)⟩, ⟨areaIndex (0,2,8),true,(329989/1000000)⟩, ⟨areaIndex (0,2,4),true,(348197/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(361739/1000000)⟩, ⟨areaIndex (7,8,9),true,(129667/1000000)⟩, ⟨areaIndex (2,4,7),false,(38841/100000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 4,[272, 234, 267, 242, 26],⟨areaIndex (0,3,9),true,(16447/125000)⟩⟩, .regular ⟨.polynomial 39,[9, 236, 268, 240, 27],⟨areaIndex (0,4,8),true,(146023/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[39, 6, 264, 255, 221],⟨areaIndex (0,2,9),true,(66543/500000)⟩⟩, .regular ⟨.polynomial 29,[3, 263, 252, 10, 20, 1, 19],⟨areaIndex (2,4,7),true,(27493/250000)⟩⟩,
   .regular ⟨.polynomial 8,[270, 252, 264, 183, 37, 253, 229],⟨areaIndex (3,7,8),true,(1954/15625)⟩⟩, .regular ⟨.polynomial 30,[184, 242, 34, 261, 254, 248, 32],⟨areaIndex (1,3,7),true,(167369/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[282, 9, 259, 8, 3, 255, 17],⟨areaIndex (0,1,9),true,(3497/25000)⟩⟩, .regular ⟨.polynomial 11,[279, 236, 40, 11, 14, 241, 227],⟨areaIndex (2,3,8),true,(99713/500000)⟩⟩,
   .regular ⟨.polynomial 12,[20, 10, 257],⟨areaIndex (0,1,4),true,(181003/500000)⟩⟩, .regular ⟨.polynomial 37,[37, 11, 5],⟨areaIndex (0,2,4),true,(34899/100000)⟩⟩,
   .regular ⟨.polynomial 14,[276, 270, 5],⟨areaIndex (0,3,8),true,(19441/62500)⟩⟩, .regular ⟨.polynomial 15,[271, 12, 21],⟨areaIndex (0,8,9),true,(159819/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(159819/500000)⟩, ⟨areaIndex (0,3,8),true,(19441/62500)⟩, ⟨areaIndex (0,2,4),true,(34899/100000)⟩,
   ⟨areaIndex (0,1,4),true,(181003/500000)⟩, ⟨areaIndex (2,3,8),true,(99713/500000)⟩, ⟨areaIndex (0,1,9),true,(3497/25000)⟩,
   ⟨areaIndex (1,3,7),true,(167369/1000000)⟩, ⟨areaIndex (3,7,8),true,(1954/15625)⟩, ⟨areaIndex (2,4,7),true,(27493/250000)⟩,
   ⟨areaIndex (0,2,9),true,(66543/500000)⟩, ⟨areaIndex (0,4,8),true,(146023/1000000)⟩, ⟨areaIndex (0,3,9),true,(16447/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 16,[4, 251, 247],⟨areaIndex (2,3,4),true,(192713/500000)⟩⟩, .regular ⟨.polynomial 31,[9, 250, 36],⟨areaIndex (2,4,5),true,(67369/200000)⟩⟩,
   .regular ⟨.polynomial 18,[249, 9, 244],⟨areaIndex (3,4,7),true,(19441/62500)⟩⟩, .support 32 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [27, 242] ⟨areaIndex (0,2,7),true,(51931/500000)⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (2,4,5),false,(307287/500000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (2,3,4),false,(132631/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[243, 267, 20, 30, 25, 39, 257],⟨areaIndex (2,7,8),true,(66869/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[35, 32, 279, 31, 18, 270, 251],⟨areaIndex (3,7,9),true,(100767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[36, 33, 280, 32, 284, 26, 251],⟨areaIndex (4,5,7),true,(66947/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,9, false⟩,[242, 6, 23, 287, 20, 283],⟨areaIndex (0,7,9),true,(1516/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[243, 257, 20, 11, 298, 279, 22],⟨areaIndex (1,2,8),true,(105859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[244, 258, 21, 12, 16, 274, 28],⟨areaIndex (1,8,9),true,(104193/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(104193/500000)⟩, ⟨areaIndex (1,2,8),true,(105859/1000000)⟩, ⟨areaIndex (0,7,9),true,(1516/15625)⟩,
   ⟨areaIndex (4,5,7),true,(66947/500000)⟩, ⟨areaIndex (3,7,9),true,(100767/1000000)⟩, ⟨areaIndex (2,7,8),true,(66869/500000)⟩,
   ⟨areaIndex (2,3,4),false,(132631/200000)⟩, ⟨areaIndex (2,4,5),false,(307287/500000)⟩, ⟨areaIndex (0,2,7),true,(51931/500000)⟩,
   ⟨areaIndex (3,4,7),true,(19441/62500)⟩, ⟨areaIndex (2,4,5),true,(67369/200000)⟩, ⟨areaIndex (2,3,4),true,(192713/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[245, 259, 22, 13, 21, 266, 28],⟨areaIndex (2,8,9),true,(207091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, true⟩,[40, 20, 285, 291, 292, 23],⟨areaIndex (0,4,7),true,(33867/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[246, 29, 4, 0, 302, 26, 279],⟨areaIndex (1,2,7),true,(24217/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[247, 256, 15, 25, 252, 250],⟨areaIndex (0,1,8),false,(128979/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[10, 263, 267, 20, 300, 249],⟨areaIndex (0,3,8),false,(36027/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[11, 264, 268, 21, 19, 296],⟨areaIndex (0,4,8),true,(146267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[12, 265, 269, 22, 3, 24, 279],⟨areaIndex (1,7,8),true,(103971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[14, 10, 268, 27, 307, 22, 305],⟨areaIndex (0,1,7),true,(133707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[15, 11, 269, 28, 15],⟨areaIndex (2,4,7),false,(2423/6250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[249, 264, 266, 268, 13, 36, 261],⟨areaIndex (7,8,9),true,(32423/250000)⟩⟩,
   .regular ⟨.polynomial 23,[2, 8, 283],⟨areaIndex (0,1,4),true,(14487/40000)⟩⟩, .regular ⟨.polynomial 38,[19, 9, 31],⟨areaIndex (0,2,4),true,(174651/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(174651/500000)⟩, ⟨areaIndex (0,1,4),true,(14487/40000)⟩, ⟨areaIndex (7,8,9),true,(32423/250000)⟩,
   ⟨areaIndex (2,4,7),false,(2423/6250)⟩, ⟨areaIndex (0,1,7),true,(133707/1000000)⟩, ⟨areaIndex (1,7,8),true,(103971/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(146267/1000000)⟩, ⟨areaIndex (0,3,8),false,(36027/62500)⟩, ⟨areaIndex (0,1,8),false,(128979/250000)⟩,
   ⟨areaIndex (1,2,7),true,(24217/250000)⟩, ⟨areaIndex (0,4,7),true,(33867/250000)⟩, ⟨areaIndex (2,8,9),true,(207091/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 24,[20, 296, 17],⟨areaIndex (0,2,8),true,(1653/5000)⟩⟩, .regular ⟨.polynomial 26,[286, 283, 16],⟨areaIndex (1,4,5),true,(159947/500000)⟩⟩,
   .regular ⟨.polynomial 33,[286, 14, 267],⟨areaIndex (1,4,9),true,(197193/500000)⟩⟩, .regular ⟨.polynomial 27,[278, 14, 268],⟨areaIndex (2,4,9),true,(393091/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[270, 269, 6],⟨areaIndex (4,7,9),true,(78923/250000)⟩⟩, .regular ⟨.polynomial 2,[308, 301, 307, 11, 12],⟨areaIndex (0,4,7),true,(67783/500000)⟩⟩,
   .regular ⟨.polynomial 35,[308, 304, 41, 0, 263],⟨areaIndex (0,7,9),true,(48521/500000)⟩⟩, .regular ⟨.polynomial 28,[319, 4, 8, 296, 266],⟨areaIndex (1,2,4),true,(128253/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[316, 278, 311, 286, 26],⟨areaIndex (0,3,9),true,(8231/62500)⟩⟩, .regular ⟨.polynomial 39,[9, 280, 312, 284, 27],⟨areaIndex (0,4,8),true,(146311/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[39, 6, 308, 299, 265],⟨areaIndex (0,2,9),true,(8353/62500)⟩⟩, .regular ⟨.polynomial 29,[3, 307, 296, 10, 20, 1, 19],⟨areaIndex (2,4,7),true,(13773/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(13773/125000)⟩, ⟨areaIndex (0,2,9),true,(8353/62500)⟩, ⟨areaIndex (0,4,8),true,(146311/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(8231/62500)⟩, ⟨areaIndex (1,2,4),true,(128253/1000000)⟩, ⟨areaIndex (0,7,9),true,(48521/500000)⟩,
   ⟨areaIndex (0,4,7),true,(67783/500000)⟩, ⟨areaIndex (4,7,9),true,(78923/250000)⟩, ⟨areaIndex (2,4,9),true,(393091/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(197193/500000)⟩, ⟨areaIndex (1,4,5),true,(159947/500000)⟩, ⟨areaIndex (0,2,8),true,(1653/5000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 30,[227, 285, 33, 304, 297, 291, 31],⟨areaIndex (1,3,7),true,(167563/1000000)⟩⟩, .regular ⟨.polynomial 36,[325, 8, 302, 7, 2, 298, 16],⟨areaIndex (0,1,9),true,(17539/125000)⟩⟩,
   .regular ⟨.polynomial 11,[322, 279, 39, 10, 13, 284, 270],⟨areaIndex (2,3,8),true,(3121/15625)⟩⟩, .regular ⟨.polynomial 12,[19, 9, 300],⟨areaIndex (0,1,4),true,(362273/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[36, 10, 4],⟨areaIndex (0,2,4),true,(87403/250000)⟩⟩, .regular ⟨.polynomial 15,[313, 10, 19],⟨areaIndex (0,8,9),true,(159867/500000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 293, 289],⟨areaIndex (2,3,4),true,(24109/62500)⟩⟩, .regular ⟨.polynomial 31,[7, 292, 34],⟨areaIndex (2,4,5),true,(168539/500000)⟩⟩,
   .support 32 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [24, 283] ⟨areaIndex (0,2,7),true,(5199/50000)⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (2,4,5),false,(38391/62500)⟩⟩,
   .regular ⟨.polynomial 20,[2],⟨areaIndex (2,3,4),false,(331461/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[284, 308, 17, 27, 22, 36, 298],⟨areaIndex (2,7,8),true,(13387/100000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(13387/100000)⟩, ⟨areaIndex (2,3,4),false,(331461/500000)⟩, ⟨areaIndex (2,4,5),false,(38391/62500)⟩,
   ⟨areaIndex (0,2,7),true,(5199/50000)⟩, ⟨areaIndex (2,4,5),true,(168539/500000)⟩, ⟨areaIndex (2,3,4),true,(24109/62500)⟩,
   ⟨areaIndex (0,8,9),true,(159867/500000)⟩, ⟨areaIndex (0,2,4),true,(87403/250000)⟩, ⟨areaIndex (0,1,4),true,(362273/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(3121/15625)⟩, ⟨areaIndex (0,1,9),true,(17539/125000)⟩, ⟨areaIndex (1,3,7),true,(167563/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[32, 29, 320, 28, 15, 311, 292],⟨areaIndex (3,7,9),true,(50399/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[33, 30, 321, 29, 325, 23, 292],⟨areaIndex (4,5,7),true,(1339/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,9, false⟩,[283, 47, 20, 328, 17, 324],⟨areaIndex (0,7,9),true,(97061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[284, 298, 17, 52, 339, 320, 19],⟨areaIndex (1,2,8),true,(105917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[285, 299, 18, 53, 14, 315, 25],⟨areaIndex (1,8,9),true,(208617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[286, 300, 19, 54, 18, 307, 25],⟨areaIndex (2,8,9),true,(207413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, true⟩,[37, 61, 326, 332, 333, 20],⟨areaIndex (0,4,7),true,(135573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[287, 26, 4, 0, 343, 23, 320],⟨areaIndex (1,2,7),true,(96887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[288, 297, 14, 22, 293, 291],⟨areaIndex (0,1,8),false,(103181/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[10, 304, 308, 18, 341, 290],⟨areaIndex (0,3,8),false,(36021/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[11, 305, 309, 19, 17, 337],⟨areaIndex (0,4,8),true,(73203/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[12, 306, 310, 20, 3, 22, 320],⟨areaIndex (1,7,8),true,(20801/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(20801/200000)⟩, ⟨areaIndex (0,4,8),true,(73203/500000)⟩, ⟨areaIndex (0,3,8),false,(36021/62500)⟩,
   ⟨areaIndex (0,1,8),false,(103181/200000)⟩, ⟨areaIndex (1,2,7),true,(96887/1000000)⟩, ⟨areaIndex (0,4,7),true,(135573/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(207413/1000000)⟩, ⟨areaIndex (1,8,9),true,(208617/1000000)⟩, ⟨areaIndex (1,2,8),true,(105917/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(97061/1000000)⟩, ⟨areaIndex (4,5,7),true,(1339/10000)⟩, ⟨areaIndex (3,7,9),true,(50399/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[14, 10, 309, 24, 348, 20, 346],⟨areaIndex (0,1,7),true,(16721/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[15, 11, 310, 25, 15],⟨areaIndex (2,4,7),false,(96839/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[290, 305, 307, 309, 13, 33, 302],⟨areaIndex (7,8,9),true,(129701/1000000)⟩⟩, .regular ⟨.polynomial 23,[2, 8, 324],⟨areaIndex (0,1,4),true,(362341/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[19, 9, 28],⟨areaIndex (0,2,4),true,(349737/1000000)⟩⟩, .regular ⟨.polynomial 24,[20, 337, 17],⟨areaIndex (0,2,8),true,(6617/20000)⟩⟩,
   .regular ⟨.polynomial 26,[327, 324, 16],⟨areaIndex (1,4,5),true,(3199/10000)⟩⟩, .regular ⟨.polynomial 33,[327, 14, 308],⟨areaIndex (1,4,9),true,(394617/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[319, 14, 309],⟨areaIndex (2,4,9),true,(393413/1000000)⟩⟩, .regular ⟨.polynomial 34,[311, 310, 6],⟨areaIndex (4,7,9),true,(315701/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[349, 342, 348, 11, 12],⟨areaIndex (0,4,7),true,(135611/1000000)⟩⟩, .regular ⟨.polynomial 35,[349, 345, 38, 0, 304],⟨areaIndex (0,7,9),true,(24267/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(24267/250000)⟩, ⟨areaIndex (0,4,7),true,(135611/1000000)⟩, ⟨areaIndex (4,7,9),true,(315701/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(393413/1000000)⟩, ⟨areaIndex (1,4,9),true,(394617/1000000)⟩, ⟨areaIndex (1,4,5),true,(3199/10000)⟩,
   ⟨areaIndex (0,2,8),true,(6617/20000)⟩, ⟨areaIndex (0,2,4),true,(349737/1000000)⟩, ⟨areaIndex (0,1,4),true,(362341/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(129701/1000000)⟩, ⟨areaIndex (2,4,7),false,(96839/250000)⟩, ⟨areaIndex (0,1,7),true,(16721/125000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 28,[360, 4, 8, 337, 307],⟨areaIndex (1,2,4),true,(401/3125)⟩⟩, .regular ⟨.polynomial 4,[357, 319, 352, 327, 26],⟨areaIndex (0,3,9),true,(131743/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 321, 353, 325, 27],⟨areaIndex (0,4,8),true,(146423/1000000)⟩⟩, .regular ⟨.polynomial 6,[37, 6, 349, 340, 306],⟨areaIndex (0,2,9),true,(133889/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[3, 348, 337, 10, 20, 1, 19],⟨areaIndex (2,4,7),true,(11027/100000)⟩⟩, .regular ⟨.polynomial 30,[268, 326, 74, 345, 338, 332, 31],⟨areaIndex (1,3,7),true,(167649/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[366, 8, 343, 7, 2, 339, 16],⟨areaIndex (0,1,9),true,(281/2000)⟩⟩, .regular ⟨.polynomial 11,[363, 320, 80, 10, 13, 325, 311],⟨areaIndex (2,3,8),true,(49971/250000)⟩⟩,
   .regular ⟨.polynomial 12,[19, 9, 341],⟨areaIndex (0,1,4),true,(362379/1000000)⟩⟩, .regular ⟨.polynomial 37,[36, 10, 4],⟨areaIndex (0,2,4),true,(349861/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[354, 10, 19],⟨areaIndex (0,8,9),true,(319769/1000000)⟩⟩, .regular ⟨.polynomial 16,[3, 334, 330],⟨areaIndex (2,3,4),true,(96471/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(96471/250000)⟩, ⟨areaIndex (0,8,9),true,(319769/1000000)⟩, ⟨areaIndex (0,2,4),true,(349861/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(362379/1000000)⟩, ⟨areaIndex (2,3,8),true,(49971/250000)⟩, ⟨areaIndex (0,1,9),true,(281/2000)⟩,
   ⟨areaIndex (1,3,7),true,(167649/1000000)⟩, ⟨areaIndex (2,4,7),true,(11027/100000)⟩, ⟨areaIndex (0,2,9),true,(133889/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(146423/1000000)⟩, ⟨areaIndex (0,3,9),true,(131743/1000000)⟩, ⟨areaIndex (1,2,4),true,(401/3125)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 31,[7, 333, 34],⟨areaIndex (2,4,5),true,(33717/100000)⟩⟩, .support 32 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [24, 324] ⟨areaIndex (0,2,7),true,(26007/250000)⟩,
   .regular ⟨.polynomial 20,[2],⟨areaIndex (2,4,5),false,(153529/250000)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (2,3,4),false,(66283/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[325, 349, 17, 27, 22, 36, 339],⟨areaIndex (2,7,8),true,(5357/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[32, 29, 361, 28, 15, 352, 333],⟨areaIndex (3,7,9),true,(10081/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[33, 30, 362, 29, 366, 23, 333],⟨areaIndex (4,5,7),true,(66951/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,9, false⟩,[324, 88, 20, 369, 17, 365],⟨areaIndex (0,7,9),true,(3883/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[325, 339, 17, 93, 380, 361, 19],⟨areaIndex (1,2,8),true,(52971/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[326, 340, 18, 94, 14, 356, 25],⟨areaIndex (1,8,9),true,(208723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[327, 341, 19, 95, 18, 348, 25],⟨areaIndex (2,8,9),true,(207557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, true⟩,[37, 102, 367, 373, 374, 20],⟨areaIndex (0,4,7),true,(67807/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(67807/500000)⟩, ⟨areaIndex (2,8,9),true,(207557/1000000)⟩, ⟨areaIndex (1,8,9),true,(208723/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(52971/500000)⟩, ⟨areaIndex (0,7,9),true,(3883/40000)⟩, ⟨areaIndex (4,5,7),true,(66951/500000)⟩,
   ⟨areaIndex (3,7,9),true,(10081/100000)⟩, ⟨areaIndex (2,7,8),true,(5357/40000)⟩, ⟨areaIndex (2,3,4),false,(66283/100000)⟩,
   ⟨areaIndex (2,4,5),false,(153529/250000)⟩, ⟨areaIndex (0,2,7),true,(26007/250000)⟩, ⟨areaIndex (2,4,5),true,(33717/100000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[328, 26, 4, 0, 384, 23, 361],⟨areaIndex (1,2,7),true,(19379/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[329, 338, 14, 22, 334, 332],⟨areaIndex (0,1,8),false,(5159/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[10, 345, 349, 18, 382, 331],⟨areaIndex (0,3,8),false,(288149/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[11, 346, 350, 19, 17, 378],⟨areaIndex (0,4,8),true,(146461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[12, 347, 351, 20, 3, 22, 361],⟨areaIndex (1,7,8),true,(5201/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[14, 10, 350, 24, 389, 20, 387],⟨areaIndex (0,1,7),true,(133793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[15, 11, 351, 25, 15],⟨areaIndex (2,4,7),false,(193607/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[331, 346, 348, 350, 13, 33, 343],⟨areaIndex (7,8,9),true,(16213/125000)⟩⟩,
   .regular ⟨.polynomial 23,[2, 8, 365],⟨areaIndex (0,1,4),true,(362407/1000000)⟩⟩, .regular ⟨.polynomial 38,[19, 9, 28],⟨areaIndex (0,2,4),true,(43739/125000)⟩⟩,
   .regular ⟨.polynomial 24,[20, 378, 17],⟨areaIndex (0,2,8),true,(330953/1000000)⟩⟩, .regular ⟨.polynomial 26,[368, 365, 16],⟨areaIndex (1,4,5),true,(159951/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(159951/500000)⟩, ⟨areaIndex (0,2,8),true,(330953/1000000)⟩, ⟨areaIndex (0,2,4),true,(43739/125000)⟩,
   ⟨areaIndex (0,1,4),true,(362407/1000000)⟩, ⟨areaIndex (7,8,9),true,(16213/125000)⟩, ⟨areaIndex (2,4,7),false,(193607/500000)⟩,
   ⟨areaIndex (0,1,7),true,(133793/1000000)⟩, ⟨areaIndex (1,7,8),true,(5201/50000)⟩, ⟨areaIndex (0,4,8),true,(146461/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(288149/500000)⟩, ⟨areaIndex (0,1,8),false,(5159/10000)⟩, ⟨areaIndex (1,2,7),true,(19379/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 33,[368, 14, 349],⟨areaIndex (1,4,9),true,(394723/1000000)⟩⟩, .regular ⟨.polynomial 27,[360, 14, 350],⟨areaIndex (2,4,9),true,(393557/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[352, 351, 6],⟨areaIndex (4,7,9),true,(39463/125000)⟩⟩, .regular ⟨.polynomial 2,[390, 383, 389, 11, 12],⟨areaIndex (0,4,7),true,(135629/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[390, 386, 38, 0, 345],⟨areaIndex (0,7,9),true,(48539/500000)⟩⟩, .regular ⟨.polynomial 28,[401, 4, 8, 378, 348],⟨areaIndex (1,2,4),true,(128349/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[398, 360, 393, 368, 26],⟨areaIndex (0,3,9),true,(131761/1000000)⟩⟩, .regular ⟨.polynomial 39,[9, 362, 394, 366, 27],⟨areaIndex (0,4,8),true,(36617/250000)⟩⟩,
   .regular ⟨.polynomial 6,[37, 6, 390, 381, 347],⟨areaIndex (0,2,9),true,(66997/500000)⟩⟩, .regular ⟨.polynomial 29,[3, 389, 378, 10, 20, 1, 19],⟨areaIndex (2,4,7),true,(55153/500000)⟩⟩,
   .regular ⟨.polynomial 36,[406, 7, 383, 6, 1, 379, 15],⟨areaIndex (0,1,9),true,(70291/500000)⟩⟩, .regular ⟨.polynomial 11,[403, 360, 120, 9, 12, 365, 351],⟨areaIndex (2,3,8),true,(99973/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(99973/500000)⟩, ⟨areaIndex (0,1,9),true,(70291/500000)⟩, ⟨areaIndex (2,4,7),true,(55153/500000)⟩,
   ⟨areaIndex (0,2,9),true,(66997/500000)⟩, ⟨areaIndex (0,4,8),true,(36617/250000)⟩, ⟨areaIndex (0,3,9),true,(131761/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(128349/1000000)⟩, ⟨areaIndex (0,7,9),true,(48539/500000)⟩, ⟨areaIndex (0,4,7),true,(135629/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(39463/125000)⟩, ⟨areaIndex (2,4,9),true,(393557/1000000)⟩, ⟨areaIndex (1,4,9),true,(394723/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 12,[18, 8, 381],⟨areaIndex (0,1,4),true,(181211/500000)⟩⟩, .regular ⟨.polynomial 37,[35, 9, 3],⟨areaIndex (0,2,4),true,(349963/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[394, 9, 18],⟨areaIndex (0,8,9),true,(159891/500000)⟩⟩, .regular ⟨.polynomial 16,[3, 374, 370],⟨areaIndex (2,3,4),true,(192973/500000)⟩⟩,
   .regular ⟨.polynomial 31,[6, 373, 33],⟨areaIndex (2,4,5),true,(42151/125000)⟩⟩, .support 32 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [23, 364] ⟨areaIndex (0,2,7),true,(104047/1000000)⟩,
   .regular ⟨.polynomial 20,[2],⟨areaIndex (2,4,5),false,(307027/500000)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (2,3,4),false,(82849/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[365, 389, 16, 26, 21, 35, 379],⟨areaIndex (2,7,8),true,(133947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[31, 28, 401, 27, 405, 21, 372],⟨areaIndex (4,5,7),true,(133903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,9, false⟩,[363, 127, 18, 408, 15, 404],⟨areaIndex (0,7,9),true,(97081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[364, 378, 15, 132, 12, 394, 22],⟨areaIndex (1,8,9),true,(20877/100000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(20877/100000)⟩, ⟨areaIndex (0,7,9),true,(97081/1000000)⟩, ⟨areaIndex (4,5,7),true,(133903/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(133947/1000000)⟩, ⟨areaIndex (2,3,4),false,(82849/125000)⟩, ⟨areaIndex (2,4,5),false,(307027/500000)⟩,
   ⟨areaIndex (0,2,7),true,(104047/1000000)⟩, ⟨areaIndex (2,4,5),true,(42151/125000)⟩, ⟨areaIndex (2,3,4),true,(192973/500000)⟩,
   ⟨areaIndex (0,8,9),true,(159891/500000)⟩, ⟨areaIndex (0,2,4),true,(349963/1000000)⟩, ⟨areaIndex (0,1,4),true,(181211/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,0,4, true⟩,[33, 139, 404, 410, 411, 16],⟨areaIndex (0,4,7),true,(13563/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[365, 22, 2, 0, 421, 19, 398],⟨areaIndex (1,2,7),true,(48449/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[366, 375, 11, 18, 371, 369],⟨areaIndex (0,1,8),false,(515899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[7, 382, 386, 15, 419, 368],⟨areaIndex (0,3,8),false,(576283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[8, 383, 387, 16, 14, 415],⟨areaIndex (0,4,8),true,(36621/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[10, 7, 386, 19, 425, 16, 423],⟨areaIndex (0,1,7),true,(33451/250000)⟩⟩,
   .regular ⟨.polynomial 23,[0, 5, 399],⟨areaIndex (0,1,4),true,(181217/500000)⟩⟩, .regular ⟨.polynomial 38,[13, 6, 21],⟨areaIndex (0,2,4),true,(349983/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[14, 412, 11],⟨areaIndex (0,2,8),true,(165497/500000)⟩⟩, .regular ⟨.polynomial 33,[401, 9, 382],⟨areaIndex (1,4,9),true,(39477/100000)⟩⟩,
   .regular ⟨.polynomial 2,[421, 414, 420, 5, 6],⟨areaIndex (0,4,7),true,(33909/250000)⟩⟩, .regular ⟨.polynomial 35,[421, 417, 28, 0, 376],⟨areaIndex (0,7,9),true,(48541/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(48541/500000)⟩, ⟨areaIndex (0,4,7),true,(33909/250000)⟩, ⟨areaIndex (1,4,9),true,(39477/100000)⟩,
   ⟨areaIndex (0,2,8),true,(165497/500000)⟩, ⟨areaIndex (0,2,4),true,(349983/1000000)⟩, ⟨areaIndex (0,1,4),true,(181217/500000)⟩,
   ⟨areaIndex (0,1,7),true,(33451/250000)⟩, ⟨areaIndex (0,4,8),true,(36621/250000)⟩, ⟨areaIndex (0,3,8),false,(576283/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(515899/1000000)⟩, ⟨areaIndex (1,2,7),true,(48449/500000)⟩, ⟨areaIndex (0,4,7),true,(13563/100000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 28,[432, 2, 5, 409, 379],⟨areaIndex (1,2,4),true,(64181/500000)⟩⟩, .regular ⟨.polynomial 4,[429, 391, 424, 399, 17],⟨areaIndex (0,3,9),true,(16471/125000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 393, 425, 397, 18],⟨areaIndex (0,4,8),true,(146487/1000000)⟩⟩, .regular ⟨.polynomial 29,[2, 419, 408, 6, 13, 0, 12],⟨areaIndex (2,4,7),true,(1379/12500)⟩⟩,
   .regular ⟨.polynomial 40,[427, 388, 394, 421, 2, 18, 380],⟨areaIndex (3,5,7),true,(103199/1000000)⟩⟩, .regular ⟨.polynomial 12,[11, 6, 410],⟨areaIndex (0,1,4),true,(9061/25000)⟩⟩,
   .regular ⟨.polynomial 41,[428, 423, 1],⟨areaIndex (0,3,5),true,(289199/1000000)⟩⟩, .regular ⟨.polynomial 42,[424, 7, 391],⟨areaIndex (0,5,9),true,(141541/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(141541/500000)⟩, ⟨areaIndex (0,3,5),true,(289199/1000000)⟩, ⟨areaIndex (0,1,4),true,(9061/25000)⟩,
   ⟨areaIndex (3,5,7),true,(103199/1000000)⟩, ⟨areaIndex (2,4,7),true,(1379/12500)⟩, ⟨areaIndex (0,4,8),true,(146487/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(16471/125000)⟩, ⟨areaIndex (1,2,4),true,(64181/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(9061/25000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,3,5),true,(289199/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(19441/62500)⟩,
   ⟨areaIndex (0,4,7),true,(33909/250000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,5,9),true,(141541/500000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(1379/12500)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(19441/62500)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(1954/15625)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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
  have hsub : exported.all (state31.contains) = true := by decide +kernel
  intro e he
  exact hb32 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmpmpppStage0
