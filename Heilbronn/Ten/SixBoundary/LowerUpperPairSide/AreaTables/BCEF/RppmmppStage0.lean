module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rppmmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RppmmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(142973/500000)), ((21139/200000),(30969/62500)), ((61471/125000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((221043/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((264739/1000000),(702851/1000000)), ((72813/250000),(667273/1000000)), ((257781/1000000),(907/1000)), ((530979/1000000),(907/1000)), ((159939/200000),(1)), ((119863/1000000),(724013/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false,
   Bracket.fact (3,5,8) false, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,3,8) true, Bracket.fact (4,7,9) true, Bracket.fact (0,7,9) false,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(2304464077/3906250000)⟩, ⟨areaIndex (4,5,9),false,(373567795037/500000000000)⟩, ⟨areaIndex (3,4,5),false,(286626621899/500000000000)⟩,
   ⟨areaIndex (2,4,9),false,(787753870949/1000000000000)⟩, ⟨areaIndex (2,3,9),false,(50006026473/125000000000)⟩, ⟨areaIndex (2,3,4),false,(858400211/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(194165910807/200000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,9),false,(280874327233/500000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(258424945803/500000000000)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,9),false,(672135791659/1000000000000)⟩, ⟨areaIndex (0,2,8),false,(403429972079/500000000000)⟩,
   ⟨areaIndex (0,2,4),false,(846296644443/1000000000000)⟩, ⟨areaIndex (0,1,9),false,(31438121923/62500000000)⟩, ⟨areaIndex (0,1,4),false,(130433742591/250000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(419058327183/1000000000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(16592280521/62500000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,7,9) true false
      [((1),[8, 13]), ((-1),[8]), ((-1),[4, 13]), ((-1),[9, 12]), ((1),[4, 9]), ((1),[12])] (2304464077/3906250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (373567795037/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (286626621899/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (787753870949/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (50006026473/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (858400211/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (194165910807/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (280874327233/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (258424945803/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (672135791659/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (403429972079/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (846296644443/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (31438121923/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (130433742591/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (419058327183/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (16592280521/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (15115950089/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,4,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,1,3,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,1,7,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 3 1 2 7 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 3 1 4 7 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 3 1 4 7 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 3 2 4 8 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 4 3 5 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 4 0 3 7 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 4 3 5 7 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 8 0 4 7 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 4 9 0 1 3 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 4 9 0 2 3 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 7 8 0 1 3 4

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,2,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,3,4,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,5,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,2,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (1,3,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (1,4,8,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,7,8,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (2,3,4,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,4,8,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (4,5,8,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .fan (0,3,4) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,3,8) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,5,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (1,2,4) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,2,8) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,8,9) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (2,4,5) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (2,4,9) 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (3,4,7) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (4,7,9) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨3,0,2,4,7⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨4,0,3,7,8⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 0 7 1 3 4 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 1 7 0 4 5 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 1 8 0 2 3 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 4 9 0 2 3 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 5 8 0 3 4 9

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (0,3,7,8)

def clause55 : Clause := [(relation55.index facts false).getD []]

def terms56 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation57 : Relation := .fan (1,3,8) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 3 8 1 2 4 9

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨0,3,4,7,9⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨3,2,5,8,9⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 0 7 1 2 4 9

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 2 4 3 5 8 9

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .affine (0,3,4,7)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (1,4,7,9)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (0,2,3,4)

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .fan (0,4,9) 7

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .fan (2,5,9) 7

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (2,3,4,9)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (2,3,5,9)

def clause70 : Clause := [(relation70.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   clause56_holds S hs,
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[15, 25],⟨areaIndex (0,7,8),false,(248991/1000000)⟩⟩, .regular ⟨.polynomial 1,[16, 57, 34],⟨areaIndex (0,3,8),false,(662841/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 49, 35],⟨areaIndex (1,3,8),false,(141661/200000)⟩⟩, .regular ⟨.polynomial 3,[10, 50, 26],⟨areaIndex (1,8,9),false,(141661/200000)⟩⟩,
   .regular ⟨.polynomial 4,[73, 50, 71, 55, 15],⟨areaIndex (0,1,9),true,(47927/500000)⟩⟩, .regular ⟨.polynomial 5,[58, 53, 56, 55, 12],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[56, 50, 55, 53, 3],⟨areaIndex (1,4,7),true,(25833/250000)⟩⟩, .regular ⟨.polynomial 7,[70, 39, 67, 49, 12],⟨areaIndex (0,3,9),true,(2079/20000)⟩⟩,
   .regular ⟨.polynomial 8,[75, 43, 65, 58, 23],⟨areaIndex (1,4,5),true,(4431/40000)⟩⟩, .regular ⟨.polynomial 9,[76, 43, 69, 2, 17],⟨areaIndex (0,4,7),true,(113161/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 33, 65, 35, 10],⟨areaIndex (0,4,8),true,(63621/500000)⟩⟩, .regular ⟨.polynomial 11,[4, 34, 57, 36, 11],⟨areaIndex (1,4,8),true,(125693/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(125693/1000000)⟩, ⟨areaIndex (0,4,8),true,(63621/500000)⟩, ⟨areaIndex (0,4,7),true,(113161/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(4431/40000)⟩, ⟨areaIndex (0,3,9),true,(2079/20000)⟩, ⟨areaIndex (1,4,7),true,(25833/250000)⟩,
   ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (0,1,9),true,(47927/500000)⟩, ⟨areaIndex (1,8,9),false,(141661/200000)⟩,
   ⟨areaIndex (1,3,8),false,(141661/200000)⟩, ⟨areaIndex (0,3,8),false,(662841/1000000)⟩, ⟨areaIndex (0,7,8),false,(248991/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[48, 80, 56, 75, 64, 71, 10],⟨areaIndex (1,2,7),true,(97601/1000000)⟩⟩, .regular ⟨.polynomial 13,[38, 81, 57, 73, 1, 72, 11],⟨areaIndex (1,4,7),true,(27243/200000)⟩⟩,
   .regular ⟨.polynomial 14,[0, 6, 38, 82, 60, 73, 29],⟨areaIndex (1,7,9),true,(89/625)⟩⟩, .regular ⟨.polynomial 15,[54, 7, 38, 78, 53, 73, 30],⟨areaIndex (2,8,9),true,(132177/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[47, 71, 43, 73, 46, 5, 31],⟨areaIndex (5,8,9),true,(20033/200000)⟩⟩, .regular ⟨.polynomial 17,[76, 63, 45, 84, 9, 3, 25],⟨areaIndex (0,7,9),true,(49497/500000)⟩⟩,
   .regular ⟨.polynomial 18,[40, 68, 46, 9, 48, 4, 25],⟨areaIndex (3,5,7),true,(48927/500000)⟩⟩, .regular ⟨.polynomial 19,[43, 83, 1, 7, 74, 63, 15],⟨areaIndex (0,4,7),true,(145321/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[88, 44, 79, 66, 85, 52, 33],⟨areaIndex (1,3,7),true,(5243/40000)⟩⟩, .regular ⟨.polynomial 21,[84, 44, 79, 59, 82, 53, 34],⟨areaIndex (2,3,8),true,(72987/500000)⟩⟩,
   .regular ⟨.polynomial 22,[90, 47, 82, 66, 89, 51, 30],⟨areaIndex (0,7,8),true,(309/3125)⟩⟩, .regular ⟨.polynomial 23,[85, 0, 59],⟨areaIndex (0,2,8),true,(3561/12500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(3561/12500)⟩, ⟨areaIndex (0,7,8),true,(309/3125)⟩, ⟨areaIndex (2,3,8),true,(72987/500000)⟩,
   ⟨areaIndex (1,3,7),true,(5243/40000)⟩, ⟨areaIndex (0,4,7),true,(145321/1000000)⟩, ⟨areaIndex (3,5,7),true,(48927/500000)⟩,
   ⟨areaIndex (0,7,9),true,(49497/500000)⟩, ⟨areaIndex (5,8,9),true,(20033/200000)⟩, ⟨areaIndex (2,8,9),true,(132177/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(89/625)⟩, ⟨areaIndex (1,4,7),true,(27243/200000)⟩, ⟨areaIndex (1,2,7),true,(97601/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[39, 13, 57],⟨areaIndex (0,3,8),false,(628599/1000000)⟩⟩, .regular ⟨.polynomial 25,[79, 7, 47],⟨areaIndex (0,5,9),true,(142497/500000)⟩⟩,
   .regular ⟨.polynomial 26,[13, 70, 62],⟨areaIndex (1,2,8),true,(283601/1000000)⟩⟩, .regular ⟨.polynomial 27,[6, 71, 56],⟨areaIndex (1,3,8),true,(12683/40000)⟩⟩,
   .regular ⟨.polynomial 28,[16, 35, 51],⟨areaIndex (1,8,9),false,(168903/250000)⟩⟩, .regular ⟨.polynomial 29,[73, 14, 50],⟨areaIndex (1,8,9),true,(821/2500)⟩⟩,
   .regular ⟨.polynomial 30,[8, 69, 63],⟨areaIndex (2,3,4),true,(165987/500000)⟩⟩, .regular ⟨.polynomial 31,[70, 15, 54],⟨areaIndex (2,4,9),true,(318177/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[58, 55, 15],⟨areaIndex (4,5,9),true,(57233/200000)⟩⟩, .regular ⟨.polynomial 33,[68],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 34,[3],⟨areaIndex (2,4,5),false,(334013/500000)⟩⟩, .regular ⟨.polynomial 34,[76],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(334013/500000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (4,5,9),true,(57233/200000)⟩, ⟨areaIndex (2,4,9),true,(318177/1000000)⟩, ⟨areaIndex (2,3,4),true,(165987/500000)⟩,
   ⟨areaIndex (1,8,9),true,(821/2500)⟩, ⟨areaIndex (1,8,9),false,(168903/250000)⟩, ⟨areaIndex (1,3,8),true,(12683/40000)⟩,
   ⟨areaIndex (1,2,8),true,(283601/1000000)⟩, ⟨areaIndex (0,5,9),true,(142497/500000)⟩, ⟨areaIndex (0,3,8),false,(628599/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[53, 72, 13, 98, 28, 78, 63],⟨areaIndex (3,7,9),true,(47131/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[52, 71, 17, 96, 32, 85, 83],⟨areaIndex (1,7,9),true,(19973/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[53, 72, 18, 97, 101, 7],⟨areaIndex (2,3,7),true,(123629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[14, 68, 16, 98, 108, 33, 12],⟨areaIndex (1,2,7),true,(61243/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[15, 69, 17, 99, 97, 75, 66],⟨areaIndex (4,5,7),true,(61129/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[49, 74, 29, 13, 92, 83, 9],⟨areaIndex (2,8,9),true,(43209/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[49, 65, 12, 30, 111, 60, 58],⟨areaIndex (0,2,8),false,(36207/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[50, 66, 13, 31, 109, 100, 17],⟨areaIndex (0,5,8),true,(7499/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[50, 66, 6, 89, 16, 75, 71],⟨areaIndex (3,7,8),true,(22893/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[16, 66, 7, 89, 112, 34, 100],⟨areaIndex (0,4,7),true,(47943/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[17, 67, 8, 90, 112, 2, 20],⟨areaIndex (0,5,7),true,(12581/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[11, 80, 86, 25, 110, 62],⟨areaIndex (0,3,8),false,(297809/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(297809/500000)⟩, ⟨areaIndex (0,5,7),true,(12581/100000)⟩, ⟨areaIndex (0,4,7),true,(47943/250000)⟩,
   ⟨areaIndex (3,7,8),true,(22893/200000)⟩, ⟨areaIndex (0,5,8),true,(7499/62500)⟩, ⟨areaIndex (0,2,8),false,(36207/50000)⟩,
   ⟨areaIndex (2,8,9),true,(43209/250000)⟩, ⟨areaIndex (4,5,7),true,(61129/500000)⟩, ⟨areaIndex (1,2,7),true,(61243/500000)⟩,
   ⟨areaIndex (2,3,7),true,(123629/1000000)⟩, ⟨areaIndex (1,7,9),true,(19973/125000)⟩, ⟨areaIndex (3,7,9),true,(47131/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[12, 81, 87, 26, 42, 56],⟨areaIndex (1,3,8),false,(325273/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[15, 30, 86, 10, 118, 117, 115],⟨areaIndex (0,1,7),true,(100501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[15, 9, 87, 90, 14, 52],⟨areaIndex (3,4,7),false,(600057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[54, 74, 9, 90, 62, 60],⟨areaIndex (1,2,8),false,(164751/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[54, 78, 83, 85, 15, 76, 74],⟨areaIndex (7,8,9),true,(123379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[2, 78, 8, 86, 121, 120, 3],⟨areaIndex (0,1,8),true,(109343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[54, 1, 77, 79, 111, 7, 28],⟨areaIndex (0,5,8),true,(64219/500000)⟩⟩, .regular ⟨.polynomial 0,[32, 80],⟨areaIndex (0,3,4),true,(69873/100000)⟩⟩,
   .regular ⟨.polynomial 35,[33, 81],⟨areaIndex (0,4,9),true,(69873/100000)⟩⟩, .regular ⟨.polynomial 36,[72, 116, 11],⟨areaIndex (3,4,7),false,(564069/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[117, 35, 13],⟨areaIndex (0,3,8),true,(61269/200000)⟩⟩, .regular ⟨.polynomial 38,[12, 41, 81],⟨areaIndex (0,5,9),true,(79451/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(79451/250000)⟩, ⟨areaIndex (0,3,8),true,(61269/200000)⟩, ⟨areaIndex (3,4,7),false,(564069/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(69873/100000)⟩, ⟨areaIndex (0,3,4),true,(69873/100000)⟩, ⟨areaIndex (0,5,8),true,(64219/500000)⟩,
   ⟨areaIndex (0,1,8),true,(109343/1000000)⟩, ⟨areaIndex (7,8,9),true,(123379/1000000)⟩, ⟨areaIndex (1,2,8),false,(164751/250000)⟩,
   ⟨areaIndex (3,4,7),false,(600057/1000000)⟩, ⟨areaIndex (0,1,7),true,(100501/1000000)⟩, ⟨areaIndex (1,3,8),false,(325273/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[20, 46, 100],⟨areaIndex (1,2,4),true,(351701/1000000)⟩⟩, .regular ⟨.polynomial 40,[21, 105, 97],⟨areaIndex (1,2,8),true,(154243/500000)⟩⟩,
   .regular ⟨.polynomial 41,[106, 24, 9],⟨areaIndex (1,8,9),true,(376163/1000000)⟩⟩, .regular ⟨.polynomial 42,[103, 100, 22],⟨areaIndex (2,4,5),true,(154129/500000)⟩⟩,
   .regular ⟨.polynomial 43,[103, 22, 87],⟨areaIndex (2,4,9),true,(89709/250000)⟩⟩, .regular ⟨.polynomial 44,[98, 20, 90],⟨areaIndex (3,4,7),true,(60093/200000)⟩⟩,
   .regular ⟨.polynomial 45,[91, 89, 13],⟨areaIndex (4,7,9),true,(309379/1000000)⟩⟩, .regular ⟨.polynomial 5,[6, 115, 118, 117, 74],⟨areaIndex (1,2,3),true,(108743/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[131, 2, 127, 37, 83],⟨areaIndex (2,3,7),true,(65171/500000)⟩⟩, .regular ⟨.polynomial 7,[132, 101, 13, 111, 33],⟨areaIndex (0,3,9),true,(12437/100000)⟩⟩,
   .regular ⟨.polynomial 47,[2, 102, 120, 112, 34],⟨areaIndex (1,3,9),true,(103543/1000000)⟩⟩, .regular ⟨.polynomial 48,[15, 96, 25, 104, 13],⟨areaIndex (0,4,8),true,(7341/50000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(7341/50000)⟩, ⟨areaIndex (1,3,9),true,(103543/1000000)⟩, ⟨areaIndex (0,3,9),true,(12437/100000)⟩,
   ⟨areaIndex (2,3,7),true,(65171/500000)⟩, ⟨areaIndex (1,2,3),true,(108743/1000000)⟩, ⟨areaIndex (4,7,9),true,(309379/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(60093/200000)⟩, ⟨areaIndex (2,4,9),true,(89709/250000)⟩, ⟨areaIndex (2,4,5),true,(154129/500000)⟩,
   ⟨areaIndex (1,8,9),true,(376163/1000000)⟩, ⟨areaIndex (1,2,8),true,(154243/500000)⟩, ⟨areaIndex (1,2,4),true,(351701/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 49,[122, 97, 58, 105, 14],⟨areaIndex (1,4,8),true,(1711/12500)⟩⟩, .regular ⟨.polynomial 13,[98, 141, 117, 17, 0, 132, 25],⟨areaIndex (1,4,7),true,(77037/500000)⟩⟩,
   .regular ⟨.polynomial 50,[106, 24, 120, 133, 3, 28, 82],⟨areaIndex (0,7,9),true,(13103/125000)⟩⟩, .regular ⟨.polynomial 51,[132, 37, 42, 25, 15, 1, 88],⟨areaIndex (1,5,7),true,(105193/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[139, 120, 7, 22, 135, 14, 27],⟨areaIndex (0,2,7),true,(103959/1000000)⟩⟩, .regular ⟨.polynomial 20,[145, 10, 136, 123, 27, 109, 90],⟨areaIndex (1,3,7),true,(27417/200000)⟩⟩,
   .regular ⟨.polynomial 53,[141, 11, 137, 13, 1, 110, 91],⟨areaIndex (2,3,7),true,(142219/1000000)⟩⟩, .regular ⟨.polynomial 21,[142, 102, 20, 14, 55, 111, 92],⟨areaIndex (2,3,8),true,(183051/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[112, 25, 23, 111, 10, 106, 95],⟨areaIndex (5,8,9),true,(104251/1000000)⟩⟩, .regular ⟨.polynomial 22,[149, 106, 25, 125, 148, 36, 89],⟨areaIndex (0,7,8),true,(101909/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[141, 0, 37],⟨areaIndex (0,3,8),true,(154687/500000)⟩⟩, .regular ⟨.polynomial 25,[36, 8, 105],⟨areaIndex (0,5,9),true,(161817/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(161817/500000)⟩, ⟨areaIndex (0,3,8),true,(154687/500000)⟩, ⟨areaIndex (0,7,8),true,(101909/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(104251/1000000)⟩, ⟨areaIndex (2,3,8),true,(183051/1000000)⟩, ⟨areaIndex (2,3,7),true,(142219/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(27417/200000)⟩, ⟨areaIndex (0,2,7),true,(103959/1000000)⟩, ⟨areaIndex (1,5,7),true,(105193/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(13103/125000)⟩, ⟨areaIndex (1,4,7),true,(77037/500000)⟩, ⟨areaIndex (1,4,8),true,(1711/12500)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 27,[6, 128, 39],⟨areaIndex (1,3,8),true,(6891/20000)⟩⟩, .regular ⟨.polynomial 28,[12, 92, 108],⟨areaIndex (1,8,9),false,(26577/40000)⟩⟩,
   .regular ⟨.polynomial 32,[112, 109, 5],⟨areaIndex (4,5,9),true,(290251/1000000)⟩⟩, .support 56 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [25, 38] ⟨areaIndex (1,2,3),true,(112313/1000000)⟩,
   .regular ⟨.polynomial 34,[24],⟨areaIndex (2,3,4),false,(345871/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[46, 125, 7, 12, 19, 131, 116],⟨areaIndex (3,7,9),true,(24257/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[105, 24, 44, 149, 85, 19, 136],⟨areaIndex (1,7,9),true,(40781/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,4,9, false⟩,[106, 25, 45, 150, 104, 123],⟨areaIndex (4,7,9),false,(112771/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[44, 47, 10, 151, 161, 4, 30],⟨areaIndex (1,2,7),true,(2599/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[105, 115, 18, 46, 10, 124, 120],⟨areaIndex (3,7,8),true,(115863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[42, 130, 138, 1, 85, 30, 120],⟨areaIndex (4,5,7),true,(62943/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[103, 128, 22, 10, 146, 137, 30],⟨areaIndex (2,8,9),true,(97709/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(97709/500000)⟩, ⟨areaIndex (4,5,7),true,(62943/500000)⟩, ⟨areaIndex (3,7,8),true,(115863/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(2599/20000)⟩, ⟨areaIndex (4,7,9),false,(112771/200000)⟩, ⟨areaIndex (1,7,9),true,(40781/250000)⟩,
   ⟨areaIndex (3,7,9),true,(24257/250000)⟩, ⟨areaIndex (2,3,4),false,(345871/500000)⟩, ⟨areaIndex (1,2,3),true,(112313/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(290251/1000000)⟩, ⟨areaIndex (1,8,9),false,(26577/40000)⟩, ⟨areaIndex (1,3,8),true,(6891/20000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[47, 2, 140, 18, 163, 40, 24],⟨areaIndex (0,4,7),true,(199139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[104, 120, 34, 24, 166, 115, 113],⟨areaIndex (0,2,8),false,(360981/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[104, 120, 7, 22, 13, 129, 125],⟨areaIndex (3,7,8),true,(117097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[13, 46, 8, 143, 165, 44, 15],⟨areaIndex (0,5,7),true,(66991/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[11, 133, 139, 20, 163, 115],⟨areaIndex (0,3,8),false,(146227/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[12, 134, 140, 21, 13, 109],⟨areaIndex (1,3,8),false,(638739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[104, 128, 133, 135, 12, 35, 124],⟨areaIndex (7,8,9),true,(128757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[45, 128, 4, 136, 171, 170, 53],⟨areaIndex (0,1,8),true,(109931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[12, 1, 127, 129, 161, 4, 20],⟨areaIndex (0,5,8),true,(137799/1000000)⟩⟩, .regular ⟨.polynomial 0,[23, 130],⟨areaIndex (0,3,4),true,(701759/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[24, 131],⟨areaIndex (0,4,9),true,(701759/1000000)⟩⟩, .regular ⟨.polynomial 36,[122, 166, 10],⟨areaIndex (3,4,7),false,(278351/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(278351/500000)⟩, ⟨areaIndex (0,4,9),true,(701759/1000000)⟩, ⟨areaIndex (0,3,4),true,(701759/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(137799/1000000)⟩, ⟨areaIndex (0,1,8),true,(109931/1000000)⟩, ⟨areaIndex (7,8,9),true,(128757/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(638739/1000000)⟩, ⟨areaIndex (0,3,8),false,(146227/250000)⟩, ⟨areaIndex (0,5,7),true,(66991/500000)⟩,
   ⟨areaIndex (3,7,8),true,(117097/1000000)⟩, ⟨areaIndex (0,2,8),false,(360981/500000)⟩, ⟨areaIndex (0,4,7),true,(199139/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 38,[8, 33, 130],⟨areaIndex (0,5,9),true,(165903/500000)⟩⟩, .regular ⟨.polynomial 39,[16, 35, 149],⟨areaIndex (1,2,4),true,(5891/15625)⟩⟩,
   .regular ⟨.polynomial 40,[17, 154, 146],⟨areaIndex (1,2,8),true,(6319/20000)⟩⟩, .regular ⟨.polynomial 57,[33, 155, 12],⟨areaIndex (1,3,8),true,(173591/500000)⟩⟩,
   .regular ⟨.polynomial 41,[156, 21, 9],⟨areaIndex (1,8,9),true,(384881/1000000)⟩⟩, .regular ⟨.polynomial 42,[153, 150, 18],⟨areaIndex (2,4,5),true,(155943/500000)⟩⟩,
   .regular ⟨.polynomial 43,[153, 18, 137],⟨areaIndex (2,4,9),true,(190709/500000)⟩⟩, .regular ⟨.polynomial 44,[148, 16, 140],⟨areaIndex (3,4,7),true,(303097/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[141, 139, 13],⟨areaIndex (4,7,9),true,(314757/1000000)⟩⟩, .regular ⟨.polynomial 5,[7, 46, 168, 167, 124],⟨areaIndex (1,2,3),true,(57911/500000)⟩⟩,
   .regular ⟨.polynomial 7,[181, 150, 12, 160, 29],⟨areaIndex (0,3,9),true,(65019/500000)⟩⟩, .regular ⟨.polynomial 47,[1, 151, 169, 161, 30],⟨areaIndex (1,3,9),true,(871/8000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(871/8000)⟩, ⟨areaIndex (0,3,9),true,(65019/500000)⟩, ⟨areaIndex (1,2,3),true,(57911/500000)⟩,
   ⟨areaIndex (4,7,9),true,(314757/1000000)⟩, ⟨areaIndex (3,4,7),true,(303097/1000000)⟩, ⟨areaIndex (2,4,9),true,(190709/500000)⟩,
   ⟨areaIndex (2,4,5),true,(155943/500000)⟩, ⟨areaIndex (1,8,9),true,(384881/1000000)⟩, ⟨areaIndex (1,3,8),true,(173591/500000)⟩,
   ⟨areaIndex (1,2,8),true,(6319/20000)⟩, ⟨areaIndex (1,2,4),true,(5891/15625)⟩, ⟨areaIndex (0,5,9),true,(165903/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 48,[14, 145, 23, 153, 12],⟨areaIndex (0,4,8),true,(150499/1000000)⟩⟩, .regular ⟨.polynomial 58,[11, 154, 171, 160, 32],⟨areaIndex (1,4,8),true,(143991/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[147, 190, 166, 16, 0, 181, 21],⟨areaIndex (1,4,7),true,(158507/1000000)⟩⟩, .regular ⟨.polynomial 50,[155, 73, 169, 182, 3, 26, 131],⟨areaIndex (0,7,9),true,(6679/62500)⟩⟩,
   .regular ⟨.polynomial 51,[181, 33, 37, 74, 15, 1, 137],⟨areaIndex (1,5,7),true,(22027/200000)⟩⟩, .regular ⟨.polynomial 52,[188, 169, 46, 21, 184, 14, 23],⟨areaIndex (0,2,7),true,(27283/250000)⟩⟩,
   .regular ⟨.polynomial 59,[16, 153, 11, 14, 177, 159, 133],⟨areaIndex (2,3,8),true,(3939/20000)⟩⟩, .regular ⟨.polynomial 20,[195, 10, 186, 173, 77, 159, 140],⟨areaIndex (1,3,7),true,(138009/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[160, 23, 21, 159, 9, 154, 143],⟨areaIndex (5,8,9),true,(10623/100000)⟩⟩, .regular ⟨.polynomial 22,[197, 154, 23, 173, 196, 30, 137],⟨areaIndex (0,7,8),true,(20507/200000)⟩⟩,
   .regular ⟨.polynomial 25,[30, 6, 152],⟨areaIndex (0,5,9),true,(166923/500000)⟩⟩, .regular ⟨.polynomial 27,[3, 175, 32],⟨areaIndex (1,3,8),true,(174053/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(174053/500000)⟩, ⟨areaIndex (0,5,9),true,(166923/500000)⟩, ⟨areaIndex (0,7,8),true,(20507/200000)⟩,
   ⟨areaIndex (5,8,9),true,(10623/100000)⟩, ⟨areaIndex (1,3,7),true,(138009/1000000)⟩, ⟨areaIndex (2,3,8),true,(3939/20000)⟩,
   ⟨areaIndex (0,2,7),true,(27283/250000)⟩, ⟨areaIndex (1,5,7),true,(22027/200000)⟩, ⟨areaIndex (0,7,9),true,(6679/62500)⟩,
   ⟨areaIndex (1,4,7),true,(158507/1000000)⟩, ⟨areaIndex (1,4,8),true,(143991/1000000)⟩, ⟨areaIndex (0,4,8),true,(150499/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 28,[10, 139, 155],⟨areaIndex (1,8,9),false,(328657/500000)⟩⟩, .regular ⟨.polynomial 32,[159, 156, 4],⟨areaIndex (4,5,9),true,(29223/100000)⟩⟩,
   .support 56 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [23, 32] ⟨areaIndex (1,2,3),true,(118677/1000000)⟩, .regular ⟨.polynomial 34,[21],⟨areaIndex (2,3,4),false,(344057/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[38, 172, 6, 10, 17, 178, 163],⟨areaIndex (3,7,9),true,(97771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,9, false⟩,[152, 21, 40, 196, 18, 30],⟨areaIndex (0,7,9),true,(1678/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[153, 22, 41, 197, 133, 18, 184],⟨areaIndex (1,7,9),true,(82221/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,4,9, false⟩,[154, 23, 42, 198, 152, 171],⟨areaIndex (4,7,9),false,(55541/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[39, 41, 10, 199, 209, 5, 29],⟨areaIndex (1,2,7),true,(2659/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[89, 177, 185, 0, 132, 27, 167],⟨areaIndex (4,5,7),true,(63199/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[150, 175, 20, 10, 193, 184, 27],⟨areaIndex (2,8,9),true,(41053/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[41, 44, 187, 15, 210, 37, 22],⟨areaIndex (0,4,7),true,(101081/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(101081/500000)⟩, ⟨areaIndex (2,8,9),true,(41053/200000)⟩, ⟨areaIndex (4,5,7),true,(63199/500000)⟩,
   ⟨areaIndex (1,2,7),true,(2659/20000)⟩, ⟨areaIndex (4,7,9),false,(55541/100000)⟩, ⟨areaIndex (1,7,9),true,(82221/500000)⟩,
   ⟨areaIndex (0,7,9),true,(1678/15625)⟩, ⟨areaIndex (3,7,9),true,(97771/1000000)⟩, ⟨areaIndex (2,3,4),false,(344057/500000)⟩,
   ⟨areaIndex (1,2,3),true,(118677/1000000)⟩, ⟨areaIndex (4,5,9),true,(29223/100000)⟩, ⟨areaIndex (1,8,9),false,(328657/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[151, 167, 31, 22, 213, 162, 160],⟨areaIndex (0,2,8),false,(720577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[151, 167, 6, 20, 13, 176, 172],⟨areaIndex (3,7,8),true,(117437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[13, 43, 7, 190, 212, 41, 15],⟨areaIndex (0,5,7),true,(138283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[11, 180, 186, 20, 210, 162],⟨areaIndex (0,3,8),false,(145879/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[12, 181, 187, 21, 13, 156],⟨areaIndex (1,3,8),false,(159133/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[13, 182, 188, 22, 13],⟨areaIndex (2,3,8),false,(251057/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[152, 176, 181, 183, 13, 33, 172],⟨areaIndex (7,8,9),true,(519/4000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[11, 0, 174, 176, 208, 4, 20],⟨areaIndex (0,5,8),true,(14091/100000)⟩⟩,
   .regular ⟨.polynomial 0,[22, 177],⟨areaIndex (0,3,4),true,(140477/200000)⟩⟩, .regular ⟨.polynomial 35,[23, 178],⟨areaIndex (0,4,9),true,(140477/200000)⟩⟩,
   .regular ⟨.polynomial 36,[169, 213, 10],⟨areaIndex (3,4,7),false,(553679/1000000)⟩⟩, .regular ⟨.polynomial 38,[8, 17, 177],⟨areaIndex (0,5,9),true,(13547/40000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(13547/40000)⟩, ⟨areaIndex (3,4,7),false,(553679/1000000)⟩, ⟨areaIndex (0,4,9),true,(140477/200000)⟩,
   ⟨areaIndex (0,3,4),true,(140477/200000)⟩, ⟨areaIndex (0,5,8),true,(14091/100000)⟩, ⟨areaIndex (7,8,9),true,(519/4000)⟩,
   ⟨areaIndex (2,3,8),false,(251057/500000)⟩, ⟨areaIndex (1,3,8),false,(159133/250000)⟩, ⟨areaIndex (0,3,8),false,(145879/250000)⟩,
   ⟨areaIndex (0,5,7),true,(138283/1000000)⟩, ⟨areaIndex (3,7,8),true,(117437/1000000)⟩, ⟨areaIndex (0,2,8),false,(720577/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 39,[15, 33, 196],⟨areaIndex (1,2,4),true,(384457/1000000)⟩⟩, .regular ⟨.polynomial 40,[16, 201, 193],⟨areaIndex (1,2,8),true,(6379/20000)⟩⟩,
   .regular ⟨.polynomial 57,[30, 202, 12],⟨areaIndex (1,3,8),true,(174223/500000)⟩⟩, .regular ⟨.polynomial 41,[203, 20, 8],⟨areaIndex (1,8,9),true,(48399/125000)⟩⟩,
   .regular ⟨.polynomial 42,[200, 197, 18],⟨areaIndex (2,4,5),true,(156199/500000)⟩⟩, .regular ⟨.polynomial 43,[200, 18, 184],⟨areaIndex (2,4,9),true,(78253/200000)⟩⟩,
   .regular ⟨.polynomial 44,[195, 16, 187],⟨areaIndex (3,4,7),true,(303437/1000000)⟩⟩, .regular ⟨.polynomial 45,[188, 186, 12],⟨areaIndex (4,7,9),true,(1263/4000)⟩⟩,
   .regular ⟨.polynomial 60,[223, 10, 45, 20, 179],⟨areaIndex (0,7,9),true,(26981/250000)⟩⟩, .regular ⟨.polynomial 5,[8, 45, 216, 215, 172],⟨areaIndex (1,2,3),true,(59487/500000)⟩⟩,
   .regular ⟨.polynomial 7,[229, 198, 13, 208, 30],⟨areaIndex (0,3,9),true,(16351/125000)⟩⟩, .regular ⟨.polynomial 47,[1, 199, 217, 209, 31],⟨areaIndex (1,3,9),true,(879/8000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(879/8000)⟩, ⟨areaIndex (0,3,9),true,(16351/125000)⟩, ⟨areaIndex (1,2,3),true,(59487/500000)⟩,
   ⟨areaIndex (0,7,9),true,(26981/250000)⟩, ⟨areaIndex (4,7,9),true,(1263/4000)⟩, ⟨areaIndex (3,4,7),true,(303437/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(78253/200000)⟩, ⟨areaIndex (2,4,5),true,(156199/500000)⟩, ⟨areaIndex (1,8,9),true,(48399/125000)⟩,
   ⟨areaIndex (1,3,8),true,(174223/500000)⟩, ⟨areaIndex (1,2,8),true,(6379/20000)⟩, ⟨areaIndex (1,2,4),true,(384457/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 61,[211, 195, 210, 199, 18],⟨areaIndex (3,5,9),true,(94841/1000000)⟩⟩, .regular ⟨.polynomial 48,[16, 194, 25, 202, 14],⟨areaIndex (0,4,8),true,(75967/500000)⟩⟩,
   .regular ⟨.polynomial 58,[13, 203, 220, 209, 34],⟨areaIndex (1,4,8),true,(29151/200000)⟩⟩, .regular ⟨.polynomial 13,[196, 239, 215, 18, 0, 230, 23],⟨areaIndex (1,4,7),true,(159267/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[15, 7, 10, 122, 223, 28, 179],⟨areaIndex (0,2,7),true,(27847/250000)⟩⟩, .regular ⟨.polynomial 51,[230, 34, 39, 123, 17, 1, 186],⟨areaIndex (1,5,7),true,(11203/100000)⟩⟩,
   .regular ⟨.polynomial 63,[205, 12, 201, 13, 5, 213, 38],⟨areaIndex (5,8,9),true,(107919/1000000)⟩⟩, .regular ⟨.polynomial 59,[18, 202, 13, 16, 226, 208, 182],⟨areaIndex (2,3,8),true,(202099/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[244, 12, 235, 222, 126, 208, 189],⟨areaIndex (1,3,7),true,(138179/1000000)⟩⟩, .regular ⟨.polynomial 22,[245, 202, 24, 221, 244, 31, 185],⟨areaIndex (0,7,8),true,(1283/12500)⟩⟩,
   .regular ⟨.polynomial 25,[31, 13, 200],⟨areaIndex (0,5,9),true,(339207/1000000)⟩⟩, .regular ⟨.polynomial 27,[2, 223, 33],⟨areaIndex (1,3,8),true,(43577/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(43577/125000)⟩, ⟨areaIndex (0,5,9),true,(339207/1000000)⟩, ⟨areaIndex (0,7,8),true,(1283/12500)⟩,
   ⟨areaIndex (1,3,7),true,(138179/1000000)⟩, ⟨areaIndex (2,3,8),true,(202099/1000000)⟩, ⟨areaIndex (5,8,9),true,(107919/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(11203/100000)⟩, ⟨areaIndex (0,2,7),true,(27847/250000)⟩, ⟨areaIndex (1,4,7),true,(159267/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(29151/200000)⟩, ⟨areaIndex (0,4,8),true,(75967/500000)⟩, ⟨areaIndex (3,5,9),true,(94841/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 28,[9, 187, 203],⟨areaIndex (1,8,9),false,(13111/20000)⟩⟩, .regular ⟨.polynomial 32,[207, 204, 6],⟨areaIndex (4,5,9),true,(293919/1000000)⟩⟩,
   .support 56 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [24, 33] ⟨areaIndex (1,2,3),true,(30123/250000)⟩, .regular ⟨.polynomial 34,[22],⟨areaIndex (2,3,4),false,(343801/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[39, 220, 6, 11, 17, 226, 211],⟨areaIndex (3,7,9),true,(97879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,9, false⟩,[200, 22, 41, 244, 18, 31],⟨areaIndex (0,7,9),true,(108107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[201, 23, 42, 245, 181, 18, 232],⟨areaIndex (1,7,9),true,(82363/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,4,9, false⟩,[202, 24, 43, 246, 200, 219],⟨areaIndex (4,7,9),false,(68993/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[40, 42, 10, 247, 257, 5, 30],⟨areaIndex (1,2,7),true,(133847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[137, 225, 233, 0, 180, 28, 215],⟨areaIndex (4,5,7),true,(12647/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[198, 223, 19, 10, 241, 232, 28],⟨areaIndex (2,8,9),true,(209269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[42, 45, 235, 14, 258, 38, 21],⟨areaIndex (0,4,7),true,(202911/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(202911/1000000)⟩, ⟨areaIndex (2,8,9),true,(209269/1000000)⟩, ⟨areaIndex (4,5,7),true,(12647/100000)⟩,
   ⟨areaIndex (1,2,7),true,(133847/1000000)⟩, ⟨areaIndex (4,7,9),false,(68993/125000)⟩, ⟨areaIndex (1,7,9),true,(82363/500000)⟩,
   ⟨areaIndex (0,7,9),true,(108107/1000000)⟩, ⟨areaIndex (3,7,9),true,(97879/1000000)⟩, ⟨areaIndex (2,3,4),false,(343801/500000)⟩,
   ⟨areaIndex (1,2,3),true,(30123/250000)⟩, ⟨areaIndex (4,5,9),true,(293919/1000000)⟩, ⟨areaIndex (1,8,9),false,(13111/20000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[199, 215, 32, 21, 261, 210, 208],⟨areaIndex (0,2,8),false,(720233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[199, 215, 6, 19, 13, 224, 220],⟨areaIndex (3,7,8),true,(58743/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[13, 43, 7, 238, 260, 42, 15],⟨areaIndex (0,5,7),true,(139967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[11, 228, 234, 19, 258, 210],⟨areaIndex (0,3,8),false,(583319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[12, 229, 235, 20, 13, 204],⟨areaIndex (1,3,8),false,(318047/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[13, 230, 236, 21, 13],⟨areaIndex (2,3,8),false,(250801/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[200, 224, 229, 231, 13, 34, 220],⟨areaIndex (7,8,9),true,(16241/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[11, 0, 222, 224, 256, 4, 20],⟨areaIndex (0,5,8),true,(71199/500000)⟩⟩,
   .regular ⟨.polynomial 0,[22, 225],⟨areaIndex (0,3,4),true,(70249/100000)⟩⟩, .regular ⟨.polynomial 35,[23, 226],⟨areaIndex (0,4,9),true,(70249/100000)⟩⟩,
   .regular ⟨.polynomial 38,[7, 16, 224],⟨areaIndex (0,5,9),true,(170537/500000)⟩⟩, .regular ⟨.polynomial 39,[14, 31, 243],⟨areaIndex (1,2,4),true,(193057/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(193057/500000)⟩, ⟨areaIndex (0,5,9),true,(170537/500000)⟩, ⟨areaIndex (0,4,9),true,(70249/100000)⟩,
   ⟨areaIndex (0,3,4),true,(70249/100000)⟩, ⟨areaIndex (0,5,8),true,(71199/500000)⟩, ⟨areaIndex (7,8,9),true,(16241/125000)⟩,
   ⟨areaIndex (2,3,8),false,(250801/500000)⟩, ⟨areaIndex (1,3,8),false,(318047/500000)⟩, ⟨areaIndex (0,3,8),false,(583319/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(139967/1000000)⟩, ⟨areaIndex (3,7,8),true,(58743/500000)⟩, ⟨areaIndex (0,2,8),false,(720233/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 40,[15, 248, 240],⟨areaIndex (1,2,8),true,(319847/1000000)⟩⟩, .regular ⟨.polynomial 57,[28, 249, 11],⟨areaIndex (1,3,8),true,(69733/200000)⟩⟩,
   .regular ⟨.polynomial 41,[250, 19, 7],⟨areaIndex (1,8,9),true,(193827/500000)⟩⟩, .regular ⟨.polynomial 42,[247, 244, 17],⟨areaIndex (2,4,5),true,(31247/100000)⟩⟩,
   .regular ⟨.polynomial 43,[247, 17, 231],⟨areaIndex (2,4,9),true,(395269/1000000)⟩⟩, .regular ⟨.polynomial 44,[242, 15, 234],⟨areaIndex (3,4,7),true,(151743/500000)⟩⟩,
   .regular ⟨.polynomial 45,[235, 233, 11],⟨areaIndex (4,7,9),true,(39491/125000)⟩⟩, .regular ⟨.polynomial 60,[270, 9, 44, 19, 226],⟨areaIndex (0,7,9),true,(54117/500000)⟩⟩,
   .regular ⟨.polynomial 7,[275, 244, 11, 254, 28],⟨areaIndex (0,3,9),true,(3273/25000)⟩⟩, .regular ⟨.polynomial 47,[30, 245, 263, 255, 29],⟨areaIndex (1,3,9),true,(55081/500000)⟩⟩,
   .regular ⟨.polynomial 61,[257, 241, 256, 245, 16],⟨areaIndex (3,5,9),true,(47469/500000)⟩⟩, .regular ⟨.polynomial 10,[23, 238, 13, 240, 27],⟨areaIndex (0,4,8),true,(30511/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(30511/200000)⟩, ⟨areaIndex (3,5,9),true,(47469/500000)⟩, ⟨areaIndex (1,3,9),true,(55081/500000)⟩,
   ⟨areaIndex (0,3,9),true,(3273/25000)⟩, ⟨areaIndex (0,7,9),true,(54117/500000)⟩, ⟨areaIndex (4,7,9),true,(39491/125000)⟩,
   ⟨areaIndex (3,4,7),true,(151743/500000)⟩, ⟨areaIndex (2,4,9),true,(395269/1000000)⟩, ⟨areaIndex (2,4,5),true,(31247/100000)⟩,
   ⟨areaIndex (1,8,9),true,(193827/500000)⟩, ⟨areaIndex (1,3,8),true,(69733/200000)⟩, ⟨areaIndex (1,2,8),true,(319847/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 58,[12, 249, 266, 255, 32],⟨areaIndex (1,4,8),true,(18261/125000)⟩⟩, .regular ⟨.polynomial 13,[242, 285, 261, 16, 0, 276, 21],⟨areaIndex (1,4,7),true,(15939/100000)⟩⟩,
   .regular ⟨.polynomial 62,[14, 6, 9, 168, 269, 26, 225],⟨areaIndex (0,2,7),true,(449/4000)⟩⟩, .regular ⟨.polynomial 51,[276, 32, 37, 169, 16, 1, 232],⟨areaIndex (1,5,7),true,(22547/200000)⟩⟩,
   .regular ⟨.polynomial 63,[251, 11, 247, 12, 5, 259, 36],⟨areaIndex (5,8,9),true,(27141/250000)⟩⟩, .regular ⟨.polynomial 59,[17, 248, 12, 15, 272, 254, 228],⟨areaIndex (2,3,8),true,(25491/125000)⟩⟩,
   .regular ⟨.polynomial 20,[290, 11, 281, 268, 172, 254, 235],⟨areaIndex (1,3,7),true,(13821/100000)⟩⟩, .regular ⟨.polynomial 22,[291, 248, 22, 267, 290, 29, 231],⟨areaIndex (0,7,8),true,(102657/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[29, 12, 246],⟨areaIndex (0,5,9),true,(341201/1000000)⟩⟩, .regular ⟨.polynomial 27,[2, 269, 31],⟨areaIndex (1,3,8),true,(43587/125000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 233, 249],⟨areaIndex (1,8,9),false,(655217/1000000)⟩⟩, .regular ⟨.polynomial 32,[253, 250, 6],⟨areaIndex (4,5,9),true,(73641/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(73641/250000)⟩, ⟨areaIndex (1,8,9),false,(655217/1000000)⟩, ⟨areaIndex (1,3,8),true,(43587/125000)⟩,
   ⟨areaIndex (0,5,9),true,(341201/1000000)⟩, ⟨areaIndex (0,7,8),true,(102657/1000000)⟩, ⟨areaIndex (1,3,7),true,(13821/100000)⟩,
   ⟨areaIndex (2,3,8),true,(25491/125000)⟩, ⟨areaIndex (5,8,9),true,(27141/250000)⟩, ⟨areaIndex (1,5,7),true,(22547/200000)⟩,
   ⟨areaIndex (0,2,7),true,(449/4000)⟩, ⟨areaIndex (1,4,7),true,(15939/100000)⟩, ⟨areaIndex (1,4,8),true,(18261/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.support 56 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [23, 31] ⟨areaIndex (1,2,3),true,(15121/125000)⟩, .regular ⟨.polynomial 34,[21],⟨areaIndex (2,3,4),false,(68753/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[37, 266, 6, 11, 17, 272, 257],⟨areaIndex (3,7,9),true,(12237/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,9, false⟩,[246, 21, 39, 290, 18, 29],⟨areaIndex (0,7,9),true,(108261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[247, 22, 40, 291, 227, 18, 278],⟨areaIndex (1,7,9),true,(164807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,4,9, false⟩,[248, 23, 41, 292, 246, 265],⟨areaIndex (4,7,9),false,(110217/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[38, 40, 10, 293, 303, 5, 29],⟨areaIndex (1,2,7),true,(16761/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[183, 271, 279, 0, 226, 27, 261],⟨areaIndex (4,5,7),true,(1581/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[244, 269, 19, 10, 287, 278, 27],⟨areaIndex (2,8,9),true,(26357/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[40, 43, 281, 14, 304, 36, 21],⟨areaIndex (0,4,7),true,(203131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[245, 261, 31, 21, 307, 256, 254],⟨areaIndex (0,2,8),false,(720169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[245, 261, 6, 19, 13, 270, 266],⟨areaIndex (3,7,8),true,(58747/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(58747/500000)⟩, ⟨areaIndex (0,2,8),false,(720169/1000000)⟩, ⟨areaIndex (0,4,7),true,(203131/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(26357/125000)⟩, ⟨areaIndex (4,5,7),true,(1581/12500)⟩, ⟨areaIndex (1,2,7),true,(16761/125000)⟩,
   ⟨areaIndex (4,7,9),false,(110217/200000)⟩, ⟨areaIndex (1,7,9),true,(164807/1000000)⟩, ⟨areaIndex (0,7,9),true,(108261/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(12237/125000)⟩, ⟨areaIndex (2,3,4),false,(68753/100000)⟩, ⟨areaIndex (1,2,3),true,(15121/125000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[13, 41, 7, 284, 306, 40, 15],⟨areaIndex (0,5,7),true,(70327/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[11, 274, 280, 19, 304, 256],⟨areaIndex (0,3,8),false,(583291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[12, 275, 281, 20, 13, 250],⟨areaIndex (1,3,8),false,(636003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[245, 269, 274, 276, 12, 32, 265],⟨areaIndex (7,8,9),true,(3249/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[10, 0, 267, 269, 301, 3, 19],⟨areaIndex (0,5,8),true,(142927/1000000)⟩⟩, .regular ⟨.polynomial 0,[21, 270],⟨areaIndex (0,3,4),true,(702507/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[22, 271],⟨areaIndex (0,4,9),true,(702507/1000000)⟩⟩, .regular ⟨.polynomial 38,[6, 15, 269],⟨areaIndex (0,5,9),true,(68383/200000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 30, 288],⟨areaIndex (1,2,4),true,(193239/500000)⟩⟩, .regular ⟨.polynomial 40,[14, 293, 285],⟨areaIndex (1,2,8),true,(40011/125000)⟩⟩,
   .regular ⟨.polynomial 57,[27, 294, 10],⟨areaIndex (1,3,8),true,(10897/31250)⟩⟩, .regular ⟨.polynomial 41,[295, 18, 7],⟨areaIndex (1,8,9),true,(387767/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(387767/1000000)⟩, ⟨areaIndex (1,3,8),true,(10897/31250)⟩, ⟨areaIndex (1,2,8),true,(40011/125000)⟩,
   ⟨areaIndex (1,2,4),true,(193239/500000)⟩, ⟨areaIndex (0,5,9),true,(68383/200000)⟩, ⟨areaIndex (0,4,9),true,(702507/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(702507/1000000)⟩, ⟨areaIndex (0,5,8),true,(142927/1000000)⟩, ⟨areaIndex (7,8,9),true,(3249/25000)⟩,
   ⟨areaIndex (1,3,8),false,(636003/1000000)⟩, ⟨areaIndex (0,3,8),false,(583291/1000000)⟩, ⟨areaIndex (0,5,7),true,(70327/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 42,[292, 289, 16],⟨areaIndex (2,4,5),true,(1953/6250)⟩⟩, .regular ⟨.polynomial 43,[292, 16, 276],⟨areaIndex (2,4,9),true,(49607/125000)⟩⟩,
   .regular ⟨.polynomial 44,[287, 14, 279],⟨areaIndex (3,4,7),true,(151747/500000)⟩⟩, .regular ⟨.polynomial 45,[280, 278, 11],⟨areaIndex (4,7,9),true,(7899/25000)⟩⟩,
   .regular ⟨.polynomial 60,[315, 9, 43, 18, 271],⟨areaIndex (0,7,9),true,(108297/1000000)⟩⟩, .regular ⟨.polynomial 7,[320, 289, 11, 299, 27],⟨areaIndex (0,3,9),true,(16367/125000)⟩⟩,
   .regular ⟨.polynomial 47,[29, 290, 308, 300, 28],⟨areaIndex (1,3,9),true,(55119/500000)⟩⟩, .regular ⟨.polynomial 10,[21, 282, 12, 284, 25],⟨areaIndex (0,4,8),true,(152833/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[11, 293, 310, 299, 30],⟨areaIndex (1,4,8),true,(18269/125000)⟩⟩, .regular ⟨.polynomial 13,[286, 329, 305, 15, 0, 320, 19],⟨areaIndex (1,4,7),true,(159411/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[13, 5, 8, 212, 313, 24, 269],⟨areaIndex (0,2,7),true,(112523/1000000)⟩⟩, .regular ⟨.polynomial 51,[320, 30, 35, 213, 15, 1, 276],⟨areaIndex (1,5,7),true,(112977/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(112977/1000000)⟩, ⟨areaIndex (0,2,7),true,(112523/1000000)⟩, ⟨areaIndex (1,4,7),true,(159411/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(18269/125000)⟩, ⟨areaIndex (0,4,8),true,(152833/1000000)⟩, ⟨areaIndex (1,3,9),true,(55119/500000)⟩,
   ⟨areaIndex (0,3,9),true,(16367/125000)⟩, ⟨areaIndex (0,7,9),true,(108297/1000000)⟩, ⟨areaIndex (4,7,9),true,(7899/25000)⟩,
   ⟨areaIndex (3,4,7),true,(151747/500000)⟩, ⟨areaIndex (2,4,9),true,(49607/125000)⟩, ⟨areaIndex (2,4,5),true,(1953/6250)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 59,[15, 291, 10, 13, 315, 297, 271],⟨areaIndex (2,3,8),true,(102301/500000)⟩⟩, .regular ⟨.polynomial 20,[333, 9, 324, 311, 215, 297, 278],⟨areaIndex (1,3,7),true,(27643/200000)⟩⟩,
   .regular ⟨.polynomial 22,[334, 291, 20, 310, 333, 26, 274],⟨areaIndex (0,7,8),true,(5133/50000)⟩⟩, .regular ⟨.polynomial 25,[26, 10, 289],⟨areaIndex (0,5,9),true,(341951/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 312, 28],⟨areaIndex (1,3,8),true,(348709/1000000)⟩⟩, .regular ⟨.polynomial 28,[8, 276, 292],⟨areaIndex (1,8,9),false,(655153/1000000)⟩⟩,
   .support 56 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [20, 27] ⟨areaIndex (1,2,3),true,(1892/15625)⟩, .regular ⟨.polynomial 34,[18],⟨areaIndex (2,3,4),false,(4297/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[33, 308, 5, 9, 14, 314, 299],⟨areaIndex (3,7,9),true,(48949/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[288, 18, 35, 332, 268, 14, 319],⟨areaIndex (1,7,9),true,(164829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,4,9, false⟩,[289, 19, 36, 333, 287, 306],⟨areaIndex (4,7,9),false,(550833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[33, 35, 8, 334, 344, 4, 25],⟨areaIndex (1,2,7),true,(2683/20000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(2683/20000)⟩, ⟨areaIndex (4,7,9),false,(550833/1000000)⟩, ⟨areaIndex (1,7,9),true,(164829/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(48949/500000)⟩, ⟨areaIndex (2,3,4),false,(4297/6250)⟩, ⟨areaIndex (1,2,3),true,(1892/15625)⟩,
   ⟨areaIndex (1,8,9),false,(655153/1000000)⟩, ⟨areaIndex (1,3,8),true,(348709/1000000)⟩, ⟨areaIndex (0,5,9),true,(341951/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(5133/50000)⟩, ⟨areaIndex (1,3,7),true,(27643/200000)⟩, ⟨areaIndex (2,3,8),true,(102301/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[224, 312, 320, 0, 267, 23, 302],⟨areaIndex (4,5,7),true,(126481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[285, 310, 16, 8, 328, 319, 23],⟨areaIndex (2,8,9),true,(5287/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[35, 38, 322, 12, 345, 32, 18],⟨areaIndex (0,4,7),true,(25401/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[286, 302, 27, 18, 348, 297, 295],⟨areaIndex (0,2,8),false,(180039/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[286, 302, 6, 16, 11, 311, 307],⟨areaIndex (3,7,8),true,(23499/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[11, 37, 7, 325, 347, 36, 13],⟨areaIndex (0,5,7),true,(1409/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[10, 315, 321, 17, 345, 297],⟨areaIndex (0,3,8),false,(583287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[11, 316, 322, 18, 12, 291],⟨areaIndex (1,3,8),false,(635983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[12, 317, 323, 19, 12],⟨areaIndex (2,3,8),false,(6269/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[287, 311, 316, 318, 12, 29, 307],⟨areaIndex (7,8,9),true,(25993/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[11, 0, 309, 311, 343, 4, 18],⟨areaIndex (0,5,8),true,(71559/500000)⟩⟩, .regular ⟨.polynomial 0,[20, 312],⟨areaIndex (0,3,4),true,(70251/100000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(70251/100000)⟩, ⟨areaIndex (0,5,8),true,(71559/500000)⟩, ⟨areaIndex (7,8,9),true,(25993/200000)⟩,
   ⟨areaIndex (2,3,8),false,(6269/12500)⟩, ⟨areaIndex (1,3,8),false,(635983/1000000)⟩, ⟨areaIndex (0,3,8),false,(583287/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(1409/10000)⟩, ⟨areaIndex (3,7,8),true,(23499/200000)⟩, ⟨areaIndex (0,2,8),false,(180039/250000)⟩,
   ⟨areaIndex (0,4,7),true,(25401/125000)⟩, ⟨areaIndex (2,8,9),true,(5287/25000)⟩, ⟨areaIndex (4,5,7),true,(126481/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 35,[21, 313],⟨areaIndex (0,4,9),true,(70251/100000)⟩⟩, .regular ⟨.polynomial 37,[348, 22, 8],⟨areaIndex (0,3,8),true,(62631/200000)⟩⟩,
   .regular ⟨.polynomial 39,[14, 28, 330],⟨areaIndex (1,2,4),true,(386561/1000000)⟩⟩, .regular ⟨.polynomial 40,[15, 335, 327],⟨areaIndex (1,2,8),true,(6403/20000)⟩⟩,
   .regular ⟨.polynomial 57,[26, 336, 11],⟨areaIndex (1,3,8),true,(34871/100000)⟩⟩, .regular ⟨.polynomial 42,[333, 330, 16],⟨areaIndex (2,4,5),true,(312481/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[333, 16, 317],⟨areaIndex (2,4,9),true,(9937/25000)⟩⟩, .regular ⟨.polynomial 44,[328, 14, 320],⟨areaIndex (3,4,7),true,(60699/200000)⟩⟩,
   .regular ⟨.polynomial 45,[321, 319, 10],⟨areaIndex (4,7,9),true,(63193/200000)⟩⟩, .regular ⟨.polynomial 60,[356, 8, 39, 18, 312],⟨areaIndex (0,7,9),true,(108313/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[361, 330, 10, 340, 26],⟨areaIndex (0,3,9),true,(65469/500000)⟩⟩, .regular ⟨.polynomial 47,[28, 331, 349, 341, 27],⟨areaIndex (1,3,9),true,(22051/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(22051/200000)⟩, ⟨areaIndex (0,3,9),true,(65469/500000)⟩, ⟨areaIndex (0,7,9),true,(108313/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(63193/200000)⟩, ⟨areaIndex (3,4,7),true,(60699/200000)⟩, ⟨areaIndex (2,4,9),true,(9937/25000)⟩,
   ⟨areaIndex (2,4,5),true,(312481/1000000)⟩, ⟨areaIndex (1,3,8),true,(34871/100000)⟩, ⟨areaIndex (1,2,8),true,(6403/20000)⟩,
   ⟨areaIndex (1,2,4),true,(386561/1000000)⟩, ⟨areaIndex (0,3,8),true,(62631/200000)⟩, ⟨areaIndex (0,4,9),true,(70251/100000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 61,[343, 327, 342, 331, 15],⟨areaIndex (3,5,9),true,(47477/500000)⟩⟩, .regular ⟨.polynomial 10,[22, 324, 12, 326, 26],⟨areaIndex (0,4,8),true,(152917/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[11, 335, 352, 341, 30],⟨areaIndex (1,4,8),true,(73083/500000)⟩⟩, .regular ⟨.polynomial 13,[328, 371, 347, 15, 0, 362, 20],⟨areaIndex (1,4,7),true,(31883/200000)⟩⟩,
   .regular ⟨.polynomial 62,[13, 6, 9, 254, 355, 25, 311],⟨areaIndex (0,2,7),true,(56309/500000)⟩⟩, .regular ⟨.polynomial 59,[14, 332, 10, 12, 356, 338, 312],⟨areaIndex (2,3,8),true,(25607/125000)⟩⟩,
   .regular ⟨.polynomial 20,[374, 9, 365, 352, 256, 338, 319],⟨areaIndex (1,3,7),true,(17277/125000)⟩⟩, .regular ⟨.polynomial 64,[322, 366, 11],⟨areaIndex (0,4,7),false,(226173/500000)⟩⟩,
   .regular ⟨.polynomial 25,[26, 10, 330],⟨areaIndex (0,5,9),true,(342213/1000000)⟩⟩, .regular ⟨.polynomial 27,[2, 353, 28],⟨areaIndex (1,3,8),true,(348711/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 317, 333],⟨areaIndex (1,8,9),false,(655139/1000000)⟩⟩, .support 56 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [19, 27] ⟨areaIndex (1,2,3),true,(121117/1000000)⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(121117/1000000)⟩, ⟨areaIndex (1,8,9),false,(655139/1000000)⟩, ⟨areaIndex (1,3,8),true,(348711/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(342213/1000000)⟩, ⟨areaIndex (0,4,7),false,(226173/500000)⟩, ⟨areaIndex (1,3,7),true,(17277/125000)⟩,
   ⟨areaIndex (2,3,8),true,(25607/125000)⟩, ⟨areaIndex (0,2,7),true,(56309/500000)⟩, ⟨areaIndex (1,4,7),true,(31883/200000)⟩,
   ⟨areaIndex (1,4,8),true,(73083/500000)⟩, ⟨areaIndex (0,4,8),true,(152917/1000000)⟩, ⟨areaIndex (3,5,9),true,(47477/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 34,[18],⟨areaIndex (2,3,4),false,(687519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[33, 349, 46, 8, 14, 355, 340],⟨areaIndex (3,7,9),true,(97899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[329, 18, 35, 373, 309, 14, 360],⟨areaIndex (1,7,9),true,(32967/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,4,9, false⟩,[330, 19, 36, 374, 328, 347],⟨areaIndex (4,7,9),false,(110149/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,4,5, true⟩,[331, 349, 14, 26, 330, 318],⟨areaIndex (4,5,8),false,(355589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[34, 36, 50, 376, 386, 5, 25],⟨areaIndex (1,2,7),true,(26833/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[266, 354, 362, 0, 309, 24, 344],⟨areaIndex (4,5,7),true,(63241/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[327, 352, 16, 9, 370, 361, 24],⟨areaIndex (2,8,9),true,(52931/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[36, 39, 364, 13, 387, 32, 18],⟨areaIndex (0,4,7),true,(20323/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[10, 35, 6, 365, 387, 34, 12],⟨areaIndex (0,5,7),true,(70493/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[9, 355, 361, 16, 10, 330],⟨areaIndex (1,3,8),false,(635979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[325, 349, 354, 356, 9, 26, 345],⟨areaIndex (7,8,9),true,(64983/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(64983/500000)⟩, ⟨areaIndex (1,3,8),false,(635979/1000000)⟩, ⟨areaIndex (0,5,7),true,(70493/500000)⟩,
   ⟨areaIndex (0,4,7),true,(20323/100000)⟩, ⟨areaIndex (2,8,9),true,(52931/250000)⟩, ⟨areaIndex (4,5,7),true,(63241/500000)⟩,
   ⟨areaIndex (1,2,7),true,(26833/200000)⟩, ⟨areaIndex (4,5,8),false,(355589/1000000)⟩, ⟨areaIndex (4,7,9),false,(110149/200000)⟩,
   ⟨areaIndex (1,7,9),true,(32967/200000)⟩, ⟨areaIndex (3,7,9),true,(97899/1000000)⟩, ⟨areaIndex (2,3,4),false,(687519/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(4,7,9), 8,0,4, true⟩,[8, 0, 347, 349, 3, 35],⟨areaIndex (0,4,8),true,(30589/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[9, 1, 348, 350, 382, 3, 16],⟨areaIndex (0,5,8),true,(28637/200000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 22, 366],⟨areaIndex (1,2,4),true,(19329/50000)⟩⟩, .regular ⟨.polynomial 40,[9, 371, 363],⟨areaIndex (1,2,8),true,(64033/200000)⟩⟩,
   .regular ⟨.polynomial 42,[368, 365, 9],⟨areaIndex (2,4,5),true,(156241/500000)⟩⟩, .regular ⟨.polynomial 43,[368, 9, 352],⟨areaIndex (2,4,9),true,(99431/250000)⟩⟩,
   .regular ⟨.polynomial 45,[355, 353, 6],⟨areaIndex (4,7,9),true,(157983/500000)⟩⟩, .regular ⟨.polynomial 60,[390, 42, 32, 10, 346],⟨areaIndex (0,7,9),true,(108317/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[20, 364, 382, 374, 19],⟨areaIndex (1,3,9),true,(5513/50000)⟩⟩, .regular ⟨.polynomial 58,[6, 366, 383, 372, 20],⟨areaIndex (1,4,8),true,(18271/125000)⟩⟩,
   .regular ⟨.polynomial 59,[7, 361, 4, 24, 385, 367, 341],⟨areaIndex (2,3,8),true,(102477/500000)⟩⟩, .regular ⟨.polynomial 25,[13, 3, 357],⟨areaIndex (0,5,9),true,(342303/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(342303/1000000)⟩, ⟨areaIndex (2,3,8),true,(102477/500000)⟩, ⟨areaIndex (1,4,8),true,(18271/125000)⟩,
   ⟨areaIndex (1,3,9),true,(5513/50000)⟩, ⟨areaIndex (0,7,9),true,(108317/1000000)⟩, ⟨areaIndex (4,7,9),true,(157983/500000)⟩,
   ⟨areaIndex (2,4,9),true,(99431/250000)⟩, ⟨areaIndex (2,4,5),true,(156241/500000)⟩, ⟨areaIndex (1,2,8),true,(64033/200000)⟩,
   ⟨areaIndex (1,2,4),true,(19329/50000)⟩, ⟨areaIndex (0,5,8),true,(28637/200000)⟩, ⟨areaIndex (0,4,8),true,(30589/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 65,[32, 343, 5],⟨areaIndex (1,7,9),false,(104731/250000)⟩⟩, .regular ⟨.polynomial 28,[3, 344, 360],⟨areaIndex (1,8,9),false,(655137/1000000)⟩⟩,
   .support 56 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [10, 15] ⟨areaIndex (1,2,3),true,(30281/250000)⟩, .regular ⟨.polynomial 34,[10],⟨areaIndex (2,3,4),false,(343759/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[355, 44, 19, 399, 335, 7, 386],⟨areaIndex (1,7,9),true,(41209/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,4,9, false⟩,[356, 45, 20, 400, 354, 373],⟨areaIndex (4,7,9),false,(550719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[59, 61, 75, 401, 411, 3, 14],⟨areaIndex (1,2,7),true,(134169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,1, true⟩,[356, 12, 11, 22, 363, 362],⟨areaIndex (0,1,7),false,(330111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[352, 377, 10, 34, 395, 386, 14],⟨areaIndex (2,8,9),true,(211819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[22, 64, 389, 38, 412, 57, 20],⟨areaIndex (0,4,7),true,(50809/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,1,3, true⟩,[353, 15, 5, 42, 354, 13],⟨areaIndex (1,3,7),false,(39927/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[9, 23, 6, 391, 413, 21, 11],⟨areaIndex (0,5,7),true,(17627/125000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(17627/125000)⟩, ⟨areaIndex (1,3,7),false,(39927/100000)⟩, ⟨areaIndex (0,4,7),true,(50809/250000)⟩,
   ⟨areaIndex (2,8,9),true,(211819/1000000)⟩, ⟨areaIndex (0,1,7),false,(330111/1000000)⟩, ⟨areaIndex (1,2,7),true,(134169/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(550719/1000000)⟩, ⟨areaIndex (1,7,9),true,(41209/250000)⟩, ⟨areaIndex (2,3,4),false,(343759/500000)⟩,
   ⟨areaIndex (1,2,3),true,(30281/250000)⟩, ⟨areaIndex (1,8,9),false,(655137/1000000)⟩, ⟨areaIndex (1,7,9),false,(104731/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[8, 381, 387, 13, 411, 363],⟨areaIndex (0,3,8),false,(291643/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[9, 382, 388, 14, 10, 357],⟨areaIndex (1,3,8),false,(635977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[10, 383, 389, 15, 23, 400],⟨areaIndex (1,4,8),true,(146169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[11, 384, 390, 16, 11],⟨areaIndex (2,3,8),false,(250759/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,4, true⟩,[10, 28, 375, 377, 6, 63],⟨areaIndex (0,4,8),true,(152953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[11, 29, 376, 378, 410, 5, 17],⟨areaIndex (0,5,8),true,(17901/125000)⟩⟩,
   .regular ⟨.polynomial 39,[11, 50, 394],⟨areaIndex (1,2,4),true,(48323/125000)⟩⟩, .regular ⟨.polynomial 40,[12, 399, 391],⟨areaIndex (1,2,8),true,(320169/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[363, 5, 379],⟨areaIndex (1,8,9),false,(20473/31250)⟩⟩, .regular ⟨.polynomial 43,[396, 12, 380],⟨areaIndex (2,4,9),true,(397819/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[417, 69, 59, 12, 373],⟨areaIndex (0,7,9),true,(54159/500000)⟩⟩, .regular ⟨.polynomial 47,[20, 391, 409, 401, 19],⟨areaIndex (1,3,9),true,(110261/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(110261/1000000)⟩, ⟨areaIndex (0,7,9),true,(54159/500000)⟩, ⟨areaIndex (2,4,9),true,(397819/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(20473/31250)⟩, ⟨areaIndex (1,2,8),true,(320169/1000000)⟩, ⟨areaIndex (1,2,4),true,(48323/125000)⟩,
   ⟨areaIndex (0,5,8),true,(17901/125000)⟩, ⟨areaIndex (0,4,8),true,(152953/1000000)⟩, ⟨areaIndex (2,3,8),false,(250759/500000)⟩,
   ⟨areaIndex (1,4,8),true,(146169/1000000)⟩, ⟨areaIndex (1,3,8),false,(635977/1000000)⟩, ⟨areaIndex (0,3,8),false,(291643/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 63,[391, 2, 387, 31, 59, 399, 20],⟨areaIndex (5,8,9),true,(54463/500000)⟩⟩, .regular ⟨.polynomial 66,[379, 73, 21],⟨areaIndex (0,2,3),false,(166261/200000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 3, 384],⟨areaIndex (0,5,9),true,(171167/500000)⟩⟩, .regular ⟨.polynomial 32,[389, 386, 2],⟨areaIndex (4,5,9),true,(147463/500000)⟩⟩,
   .support 56 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [8, 14] ⟨areaIndex (1,2,3),true,(60563/500000)⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[380, 69, 19, 424, 360, 5, 411],⟨areaIndex (1,7,9),true,(164837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,4,9, false⟩,[381, 70, 20, 425, 379, 398],⟨areaIndex (4,7,9),false,(550713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[18, 86, 100, 426, 436, 2, 11],⟨areaIndex (1,2,7),true,(13417/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[376, 72, 64, 61, 419, 410, 10],⟨areaIndex (2,7,9),true,(14011/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[377, 402, 18, 59, 14, 29],⟨areaIndex (2,4,8),false,(307741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[378, 403, 19, 60, 421, 412, 12],⟨areaIndex (2,8,9),true,(13241/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[21, 90, 415, 64, 438, 83, 18],⟨areaIndex (0,4,7),true,(101619/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(101619/500000)⟩, ⟨areaIndex (2,8,9),true,(13241/62500)⟩, ⟨areaIndex (2,4,8),false,(307741/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(14011/100000)⟩, ⟨areaIndex (1,2,7),true,(13417/100000)⟩, ⟨areaIndex (4,7,9),false,(550713/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(164837/1000000)⟩, ⟨areaIndex (1,2,3),true,(60563/500000)⟩, ⟨areaIndex (4,5,9),true,(147463/500000)⟩,
   ⟨areaIndex (0,5,9),true,(171167/500000)⟩, ⟨areaIndex (0,2,3),false,(166261/200000)⟩, ⟨areaIndex (5,8,9),true,(54463/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[15, 48, 6, 416, 438, 18, 9],⟨areaIndex (0,5,7),true,(70513/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,4, true⟩,[6, 49, 396, 398, 1, 84],⟨areaIndex (0,4,8),true,(30591/200000)⟩⟩,
   .regular ⟨.polynomial 36,[389, 433, 2],⟨areaIndex (3,4,7),false,(552603/1000000)⟩⟩, .regular ⟨.polynomial 67,[388, 3, 44],⟨areaIndex (0,7,9),false,(360933/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[3, 17, 398],⟨areaIndex (0,5,9),true,(42793/125000)⟩⟩, .regular ⟨.polynomial 39,[9, 73, 417],⟨areaIndex (1,2,4),true,(77317/200000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 422, 414],⟨areaIndex (1,2,8),true,(32017/100000)⟩⟩, .regular ⟨.polynomial 41,[423, 13, 55],⟨areaIndex (1,8,9),true,(387803/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[419, 9, 403],⟨areaIndex (2,4,9),true,(12433/31250)⟩⟩, .regular ⟨.polynomial 68,[418, 12, 403],⟨areaIndex (2,5,9),true,(32611/100000)⟩⟩,
   .regular ⟨.polynomial 44,[7, 101, 407],⟨areaIndex (3,4,8),false,(85527/250000)⟩⟩, .regular ⟨.polynomial 62,[5, 24, 2, 333, 434, 11, 390],⟨areaIndex (0,2,7),true,(28167/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(28167/250000)⟩, ⟨areaIndex (3,4,8),false,(85527/250000)⟩, ⟨areaIndex (2,5,9),true,(32611/100000)⟩,
   ⟨areaIndex (2,4,9),true,(12433/31250)⟩, ⟨areaIndex (1,8,9),true,(387803/1000000)⟩, ⟨areaIndex (1,2,8),true,(32017/100000)⟩,
   ⟨areaIndex (1,2,4),true,(77317/200000)⟩, ⟨areaIndex (0,5,9),true,(42793/125000)⟩, ⟨areaIndex (0,7,9),false,(360933/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(552603/1000000)⟩, ⟨areaIndex (0,4,8),true,(30591/200000)⟩, ⟨areaIndex (0,5,7),true,(70513/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 51,[441, 18, 20, 334, 7, 80, 397],⟨areaIndex (1,5,7),true,(113101/1000000)⟩⟩, .regular ⟨.polynomial 63,[416, 4, 412, 56, 84, 424, 45],⟨areaIndex (5,8,9),true,(108931/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[393, 6, 409],⟨areaIndex (1,4,8),false,(206751/500000)⟩⟩, .regular ⟨.polynomial 69,[47, 391, 6],⟨areaIndex (3,4,9),false,(689711/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[354, 392, 6],⟨areaIndex (3,5,9),false,(794939/1000000)⟩⟩, .regular ⟨.polynomial 32,[415, 412, 3],⟨areaIndex (4,5,9),true,(294931/1000000)⟩⟩,
   .support 56 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [11, 40] ⟨areaIndex (1,2,3),true,(121127/1000000)⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,4,9, false⟩,[406, 95, 19, 450, 404, 423],⟨areaIndex (4,7,9),false,(55071/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[42, 111, 436, 85, 459, 104, 18],⟨areaIndex (0,4,7),true,(203239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,9, false⟩,[18, 418, 112, 426, 425, 1],⟨areaIndex (4,8,9),false,(65057/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,3,7, false⟩,[2, 70, 417, 419, 19, 80],⟨areaIndex (3,7,8),false,(43679/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,5,9, true⟩,[3, 71, 418, 420, 396, 417],⟨areaIndex (5,8,9),false,(479089/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(479089/1000000)⟩, ⟨areaIndex (3,7,8),false,(43679/125000)⟩, ⟨areaIndex (4,8,9),false,(65057/200000)⟩,
   ⟨areaIndex (0,4,7),true,(203239/1000000)⟩, ⟨areaIndex (4,7,9),false,(55071/100000)⟩, ⟨areaIndex (1,2,3),true,(121127/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(294931/1000000)⟩, ⟨areaIndex (3,5,9),false,(794939/1000000)⟩, ⟨areaIndex (3,4,9),false,(689711/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(206751/500000)⟩, ⟨areaIndex (5,8,9),true,(108931/1000000)⟩, ⟨areaIndex (1,5,7),true,(113101/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(4,7,9), 8,7,9, true⟩,[4, 72, 419, 421, 4],⟨areaIndex (7,8,9),false,(36471/100000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (7,8,9),false,(36471/100000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(100501/1000000)⟩, ⟨areaIndex (0,1,7),false,(330111/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(47927/500000)⟩, ⟨areaIndex (0,2,3),true,(16592280521/62500000000)⟩, ⟨areaIndex (0,2,3),false,(166261/200000)⟩,
   ⟨areaIndex (0,2,7),true,(28167/250000)⟩, ⟨areaIndex (0,3,4),true,(70251/100000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(62631/200000)⟩, ⟨areaIndex (0,3,8),false,(291643/500000)⟩,
   ⟨areaIndex (0,3,9),true,(65469/500000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),false,(258424945803/500000000000)⟩,
   ⟨areaIndex (0,4,7),true,(203239/1000000)⟩, ⟨areaIndex (0,4,7),false,(226173/500000)⟩, ⟨areaIndex (0,4,9),true,(70251/100000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,8),true,(5133/50000)⟩, ⟨areaIndex (0,7,8),false,(248991/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(54159/500000)⟩, ⟨areaIndex (0,7,9),false,(360933/1000000)⟩, ⟨areaIndex (1,2,3),true,(121127/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(77317/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,7),true,(13417/100000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,3,7),true,(17277/125000)⟩, ⟨areaIndex (1,3,7),false,(39927/100000)⟩,
   ⟨areaIndex (1,3,8),true,(348711/1000000)⟩, ⟨areaIndex (1,3,8),false,(635977/1000000)⟩, ⟨areaIndex (1,3,9),true,(110261/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(31883/200000)⟩, ⟨areaIndex (1,4,8),true,(146169/1000000)⟩, ⟨areaIndex (1,4,8),false,(206751/500000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,5,7),true,(113101/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(164837/1000000)⟩, ⟨areaIndex (1,7,9),false,(104731/250000)⟩,
   ⟨areaIndex (1,8,9),true,(387803/1000000)⟩, ⟨areaIndex (1,8,9),false,(20473/31250)⟩, ⟨areaIndex (2,3,4),false,(343759/500000)⟩,
   ⟨areaIndex (2,3,8),false,(250759/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(156241/500000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),false,(307741/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(12433/31250)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (3,4,5),false,(286626621899/500000000000)⟩, ⟨areaIndex (3,4,7),true,(60699/200000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),false,(85527/250000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),false,(689711/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(47477/500000)⟩,
   ⟨areaIndex (3,5,9),false,(794939/1000000)⟩, ⟨areaIndex (3,7,8),true,(23499/200000)⟩, ⟨areaIndex (3,7,8),false,(43679/125000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(63241/500000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),false,(355589/1000000)⟩, ⟨areaIndex (4,5,9),true,(294931/1000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(157983/500000)⟩, ⟨areaIndex (4,7,9),false,(55071/100000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),false,(65057/200000)⟩, ⟨areaIndex (5,8,9),true,(108931/1000000)⟩, ⟨areaIndex (5,8,9),false,(479089/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(64983/500000)⟩, ⟨areaIndex (7,8,9),false,(36471/100000)⟩]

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
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hsub : exported.all (state33.contains) = true := by decide +kernel
  intro e he
  exact hb34 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RppmmppStage0
