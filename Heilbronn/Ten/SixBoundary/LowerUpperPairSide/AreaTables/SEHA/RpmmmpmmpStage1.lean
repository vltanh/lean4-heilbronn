module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rpmmmpmmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmmmpmmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(117583/500000)), ((21139/200000),(30167/100000)), ((263849/500000),(881577/1000000)), ((440947/1000000),(907/1000)), ((151049/1000000),(56989/125000)), ((206213/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((260627/500000),(907/1000)), ((190109/500000),(748813/1000000)), ((4459/20000),(555479/1000000)), ((66851/125000),(198827/250000)), ((71/100),(1)), ((119863/1000000),(250217/500000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false, Bracket.fact (5,8,9) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,3,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,9),false,(184095005233/250000000000)⟩,
   ⟨areaIndex (2,4,5),false,(26523318671/50000000000)⟩, ⟨areaIndex (2,3,5),false,(475462043/500000000)⟩, ⟨areaIndex (2,3,4),false,(813922643/1000000000)⟩,
   ⟨areaIndex (1,4,9),false,(444434366749/500000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(437153144881/500000000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,8),false,(3019296611/5000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(207909395721/250000000000)⟩, ⟨areaIndex (0,2,4),false,(166111103221/200000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,4,9),true,(82785514743/250000000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(17888167201/125000000000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(14180787573/20000000000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(3777549457/31250000000)⟩, ⟨areaIndex (1,2,5),true,(11652477991/62500000000)⟩,
   ⟨areaIndex (0,4,9),true,(6595207431/15625000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(26318842977/125000000000)⟩,
   ⟨areaIndex (0,2,5),true,(77794030707/250000000000)⟩, ⟨areaIndex (0,2,4),true,(219561480633/500000000000)⟩, ⟨areaIndex (0,2,3),true,(36162298079/125000000000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(55565633251/500000000000)⟩,
   ⟨areaIndex (0,1,3),true,(7689998669/50000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (184095005233/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (26523318671/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (475462043/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (813922643/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (444434366749/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (437153144881/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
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
   box_seed hbox hs (0,3,8) true false
      [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10])] (3019296611/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (207909395721/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (166111103221/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (82785514743/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (17888167201/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (14180787573/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,8) true true
      [((-1),[2, 11]), ((1),[1, 11])] (3777549457/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (11652477991/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (6595207431/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (26318842977/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (77794030707/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (219561480633/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (36162298079/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (55565633251/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (7689998669/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,4,5,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,5,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 3 1 2 4 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 3 2 5 8 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 3 4 5 8 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 4 3 5 8 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 4 0 3 5 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 1 4 3 5 8 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 5 0 3 8 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 4 7 2 3 5 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 4 9 0 3 7 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 4 9 1 3 7 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 5 7 0 3 4 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 7 8 0 3 4 5

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 7 9 2 3 4 5

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,3,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,4,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,5,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (1,2,4,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,3,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (2,3,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (2,5,8,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (3,4,7,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def terms31 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-1),[(2,5,9),(2,4,5)]), ((20164/15625),[(2,5,9)]), ((-20164/15625),[(2,4,9)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 9)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation41 : Relation := .fan (0,3,4) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (1,3,8) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (2,5,9) 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (3,4,9) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (3,5,9) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (3,8,9) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 0 3 1 4 5 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 0 4 3 5 7 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 1 4 2 3 5 9

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 2 4 0 3 7 8

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 2 5 1 3 8 9

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 7 9 0 2 3 4

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (0,3,5,7)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (1,4,8,9)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (1,5,7,8)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .fan (2,3,4) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (2,3,8) 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨3,0,7,8,9⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 1 4 0 2 3 8

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 1 4 3 5 7 8

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 2 4 1 3 7 8

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (3,7,8,9)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .fan (1,4,7) 8

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 4 7 1 2 3 9

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (2,3,5,8)

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (0,2,4,8)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .fan (0,2,4) 8

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .fan (0,3,8) 7

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .plucker ⟨7,0,3,8,9⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (0,3,4,7)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (1,4,7,8)

def clause78 : Clause := [(relation78.index facts false).getD []]

def terms79 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause79 : Clause := [(terms79.index facts).getD []]

theorem clause79_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause79).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms79 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms79,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   clause31_holds S hbox hs,
   clause32_holds S hbox hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   clause79_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[14, 52, 27],⟨areaIndex (0,5,7),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 1,[47, 41, 36],⟨areaIndex (1,2,4),true,(306881/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[49, 39, 47, 40, 4],⟨areaIndex (1,2,3),true,(111193/1000000)⟩⟩, .regular ⟨.polynomial 3,[66, 32, 55, 47, 18],⟨areaIndex (1,3,7),true,(94807/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[63, 32, 58, 41, 9],⟨areaIndex (0,3,9),true,(5577/31250)⟩⟩, .regular ⟨.polynomial 5,[64, 32, 57, 43, 19],⟨areaIndex (2,3,7),true,(1039/10000)⟩⟩,
   .regular ⟨.polynomial 6,[60, 32, 57, 36, 20],⟨areaIndex (3,4,8),true,(25703/250000)⟩⟩, .regular ⟨.polynomial 7,[61, 31, 59, 0, 20],⟨areaIndex (3,4,7),true,(30679/250000)⟩⟩,
   .regular ⟨.polynomial 8,[61, 32, 60, 34, 21],⟨areaIndex (3,5,7),true,(24241/200000)⟩⟩, .regular ⟨.polynomial 9,[45, 34, 42, 39, 13],⟨areaIndex (4,5,9),true,(13643/125000)⟩⟩,
   .regular ⟨.polynomial 10,[8, 61, 45, 73, 50, 69, 25],⟨areaIndex (1,2,8),true,(152503/1000000)⟩⟩, .regular ⟨.polynomial 11,[45, 6, 28, 70, 44, 62, 25],⟨areaIndex (2,8,9),true,(34467/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(34467/250000)⟩, ⟨areaIndex (1,2,8),true,(152503/1000000)⟩, ⟨areaIndex (4,5,9),true,(13643/125000)⟩,
   ⟨areaIndex (3,5,7),true,(24241/200000)⟩, ⟨areaIndex (3,4,7),true,(30679/250000)⟩, ⟨areaIndex (3,4,8),true,(25703/250000)⟩,
   ⟨areaIndex (2,3,7),true,(1039/10000)⟩, ⟨areaIndex (0,3,9),true,(5577/31250)⟩, ⟨areaIndex (1,3,7),true,(94807/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(111193/1000000)⟩, ⟨areaIndex (1,2,4),true,(306881/1000000)⟩, ⟨areaIndex (0,5,7),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[32, 7, 29, 66, 2, 63, 26],⟨areaIndex (4,8,9),true,(126787/1000000)⟩⟩, .regular ⟨.polynomial 13,[30, 67, 35, 63, 38, 62, 25],⟨areaIndex (3,5,8),true,(132293/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[67, 54, 0, 76, 65, 55, 22],⟨areaIndex (0,5,8),true,(68151/500000)⟩⟩, .regular ⟨.polynomial 15,[32, 59, 37, 56, 40, 55, 21],⟨areaIndex (3,5,8),true,(917/6250)⟩⟩,
   .regular ⟨.polynomial 16,[67, 49, 38, 73, 11, 50, 20],⟨areaIndex (0,8,9),true,(19061/100000)⟩⟩, .regular ⟨.polynomial 17,[55, 36, 50, 9, 54, 38, 17],⟨areaIndex (2,4,7),true,(131959/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[70, 5, 42, 66, 69, 37, 19],⟨areaIndex (0,7,8),true,(5547/50000)⟩⟩, .regular ⟨.polynomial 19,[15, 6, 43, 58, 61, 38, 20],⟨areaIndex (1,7,8),true,(49541/500000)⟩⟩,
   .regular ⟨.polynomial 20,[74, 38, 69, 11, 71, 41, 19],⟨areaIndex (3,4,8),true,(733/5000)⟩⟩, .regular ⟨.polynomial 21,[75, 39, 51, 2, 71, 45, 35],⟨areaIndex (4,7,8),true,(94881/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[52, 53, 58, 45, 60, 41, 27],⟨areaIndex (5,7,9),true,(60901/500000)⟩⟩, .regular ⟨.polynomial 23,[75, 4, 47],⟨areaIndex (0,3,8),true,(14847/50000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(14847/50000)⟩, ⟨areaIndex (5,7,9),true,(60901/500000)⟩, ⟨areaIndex (4,7,8),true,(94881/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(733/5000)⟩, ⟨areaIndex (1,7,8),true,(49541/500000)⟩, ⟨areaIndex (0,7,8),true,(5547/50000)⟩,
   ⟨areaIndex (2,4,7),true,(131959/1000000)⟩, ⟨areaIndex (0,8,9),true,(19061/100000)⟩, ⟨areaIndex (3,5,8),true,(917/6250)⟩,
   ⟨areaIndex (0,5,8),true,(68151/500000)⟩, ⟨areaIndex (3,5,8),true,(132293/1000000)⟩, ⟨areaIndex (4,8,9),true,(126787/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[73, 5, 2],⟨areaIndex (0,4,7),true,(298821/1000000)⟩⟩, .regular ⟨.polynomial 25,[10, 6, 43],⟨areaIndex (0,5,7),true,(170121/500000)⟩⟩,
   .regular ⟨.polynomial 26,[15, 66, 61],⟨areaIndex (1,2,4),true,(338503/1000000)⟩⟩, .regular ⟨.polynomial 27,[23, 7, 51],⟨areaIndex (1,3,8),true,(286889/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[22, 60, 52],⟨areaIndex (2,3,8),true,(2899/10000)⟩⟩, .regular ⟨.polynomial 29,[63, 17, 46],⟨areaIndex (2,5,9),true,(80967/250000)⟩⟩,
   .regular ⟨.polynomial 30,[22, 53, 49],⟨areaIndex (3,4,9),true,(77179/250000)⟩⟩, .regular ⟨.polynomial 31,[85],⟨areaIndex (0,1,3),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 32,[62],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .support 33 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [28, 1] ⟨areaIndex (1,3,9),true,(125081/1000000)⟩,
   .regular ⟨.polynomial 34,[64],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 35,[71],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,3,9),true,(125081/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (3,4,9),true,(77179/250000)⟩,
   ⟨areaIndex (2,5,9),true,(80967/250000)⟩, ⟨areaIndex (2,3,8),true,(2899/10000)⟩, ⟨areaIndex (1,3,8),true,(286889/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(338503/1000000)⟩, ⟨areaIndex (0,5,7),true,(170121/500000)⟩, ⟨areaIndex (0,4,7),true,(298821/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[51, 28, 11, 88, 99, 80],⟨areaIndex (1,3,7),true,(50151/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[52, 16, 86, 13, 101, 34, 10],⟨areaIndex (1,2,8),true,(45673/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[52, 29, 12, 90, 97, 76],⟨areaIndex (2,3,7),true,(113171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[53, 30, 13, 91, 94, 76, 9],⟨areaIndex (2,7,9),true,(58697/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[54, 24, 25, 16, 95, 77, 10],⟨areaIndex (2,8,9),true,(17089/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[52, 58, 24, 26, 95, 71, 10],⟨areaIndex (3,4,8),true,(189911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[53, 59, 25, 27, 17, 63, 61],⟨areaIndex (4,7,8),true,(28687/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[52, 78, 83, 5, 53, 7],⟨areaIndex (2,3,8),false,(631343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[52, 2, 84, 16, 107, 59],⟨areaIndex (0,3,8),false,(529127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[53, 3, 85, 17, 106, 98, 95],⟨areaIndex (0,5,8),true,(2452/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[54, 4, 86, 18, 54],⟨areaIndex (1,3,8),false,(147849/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,3,4, false⟩,[0, 71, 27, 10, 91, 5],⟨areaIndex (3,4,7),true,(4417/31250)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(4417/31250)⟩, ⟨areaIndex (1,3,8),false,(147849/250000)⟩, ⟨areaIndex (0,5,8),true,(2452/15625)⟩,
   ⟨areaIndex (0,3,8),false,(529127/1000000)⟩, ⟨areaIndex (2,3,8),false,(631343/1000000)⟩, ⟨areaIndex (4,7,8),true,(28687/250000)⟩,
   ⟨areaIndex (3,4,8),true,(189911/1000000)⟩, ⟨areaIndex (2,8,9),true,(17089/100000)⟩, ⟨areaIndex (2,7,9),true,(58697/500000)⟩,
   ⟨areaIndex (2,3,7),true,(113171/1000000)⟩, ⟨areaIndex (1,2,8),true,(45673/250000)⟩, ⟨areaIndex (1,3,7),true,(50151/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,3,5, false⟩,[1, 72, 28, 11, 91, 32],⟨areaIndex (3,5,7),true,(2131/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[5, 73, 81, 10, 85, 79, 69],⟨areaIndex (4,5,7),true,(60199/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[53, 70, 84, 85, 10, 69, 27],⟨areaIndex (7,8,9),true,(51163/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[52, 70, 74, 3, 22, 86, 10],⟨areaIndex (2,7,8),true,(135249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[53, 71, 75, 4, 36, 72, 69],⟨areaIndex (5,7,8),true,(50099/500000)⟩⟩, .support 36 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [23, 56] ⟨areaIndex (2,4,9),true,(9537/50000)⟩,
   .regular ⟨.polynomial 37,[78, 11],⟨areaIndex (0,3,4),true,(357299/500000)⟩⟩, .regular ⟨.polynomial 38,[79, 2],⟨areaIndex (0,3,5),true,(43753/62500)⟩⟩,
   .regular ⟨.polynomial 39,[80, 13],⟨areaIndex (1,3,4),true,(357299/500000)⟩⟩, .regular ⟨.polynomial 40,[81, 4],⟨areaIndex (2,3,5),true,(43753/62500)⟩⟩,
   .regular ⟨.polynomial 41,[73, 110, 10],⟨areaIndex (0,4,7),false,(298647/500000)⟩⟩, .regular ⟨.polynomial 1,[21, 99, 94],⟨areaIndex (1,2,4),true,(92173/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(92173/250000)⟩, ⟨areaIndex (0,4,7),false,(298647/500000)⟩, ⟨areaIndex (2,3,5),true,(43753/62500)⟩,
   ⟨areaIndex (1,3,4),true,(357299/500000)⟩, ⟨areaIndex (0,3,5),true,(43753/62500)⟩, ⟨areaIndex (0,3,4),true,(357299/500000)⟩,
   ⟨areaIndex (2,4,9),true,(9537/50000)⟩, ⟨areaIndex (5,7,8),true,(50099/500000)⟩, ⟨areaIndex (2,7,8),true,(135249/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(51163/500000)⟩, ⟨areaIndex (4,5,7),true,(60199/500000)⟩, ⟨areaIndex (3,5,7),true,(2131/15625)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 42,[23, 40, 84],⟨areaIndex (1,3,8),true,(9137/31250)⟩⟩, .regular ⟨.polynomial 43,[95, 20, 78],⟨areaIndex (2,5,9),true,(35689/100000)⟩⟩,
   .regular ⟨.polynomial 44,[14, 85, 81],⟨areaIndex (3,4,9),true,(20459/62500)⟩⟩, .regular ⟨.polynomial 45,[14, 86, 40],⟨areaIndex (3,5,9),true,(175593/500000)⟩⟩,
   .regular ⟨.polynomial 46,[88, 87, 13],⟨areaIndex (3,8,9),true,(144163/500000)⟩⟩, .regular ⟨.polynomial 47,[129, 108, 126, 62, 33],⟨areaIndex (1,2,5),true,(124643/500000)⟩⟩,
   .regular ⟨.polynomial 48,[6, 32, 111, 9, 72],⟨areaIndex (1,2,3),true,(15831/125000)⟩⟩, .regular ⟨.polynomial 3,[130, 19, 119, 10, 82],⟨areaIndex (1,3,7),true,(106051/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[127, 5, 13, 105, 32],⟨areaIndex (0,3,9),true,(223519/1000000)⟩⟩, .regular ⟨.polynomial 5,[128, 20, 121, 11, 83],⟨areaIndex (2,3,7),true,(118799/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[15, 94, 122, 28, 25],⟨areaIndex (3,4,7),true,(158977/1000000)⟩⟩, .regular ⟨.polynomial 8,[15, 95, 123, 55, 26],⟨areaIndex (3,5,7),true,(37207/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(37207/250000)⟩, ⟨areaIndex (3,4,7),true,(158977/1000000)⟩, ⟨areaIndex (2,3,7),true,(118799/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(223519/1000000)⟩, ⟨areaIndex (1,3,7),true,(106051/1000000)⟩, ⟨areaIndex (1,2,3),true,(15831/125000)⟩,
   ⟨areaIndex (1,2,5),true,(124643/500000)⟩, ⟨areaIndex (3,8,9),true,(144163/500000)⟩, ⟨areaIndex (3,5,9),true,(175593/500000)⟩,
   ⟨areaIndex (3,4,9),true,(20459/62500)⟩, ⟨areaIndex (2,5,9),true,(35689/100000)⟩, ⟨areaIndex (1,3,8),true,(9137/31250)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 49,[5, 9, 15, 109, 36],⟨areaIndex (1,3,9),true,(74837/500000)⟩⟩, .regular ⟨.polynomial 50,[135, 31, 18, 113, 81],⟨areaIndex (0,4,8),true,(100151/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[110, 11, 20, 104, 38],⟨areaIndex (4,5,9),true,(18909/125000)⟩⟩, .regular ⟨.polynomial 52,[116, 51, 95, 138, 115, 19, 90],⟨areaIndex (1,5,8),true,(7329/50000)⟩⟩,
   .regular ⟨.polynomial 11,[110, 7, 93, 135, 14, 52, 90],⟨areaIndex (2,8,9),true,(87297/500000)⟩⟩, .regular ⟨.polynomial 12,[97, 8, 94, 22, 2, 53, 91],⟨areaIndex (4,8,9),true,(75081/500000)⟩⟩,
   .regular ⟨.polynomial 53,[6, 4, 25, 23, 102, 128, 19],⟨areaIndex (3,5,8),true,(159311/1000000)⟩⟩, .regular ⟨.polynomial 54,[15, 19, 17, 22, 116, 120, 44],⟨areaIndex (1,4,9),true,(109653/250000)⟩⟩,
   .regular ⟨.polynomial 55,[132, 115, 104, 138, 56, 62, 44],⟨areaIndex (0,7,8),true,(122983/1000000)⟩⟩, .regular ⟨.polynomial 16,[57, 19, 16, 138, 12, 115, 46],⟨areaIndex (0,8,9),true,(238679/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[21, 20, 17, 16, 9, 116, 47],⟨areaIndex (1,8,9),true,(5241/25000)⟩⟩, .regular ⟨.polynomial 17,[25, 102, 21, 12, 120, 33, 50],⟨areaIndex (2,4,7),true,(21127/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(21127/125000)⟩, ⟨areaIndex (1,8,9),true,(5241/25000)⟩, ⟨areaIndex (0,8,9),true,(238679/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(122983/1000000)⟩, ⟨areaIndex (1,4,9),true,(109653/250000)⟩, ⟨areaIndex (3,5,8),true,(159311/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(75081/500000)⟩, ⟨areaIndex (2,8,9),true,(87297/500000)⟩, ⟨areaIndex (1,5,8),true,(7329/50000)⟩,
   ⟨areaIndex (4,5,9),true,(18909/125000)⟩, ⟨areaIndex (0,4,8),true,(100151/1000000)⟩, ⟨areaIndex (1,3,9),true,(74837/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 19,[16, 6, 108, 4, 23, 103, 85],⟨areaIndex (1,7,8),true,(15113/125000)⟩⟩, .regular ⟨.polynomial 57,[144, 104, 30, 45, 143, 108, 49],⟨areaIndex (0,7,9),true,(52577/250000)⟩⟩,
   .regular ⟨.polynomial 58,[100, 138, 14],⟨areaIndex (0,5,7),false,(638309/1000000)⟩⟩, .regular ⟨.polynomial 23,[139, 6, 111],⟨areaIndex (0,3,8),true,(308983/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[14, 7, 45],⟨areaIndex (0,4,7),true,(168941/500000)⟩⟩, .regular ⟨.polynomial 25,[43, 8, 36],⟨areaIndex (0,5,7),true,(380109/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[22, 5, 114],⟨areaIndex (1,3,8),true,(63991/200000)⟩⟩, .regular ⟨.polynomial 59,[131, 8, 13],⟨areaIndex (1,4,9),true,(226401/500000)⟩⟩,
   .regular ⟨.polynomial 60,[16, 7, 39],⟨areaIndex (1,5,7),true,(183841/500000)⟩⟩, .regular ⟨.polynomial 28,[23, 41, 117],⟨areaIndex (2,3,8),true,(43381/125000)⟩⟩,
   .regular ⟨.polynomial 29,[128, 17, 111],⟨areaIndex (2,5,9),true,(180297/500000)⟩⟩, .regular ⟨.polynomial 30,[24, 118, 114],⟨areaIndex (3,4,9),true,(344977/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(344977/1000000)⟩, ⟨areaIndex (2,5,9),true,(180297/500000)⟩, ⟨areaIndex (2,3,8),true,(43381/125000)⟩,
   ⟨areaIndex (1,5,7),true,(183841/500000)⟩, ⟨areaIndex (1,4,9),true,(226401/500000)⟩, ⟨areaIndex (1,3,8),true,(63991/200000)⟩,
   ⟨areaIndex (0,5,7),true,(380109/1000000)⟩, ⟨areaIndex (0,4,7),true,(168941/500000)⟩, ⟨areaIndex (0,3,8),true,(308983/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(638309/1000000)⟩, ⟨areaIndex (0,7,9),true,(52577/250000)⟩, ⟨areaIndex (1,7,8),true,(15113/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 31,[41],⟨areaIndex (0,1,3),false,(142701/500000)⟩⟩, .support 33 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [28, 0] ⟨areaIndex (1,3,9),true,(4029/25000)⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[114, 133, 24, 154, 12, 58, 117],⟨areaIndex (7,8,9),true,(27269/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[114, 28, 10, 151, 162, 42],⟨areaIndex (1,3,7),true,(1708/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[115, 29, 11, 152, 162, 108],⟨areaIndex (1,4,7),false,(294079/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[116, 59, 27, 13, 165, 34, 41],⟨areaIndex (1,2,8),true,(199481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[117, 60, 28, 14, 162, 4, 10],⟨areaIndex (1,8,9),true,(234887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[117, 31, 13, 155, 162, 45],⟨areaIndex (2,3,7),true,(12289/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[118, 25, 58, 16, 159, 141, 9],⟨areaIndex (2,8,9),true,(93471/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[60, 129, 24, 157, 49, 26],⟨areaIndex (3,5,7),true,(151041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[19, 53, 25, 60, 51, 136, 35],⟨areaIndex (3,4,8),true,(41359/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[118, 124, 25, 61, 18, 57, 126],⟨areaIndex (4,7,8),true,(25261/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(25261/200000)⟩, ⟨areaIndex (3,4,8),true,(41359/200000)⟩, ⟨areaIndex (3,5,7),true,(151041/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(93471/500000)⟩, ⟨areaIndex (2,3,7),true,(12289/100000)⟩, ⟨areaIndex (1,8,9),true,(234887/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(199481/1000000)⟩, ⟨areaIndex (1,4,7),false,(294079/500000)⟩, ⟨areaIndex (1,3,7),true,(1708/15625)⟩,
   ⟨areaIndex (7,8,9),true,(27269/250000)⟩, ⟨areaIndex (1,3,9),true,(4029/25000)⟩, ⟨areaIndex (0,1,3),false,(142701/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[116, 1, 148, 17, 171, 123],⟨areaIndex (0,3,8),false,(31881/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[117, 2, 149, 18, 170, 53, 159],⟨areaIndex (0,5,8),true,(157571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[117, 4, 17, 10, 155, 147, 15],⟨areaIndex (2,7,9),true,(122541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[117, 33, 8, 151, 121, 75, 148],⟨areaIndex (2,3,8),false,(631273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[0, 136, 60, 8, 148, 142, 132],⟨areaIndex (4,5,7),true,(120401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[114, 132, 136, 42, 19, 148, 8],⟨areaIndex (2,7,8),true,(148563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[115, 133, 137, 43, 35, 134, 131],⟨areaIndex (5,7,8),true,(50943/500000)⟩⟩, .regular ⟨.polynomial 37,[139, 7],⟨areaIndex (0,3,4),true,(145231/200000)⟩⟩,
   .regular ⟨.polynomial 38,[140, 1],⟨areaIndex (0,3,5),true,(87717/125000)⟩⟩, .regular ⟨.polynomial 39,[141, 9],⟨areaIndex (1,3,4),true,(145231/200000)⟩⟩,
   .regular ⟨.polynomial 40,[142, 3],⟨areaIndex (2,3,5),true,(87717/125000)⟩⟩, .regular ⟨.polynomial 1,[17, 159, 154],⟨areaIndex (1,2,4),true,(385481/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(385481/1000000)⟩, ⟨areaIndex (2,3,5),true,(87717/125000)⟩, ⟨areaIndex (1,3,4),true,(145231/200000)⟩,
   ⟨areaIndex (0,3,5),true,(87717/125000)⟩, ⟨areaIndex (0,3,4),true,(145231/200000)⟩, ⟨areaIndex (5,7,8),true,(50943/500000)⟩,
   ⟨areaIndex (2,7,8),true,(148563/1000000)⟩, ⟨areaIndex (4,5,7),true,(120401/1000000)⟩, ⟨areaIndex (2,3,8),false,(631273/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(122541/1000000)⟩, ⟨areaIndex (0,5,8),true,(157571/1000000)⟩, ⟨areaIndex (0,3,8),false,(31881/62500)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 42,[20, 35, 144],⟨areaIndex (1,3,8),true,(20201/62500)⟩⟩, .regular ⟨.polynomial 61,[17, 37, 50],⟨areaIndex (2,3,4),true,(450883/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[18, 8, 146],⟨areaIndex (2,3,8),true,(364453/1000000)⟩⟩, .regular ⟨.polynomial 43,[157, 18, 140],⟨areaIndex (2,5,9),true,(186471/500000)⟩⟩,
   .regular ⟨.polynomial 46,[148, 147, 25],⟨areaIndex (3,8,9),true,(73769/250000)⟩⟩, .regular ⟨.polynomial 63,[189, 8, 186, 184, 28],⟨areaIndex (0,2,5),true,(161467/500000)⟩⟩,
   .regular ⟨.polynomial 47,[190, 169, 187, 59, 29],⟨areaIndex (1,2,5),true,(272313/1000000)⟩⟩, .regular ⟨.polynomial 48,[7, 29, 172, 9, 133],⟨areaIndex (1,2,3),true,(72933/500000)⟩⟩,
   .regular ⟨.polynomial 64,[6, 4, 165, 164, 93],⟨areaIndex (2,4,9),true,(107001/500000)⟩⟩, .regular ⟨.polynomial 3,[192, 58, 181, 11, 144],⟨areaIndex (1,3,7),true,(27651/250000)⟩⟩,
   .regular ⟨.polynomial 4,[189, 34, 14, 167, 94],⟨areaIndex (0,3,9),true,(46417/200000)⟩⟩, .regular ⟨.polynomial 5,[190, 25, 183, 12, 145],⟨areaIndex (2,3,7),true,(24759/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(24759/200000)⟩, ⟨areaIndex (0,3,9),true,(46417/200000)⟩, ⟨areaIndex (1,3,7),true,(27651/250000)⟩,
   ⟨areaIndex (2,4,9),true,(107001/500000)⟩, ⟨areaIndex (1,2,3),true,(72933/500000)⟩, ⟨areaIndex (1,2,5),true,(272313/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(161467/500000)⟩, ⟨areaIndex (3,8,9),true,(73769/250000)⟩, ⟨areaIndex (2,5,9),true,(186471/500000)⟩,
   ⟨areaIndex (2,3,8),true,(364453/1000000)⟩, ⟨areaIndex (2,3,4),true,(450883/1000000)⟩, ⟨areaIndex (1,3,8),true,(20201/62500)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 7,[16, 156, 184, 25, 23],⟨areaIndex (3,4,7),true,(85047/500000)⟩⟩, .regular ⟨.polynomial 8,[16, 157, 185, 54, 24],⟨areaIndex (3,5,7),true,(19623/125000)⟩⟩,
   .regular ⟨.polynomial 65,[186, 9, 3, 158, 25],⟨areaIndex (3,7,9),true,(96111/1000000)⟩⟩, .regular ⟨.polynomial 49,[7, 39, 17, 172, 99],⟨areaIndex (1,3,9),true,(163457/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[198, 29, 20, 176, 144],⟨areaIndex (0,4,8),true,(51763/500000)⟩⟩, .regular ⟨.polynomial 51,[173, 41, 8, 167, 101],⟨areaIndex (4,5,9),true,(20137/125000)⟩⟩,
   .regular ⟨.polynomial 52,[179, 50, 158, 201, 178, 21, 153],⟨areaIndex (1,5,8),true,(148841/1000000)⟩⟩, .regular ⟨.polynomial 12,[159, 8, 156, 23, 1, 51, 153],⟨areaIndex (4,8,9),true,(157807/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[199, 180, 17, 202, 52, 20, 148],⟨areaIndex (0,2,8),true,(213327/1000000)⟩⟩, .regular ⟨.polynomial 67,[7, 181, 26, 23, 165, 182, 40],⟨areaIndex (3,5,8),true,(173241/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[194, 177, 166, 200, 54, 58, 106],⟨areaIndex (0,7,8),true,(35267/250000)⟩⟩, .regular ⟨.polynomial 68,[13, 178, 167, 23, 22, 59, 107],⟨areaIndex (1,7,8),true,(34939/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(34939/250000)⟩, ⟨areaIndex (0,7,8),true,(35267/250000)⟩, ⟨areaIndex (3,5,8),true,(173241/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(213327/1000000)⟩, ⟨areaIndex (4,8,9),true,(157807/1000000)⟩, ⟨areaIndex (1,5,8),true,(148841/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(20137/125000)⟩, ⟨areaIndex (0,4,8),true,(51763/500000)⟩, ⟨areaIndex (1,3,9),true,(163457/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(96111/1000000)⟩, ⟨areaIndex (3,5,7),true,(19623/125000)⟩, ⟨areaIndex (3,4,7),true,(85047/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 16,[56, 20, 19, 18, 13, 178, 109],⟨areaIndex (0,8,9),true,(51181/200000)⟩⟩, .regular ⟨.polynomial 56,[24, 21, 20, 18, 9, 179, 110],⟨areaIndex (1,8,9),true,(59563/250000)⟩⟩,
   .regular ⟨.polynomial 17,[27, 165, 22, 13, 183, 33, 113],⟨areaIndex (2,4,7),true,(7109/40000)⟩⟩, .regular ⟨.polynomial 57,[206, 166, 31, 36, 205, 12, 111],⟨areaIndex (0,7,9),true,(219269/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[200, 5, 172],⟨areaIndex (0,3,8),true,(81767/250000)⟩⟩, .regular ⟨.polynomial 24,[12, 6, 41],⟨areaIndex (0,4,7),true,(370899/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[40, 7, 35],⟨areaIndex (0,5,7),true,(16021/40000)⟩⟩, .regular ⟨.polynomial 27,[21, 7, 175],⟨areaIndex (1,3,8),true,(1073/3125)⟩⟩,
   .regular ⟨.polynomial 59,[192, 6, 12],⟨areaIndex (1,4,9),true,(489059/1000000)⟩⟩, .regular ⟨.polynomial 60,[14, 9, 38],⟨areaIndex (1,5,7),true,(390483/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[22, 40, 178],⟨areaIndex (2,3,8),true,(182679/500000)⟩⟩, .regular ⟨.polynomial 69,[179, 20, 56],⟨areaIndex (3,8,9),true,(298187/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(298187/1000000)⟩, ⟨areaIndex (2,3,8),true,(182679/500000)⟩, ⟨areaIndex (1,5,7),true,(390483/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(489059/1000000)⟩, ⟨areaIndex (1,3,8),true,(1073/3125)⟩, ⟨areaIndex (0,5,7),true,(16021/40000)⟩,
   ⟨areaIndex (0,4,7),true,(370899/1000000)⟩, ⟨areaIndex (0,3,8),true,(81767/250000)⟩, ⟨areaIndex (0,7,9),true,(219269/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(7109/40000)⟩, ⟨areaIndex (1,8,9),true,(59563/250000)⟩, ⟨areaIndex (0,8,9),true,(51181/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 31,[40],⟨areaIndex (0,1,3),false,(54769/200000)⟩⟩, .support 33 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [26, 0] ⟨areaIndex (1,3,9),true,(84979/500000)⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[174, 193, 21, 17, 10, 47, 177],⟨areaIndex (7,8,9),true,(5541/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[174, 26, 9, 211, 222, 41],⟨areaIndex (1,3,7),true,(5633/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[175, 27, 10, 212, 222, 168],⟨areaIndex (1,4,7),false,(114997/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[176, 54, 24, 12, 225, 33, 41],⟨areaIndex (1,2,8),true,(13413/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[177, 55, 25, 13, 222, 4, 9],⟨areaIndex (1,8,9),true,(129171/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[177, 29, 12, 215, 222, 44],⟨areaIndex (2,3,7),true,(125749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[178, 22, 54, 15, 178],⟨areaIndex (0,5,8),false,(94957/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[179, 23, 55, 16, 220, 202, 41],⟨areaIndex (2,8,9),true,(197029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[57, 190, 23, 218, 180, 1],⟨areaIndex (0,5,7),false,(78557/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,4, false⟩,[58, 191, 24, 219, 225, 131, 202],⟨areaIndex (2,4,7),false,(361081/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(361081/1000000)⟩, ⟨areaIndex (0,5,7),false,(78557/125000)⟩, ⟨areaIndex (2,8,9),true,(197029/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(94957/250000)⟩, ⟨areaIndex (2,3,7),true,(125749/1000000)⟩, ⟨areaIndex (1,8,9),true,(129171/500000)⟩,
   ⟨areaIndex (1,2,8),true,(13413/62500)⟩, ⟨areaIndex (1,4,7),false,(114997/200000)⟩, ⟨areaIndex (1,3,7),true,(5633/50000)⟩,
   ⟨areaIndex (7,8,9),true,(5541/50000)⟩, ⟨areaIndex (1,3,9),true,(84979/500000)⟩, ⟨areaIndex (0,1,3),false,(54769/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[59, 192, 25, 220, 51, 26],⟨areaIndex (3,5,7),true,(39881/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,9, true⟩,[60, 193, 26, 221, 38, 13],⟨areaIndex (3,7,9),true,(48339/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[3, 55, 27, 60, 54, 200, 37],⟨areaIndex (3,4,8),true,(214977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[182, 188, 26, 61, 21, 58, 190],⟨areaIndex (4,7,8),true,(130331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[180, 1, 212, 20, 235, 187],⟨areaIndex (0,3,8),false,(250437/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[181, 2, 213, 21, 234, 56, 223],⟨areaIndex (0,5,8),true,(157751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[181, 5, 20, 14, 219, 211, 50],⟨areaIndex (2,7,9),true,(124851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[181, 35, 12, 215, 185, 139, 212],⟨areaIndex (2,3,8),false,(1972/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[0, 200, 62, 12, 212, 206, 196],⟨areaIndex (4,5,7),true,(120411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[178, 196, 7, 44, 22, 212, 11],⟨areaIndex (2,7,8),true,(77497/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[179, 197, 8, 45, 36, 198, 195],⟨areaIndex (5,7,8),true,(12969/125000)⟩⟩, .regular ⟨.polynomial 37,[203, 7],⟨areaIndex (0,3,4),true,(730181/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(730181/1000000)⟩, ⟨areaIndex (5,7,8),true,(12969/125000)⟩, ⟨areaIndex (2,7,8),true,(77497/500000)⟩,
   ⟨areaIndex (4,5,7),true,(120411/1000000)⟩, ⟨areaIndex (2,3,8),false,(1972/3125)⟩, ⟨areaIndex (2,7,9),true,(124851/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(157751/1000000)⟩, ⟨areaIndex (0,3,8),false,(250437/500000)⟩, ⟨areaIndex (4,7,8),true,(130331/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(214977/1000000)⟩, ⟨areaIndex (3,7,9),true,(48339/500000)⟩, ⟨areaIndex (3,5,7),true,(39881/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 38,[204, 1],⟨areaIndex (0,3,5),true,(351801/500000)⟩⟩, .regular ⟨.polynomial 39,[205, 9],⟨areaIndex (1,3,4),true,(730181/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[206, 3],⟨areaIndex (2,3,5),true,(351801/500000)⟩⟩, .regular ⟨.polynomial 1,[21, 223, 218],⟨areaIndex (1,2,4),true,(12519/31250)⟩⟩,
   .regular ⟨.polynomial 42,[24, 40, 208],⟨areaIndex (1,3,8),true,(43177/125000)⟩⟩, .regular ⟨.polynomial 70,[225, 41, 13],⟨areaIndex (1,4,7),true,(363087/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[22, 39, 53],⟨areaIndex (2,3,4),true,(14799/31250)⟩⟩, .regular ⟨.polynomial 62,[23, 9, 211],⟨areaIndex (2,3,8),true,(373743/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[222, 22, 205],⟨areaIndex (2,5,9),true,(383029/1000000)⟩⟩, .regular ⟨.polynomial 44,[56, 19, 208],⟨areaIndex (3,4,9),true,(89943/250000)⟩⟩,
   .regular ⟨.polynomial 46,[214, 20, 31],⟨areaIndex (3,8,9),true,(150249/500000)⟩⟩, .regular ⟨.polynomial 63,[255, 10, 252, 250, 34],⟨areaIndex (0,2,5),true,(337197/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(337197/1000000)⟩, ⟨areaIndex (3,8,9),true,(150249/500000)⟩, ⟨areaIndex (3,4,9),true,(89943/250000)⟩,
   ⟨areaIndex (2,5,9),true,(383029/1000000)⟩, ⟨areaIndex (2,3,8),true,(373743/1000000)⟩, ⟨areaIndex (2,3,4),true,(14799/31250)⟩,
   ⟨areaIndex (1,4,7),true,(363087/1000000)⟩, ⟨areaIndex (1,3,8),true,(43177/125000)⟩, ⟨areaIndex (1,2,4),true,(12519/31250)⟩,
   ⟨areaIndex (2,3,5),true,(351801/500000)⟩, ⟨areaIndex (1,3,4),true,(730181/1000000)⟩, ⟨areaIndex (0,3,5),true,(351801/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 47,[256, 235, 253, 64, 35],⟨areaIndex (1,2,5),true,(72583/250000)⟩⟩, .regular ⟨.polynomial 48,[9, 35, 238, 11, 199],⟨areaIndex (1,2,3),true,(38249/250000)⟩⟩,
   .regular ⟨.polynomial 64,[7, 5, 231, 230, 159],⟨areaIndex (2,4,9),true,(57149/250000)⟩⟩, .regular ⟨.polynomial 3,[258, 62, 247, 13, 210],⟨areaIndex (1,3,7),true,(11311/100000)⟩⟩,
   .regular ⟨.polynomial 4,[255, 6, 16, 233, 160],⟨areaIndex (0,3,9),true,(238541/1000000)⟩⟩, .regular ⟨.polynomial 5,[256, 28, 249, 14, 211],⟨areaIndex (2,3,7),true,(126781/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[18, 222, 250, 27, 25],⟨areaIndex (3,4,7),true,(43873/250000)⟩⟩, .regular ⟨.polynomial 8,[18, 223, 251, 57, 26],⟨areaIndex (3,5,7),true,(20351/125000)⟩⟩,
   .regular ⟨.polynomial 65,[252, 9, 3, 224, 27],⟨areaIndex (3,7,9),true,(50043/500000)⟩⟩, .regular ⟨.polynomial 49,[7, 11, 19, 238, 165],⟨areaIndex (1,3,9),true,(170527/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[264, 31, 22, 242, 210],⟨areaIndex (0,4,8),true,(52497/500000)⟩⟩, .regular ⟨.polynomial 51,[239, 13, 8, 233, 167],⟨areaIndex (4,5,9),true,(2636/15625)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(2636/15625)⟩, ⟨areaIndex (0,4,8),true,(52497/500000)⟩, ⟨areaIndex (1,3,9),true,(170527/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(50043/500000)⟩, ⟨areaIndex (3,5,7),true,(20351/125000)⟩, ⟨areaIndex (3,4,7),true,(43873/250000)⟩,
   ⟨areaIndex (2,3,7),true,(126781/1000000)⟩, ⟨areaIndex (0,3,9),true,(238541/1000000)⟩, ⟨areaIndex (1,3,7),true,(11311/100000)⟩,
   ⟨areaIndex (2,4,9),true,(57149/250000)⟩, ⟨areaIndex (1,2,3),true,(38249/250000)⟩, ⟨areaIndex (1,2,5),true,(72583/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 52,[245, 55, 224, 267, 244, 23, 219],⟨areaIndex (1,5,8),true,(152161/1000000)⟩⟩, .regular ⟨.polynomial 11,[239, 8, 222, 264, 16, 56, 219],⟨areaIndex (2,8,9),true,(198111/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[226, 9, 223, 26, 2, 57, 220],⟨areaIndex (4,8,9),true,(41263/250000)⟩⟩, .regular ⟨.polynomial 66,[266, 247, 19, 269, 58, 23, 215],⟨areaIndex (0,2,8),true,(228141/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[8, 248, 29, 26, 232, 249, 47],⟨areaIndex (3,5,8),true,(36247/200000)⟩⟩, .regular ⟨.polynomial 55,[261, 244, 233, 267, 60, 62, 173],⟨areaIndex (0,7,8),true,(74629/500000)⟩⟩,
   .regular ⟨.polynomial 68,[14, 245, 234, 26, 25, 63, 174],⟨areaIndex (1,7,8),true,(151407/1000000)⟩⟩, .regular ⟨.polynomial 16,[62, 22, 20, 19, 14, 245, 176],⟨areaIndex (0,8,9),true,(274297/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[27, 23, 21, 19, 10, 246, 177],⟨areaIndex (1,8,9),true,(51909/200000)⟩⟩, .regular ⟨.polynomial 71,[19, 232, 250, 27, 258, 14, 45],⟨areaIndex (1,3,9),true,(89061/500000)⟩⟩,
   .regular ⟨.polynomial 17,[31, 233, 25, 15, 251, 37, 181],⟨areaIndex (2,4,7),true,(182753/1000000)⟩⟩, .regular ⟨.polynomial 57,[274, 234, 35, 40, 273, 14, 179],⟨areaIndex (0,7,9),true,(224713/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(224713/1000000)⟩, ⟨areaIndex (2,4,7),true,(182753/1000000)⟩, ⟨areaIndex (1,3,9),true,(89061/500000)⟩,
   ⟨areaIndex (1,8,9),true,(51909/200000)⟩, ⟨areaIndex (0,8,9),true,(274297/1000000)⟩, ⟨areaIndex (1,7,8),true,(151407/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(74629/500000)⟩, ⟨areaIndex (3,5,8),true,(36247/200000)⟩, ⟨areaIndex (0,2,8),true,(228141/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(41263/250000)⟩, ⟨areaIndex (2,8,9),true,(198111/1000000)⟩, ⟨areaIndex (1,5,8),true,(152161/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 23,[268, 6, 240],⟨areaIndex (0,3,8),true,(167629/500000)⟩⟩, .regular ⟨.polynomial 24,[14, 7, 45],⟨areaIndex (0,4,7),true,(384583/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[44, 8, 39],⟨areaIndex (0,5,7),true,(410761/1000000)⟩⟩, .regular ⟨.polynomial 27,[23, 8, 243],⟨areaIndex (1,3,8),true,(357517/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[260, 7, 13],⟨areaIndex (1,4,9),true,(517597/1000000)⟩⟩, .regular ⟨.polynomial 60,[16, 10, 42],⟨areaIndex (1,5,7),true,(10183/25000)⟩⟩,
   .regular ⟨.polynomial 28,[24, 44, 246],⟨areaIndex (2,3,8),true,(14991/40000)⟩⟩, .regular ⟨.polynomial 29,[257, 17, 240],⟨areaIndex (2,5,9),true,(384111/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[248, 23, 65],⟨areaIndex (3,8,9),true,(151953/500000)⟩⟩, .regular ⟨.polynomial 31,[45],⟨areaIndex (0,1,3),false,(269819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[242, 261, 23, 18, 10, 51, 245],⟨areaIndex (7,8,9),true,(55887/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[242, 28, 9, 279, 290, 45],⟨areaIndex (1,3,7),true,(114109/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(114109/1000000)⟩, ⟨areaIndex (7,8,9),true,(55887/500000)⟩, ⟨areaIndex (0,1,3),false,(269819/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(151953/500000)⟩, ⟨areaIndex (2,5,9),true,(384111/1000000)⟩, ⟨areaIndex (2,3,8),true,(14991/40000)⟩,
   ⟨areaIndex (1,5,7),true,(10183/25000)⟩, ⟨areaIndex (1,4,9),true,(517597/1000000)⟩, ⟨areaIndex (1,3,8),true,(357517/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(410761/1000000)⟩, ⟨areaIndex (0,4,7),true,(384583/1000000)⟩, ⟨areaIndex (0,3,8),true,(167629/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[243, 29, 10, 280, 290, 236],⟨areaIndex (1,4,7),false,(142147/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[244, 58, 26, 12, 293, 35, 45],⟨areaIndex (1,2,8),true,(11229/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[245, 59, 27, 13, 290, 16, 9],⟨areaIndex (1,8,9),true,(137457/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[245, 31, 12, 283, 290, 48],⟨areaIndex (2,3,7),true,(6393/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[246, 23, 58, 15, 246],⟨areaIndex (0,5,8),false,(90911/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[247, 24, 59, 16, 288, 270, 9],⟨areaIndex (2,8,9),true,(12743/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[61, 258, 24, 286, 248, 1],⟨areaIndex (0,5,7),false,(310409/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,4, false⟩,[62, 259, 25, 287, 293, 199, 270],⟨areaIndex (2,4,7),false,(177227/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[63, 260, 26, 288, 55, 27],⟨areaIndex (3,5,7),true,(41073/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,9, true⟩,[64, 261, 27, 289, 40, 12],⟨areaIndex (3,7,9),true,(100719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[3, 59, 28, 64, 58, 268, 39],⟨areaIndex (3,4,8),true,(220447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[250, 256, 27, 65, 21, 62, 258],⟨areaIndex (4,7,8),true,(2068/15625)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(2068/15625)⟩, ⟨areaIndex (3,4,8),true,(220447/1000000)⟩, ⟨areaIndex (3,7,9),true,(100719/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(41073/250000)⟩, ⟨areaIndex (2,4,7),false,(177227/500000)⟩, ⟨areaIndex (0,5,7),false,(310409/500000)⟩,
   ⟨areaIndex (2,8,9),true,(12743/62500)⟩, ⟨areaIndex (0,5,8),false,(90911/250000)⟩, ⟨areaIndex (2,3,7),true,(6393/50000)⟩,
   ⟨areaIndex (1,8,9),true,(137457/500000)⟩, ⟨areaIndex (1,2,8),true,(11229/50000)⟩, ⟨areaIndex (1,4,7),false,(142147/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[248, 1, 280, 20, 303, 255],⟨areaIndex (0,3,8),false,(494709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[249, 2, 281, 21, 302, 60, 291],⟨areaIndex (0,5,8),true,(157949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[249, 5, 20, 14, 287, 279, 18],⟨areaIndex (2,7,9),true,(31637/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[249, 36, 12, 283, 253, 207, 280],⟨areaIndex (2,3,8),false,(31541/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[0, 268, 66, 12, 280, 274, 264],⟨areaIndex (4,5,7),true,(120421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[246, 264, 7, 46, 22, 280, 11],⟨areaIndex (2,7,8),true,(158799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[247, 265, 8, 47, 37, 266, 263],⟨areaIndex (5,7,8),true,(104823/1000000)⟩⟩, .regular ⟨.polynomial 37,[271, 7],⟨areaIndex (0,3,4),true,(366101/500000)⟩⟩,
   .regular ⟨.polynomial 38,[272, 1],⟨areaIndex (0,3,5),true,(704673/1000000)⟩⟩, .regular ⟨.polynomial 39,[273, 9],⟨areaIndex (1,3,4),true,(366101/500000)⟩⟩,
   .regular ⟨.polynomial 40,[274, 3],⟨areaIndex (2,3,5),true,(704673/1000000)⟩⟩, .regular ⟨.polynomial 1,[21, 291, 286],⟨areaIndex (1,2,4),true,(20529/50000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(20529/50000)⟩, ⟨areaIndex (2,3,5),true,(704673/1000000)⟩, ⟨areaIndex (1,3,4),true,(366101/500000)⟩,
   ⟨areaIndex (0,3,5),true,(704673/1000000)⟩, ⟨areaIndex (0,3,4),true,(366101/500000)⟩, ⟨areaIndex (5,7,8),true,(104823/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(158799/1000000)⟩, ⟨areaIndex (4,5,7),true,(120421/1000000)⟩, ⟨areaIndex (2,3,8),false,(31541/50000)⟩,
   ⟨areaIndex (2,7,9),true,(31637/250000)⟩, ⟨areaIndex (0,5,8),true,(157949/1000000)⟩, ⟨areaIndex (0,3,8),false,(494709/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 42,[24, 41, 276],⟨areaIndex (1,3,8),true,(89629/250000)⟩⟩, .regular ⟨.polynomial 70,[293, 42, 13],⟨areaIndex (1,4,7),true,(376759/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[22, 8, 278],⟨areaIndex (2,3,8),true,(379659/1000000)⟩⟩, .regular ⟨.polynomial 43,[289, 21, 272],⟨areaIndex (2,5,9),true,(6092/15625)⟩⟩,
   .regular ⟨.polynomial 44,[57, 18, 275],⟨areaIndex (3,4,9),true,(369211/1000000)⟩⟩, .regular ⟨.polynomial 46,[281, 19, 30],⟨areaIndex (3,8,9),true,(305493/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[322, 9, 319, 317, 32],⟨areaIndex (0,2,5),true,(342597/1000000)⟩⟩, .regular ⟨.polynomial 48,[7, 45, 304, 9, 265],⟨areaIndex (1,2,3),true,(31777/200000)⟩⟩,
   .regular ⟨.polynomial 3,[323, 61, 312, 10, 275],⟨areaIndex (1,3,7),true,(22867/200000)⟩⟩, .regular ⟨.polynomial 4,[320, 4, 13, 298, 225],⟨areaIndex (0,3,9),true,(242589/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[321, 25, 314, 11, 276],⟨areaIndex (2,3,7),true,(128461/1000000)⟩⟩, .regular ⟨.polynomial 7,[15, 287, 315, 24, 22],⟨areaIndex (3,4,7),true,(179087/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(179087/1000000)⟩, ⟨areaIndex (2,3,7),true,(128461/1000000)⟩, ⟨areaIndex (0,3,9),true,(242589/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(22867/200000)⟩, ⟨areaIndex (1,2,3),true,(31777/200000)⟩, ⟨areaIndex (0,2,5),true,(342597/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(305493/1000000)⟩, ⟨areaIndex (3,4,9),true,(369211/1000000)⟩, ⟨areaIndex (2,5,9),true,(6092/15625)⟩,
   ⟨areaIndex (2,3,8),true,(379659/1000000)⟩, ⟨areaIndex (1,4,7),true,(376759/1000000)⟩, ⟨areaIndex (1,3,8),true,(89629/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 8,[15, 288, 316, 55, 23],⟨areaIndex (3,5,7),true,(166541/1000000)⟩⟩, .regular ⟨.polynomial 65,[317, 7, 3, 289, 24],⟨areaIndex (3,7,9),true,(103033/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[328, 27, 18, 306, 274],⟨areaIndex (0,4,8),true,(6619/62500)⟩⟩, .regular ⟨.polynomial 52,[308, 50, 287, 330, 307, 18, 282],⟨areaIndex (1,5,8),true,(15369/100000)⟩⟩,
   .regular ⟨.polynomial 11,[302, 6, 285, 327, 12, 51, 282],⟨areaIndex (2,8,9),true,(51179/250000)⟩⟩, .regular ⟨.polynomial 66,[328, 309, 14, 331, 52, 17, 277],⟨areaIndex (0,2,8),true,(236469/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[5, 310, 23, 20, 294, 311, 41],⟨areaIndex (3,5,8),true,(185633/1000000)⟩⟩, .regular ⟨.polynomial 55,[323, 306, 295, 329, 54, 56, 235],⟨areaIndex (0,7,8),true,(30723/200000)⟩⟩,
   .regular ⟨.polynomial 68,[11, 307, 296, 20, 19, 57, 236],⟨areaIndex (1,7,8),true,(158581/1000000)⟩⟩, .regular ⟨.polynomial 16,[56, 17, 15, 14, 11, 307, 238],⟨areaIndex (0,8,9),true,(142191/500000)⟩⟩,
   .regular ⟨.polynomial 71,[14, 293, 311, 20, 319, 10, 38],⟨areaIndex (1,3,9),true,(187527/1000000)⟩⟩, .regular ⟨.polynomial 17,[24, 294, 19, 11, 312, 30, 242],⟨areaIndex (2,4,7),true,(18619/100000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(18619/100000)⟩, ⟨areaIndex (1,3,9),true,(187527/1000000)⟩, ⟨areaIndex (0,8,9),true,(142191/500000)⟩,
   ⟨areaIndex (1,7,8),true,(158581/1000000)⟩, ⟨areaIndex (0,7,8),true,(30723/200000)⟩, ⟨areaIndex (3,5,8),true,(185633/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(236469/1000000)⟩, ⟨areaIndex (2,8,9),true,(51179/250000)⟩, ⟨areaIndex (1,5,8),true,(15369/100000)⟩,
   ⟨areaIndex (0,4,8),true,(6619/62500)⟩, ⟨areaIndex (3,7,9),true,(103033/1000000)⟩, ⟨areaIndex (3,5,7),true,(166541/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 57,[335, 295, 28, 33, 334, 10, 240],⟨areaIndex (0,7,9),true,(228581/1000000)⟩⟩, .regular ⟨.polynomial 23,[329, 5, 301],⟨areaIndex (0,3,8),true,(67923/200000)⟩⟩,
   .regular ⟨.polynomial 24,[11, 6, 38],⟨areaIndex (0,4,7),true,(391871/1000000)⟩⟩, .regular ⟨.polynomial 25,[37, 7, 32],⟨areaIndex (0,5,7),true,(416387/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[19, 7, 304],⟨areaIndex (1,3,8),true,(91479/250000)⟩⟩, .regular ⟨.polynomial 60,[13, 8, 34],⟨areaIndex (1,5,7),true,(208547/500000)⟩⟩,
   .regular ⟨.polynomial 72,[247, 316, 11],⟨areaIndex (2,3,8),false,(628367/1000000)⟩⟩, .regular ⟨.polynomial 28,[20, 37, 307],⟨areaIndex (2,3,8),true,(19013/50000)⟩⟩,
   .regular ⟨.polynomial 29,[318, 15, 301],⟨areaIndex (2,5,9),true,(97679/250000)⟩⟩, .regular ⟨.polynomial 69,[309, 19, 58],⟨areaIndex (3,8,9),true,(307807/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[38],⟨areaIndex (0,1,3),false,(133899/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[303, 322, 20, 17, 10, 44, 306],⟨areaIndex (7,8,9),true,(112459/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(112459/1000000)⟩, ⟨areaIndex (0,1,3),false,(133899/500000)⟩, ⟨areaIndex (3,8,9),true,(307807/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(97679/250000)⟩, ⟨areaIndex (2,3,8),true,(19013/50000)⟩, ⟨areaIndex (2,3,8),false,(628367/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(208547/500000)⟩, ⟨areaIndex (1,3,8),true,(91479/250000)⟩, ⟨areaIndex (0,5,7),true,(416387/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(391871/1000000)⟩, ⟨areaIndex (0,3,8),true,(67923/200000)⟩, ⟨areaIndex (0,7,9),true,(228581/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[303, 24, 9, 340, 351, 38],⟨areaIndex (1,3,7),true,(23/200)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[304, 25, 10, 341, 351, 297],⟨areaIndex (1,4,7),false,(564329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[305, 51, 23, 12, 354, 30, 38],⟨areaIndex (1,2,8),true,(231079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[305, 26, 11, 343, 350, 40],⟨areaIndex (2,3,7),true,(129201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[306, 21, 50, 14, 306],⟨areaIndex (0,5,8),false,(354889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[307, 22, 51, 15, 348, 330, 8],⟨areaIndex (2,8,9),true,(103939/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[53, 318, 22, 346, 308, 1],⟨areaIndex (0,5,7),false,(30797/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,4, false⟩,[54, 319, 23, 347, 353, 259, 330],⟨areaIndex (2,4,7),false,(349887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[55, 320, 24, 348, 47, 25],⟨areaIndex (3,5,7),true,(20921/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,9, true⟩,[56, 321, 25, 349, 35, 11],⟨areaIndex (3,7,9),true,(25867/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[3, 51, 26, 56, 50, 328, 34],⟨areaIndex (3,4,8),true,(223857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[310, 316, 25, 57, 20, 54, 318],⟨areaIndex (4,7,8),true,(417/3125)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(417/3125)⟩, ⟨areaIndex (3,4,8),true,(223857/1000000)⟩, ⟨areaIndex (3,7,9),true,(25867/250000)⟩,
   ⟨areaIndex (3,5,7),true,(20921/125000)⟩, ⟨areaIndex (2,4,7),false,(349887/1000000)⟩, ⟨areaIndex (0,5,7),false,(30797/50000)⟩,
   ⟨areaIndex (2,8,9),true,(103939/500000)⟩, ⟨areaIndex (0,5,8),false,(354889/1000000)⟩, ⟨areaIndex (2,3,7),true,(129201/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(231079/1000000)⟩, ⟨areaIndex (1,4,7),false,(564329/1000000)⟩, ⟨areaIndex (1,3,7),true,(23/200)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[308, 1, 340, 19, 363, 315],⟨areaIndex (0,3,8),false,(245433/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[309, 2, 341, 20, 362, 52, 351],⟨areaIndex (0,5,8),true,(158063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[309, 5, 20, 13, 347, 339, 17],⟨areaIndex (2,7,9),true,(127577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[20, 327, 57, 11, 339, 333, 323],⟨areaIndex (4,5,7),true,(7533/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[305, 323, 6, 40, 20, 339, 10],⟨areaIndex (2,7,8),true,(80569/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[306, 324, 7, 41, 34, 325, 322],⟨areaIndex (5,7,8),true,(105413/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[330, 6],⟨areaIndex (0,3,4),true,(73329/100000)⟩⟩, .regular ⟨.polynomial 38,[331, 1],⟨areaIndex (0,3,5),true,(705263/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[332, 8],⟨areaIndex (1,3,4),true,(73329/100000)⟩⟩, .regular ⟨.polynomial 40,[333, 3],⟨areaIndex (2,3,5),true,(705263/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[19, 350, 345],⟨areaIndex (1,2,4),true,(417079/1000000)⟩⟩, .regular ⟨.polynomial 42,[22, 38, 335],⟨areaIndex (1,3,8),true,(366581/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(366581/1000000)⟩, ⟨areaIndex (1,2,4),true,(417079/1000000)⟩, ⟨areaIndex (2,3,5),true,(705263/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(73329/100000)⟩, ⟨areaIndex (0,3,5),true,(705263/1000000)⟩, ⟨areaIndex (0,3,4),true,(73329/100000)⟩,
   ⟨areaIndex (5,7,8),true,(105413/1000000)⟩, ⟨areaIndex (2,7,8),true,(80569/500000)⟩, ⟨areaIndex (4,5,7),true,(7533/62500)⟩,
   ⟨areaIndex (2,7,9),true,(127577/1000000)⟩, ⟨areaIndex (0,5,8),true,(158063/1000000)⟩, ⟨areaIndex (0,3,8),false,(245433/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 70,[352, 39, 12],⟨areaIndex (1,4,7),true,(385021/1000000)⟩⟩, .regular ⟨.polynomial 62,[21, 8, 337],⟨areaIndex (2,3,8),true,(383339/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[348, 20, 331],⟨areaIndex (2,5,9),true,(196939/500000)⟩⟩, .regular ⟨.polynomial 44,[51, 17, 334],⟨areaIndex (3,4,9),true,(75111/200000)⟩⟩,
   .regular ⟨.polynomial 46,[340, 18, 28],⟨areaIndex (3,8,9),true,(308927/1000000)⟩⟩, .regular ⟨.polynomial 63,[381, 9, 378, 376, 30],⟨areaIndex (0,2,5),true,(345387/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 43, 363, 9, 324],⟨areaIndex (1,2,3),true,(82357/500000)⟩⟩, .regular ⟨.polynomial 3,[382, 55, 371, 10, 334],⟨areaIndex (1,3,7),true,(115121/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[379, 4, 13, 357, 284],⟨areaIndex (0,3,9),true,(9811/40000)⟩⟩, .regular ⟨.polynomial 5,[380, 24, 373, 11, 335],⟨areaIndex (2,3,7),true,(25907/200000)⟩⟩,
   .regular ⟨.polynomial 7,[15, 346, 374, 23, 21],⟨areaIndex (3,4,7),true,(90671/500000)⟩⟩, .regular ⟨.polynomial 8,[15, 347, 375, 52, 22],⟨areaIndex (3,5,7),true,(16879/100000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(16879/100000)⟩, ⟨areaIndex (3,4,7),true,(90671/500000)⟩, ⟨areaIndex (2,3,7),true,(25907/200000)⟩,
   ⟨areaIndex (0,3,9),true,(9811/40000)⟩, ⟨areaIndex (1,3,7),true,(115121/1000000)⟩, ⟨areaIndex (1,2,3),true,(82357/500000)⟩,
   ⟨areaIndex (0,2,5),true,(345387/1000000)⟩, ⟨areaIndex (3,8,9),true,(308927/1000000)⟩, ⟨areaIndex (3,4,9),true,(75111/200000)⟩,
   ⟨areaIndex (2,5,9),true,(196939/500000)⟩, ⟨areaIndex (2,3,8),true,(383339/1000000)⟩, ⟨areaIndex (1,4,7),true,(385021/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 65,[376, 7, 3, 348, 23],⟨areaIndex (3,7,9),true,(104999/1000000)⟩⟩, .regular ⟨.polynomial 50,[387, 26, 18, 365, 333],⟨areaIndex (0,4,8),true,(53227/500000)⟩⟩,
   .regular ⟨.polynomial 52,[367, 48, 346, 389, 366, 18, 341],⟨areaIndex (1,5,8),true,(77253/500000)⟩⟩, .regular ⟨.polynomial 11,[361, 6, 344, 386, 12, 49, 341],⟨areaIndex (2,8,9),true,(20847/100000)⟩⟩,
   .regular ⟨.polynomial 66,[387, 368, 14, 390, 50, 17, 336],⟨areaIndex (0,2,8),true,(60377/250000)⟩⟩, .regular ⟨.polynomial 67,[5, 369, 23, 20, 353, 370, 39],⟨areaIndex (3,5,8),true,(188373/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[382, 365, 354, 388, 52, 54, 294],⟨areaIndex (0,7,8),true,(78169/500000)⟩⟩, .regular ⟨.polynomial 68,[11, 366, 355, 20, 19, 55, 295],⟨areaIndex (1,7,8),true,(10207/62500)⟩⟩,
   .regular ⟨.polynomial 16,[54, 17, 15, 14, 11, 366, 297],⟨areaIndex (0,8,9),true,(9071/31250)⟩⟩, .regular ⟨.polynomial 71,[14, 352, 370, 20, 378, 10, 37],⟨areaIndex (1,3,9),true,(2429/12500)⟩⟩,
   .regular ⟨.polynomial 17,[24, 353, 19, 11, 371, 30, 301],⟨areaIndex (2,4,7),true,(188309/1000000)⟩⟩, .regular ⟨.polynomial 57,[394, 354, 28, 32, 393, 10, 299],⟨areaIndex (0,7,9),true,(28877/125000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(28877/125000)⟩, ⟨areaIndex (2,4,7),true,(188309/1000000)⟩, ⟨areaIndex (1,3,9),true,(2429/12500)⟩,
   ⟨areaIndex (0,8,9),true,(9071/31250)⟩, ⟨areaIndex (1,7,8),true,(10207/62500)⟩, ⟨areaIndex (0,7,8),true,(78169/500000)⟩,
   ⟨areaIndex (3,5,8),true,(188373/1000000)⟩, ⟨areaIndex (0,2,8),true,(60377/250000)⟩, ⟨areaIndex (2,8,9),true,(20847/100000)⟩,
   ⟨areaIndex (1,5,8),true,(77253/500000)⟩, ⟨areaIndex (0,4,8),true,(53227/500000)⟩, ⟨areaIndex (3,7,9),true,(104999/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 73,[7, 10, 371],⟨areaIndex (0,2,4),true,(220481/500000)⟩⟩, .regular ⟨.polynomial 23,[389, 6, 361],⟨areaIndex (0,3,8),true,(171169/500000)⟩⟩,
   .regular ⟨.polynomial 24,[12, 7, 38],⟨areaIndex (0,4,7),true,(49529/125000)⟩⟩, .regular ⟨.polynomial 25,[37, 8, 33],⟨areaIndex (0,5,7),true,(209907/500000)⟩⟩,
   .regular ⟨.polynomial 27,[20, 8, 364],⟨areaIndex (1,3,8),true,(371433/1000000)⟩⟩, .regular ⟨.polynomial 60,[14, 9, 35],⟨areaIndex (1,5,7),true,(423231/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[307, 376, 12],⟨areaIndex (2,3,8),false,(625627/1000000)⟩⟩, .regular ⟨.polynomial 28,[21, 38, 367],⟨areaIndex (2,3,8),true,(383673/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[378, 16, 361],⟨areaIndex (2,5,9),true,(39447/100000)⟩⟩, .regular ⟨.polynomial 69,[369, 20, 57],⟨areaIndex (3,8,9),true,(155229/500000)⟩⟩,
   .regular ⟨.polynomial 31,[39],⟨areaIndex (0,1,3),false,(26671/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[363, 382, 21, 18, 11, 44, 366],⟨areaIndex (7,8,9),true,(22577/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(22577/200000)⟩, ⟨areaIndex (0,1,3),false,(26671/100000)⟩, ⟨areaIndex (3,8,9),true,(155229/500000)⟩,
   ⟨areaIndex (2,5,9),true,(39447/100000)⟩, ⟨areaIndex (2,3,8),true,(383673/1000000)⟩, ⟨areaIndex (2,3,8),false,(625627/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(423231/1000000)⟩, ⟨areaIndex (1,3,8),true,(371433/1000000)⟩, ⟨areaIndex (0,5,7),true,(209907/500000)⟩,
   ⟨areaIndex (0,4,7),true,(49529/125000)⟩, ⟨areaIndex (0,3,8),true,(171169/500000)⟩, ⟨areaIndex (0,2,4),true,(220481/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[363, 25, 9, 400, 411, 39],⟨areaIndex (1,3,7),true,(57769/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[364, 26, 10, 401, 411, 357],⟨areaIndex (1,4,7),false,(561657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[365, 51, 24, 12, 414, 31, 39],⟨areaIndex (1,2,8),true,(3681/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[365, 27, 11, 403, 410, 41],⟨areaIndex (2,3,7),true,(65001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[366, 22, 50, 14, 366],⟨areaIndex (0,5,8),false,(174713/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[367, 23, 51, 15, 414, 360],⟨areaIndex (1,5,8),false,(373207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[368, 24, 52, 16, 409, 391, 9],⟨areaIndex (2,8,9),true,(210259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[54, 379, 24, 407, 369, 2],⟨areaIndex (0,5,7),false,(612837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,5, false⟩,[55, 380, 25, 408, 417, 363, 2],⟨areaIndex (1,5,7),false,(334031/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,4, false⟩,[56, 381, 26, 409, 20, 321, 392],⟨areaIndex (2,4,7),false,(346633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[57, 382, 27, 410, 50, 28],⟨areaIndex (3,5,7),true,(169309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,9, true⟩,[58, 383, 28, 411, 38, 13],⟨areaIndex (3,7,9),true,(105289/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(105289/1000000)⟩, ⟨areaIndex (3,5,7),true,(169309/1000000)⟩, ⟨areaIndex (2,4,7),false,(346633/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(334031/500000)⟩, ⟨areaIndex (0,5,7),false,(612837/1000000)⟩, ⟨areaIndex (2,8,9),true,(210259/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(373207/1000000)⟩, ⟨areaIndex (0,5,8),false,(174713/500000)⟩, ⟨areaIndex (2,3,7),true,(65001/500000)⟩,
   ⟨areaIndex (1,2,8),true,(3681/15625)⟩, ⟨areaIndex (1,4,7),false,(561657/1000000)⟩, ⟨areaIndex (1,3,7),true,(57769/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,1,5, false⟩,[4, 54, 29, 58, 421, 3],⟨areaIndex (1,5,8),false,(366727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[5, 55, 30, 59, 54, 391, 38],⟨areaIndex (3,4,8),true,(706/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[373, 379, 29, 60, 23, 58, 381],⟨areaIndex (4,7,8),true,(134119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[371, 1, 403, 22, 426, 378],⟨areaIndex (0,3,8),false,(488541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[372, 2, 404, 23, 426, 57],⟨areaIndex (0,4,8),true,(26679/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[373, 3, 405, 24, 426, 57, 415],⟨areaIndex (0,5,8),true,(79063/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[373, 7, 24, 17, 411, 403, 21],⟨areaIndex (2,7,9),true,(128177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[24, 391, 62, 15, 403, 397, 387],⟨areaIndex (4,5,7),true,(120649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[369, 387, 8, 45, 24, 403, 13],⟨areaIndex (2,7,8),true,(162591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[370, 388, 9, 46, 39, 389, 386],⟨areaIndex (5,7,8),true,(5289/50000)⟩⟩,
   .regular ⟨.polynomial 37,[394, 7],⟨areaIndex (0,3,4),true,(733969/1000000)⟩⟩, .regular ⟨.polynomial 38,[395, 1],⟨areaIndex (0,3,5),true,(70563/100000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(70563/100000)⟩, ⟨areaIndex (0,3,4),true,(733969/1000000)⟩, ⟨areaIndex (5,7,8),true,(5289/50000)⟩,
   ⟨areaIndex (2,7,8),true,(162591/1000000)⟩, ⟨areaIndex (4,5,7),true,(120649/1000000)⟩, ⟨areaIndex (2,7,9),true,(128177/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(79063/500000)⟩, ⟨areaIndex (0,4,8),true,(26679/250000)⟩, ⟨areaIndex (0,3,8),false,(488541/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(134119/1000000)⟩, ⟨areaIndex (3,4,8),true,(706/3125)⟩, ⟨areaIndex (1,5,8),false,(366727/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 39,[396, 9],⟨areaIndex (1,3,4),true,(733969/1000000)⟩⟩, .regular ⟨.polynomial 40,[397, 3],⟨areaIndex (2,3,5),true,(70563/100000)⟩⟩,
   .regular ⟨.polynomial 74,[45, 9, 409],⟨areaIndex (0,2,4),true,(55153/125000)⟩⟩, .regular ⟨.polynomial 1,[24, 415, 410],⟨areaIndex (1,2,4),true,(26349/62500)⟩⟩,
   .regular ⟨.polynomial 42,[27, 44, 400],⟨areaIndex (1,3,8),true,(7437/20000)⟩⟩, .regular ⟨.polynomial 70,[417, 45, 14],⟨areaIndex (1,4,7),true,(390431/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[26, 9, 402],⟨areaIndex (2,3,8),true,(385593/1000000)⟩⟩, .regular ⟨.polynomial 43,[413, 24, 396],⟨areaIndex (2,5,9),true,(396259/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[57, 20, 399],⟨areaIndex (3,4,9),true,(379631/1000000)⟩⟩, .regular ⟨.polynomial 46,[405, 21, 33],⟨areaIndex (3,8,9),true,(155587/500000)⟩⟩,
   .regular ⟨.polynomial 63,[446, 10, 443, 441, 35],⟨areaIndex (0,2,5),true,(86731/250000)⟩⟩, .regular ⟨.polynomial 48,[7, 49, 428, 10, 389],⟨areaIndex (1,2,3),true,(168957/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(168957/1000000)⟩, ⟨areaIndex (0,2,5),true,(86731/250000)⟩, ⟨areaIndex (3,8,9),true,(155587/500000)⟩,
   ⟨areaIndex (3,4,9),true,(379631/1000000)⟩, ⟨areaIndex (2,5,9),true,(396259/1000000)⟩, ⟨areaIndex (2,3,8),true,(385593/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(390431/1000000)⟩, ⟨areaIndex (1,3,8),true,(7437/20000)⟩, ⟨areaIndex (1,2,4),true,(26349/62500)⟩,
   ⟨areaIndex (0,2,4),true,(55153/125000)⟩, ⟨areaIndex (2,3,5),true,(70563/100000)⟩, ⟨areaIndex (1,3,4),true,(733969/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 3,[447, 61, 436, 11, 399],⟨areaIndex (1,3,7),true,(57807/500000)⟩⟩, .regular ⟨.polynomial 4,[444, 4, 14, 422, 349],⟨areaIndex (0,3,9),true,(123499/500000)⟩⟩,
   .regular ⟨.polynomial 5,[445, 27, 438, 12, 400],⟨areaIndex (2,3,7),true,(32553/250000)⟩⟩, .regular ⟨.polynomial 7,[16, 411, 439, 25, 23],⟨areaIndex (3,4,7),true,(182727/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[16, 412, 440, 58, 24],⟨areaIndex (3,5,7),true,(21273/125000)⟩⟩, .regular ⟨.polynomial 65,[441, 7, 3, 413, 25],⟨areaIndex (3,7,9),true,(21251/200000)⟩⟩,
   .regular ⟨.polynomial 50,[452, 28, 19, 430, 398],⟨areaIndex (0,4,8),true,(26697/250000)⟩⟩, .regular ⟨.polynomial 52,[432, 53, 411, 454, 431, 19, 406],⟨areaIndex (1,5,8),true,(19377/125000)⟩⟩,
   .regular ⟨.polynomial 11,[426, 6, 409, 451, 12, 54, 406],⟨areaIndex (2,8,9),true,(52699/250000)⟩⟩, .regular ⟨.polynomial 66,[452, 433, 14, 455, 55, 17, 401],⟨areaIndex (0,2,8),true,(244857/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[5, 434, 24, 21, 418, 435, 44],⟨areaIndex (3,5,8),true,(190107/1000000)⟩⟩, .regular ⟨.polynomial 55,[447, 430, 419, 20, 57, 60, 359],⟨areaIndex (0,7,8),true,(158319/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(158319/1000000)⟩, ⟨areaIndex (3,5,8),true,(190107/1000000)⟩, ⟨areaIndex (0,2,8),true,(244857/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(52699/250000)⟩, ⟨areaIndex (1,5,8),true,(19377/125000)⟩, ⟨areaIndex (0,4,8),true,(26697/250000)⟩,
   ⟨areaIndex (3,7,9),true,(21251/200000)⟩, ⟨areaIndex (3,5,7),true,(21273/125000)⟩, ⟨areaIndex (3,4,7),true,(182727/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(32553/250000)⟩, ⟨areaIndex (0,3,9),true,(123499/500000)⟩, ⟨areaIndex (1,3,7),true,(57807/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 68,[11, 431, 420, 20, 19, 61, 360],⟨areaIndex (1,7,8),true,(16641/100000)⟩⟩, .regular ⟨.polynomial 16,[59, 17, 15, 14, 11, 431, 362],⟨areaIndex (0,8,9),true,(36739/125000)⟩⟩,
   .regular ⟨.polynomial 71,[14, 417, 435, 20, 443, 10, 40],⟨areaIndex (1,3,9),true,(39821/200000)⟩⟩, .regular ⟨.polynomial 17,[25, 418, 19, 11, 436, 31, 366],⟨areaIndex (2,4,7),true,(47403/250000)⟩⟩,
   .regular ⟨.polynomial 57,[459, 419, 29, 33, 25, 10, 364],⟨areaIndex (0,7,9),true,(116411/500000)⟩⟩, .regular ⟨.polynomial 73,[7, 10, 436],⟨areaIndex (0,2,4),true,(88929/200000)⟩⟩,
   .regular ⟨.polynomial 23,[454, 6, 426],⟨areaIndex (0,3,8),true,(344319/1000000)⟩⟩, .regular ⟨.polynomial 24,[12, 7, 40],⟨areaIndex (0,4,7),true,(199613/500000)⟩⟩,
   .regular ⟨.polynomial 25,[38, 8, 34],⟨areaIndex (0,5,7),true,(16889/40000)⟩⟩, .regular ⟨.polynomial 27,[20, 8, 429],⟨areaIndex (1,3,8),true,(23439/62500)⟩⟩,
   .regular ⟨.polynomial 60,[14, 9, 36],⟨areaIndex (1,5,7),true,(213603/500000)⟩⟩, .regular ⟨.polynomial 72,[372, 441, 12],⟨areaIndex (2,3,8),false,(623893/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(623893/1000000)⟩, ⟨areaIndex (1,5,7),true,(213603/500000)⟩, ⟨areaIndex (1,3,8),true,(23439/62500)⟩,
   ⟨areaIndex (0,5,7),true,(16889/40000)⟩, ⟨areaIndex (0,4,7),true,(199613/500000)⟩, ⟨areaIndex (0,3,8),true,(344319/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(88929/200000)⟩, ⟨areaIndex (0,7,9),true,(116411/500000)⟩, ⟨areaIndex (2,4,7),true,(47403/250000)⟩,
   ⟨areaIndex (1,3,9),true,(39821/200000)⟩, ⟨areaIndex (0,8,9),true,(36739/125000)⟩, ⟨areaIndex (1,7,8),true,(16641/100000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 28,[21, 39, 432],⟨areaIndex (2,3,8),true,(385803/1000000)⟩⟩, .regular ⟨.polynomial 29,[443, 16, 426],⟨areaIndex (2,5,9),true,(99199/250000)⟩⟩,
   .regular ⟨.polynomial 69,[434, 20, 62],⟨areaIndex (3,8,9),true,(15607/50000)⟩⟩, .regular ⟨.polynomial 31,[40],⟨areaIndex (0,1,3),false,(266031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[428, 447, 21, 18, 11, 45, 431],⟨areaIndex (7,8,9),true,(113179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[428, 25, 9, 465, 476, 40],⟨areaIndex (1,3,7),true,(11587/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[429, 26, 10, 466, 476, 422],⟨areaIndex (1,4,7),false,(112003/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[430, 53, 24, 12, 479, 31, 39],⟨areaIndex (1,2,8),true,(47759/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[430, 27, 11, 468, 475, 42],⟨areaIndex (2,3,7),true,(130499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[431, 22, 51, 14, 431],⟨areaIndex (0,5,8),false,(345711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[432, 23, 52, 15, 473, 455, 8],⟨areaIndex (2,8,9),true,(26481/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[55, 443, 23, 471, 433, 1],⟨areaIndex (0,5,7),false,(610857/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(610857/1000000)⟩, ⟨areaIndex (2,8,9),true,(26481/125000)⟩, ⟨areaIndex (0,5,8),false,(345711/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(130499/1000000)⟩, ⟨areaIndex (1,2,8),true,(47759/200000)⟩, ⟨areaIndex (1,4,7),false,(112003/200000)⟩,
   ⟨areaIndex (1,3,7),true,(11587/100000)⟩, ⟨areaIndex (7,8,9),true,(113179/1000000)⟩, ⟨areaIndex (0,1,3),false,(266031/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(15607/50000)⟩, ⟨areaIndex (2,5,9),true,(99199/250000)⟩, ⟨areaIndex (2,3,8),true,(385803/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,1,5, false⟩,[56, 444, 24, 472, 481, 427, 59],⟨areaIndex (1,5,7),false,(133059/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,4, false⟩,[57, 445, 25, 473, 19, 385, 456],⟨areaIndex (2,4,7),false,(6883/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[58, 446, 26, 474, 50, 27],⟨areaIndex (3,5,7),true,(85257/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,9, true⟩,[59, 447, 27, 475, 37, 12],⟨areaIndex (3,7,9),true,(106439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,5, false⟩,[4, 54, 28, 58, 485, 3],⟨areaIndex (1,5,8),false,(90389/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[5, 55, 29, 59, 54, 455, 37],⟨areaIndex (3,4,8),true,(227221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[437, 443, 28, 60, 22, 58, 445],⟨areaIndex (4,7,8),true,(13459/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[435, 1, 467, 21, 490, 442],⟨areaIndex (0,3,8),false,(243537/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[436, 2, 468, 22, 490, 57],⟨areaIndex (0,4,8),true,(106953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[437, 3, 469, 23, 490, 57, 479],⟨areaIndex (0,5,8),true,(31633/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[437, 7, 23, 16, 475, 467, 20],⟨areaIndex (2,7,9),true,(2571/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[23, 455, 62, 14, 467, 461, 451],⟨areaIndex (4,5,7),true,(4829/40000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(4829/40000)⟩, ⟨areaIndex (2,7,9),true,(2571/20000)⟩, ⟨areaIndex (0,5,8),true,(31633/200000)⟩,
   ⟨areaIndex (0,4,8),true,(106953/1000000)⟩, ⟨areaIndex (0,3,8),false,(243537/500000)⟩, ⟨areaIndex (4,7,8),true,(13459/100000)⟩,
   ⟨areaIndex (3,4,8),true,(227221/1000000)⟩, ⟨areaIndex (1,5,8),false,(90389/250000)⟩, ⟨areaIndex (3,7,9),true,(106439/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(85257/500000)⟩, ⟨areaIndex (2,4,7),false,(6883/20000)⟩, ⟨areaIndex (1,5,7),false,(133059/200000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[433, 451, 8, 44, 58, 468, 22],⟨areaIndex (2,5,7),true,(183593/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[434, 452, 9, 45, 24, 468, 14],⟨areaIndex (2,7,8),true,(163529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[435, 453, 10, 46, 39, 454, 451],⟨areaIndex (5,7,8),true,(26503/250000)⟩⟩, .regular ⟨.polynomial 37,[459, 8],⟨areaIndex (0,3,4),true,(18361/25000)⟩⟩,
   .regular ⟨.polynomial 38,[460, 1],⟨areaIndex (0,3,5),true,(352931/500000)⟩⟩, .regular ⟨.polynomial 39,[461, 10],⟨areaIndex (1,3,4),true,(18361/25000)⟩⟩,
   .regular ⟨.polynomial 40,[462, 3],⟨areaIndex (2,3,5),true,(352931/500000)⟩⟩, .regular ⟨.polynomial 74,[45, 10, 474],⟨areaIndex (0,2,4),true,(44481/100000)⟩⟩,
   .regular ⟨.polynomial 1,[24, 480, 475],⟨areaIndex (1,2,4),true,(84959/200000)⟩⟩, .regular ⟨.polynomial 42,[27, 44, 465],⟨areaIndex (1,3,8),true,(4691/12500)⟩⟩,
   .regular ⟨.polynomial 70,[482, 45, 15],⟨areaIndex (1,4,7),true,(197/500)⟩⟩, .regular ⟨.polynomial 62,[26, 9, 467],⟨areaIndex (2,3,8),true,(96757/250000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(96757/250000)⟩, ⟨areaIndex (1,4,7),true,(197/500)⟩, ⟨areaIndex (1,3,8),true,(4691/12500)⟩,
   ⟨areaIndex (1,2,4),true,(84959/200000)⟩, ⟨areaIndex (0,2,4),true,(44481/100000)⟩, ⟨areaIndex (2,3,5),true,(352931/500000)⟩,
   ⟨areaIndex (1,3,4),true,(18361/25000)⟩, ⟨areaIndex (0,3,5),true,(352931/500000)⟩, ⟨areaIndex (0,3,4),true,(18361/25000)⟩,
   ⟨areaIndex (5,7,8),true,(26503/250000)⟩, ⟨areaIndex (2,7,8),true,(163529/1000000)⟩, ⟨areaIndex (2,5,7),true,(183593/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 43,[478, 25, 461],⟨areaIndex (2,5,9),true,(49731/125000)⟩⟩, .regular ⟨.polynomial 44,[57, 21, 464],⟨areaIndex (3,4,9),true,(191083/500000)⟩⟩,
   .regular ⟨.polynomial 46,[470, 22, 33],⟨areaIndex (3,8,9),true,(156309/500000)⟩⟩, .regular ⟨.polynomial 63,[511, 10, 508, 506, 35],⟨areaIndex (0,2,5),true,(347891/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 49, 493, 10, 454],⟨areaIndex (1,2,3),true,(34399/200000)⟩⟩, .regular ⟨.polynomial 3,[512, 61, 501, 11, 464],⟨areaIndex (1,3,7),true,(115923/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[509, 4, 14, 487, 414],⟨areaIndex (0,3,9),true,(62019/250000)⟩⟩, .regular ⟨.polynomial 5,[510, 28, 503, 12, 465],⟨areaIndex (2,3,7),true,(16329/125000)⟩⟩,
   .regular ⟨.polynomial 7,[16, 476, 504, 26, 24],⟨areaIndex (3,4,7),true,(36723/200000)⟩⟩, .regular ⟨.polynomial 8,[16, 477, 505, 58, 25],⟨areaIndex (3,5,7),true,(2673/15625)⟩⟩,
   .regular ⟨.polynomial 65,[506, 7, 3, 478, 26],⟨areaIndex (3,7,9),true,(6691/62500)⟩⟩, .regular ⟨.polynomial 50,[517, 29, 19, 495, 463],⟨areaIndex (0,4,8),true,(26751/250000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(26751/250000)⟩, ⟨areaIndex (3,7,9),true,(6691/62500)⟩, ⟨areaIndex (3,5,7),true,(2673/15625)⟩,
   ⟨areaIndex (3,4,7),true,(36723/200000)⟩, ⟨areaIndex (2,3,7),true,(16329/125000)⟩, ⟨areaIndex (0,3,9),true,(62019/250000)⟩,
   ⟨areaIndex (1,3,7),true,(115923/1000000)⟩, ⟨areaIndex (1,2,3),true,(34399/200000)⟩, ⟨areaIndex (0,2,5),true,(347891/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(156309/500000)⟩, ⟨areaIndex (3,4,9),true,(191083/500000)⟩, ⟨areaIndex (2,5,9),true,(49731/125000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 52,[497, 53, 476, 519, 496, 19, 471],⟨areaIndex (1,5,8),true,(155383/1000000)⟩⟩, .regular ⟨.polynomial 11,[491, 6, 474, 516, 12, 54, 471],⟨areaIndex (2,8,9),true,(26553/125000)⟩⟩,
   .regular ⟨.polynomial 66,[517, 498, 14, 520, 55, 17, 466],⟨areaIndex (0,2,8),true,(247259/1000000)⟩⟩, .regular ⟨.polynomial 67,[5, 499, 24, 21, 483, 500, 44],⟨areaIndex (3,5,8),true,(38241/200000)⟩⟩,
   .regular ⟨.polynomial 55,[512, 495, 484, 20, 57, 60, 424],⟨areaIndex (0,7,8),true,(159921/1000000)⟩⟩, .regular ⟨.polynomial 68,[11, 496, 485, 20, 19, 61, 425],⟨areaIndex (1,7,8),true,(84219/500000)⟩⟩,
   .regular ⟨.polynomial 16,[59, 17, 15, 14, 11, 496, 427],⟨areaIndex (0,8,9),true,(296377/1000000)⟩⟩, .regular ⟨.polynomial 71,[14, 482, 500, 20, 508, 10, 41],⟨areaIndex (1,3,9),true,(202567/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[25, 483, 19, 11, 501, 32, 431],⟨areaIndex (2,4,7),true,(95233/500000)⟩⟩, .regular ⟨.polynomial 57,[524, 484, 29, 34, 25, 10, 429],⟨areaIndex (0,7,9),true,(58577/250000)⟩⟩,
   .regular ⟨.polynomial 23,[518, 5, 490],⟨areaIndex (0,3,8),true,(345921/1000000)⟩⟩, .regular ⟨.polynomial 24,[11, 6, 40],⟨areaIndex (0,4,7),true,(80303/200000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(80303/200000)⟩, ⟨areaIndex (0,3,8),true,(345921/1000000)⟩, ⟨areaIndex (0,7,9),true,(58577/250000)⟩,
   ⟨areaIndex (2,4,7),true,(95233/500000)⟩, ⟨areaIndex (1,3,9),true,(202567/1000000)⟩, ⟨areaIndex (0,8,9),true,(296377/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(84219/500000)⟩, ⟨areaIndex (0,7,8),true,(159921/1000000)⟩, ⟨areaIndex (3,5,8),true,(38241/200000)⟩,
   ⟨areaIndex (0,2,8),true,(247259/1000000)⟩, ⟨areaIndex (2,8,9),true,(26553/125000)⟩, ⟨areaIndex (1,5,8),true,(155383/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 25,[38, 7, 33],⟨areaIndex (0,5,7),true,(212049/500000)⟩⟩, .regular ⟨.polynomial 27,[19, 7, 493],⟨areaIndex (1,3,8),true,(377361/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[13, 8, 35],⟨areaIndex (1,5,7),true,(429833/1000000)⟩⟩, .regular ⟨.polynomial 72,[436, 505, 11],⟨areaIndex (2,3,8),false,(124559/200000)⟩⟩,
   .regular ⟨.polynomial 28,[20, 38, 496],⟨areaIndex (2,3,8),true,(387161/1000000)⟩⟩, .regular ⟨.polynomial 29,[507, 15, 490],⟨areaIndex (2,5,9),true,(49803/125000)⟩⟩,
   .regular ⟨.polynomial 69,[498, 19, 61],⟨areaIndex (3,8,9),true,(62647/200000)⟩⟩, .regular ⟨.polynomial 31,[39],⟨areaIndex (0,1,3),false,(6639/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[492, 511, 20, 17, 10, 45, 495],⟨areaIndex (7,8,9),true,(56701/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[492, 24, 9, 529, 540, 39],⟨areaIndex (1,3,7),true,(116087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[493, 25, 10, 530, 540, 486],⟨areaIndex (1,4,7),false,(558963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[494, 53, 23, 12, 543, 30, 38],⟨areaIndex (1,2,8),true,(120587/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(120587/500000)⟩, ⟨areaIndex (1,4,7),false,(558963/1000000)⟩, ⟨areaIndex (1,3,7),true,(116087/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(56701/500000)⟩, ⟨areaIndex (0,1,3),false,(6639/25000)⟩, ⟨areaIndex (3,8,9),true,(62647/200000)⟩,
   ⟨areaIndex (2,5,9),true,(49803/125000)⟩, ⟨areaIndex (2,3,8),true,(387161/1000000)⟩, ⟨areaIndex (2,3,8),false,(124559/200000)⟩,
   ⟨areaIndex (1,5,7),true,(429833/1000000)⟩, ⟨areaIndex (1,3,8),true,(377361/1000000)⟩, ⟨areaIndex (0,5,7),true,(212049/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[494, 26, 11, 532, 539, 41],⟨areaIndex (2,3,7),true,(2044/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[495, 21, 51, 14, 495],⟨areaIndex (0,5,8),false,(343011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[496, 22, 52, 15, 537, 519, 8],⟨areaIndex (2,8,9),true,(213041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[55, 507, 22, 535, 497, 1],⟨areaIndex (0,5,7),false,(609531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,5, false⟩,[56, 508, 23, 536, 545, 491, 59],⟨areaIndex (1,5,7),false,(663329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[57, 509, 24, 537, 48, 25],⟨areaIndex (3,5,7),true,(85641/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,9, true⟩,[58, 510, 25, 538, 35, 11],⟨areaIndex (3,7,9),true,(53587/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,5, false⟩,[3, 52, 26, 57, 548, 2],⟨areaIndex (1,5,8),false,(1431/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[4, 53, 27, 58, 52, 518, 35],⟨areaIndex (3,4,8),true,(9123/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[500, 506, 26, 59, 21, 57, 508],⟨areaIndex (4,7,8),true,(26987/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[498, 1, 530, 20, 553, 505],⟨areaIndex (0,3,8),false,(15191/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[499, 2, 531, 21, 553, 55],⟨areaIndex (0,4,8),true,(13389/125000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(13389/125000)⟩, ⟨areaIndex (0,3,8),false,(15191/31250)⟩, ⟨areaIndex (4,7,8),true,(26987/200000)⟩,
   ⟨areaIndex (3,4,8),true,(9123/40000)⟩, ⟨areaIndex (1,5,8),false,(1431/4000)⟩, ⟨areaIndex (3,7,9),true,(53587/500000)⟩,
   ⟨areaIndex (3,5,7),true,(85641/500000)⟩, ⟨areaIndex (1,5,7),false,(663329/1000000)⟩, ⟨areaIndex (0,5,7),false,(609531/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(213041/1000000)⟩, ⟨areaIndex (0,5,8),false,(343011/1000000)⟩, ⟨areaIndex (2,3,7),true,(2044/15625)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[500, 3, 532, 22, 553, 55, 542],⟨areaIndex (0,5,8),true,(15819/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[500, 7, 22, 15, 538, 530, 19],⟨areaIndex (2,7,9),true,(128807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[459, 8, 61, 13, 558, 557, 555],⟨areaIndex (0,1,7),true,(58807/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[23, 519, 61, 14, 531, 525, 515],⟨areaIndex (4,5,7),true,(60387/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[497, 515, 9, 43, 23, 531, 13],⟨areaIndex (2,7,8),true,(164179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[498, 516, 10, 44, 37, 517, 514],⟨areaIndex (5,7,8),true,(1327/12500)⟩⟩,
   .regular ⟨.polynomial 37,[522, 8],⟨areaIndex (0,3,4),true,(146957/200000)⟩⟩, .regular ⟨.polynomial 38,[523, 1],⟨areaIndex (0,3,5),true,(70601/100000)⟩⟩,
   .regular ⟨.polynomial 39,[524, 10],⟨areaIndex (1,3,4),true,(146957/200000)⟩⟩, .regular ⟨.polynomial 40,[525, 3],⟨areaIndex (2,3,5),true,(70601/100000)⟩⟩,
   .regular ⟨.polynomial 74,[43, 10, 537],⟨areaIndex (0,2,4),true,(447371/1000000)⟩⟩, .regular ⟨.polynomial 75,[12, 555, 527],⟨areaIndex (0,7,8),false,(18757/62500)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,7,8),false,(18757/62500)⟩, ⟨areaIndex (0,2,4),true,(447371/1000000)⟩, ⟨areaIndex (2,3,5),true,(70601/100000)⟩,
   ⟨areaIndex (1,3,4),true,(146957/200000)⟩, ⟨areaIndex (0,3,5),true,(70601/100000)⟩, ⟨areaIndex (0,3,4),true,(146957/200000)⟩,
   ⟨areaIndex (5,7,8),true,(1327/12500)⟩, ⟨areaIndex (2,7,8),true,(164179/1000000)⟩, ⟨areaIndex (4,5,7),true,(60387/500000)⟩,
   ⟨areaIndex (0,1,7),true,(58807/500000)⟩, ⟨areaIndex (2,7,9),true,(128807/1000000)⟩, ⟨areaIndex (0,5,8),true,(15819/100000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 1,[24, 544, 539],⟨areaIndex (1,2,4),true,(213587/500000)⟩⟩, .regular ⟨.polynomial 42,[27, 43, 529],⟨areaIndex (1,3,8),true,(15101/40000)⟩⟩,
   .regular ⟨.polynomial 62,[25, 9, 530],⟨areaIndex (2,3,8),true,(77599/200000)⟩⟩, .regular ⟨.polynomial 43,[541, 24, 524],⟨areaIndex (2,5,9),true,(399041/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[55, 21, 527],⟨areaIndex (3,4,9),true,(383789/1000000)⟩⟩, .regular ⟨.polynomial 46,[533, 22, 32],⟨areaIndex (3,8,9),true,(39197/125000)⟩⟩,
   .regular ⟨.polynomial 63,[574, 10, 571, 569, 34],⟨areaIndex (0,2,5),true,(4357/12500)⟩⟩, .regular ⟨.polynomial 48,[6, 47, 556, 10, 517],⟨areaIndex (1,2,3),true,(43557/250000)⟩⟩,
   .regular ⟨.polynomial 3,[575, 59, 564, 11, 527],⟨areaIndex (1,3,7),true,(58063/500000)⟩⟩, .regular ⟨.polynomial 4,[572, 4, 14, 550, 477],⟨areaIndex (0,3,9),true,(248771/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[15, 538, 566, 25, 23],⟨areaIndex (3,4,7),true,(11513/62500)⟩⟩, .regular ⟨.polynomial 8,[15, 539, 567, 55, 24],⟨areaIndex (3,5,7),true,(171649/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(171649/1000000)⟩, ⟨areaIndex (3,4,7),true,(11513/62500)⟩, ⟨areaIndex (0,3,9),true,(248771/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(58063/500000)⟩, ⟨areaIndex (1,2,3),true,(43557/250000)⟩, ⟨areaIndex (0,2,5),true,(4357/12500)⟩,
   ⟨areaIndex (3,8,9),true,(39197/125000)⟩, ⟨areaIndex (3,4,9),true,(383789/1000000)⟩, ⟨areaIndex (2,5,9),true,(399041/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(77599/200000)⟩, ⟨areaIndex (1,3,8),true,(15101/40000)⟩, ⟨areaIndex (1,2,4),true,(213587/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 50,[578, 27, 17, 556, 524],⟨areaIndex (0,4,8),true,(107149/1000000)⟩⟩, .regular ⟨.polynomial 76,[569, 40, 51, 541, 13],⟨areaIndex (3,7,9),true,(107749/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[577, 558, 11, 580, 51, 13, 526],⟨areaIndex (0,2,8),true,(124551/500000)⟩⟩, .regular ⟨.polynomial 67,[3, 559, 21, 18, 543, 560, 40],⟨areaIndex (3,5,8),true,(191921/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[572, 555, 544, 17, 53, 55, 484],⟨areaIndex (0,7,8),true,(80541/500000)⟩⟩, .regular ⟨.polynomial 68,[8, 556, 545, 16, 15, 56, 485],⟨areaIndex (1,7,8),true,(169809/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[55, 14, 12, 11, 8, 556, 487],⟨areaIndex (0,8,9),true,(59641/200000)⟩⟩, .regular ⟨.polynomial 17,[21, 542, 15, 8, 560, 27, 490],⟨areaIndex (2,4,7),true,(47767/250000)⟩⟩,
   .regular ⟨.polynomial 57,[583, 543, 25, 30, 21, 6, 488],⟨areaIndex (0,7,9),true,(117721/500000)⟩⟩, .regular ⟨.polynomial 77,[540, 577, 10],⟨areaIndex (0,4,7),false,(55443/100000)⟩⟩,
   .regular ⟨.polynomial 23,[578, 5, 550],⟨areaIndex (0,3,8),true,(173541/500000)⟩⟩, .regular ⟨.polynomial 24,[10, 6, 37],⟨areaIndex (0,4,7),true,(201583/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(201583/500000)⟩, ⟨areaIndex (0,3,8),true,(173541/500000)⟩, ⟨areaIndex (0,4,7),false,(55443/100000)⟩,
   ⟨areaIndex (0,7,9),true,(117721/500000)⟩, ⟨areaIndex (2,4,7),true,(47767/250000)⟩, ⟨areaIndex (0,8,9),true,(59641/200000)⟩,
   ⟨areaIndex (1,7,8),true,(169809/1000000)⟩, ⟨areaIndex (0,7,8),true,(80541/500000)⟩, ⟨areaIndex (3,5,8),true,(191921/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(124551/500000)⟩, ⟨areaIndex (3,7,9),true,(107749/1000000)⟩, ⟨areaIndex (0,4,8),true,(107149/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 27,[15, 6, 552],⟨areaIndex (1,3,8),true,(75787/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[545, 564, 12, 10, 4, 35, 548],⟨areaIndex (7,8,9),true,(113569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[545, 15, 2, 582, 593, 29],⟨areaIndex (1,3,7),true,(23247/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[546, 16, 3, 583, 593, 539],⟨areaIndex (1,4,7),false,(558261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[547, 43, 15, 5, 596, 20, 27],⟨areaIndex (1,2,8),true,(60733/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[547, 13, 40, 6, 547],⟨areaIndex (0,5,8),false,(170567/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[43, 558, 13, 586, 548, 0],⟨areaIndex (0,5,7),false,(152159/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,5, false⟩,[44, 559, 14, 587, 596, 542, 47],⟨areaIndex (1,5,7),false,(330977/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,5, false⟩,[1, 38, 15, 43, 597, 0],⟨areaIndex (1,5,8),false,(8877/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[2, 39, 16, 44, 38, 567, 22],⟨areaIndex (3,4,8),true,(228647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[549, 555, 15, 45, 10, 42, 557],⟨areaIndex (4,7,8),true,(8449/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[547, 1, 579, 10, 602, 554],⟨areaIndex (0,3,8),false,(485467/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(485467/1000000)⟩, ⟨areaIndex (4,7,8),true,(8449/62500)⟩, ⟨areaIndex (3,4,8),true,(228647/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(8877/25000)⟩, ⟨areaIndex (1,5,7),false,(330977/500000)⟩, ⟨areaIndex (0,5,7),false,(152159/250000)⟩,
   ⟨areaIndex (0,5,8),false,(170567/500000)⟩, ⟨areaIndex (1,2,8),true,(60733/250000)⟩, ⟨areaIndex (1,4,7),false,(558261/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(23247/200000)⟩, ⟨areaIndex (7,8,9),true,(113569/1000000)⟩, ⟨areaIndex (1,3,8),true,(75787/200000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[548, 2, 580, 11, 602, 41],⟨areaIndex (0,4,8),true,(107221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[549, 3, 581, 12, 602, 41, 591],⟨areaIndex (0,5,8),true,(31641/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,7, true⟩,[10, 3, 20, 582, 47, 16],⟨areaIndex (0,7,8),false,(74833/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[544, 562, 25, 28, 23, 563, 560],⟨areaIndex (5,7,8),true,(21251/200000)⟩⟩,
   .regular ⟨.polynomial 37,[568, 5],⟨areaIndex (0,3,4),true,(367517/500000)⟩⟩, .regular ⟨.polynomial 38,[569, 1],⟨areaIndex (0,3,5),true,(141221/200000)⟩⟩,
   .regular ⟨.polynomial 39,[570, 7],⟨areaIndex (1,3,4),true,(367517/500000)⟩⟩, .regular ⟨.polynomial 40,[571, 3],⟨areaIndex (2,3,5),true,(141221/200000)⟩⟩,
   .regular ⟨.polynomial 74,[29, 7, 583],⟨areaIndex (0,2,4),true,(449323/1000000)⟩⟩, .regular ⟨.polynomial 1,[16, 589, 584],⟨areaIndex (1,2,4),true,(107233/250000)⟩⟩,
   .regular ⟨.polynomial 42,[19, 28, 574],⟨areaIndex (1,3,8),true,(94761/250000)⟩⟩, .regular ⟨.polynomial 3,[614, 36, 603, 4, 566],⟨areaIndex (1,3,7),true,(116263/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(116263/1000000)⟩, ⟨areaIndex (1,3,8),true,(94761/250000)⟩, ⟨areaIndex (1,2,4),true,(107233/250000)⟩,
   ⟨areaIndex (0,2,4),true,(449323/1000000)⟩, ⟨areaIndex (2,3,5),true,(141221/200000)⟩, ⟨areaIndex (1,3,4),true,(367517/500000)⟩,
   ⟨areaIndex (0,3,5),true,(141221/200000)⟩, ⟨areaIndex (0,3,4),true,(367517/500000)⟩, ⟨areaIndex (5,7,8),true,(21251/200000)⟩,
   ⟨areaIndex (0,7,8),false,(74833/250000)⟩, ⟨areaIndex (0,5,8),true,(31641/200000)⟩, ⟨areaIndex (0,4,8),true,(107221/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 7,[7, 576, 604, 14, 12],⟨areaIndex (3,4,7),true,(18461/100000)⟩⟩, .regular ⟨.polynomial 8,[7, 577, 605, 33, 13],⟨areaIndex (3,5,7),true,(172033/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[606, 24, 29, 578, 11],⟨areaIndex (3,7,9),true,(54217/500000)⟩⟩, .regular ⟨.polynomial 67,[1, 595, 11, 8, 579, 596, 23],⟨areaIndex (3,5,8),true,(192399/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[608, 591, 580, 7, 29, 32, 520],⟨areaIndex (0,7,8),true,(161931/1000000)⟩⟩, .regular ⟨.polynomial 68,[5, 592, 581, 7, 6, 33, 521],⟨areaIndex (1,7,8),true,(170771/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[610, 1, 582],⟨areaIndex (0,3,8),true,(347931/1000000)⟩⟩, .regular ⟨.polynomial 78,[599, 1, 20],⟨areaIndex (1,4,7),true,(79791/200000)⟩⟩,
   .regular ⟨.polynomial 30,[7, 5, 579],⟨areaIndex (3,4,9),true,(96511/250000)⟩⟩, .regular ⟨.polynomial 79,[14],⟨areaIndex (0,1,4),false,(132483/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[576, 6, 20, 3, 576],⟨areaIndex (0,5,8),false,(339807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[23, 587, 6, 615, 577, 0],⟨areaIndex (0,5,7),false,(608021/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(608021/1000000)⟩, ⟨areaIndex (0,5,8),false,(339807/1000000)⟩, ⟨areaIndex (0,1,4),false,(132483/500000)⟩,
   ⟨areaIndex (3,4,9),true,(96511/250000)⟩, ⟨areaIndex (1,4,7),true,(79791/200000)⟩, ⟨areaIndex (0,3,8),true,(347931/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(170771/1000000)⟩, ⟨areaIndex (0,7,8),true,(161931/1000000)⟩, ⟨areaIndex (3,5,8),true,(192399/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(54217/500000)⟩, ⟨areaIndex (3,5,7),true,(172033/1000000)⟩, ⟨areaIndex (3,4,7),true,(18461/100000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,1,5, false⟩,[24, 588, 7, 616, 625, 571, 27],⟨areaIndex (1,5,7),false,(661007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,5, false⟩,[1, 21, 8, 23, 626, 0],⟨areaIndex (1,5,8),false,(176599/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[567, 585, 11, 13, 10, 586, 583],⟨areaIndex (5,7,8),true,(1329/12500)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(1329/12500)⟩, ⟨areaIndex (1,5,8),false,(176599/500000)⟩, ⟨areaIndex (1,5,7),false,(661007/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(132483/500000)⟩, ⟨areaIndex (0,3,4),true,(367517/500000)⟩, ⟨areaIndex (0,3,5),true,(141221/200000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(347931/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(161931/1000000)⟩, ⟨areaIndex (1,2,4),true,(107233/250000)⟩, ⟨areaIndex (1,4,7),true,(79791/200000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),false,(176599/500000)⟩, ⟨areaIndex (2,3,5),true,(141221/200000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(18461/100000)⟩, ⟨areaIndex (3,4,9),true,(96511/250000)⟩,
   ⟨areaIndex (3,5,8),true,(192399/1000000)⟩, ⟨areaIndex (5,7,8),true,(1329/12500)⟩]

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
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hsub : exported.all (state47.contains) = true := by decide +kernel
  intro e he
  exact hb48 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmmmpmmpStage1
