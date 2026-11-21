module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmppppmppm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppppmppmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(575303/1000000)), ((21139/200000),(268081/500000)), ((347/500),(881577/1000000)), ((299/500),(907/1000)), ((347/500),(881577/1000000)), ((299/500),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((254903/1000000),(659789/1000000)), ((13553/62500),(64321/100000)), ((210423/1000000),(268143/500000)), ((134931/250000),(441959/500000)), ((418487/500000),(1)), ((119863/1000000),(538411/1000000))]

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
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) true,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(339828617/500000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(467729/500000)⟩,
   ⟨areaIndex (1,5,9),false,(190242470129/200000000000)⟩, ⟨areaIndex (1,4,9),false,(164757799557/200000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,8),false,(171454016419/250000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,8,9),false,(152811/200000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(274154961/500000000)⟩,
   ⟨areaIndex (0,2,8),false,(737854163553/1000000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(867719446169/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(146976057149/200000000000)⟩, ⟨areaIndex (0,1,3),false,(376573163457/500000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(30109319/200000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(78919/500000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (339828617/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (467729/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (190242470129/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (164757799557/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (171454016419/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (152811/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (274154961/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (737854163553/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (867719446169/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (146976057149/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (376573163457/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (30109319/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (78919/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (347/500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,1,2,4,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 4 2 3 5 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 7 2 4 5 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 2 5 0 3 4 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 5 0 3 4 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 5 1 3 4 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 7 1 4 5 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 3 9 1 4 5 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 7 8 2 3 4 5

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,1,4,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,3,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (3,5,7,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (3,5,8,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (4,5,7,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def terms26 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation30 : Relation := .fan (0,3,5) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (1,2,8) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (1,4,8) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,5,9) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (3,5,7) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (3,5,9) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨2,0,1,5,8⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨8,1,2,4,5⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 1 7 2 3 4 5

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 1 7 2 3 5 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 1 7 2 3 5 9

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (0,4,5,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (1,4,5,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (1,5,7,9)

def clause44 : Clause := [(relation44.index facts true).getD []]

def terms45 : SignedPoly := [((1),[(1,2,8),(1,4,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,4)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms46 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation47 : Relation := .six 2 5 0 4 7 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 4 8 1 3 5 9

def clause48 : Clause := [(relation48.index facts true).getD []]

def terms49 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation50 : Relation := .fan (4,5,7) 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (2,4,5,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def terms53 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms54 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation55 : Relation := .fan (1,3,8) 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 2 7 1 3 5 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (0,2,3) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 1 4 2 3 5 9

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (4,5,8,9)

def clause59 : Clause := [(relation59.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   clause45_holds S hs,
   clause46_holds S hs,
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   clause49_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   clause53_holds S hbox hs,
   clause54_holds S hs,
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 46, 29],⟨areaIndex (1,5,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 39, 32],⟨areaIndex (2,3,8),false,(281729/500000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 40, 31],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 3,[68, 61, 67, 65, 25],⟨areaIndex (0,2,5),true,(61567/500000)⟩⟩,
   .regular ⟨.polynomial 4,[69, 52, 68, 58, 26],⟨areaIndex (1,2,5),true,(107801/1000000)⟩⟩, .regular ⟨.polynomial 5,[70, 45, 67, 56, 14],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 48, 57, 49, 6],⟨areaIndex (1,2,3),true,(109713/1000000)⟩⟩, .regular ⟨.polynomial 7,[51, 44, 49, 48, 9],⟨areaIndex (2,4,9),true,(52157/500000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 38, 57, 50, 10],⟨areaIndex (1,3,9),true,(25429/250000)⟩⟩, .regular ⟨.polynomial 9,[71, 42, 66, 53, 6],⟨areaIndex (0,3,4),true,(14827/100000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 39, 58, 48, 11],⟨areaIndex (1,5,8),true,(7219/31250)⟩⟩, .regular ⟨.polynomial 11,[52, 42, 49, 46, 13],⟨areaIndex (4,5,8),true,(24183/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(24183/250000)⟩, ⟨areaIndex (1,5,8),true,(7219/31250)⟩, ⟨areaIndex (0,3,4),true,(14827/100000)⟩,
   ⟨areaIndex (1,3,9),true,(25429/250000)⟩, ⟨areaIndex (2,4,9),true,(52157/500000)⟩, ⟨areaIndex (1,2,3),true,(109713/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (1,2,5),true,(107801/1000000)⟩, ⟨areaIndex (0,2,5),true,(61567/500000)⟩,
   ⟨areaIndex (2,4,8),false,(509577/1000000)⟩, ⟨areaIndex (2,3,8),false,(281729/500000)⟩, ⟨areaIndex (1,5,8),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[72, 0, 69, 50, 9],⟨areaIndex (0,5,8),true,(2597/25000)⟩⟩, .regular ⟨.polynomial 13,[56, 70, 44, 75, 51, 3, 11],⟨areaIndex (0,4,5),true,(302509/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[55, 59, 2, 67, 52, 61, 11],⟨areaIndex (1,5,7),true,(19523/100000)⟩⟩, .regular ⟨.polynomial 15,[5, 54, 49, 11, 74, 56, 17],⟨areaIndex (0,4,7),true,(95977/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 54, 49, 12, 73, 59, 17],⟨areaIndex (0,3,8),true,(213/1600)⟩⟩, .regular ⟨.polynomial 17,[67, 56, 51, 12, 64, 60, 18],⟨areaIndex (1,3,7),true,(20093/200000)⟩⟩,
   .regular ⟨.polynomial 18,[66, 54, 6, 71, 64, 57, 17],⟨areaIndex (2,4,7),true,(19523/100000)⟩⟩, .regular ⟨.polynomial 19,[7, 10, 8, 51, 65, 49, 24],⟨areaIndex (3,8,9),true,(30957/250000)⟩⟩,
   .regular ⟨.polynomial 20,[64, 47, 55, 56, 63, 48, 21],⟨areaIndex (3,7,8),true,(19103/200000)⟩⟩, .regular ⟨.polynomial 21,[84, 5, 68],⟨areaIndex (0,1,4),true,(281977/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[5, 9, 53],⟨areaIndex (0,3,5),true,(66001/200000)⟩⟩, .regular ⟨.polynomial 23,[54, 2, 50],⟨areaIndex (3,5,7),true,(56303/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(56303/200000)⟩, ⟨areaIndex (0,3,5),true,(66001/200000)⟩, ⟨areaIndex (0,1,4),true,(281977/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(19103/200000)⟩, ⟨areaIndex (3,8,9),true,(30957/250000)⟩, ⟨areaIndex (2,4,7),true,(19523/100000)⟩,
   ⟨areaIndex (1,3,7),true,(20093/200000)⟩, ⟨areaIndex (0,3,8),true,(213/1600)⟩, ⟨areaIndex (0,4,7),true,(95977/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(19523/100000)⟩, ⟨areaIndex (0,4,5),true,(302509/1000000)⟩, ⟨areaIndex (0,5,8),true,(2597/25000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[55, 4, 49],⟨areaIndex (3,5,9),true,(77457/250000)⟩⟩, .regular ⟨.polynomial 25,[13, 53, 52],⟨areaIndex (4,5,7),true,(70683/250000)⟩⟩,
   .regular ⟨.polynomial 26,[12],⟨areaIndex (0,2,5),true,(302509/1000000)⟩⟩, .regular ⟨.polynomial 27,[62],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[51, 10, 87, 91, 85, 74, 61],⟨areaIndex (4,7,8),true,(115967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[47, 65, 85, 90, 19, 73, 62],⟨areaIndex (3,4,7),true,(10317/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[44, 18, 17, 87, 89, 0, 6],⟨areaIndex (3,7,8),true,(29239/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[42, 55, 86, 87, 96, 83, 82],⟨areaIndex (1,2,7),true,(115639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[39, 68, 77, 0, 82, 76, 65],⟨areaIndex (3,4,7),true,(104251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[38, 7, 18, 80, 84, 25, 70],⟨areaIndex (2,7,9),true,(115127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[39, 22, 23, 80, 27, 78, 77],⟨areaIndex (2,3,8),true,(296909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[40, 23, 24, 81, 26, 67, 10],⟨areaIndex (3,8,9),true,(162577/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(162577/1000000)⟩, ⟨areaIndex (2,3,8),true,(296909/1000000)⟩, ⟨areaIndex (2,7,9),true,(115127/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(104251/1000000)⟩, ⟨areaIndex (1,2,7),true,(115639/1000000)⟩, ⟨areaIndex (3,7,8),true,(29239/250000)⟩,
   ⟨areaIndex (3,4,7),true,(10317/100000)⟩, ⟨areaIndex (4,7,8),true,(115967/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(302509/1000000)⟩, ⟨areaIndex (4,5,7),true,(70683/250000)⟩, ⟨areaIndex (3,5,9),true,(77457/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[8, 67, 74, 1, 9, 13],⟨areaIndex (0,5,8),true,(13253/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[9, 68, 75, 2, 31, 52, 49],⟨areaIndex (0,8,9),false,(187903/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[10, 69, 76, 3, 48, 46],⟨areaIndex (1,2,8),false,(671139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[11, 70, 77, 4, 32, 45],⟨areaIndex (1,3,8),false,(57281/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[12, 71, 78, 5, 94, 90, 45],⟨areaIndex (1,4,8),false,(457511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[13, 72, 79, 6, 13],⟨areaIndex (2,3,8),false,(107/200)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[14, 73, 80, 7, 86, 43],⟨areaIndex (2,4,8),false,(483577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[15, 74, 81, 8, 84, 78],⟨areaIndex (4,5,8),true,(99767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[45, 18, 83, 25, 109, 22, 108],⟨areaIndex (0,1,7),true,(22587/200000)⟩⟩, .regular ⟨.polynomial 28,[81, 14],⟨areaIndex (2,3,5),true,(358403/500000)⟩⟩,
   .regular ⟨.polynomial 29,[82, 17],⟨areaIndex (2,4,5),true,(715817/1000000)⟩⟩, .regular ⟨.polynomial 30,[30, 10, 78],⟨areaIndex (0,3,5),true,(71731/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(71731/200000)⟩, ⟨areaIndex (2,4,5),true,(715817/1000000)⟩, ⟨areaIndex (2,3,5),true,(358403/500000)⟩,
   ⟨areaIndex (0,1,7),true,(22587/200000)⟩, ⟨areaIndex (4,5,8),true,(99767/1000000)⟩, ⟨areaIndex (2,4,8),false,(483577/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(107/200)⟩, ⟨areaIndex (1,4,8),false,(457511/1000000)⟩, ⟨areaIndex (1,3,8),false,(57281/100000)⟩,
   ⟨areaIndex (1,2,8),false,(671139/1000000)⟩, ⟨areaIndex (0,8,9),false,(187903/250000)⟩, ⟨areaIndex (0,5,8),true,(13253/100000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[16, 93, 84],⟨areaIndex (1,2,8),true,(301639/1000000)⟩⟩, .regular ⟨.polynomial 31,[10, 94, 85],⟨areaIndex (1,2,7),false,(485139/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[55, 96, 6],⟨areaIndex (1,5,8),false,(50281/100000)⟩⟩, .regular ⟨.polynomial 32,[98, 96, 22],⟨areaIndex (1,4,8),true,(301967/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[91, 18, 78],⟨areaIndex (2,5,9),true,(301127/1000000)⟩⟩, .regular ⟨.polynomial 34,[84, 22, 80],⟨areaIndex (3,5,7),true,(75739/250000)⟩⟩,
   .regular ⟨.polynomial 35,[85, 18, 79],⟨areaIndex (3,5,9),true,(348577/1000000)⟩⟩, .regular ⟨.polynomial 5,[120, 47, 117, 106, 64],⟨areaIndex (0,2,9),true,(11961/125000)⟩⟩,
   .regular ⟨.polynomial 36,[121, 94, 29, 7, 74],⟨areaIndex (1,2,5),true,(9927/62500)⟩⟩, .regular ⟨.polynomial 6,[0, 99, 108, 11, 57],⟨areaIndex (1,2,3),true,(14977/125000)⟩⟩,
   .regular ⟨.polynomial 7,[102, 5, 100, 11, 30],⟨areaIndex (2,4,9),true,(112713/1000000)⟩⟩, .regular ⟨.polynomial 8,[1, 4, 108, 101, 31],⟨areaIndex (1,3,9),true,(117207/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(117207/1000000)⟩, ⟨areaIndex (2,4,9),true,(112713/1000000)⟩, ⟨areaIndex (1,2,3),true,(14977/125000)⟩,
   ⟨areaIndex (1,2,5),true,(9927/62500)⟩, ⟨areaIndex (0,2,9),true,(11961/125000)⟩, ⟨areaIndex (3,5,9),true,(348577/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(75739/250000)⟩, ⟨areaIndex (2,5,9),true,(301127/1000000)⟩, ⟨areaIndex (1,4,8),true,(301967/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(50281/100000)⟩, ⟨areaIndex (1,2,7),false,(485139/1000000)⟩, ⟨areaIndex (1,2,8),true,(301639/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 9,[122, 93, 117, 104, 17],⟨areaIndex (0,3,4),true,(78121/500000)⟩⟩, .regular ⟨.polynomial 37,[34, 92, 13, 99, 33],⟨areaIndex (0,5,8),true,(70671/500000)⟩⟩,
   .regular ⟨.polynomial 11,[15, 93, 100, 97, 34],⟨areaIndex (4,5,8),true,(25501/250000)⟩⟩, .regular ⟨.polynomial 38,[14, 0, 11, 101, 20],⟨areaIndex (1,5,8),true,(118923/500000)⟩⟩,
   .regular ⟨.polynomial 39,[108, 49, 99, 32, 18, 111, 65],⟨areaIndex (1,3,7),true,(57021/500000)⟩⟩, .regular ⟨.polynomial 40,[19, 110, 96, 33, 103, 0, 23],⟨areaIndex (1,5,7),true,(204177/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[11, 34, 13, 1, 108, 0, 38],⟨areaIndex (1,7,9),true,(2581/25000)⟩⟩, .regular ⟨.polynomial 14,[20, 112, 4, 35, 105, 114, 24],⟨areaIndex (1,5,7),true,(6741/31250)⟩⟩,
   .regular ⟨.polynomial 15,[7, 107, 35, 41, 127, 21, 40],⟨areaIndex (0,4,7),true,(124187/1000000)⟩⟩, .regular ⟨.polynomial 16,[8, 107, 102, 42, 126, 23, 70],⟨areaIndex (0,3,8),true,(156977/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[118, 106, 7, 38, 18, 109, 19],⟨areaIndex (2,4,7),true,(103837/500000)⟩⟩, .regular ⟨.polynomial 21,[26, 2, 118],⟨areaIndex (0,1,4),true,(165061/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(165061/500000)⟩, ⟨areaIndex (2,4,7),true,(103837/500000)⟩, ⟨areaIndex (0,3,8),true,(156977/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(124187/1000000)⟩, ⟨areaIndex (1,5,7),true,(6741/31250)⟩, ⟨areaIndex (1,7,9),true,(2581/25000)⟩,
   ⟨areaIndex (1,5,7),true,(204177/1000000)⟩, ⟨areaIndex (1,3,7),true,(57021/500000)⟩, ⟨areaIndex (1,5,8),true,(118923/500000)⟩,
   ⟨areaIndex (4,5,8),true,(25501/250000)⟩, ⟨areaIndex (0,5,8),true,(70671/500000)⟩, ⟨areaIndex (0,3,4),true,(78121/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 22,[2, 10, 103],⟨areaIndex (0,3,5),true,(391319/1000000)⟩⟩, .regular ⟨.polynomial 42,[130, 11, 10],⟨areaIndex (0,4,5),true,(168173/500000)⟩⟩,
   .regular ⟨.polynomial 43,[79, 22, 11],⟨areaIndex (1,5,8),false,(238803/500000)⟩⟩, .regular ⟨.polynomial 44,[7, 8, 101],⟨areaIndex (1,5,9),true,(25747/62500)⟩⟩,
   .regular ⟨.polynomial 25,[13, 47, 103],⟨areaIndex (4,5,7),true,(310971/1000000)⟩⟩, .support 45 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [28, 36] ⟨areaIndex (1,2,4),true,(83369/500000)⟩,
   .support 46 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [29, 38] ⟨areaIndex (1,2,3),true,(132741/1000000)⟩, .regular ⟨.polynomial 26,[5],⟨areaIndex (0,2,5),true,(168173/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[103, 15, 139, 35, 137, 28, 113],⟨areaIndex (4,7,8),true,(118803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[95, 18, 19, 138, 140, 48, 27],⟨areaIndex (3,7,8),true,(60107/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[44, 106, 137, 138, 147, 33, 133],⟨areaIndex (1,2,7),true,(23763/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[44, 119, 128, 0, 133, 127, 116],⟨areaIndex (3,4,7),true,(104497/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(104497/1000000)⟩, ⟨areaIndex (1,2,7),true,(23763/200000)⟩, ⟨areaIndex (3,7,8),true,(60107/500000)⟩,
   ⟨areaIndex (4,7,8),true,(118803/1000000)⟩, ⟨areaIndex (0,2,5),true,(168173/500000)⟩, ⟨areaIndex (1,2,3),true,(132741/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(83369/500000)⟩, ⟨areaIndex (4,5,7),true,(310971/1000000)⟩, ⟨areaIndex (1,5,9),true,(25747/62500)⟩,
   ⟨areaIndex (1,5,8),false,(238803/500000)⟩, ⟨areaIndex (0,4,5),true,(168173/500000)⟩, ⟨areaIndex (0,3,5),true,(391319/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[89, 7, 16, 131, 135, 25, 31],⟨areaIndex (2,7,9),true,(119779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[90, 22, 21, 33, 6, 129, 39],⟨areaIndex (2,3,8),true,(81261/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[91, 23, 22, 34, 26, 118, 31],⟨areaIndex (3,8,9),true,(183343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[59, 118, 125, 1, 7, 14],⟨areaIndex (0,5,8),true,(7743/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[60, 119, 126, 2, 32, 103, 100],⟨areaIndex (0,8,9),false,(751473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[61, 120, 127, 3, 10, 95],⟨areaIndex (1,3,8),false,(35653/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[62, 121, 128, 4, 12, 140, 95],⟨areaIndex (1,4,8),false,(456599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[92, 14, 130, 20, 156, 19, 155],⟨areaIndex (0,1,7),true,(59007/500000)⟩⟩,
   .regular ⟨.polynomial 28,[128, 10],⟨areaIndex (2,3,5),true,(11251/15625)⟩⟩, .regular ⟨.polynomial 29,[129, 12],⟨areaIndex (2,4,5),true,(718653/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[24, 6, 125],⟨areaIndex (0,3,5),true,(404837/1000000)⟩⟩, .regular ⟨.polynomial 31,[12, 140, 131],⟨areaIndex (1,2,8),true,(60963/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(60963/200000)⟩, ⟨areaIndex (0,3,5),true,(404837/1000000)⟩, ⟨areaIndex (2,4,5),true,(718653/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(11251/15625)⟩, ⟨areaIndex (0,1,7),true,(59007/500000)⟩, ⟨areaIndex (1,4,8),false,(456599/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(35653/62500)⟩, ⟨areaIndex (0,8,9),false,(751473/1000000)⟩, ⟨areaIndex (0,5,8),true,(7743/50000)⟩,
   ⟨areaIndex (3,8,9),true,(183343/1000000)⟩, ⟨areaIndex (2,3,8),true,(81261/250000)⟩, ⟨areaIndex (2,7,9),true,(119779/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 32,[143, 141, 15],⟨areaIndex (1,4,8),true,(304803/1000000)⟩⟩, .regular ⟨.polynomial 33,[136, 12, 123],⟨areaIndex (2,5,9),true,(305779/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[129, 16, 125],⟨areaIndex (3,5,7),true,(153107/500000)⟩⟩, .regular ⟨.polynomial 35,[130, 12, 124],⟨areaIndex (3,5,9),true,(369343/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[144, 2, 142, 6, 72],⟨areaIndex (2,4,9),true,(113611/1000000)⟩⟩, .regular ⟨.polynomial 8,[22, 1, 150, 143, 73],⟨areaIndex (1,3,9),true,(125213/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[22, 133, 7, 140, 74],⟨areaIndex (0,5,8),true,(79509/500000)⟩⟩, .regular ⟨.polynomial 11,[9, 134, 141, 138, 75],⟨areaIndex (4,5,8),true,(20459/200000)⟩⟩,
   .regular ⟨.polynomial 38,[8, 0, 7, 142, 61],⟨areaIndex (1,5,8),true,(15021/62500)⟩⟩, .regular ⟨.polynomial 39,[149, 37, 140, 22, 12, 152, 106],⟨areaIndex (1,3,7),true,(3671/31250)⟩⟩,
   .regular ⟨.polynomial 41,[6, 23, 8, 0, 148, 38, 78],⟨areaIndex (1,7,9),true,(13763/125000)⟩⟩, .regular ⟨.polynomial 14,[13, 152, 3, 24, 145, 154, 64],⟨areaIndex (1,5,7),true,(216999/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(216999/1000000)⟩, ⟨areaIndex (1,7,9),true,(13763/125000)⟩, ⟨areaIndex (1,3,7),true,(3671/31250)⟩,
   ⟨areaIndex (1,5,8),true,(15021/62500)⟩, ⟨areaIndex (4,5,8),true,(20459/200000)⟩, ⟨areaIndex (0,5,8),true,(79509/500000)⟩,
   ⟨areaIndex (1,3,9),true,(125213/1000000)⟩, ⟨areaIndex (2,4,9),true,(113611/1000000)⟩, ⟨areaIndex (3,5,9),true,(369343/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(153107/500000)⟩, ⟨areaIndex (2,5,9),true,(305779/1000000)⟩, ⟨areaIndex (1,4,8),true,(304803/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 15,[47, 147, 24, 28, 167, 14, 80],⟨areaIndex (0,4,7),true,(128459/1000000)⟩⟩, .regular ⟨.polynomial 16,[48, 147, 142, 29, 166, 16, 110],⟨areaIndex (0,3,8),true,(16089/100000)⟩⟩,
   .regular ⟨.polynomial 47,[1, 148, 29, 30, 167, 149, 111],⟨areaIndex (0,7,8),true,(95791/1000000)⟩⟩, .regular ⟨.polynomial 18,[159, 147, 7, 28, 14, 150, 36],⟨areaIndex (2,4,7),true,(6873/31250)⟩⟩,
   .regular ⟨.polynomial 48,[12, 15, 36, 145, 10, 8, 118],⟨areaIndex (4,8,9),true,(82661/500000)⟩⟩, .regular ⟨.polynomial 21,[21, 4, 160],⟨areaIndex (0,1,4),true,(339473/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 11, 145],⟨areaIndex (0,3,5),true,(103227/250000)⟩⟩, .regular ⟨.polynomial 42,[172, 12, 11],⟨areaIndex (0,4,5),true,(354313/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[121, 19, 12],⟨areaIndex (1,5,8),false,(474479/1000000)⟩⟩, .regular ⟨.polynomial 44,[9, 10, 143],⟨areaIndex (1,5,9),true,(420103/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 37, 145],⟨areaIndex (4,5,7),true,(157049/500000)⟩⟩, .regular ⟨.polynomial 49,[21],⟨areaIndex (4,5,9),false,(694221/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(694221/1000000)⟩, ⟨areaIndex (4,5,7),true,(157049/500000)⟩, ⟨areaIndex (1,5,9),true,(420103/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(474479/1000000)⟩, ⟨areaIndex (0,4,5),true,(354313/1000000)⟩, ⟨areaIndex (0,3,5),true,(103227/250000)⟩,
   ⟨areaIndex (0,1,4),true,(339473/1000000)⟩, ⟨areaIndex (4,8,9),true,(82661/500000)⟩, ⟨areaIndex (2,4,7),true,(6873/31250)⟩,
   ⟨areaIndex (0,7,8),true,(95791/1000000)⟩, ⟨areaIndex (0,3,8),true,(16089/100000)⟩, ⟨areaIndex (0,4,7),true,(128459/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.support 45 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [24, 29] ⟨areaIndex (1,2,4),true,(33753/200000)⟩, .support 46 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [25, 31] ⟨areaIndex (1,2,3),true,(134843/1000000)⟩,
   .regular ⟨.polynomial 26,[6],⟨areaIndex (0,2,5),true,(354313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[146, 17, 182, 31, 180, 26, 156],⟨areaIndex (4,7,8),true,(119153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[138, 20, 21, 181, 183, 40, 25],⟨areaIndex (3,7,8),true,(120911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[36, 149, 180, 14, 190, 29, 176],⟨areaIndex (1,2,7),true,(119213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[131, 7, 18, 173, 177, 25, 28],⟨areaIndex (2,7,9),true,(3013/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[132, 23, 22, 30, 192, 147, 146],⟨areaIndex (0,2,8),false,(731957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[133, 24, 23, 31, 6, 172, 35],⟨areaIndex (2,3,8),true,(41043/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[134, 25, 24, 32, 27, 161, 29],⟨areaIndex (3,8,9),true,(96141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[102, 161, 168, 1, 7, 15],⟨areaIndex (0,5,8),true,(163343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[103, 162, 169, 2, 9, 137],⟨areaIndex (1,3,8),false,(570233/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(570233/1000000)⟩, ⟨areaIndex (0,5,8),true,(163343/1000000)⟩, ⟨areaIndex (3,8,9),true,(96141/500000)⟩,
   ⟨areaIndex (2,3,8),true,(41043/125000)⟩, ⟨areaIndex (0,2,8),false,(731957/1000000)⟩, ⟨areaIndex (2,7,9),true,(3013/25000)⟩,
   ⟨areaIndex (1,2,7),true,(119213/1000000)⟩, ⟨areaIndex (3,7,8),true,(120911/1000000)⟩, ⟨areaIndex (4,7,8),true,(119153/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(354313/1000000)⟩, ⟨areaIndex (1,2,3),true,(134843/1000000)⟩, ⟨areaIndex (1,2,4),true,(33753/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[104, 163, 170, 3, 11, 182, 137],⟨areaIndex (1,4,8),false,(456391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[134, 14, 172, 21, 198, 19, 197],⟨areaIndex (0,1,7),true,(119001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[14, 159, 21, 30, 147, 146],⟨areaIndex (0,8,9),false,(750447/1000000)⟩⟩, .regular ⟨.polynomial 28,[171, 10],⟨areaIndex (2,3,5),true,(720761/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[172, 12],⟨areaIndex (2,4,5),true,(719003/1000000)⟩⟩, .regular ⟨.polynomial 30,[27, 6, 168],⟨areaIndex (0,3,5),true,(417233/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[12, 183, 174],⟨areaIndex (1,2,8),true,(305213/1000000)⟩⟩, .regular ⟨.polynomial 32,[186, 184, 15],⟨areaIndex (1,4,8),true,(305153/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[179, 13, 166],⟨areaIndex (2,5,9),true,(7663/25000)⟩⟩, .regular ⟨.polynomial 34,[172, 16, 168],⟨areaIndex (3,5,7),true,(306911/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[173, 12, 167],⟨areaIndex (3,5,9),true,(189141/500000)⟩⟩, .regular ⟨.polynomial 36,[208, 181, 20, 4, 15],⟨areaIndex (1,2,5),true,(18319/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(18319/100000)⟩, ⟨areaIndex (3,5,9),true,(189141/500000)⟩, ⟨areaIndex (3,5,7),true,(306911/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(7663/25000)⟩, ⟨areaIndex (1,4,8),true,(305153/1000000)⟩, ⟨areaIndex (1,2,8),true,(305213/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(417233/1000000)⟩, ⟨areaIndex (2,4,5),true,(719003/1000000)⟩, ⟨areaIndex (2,3,5),true,(720761/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(750447/1000000)⟩, ⟨areaIndex (0,1,7),true,(119001/1000000)⟩, ⟨areaIndex (1,4,8),false,(456391/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 7,[188, 3, 186, 7, 116],⟨areaIndex (2,4,9),true,(7109/62500)⟩⟩, .regular ⟨.polynomial 8,[23, 2, 194, 187, 117],⟨areaIndex (1,3,9),true,(63699/500000)⟩⟩,
   .regular ⟨.polynomial 37,[23, 177, 8, 184, 118],⟨areaIndex (0,5,8),true,(164673/1000000)⟩⟩, .regular ⟨.polynomial 10,[3, 43, 195, 185, 148],⟨areaIndex (1,5,8),true,(60223/250000)⟩⟩,
   .regular ⟨.polynomial 11,[11, 179, 186, 183, 120],⟨areaIndex (4,5,8),true,(102331/1000000)⟩⟩, .regular ⟨.polynomial 39,[193, 41, 184, 23, 13, 196, 150],⟨areaIndex (1,3,7),true,(368/3125)⟩⟩,
   .regular ⟨.polynomial 41,[7, 24, 9, 0, 192, 42, 122],⟨areaIndex (1,7,9),true,(111767/1000000)⟩⟩, .regular ⟨.polynomial 14,[14, 196, 2, 25, 189, 198, 108],⟨areaIndex (1,5,7),true,(217159/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[91, 191, 68, 29, 211, 15, 124],⟨areaIndex (0,4,7),true,(32641/250000)⟩⟩, .regular ⟨.polynomial 16,[92, 191, 186, 30, 210, 17, 154],⟨areaIndex (0,3,8),true,(162859/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[1, 192, 30, 31, 211, 193, 155],⟨areaIndex (0,7,8),true,(4951/50000)⟩⟩, .regular ⟨.polynomial 18,[203, 191, 6, 29, 15, 194, 38],⟨areaIndex (2,4,7),true,(221549/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(221549/1000000)⟩, ⟨areaIndex (0,7,8),true,(4951/50000)⟩, ⟨areaIndex (0,3,8),true,(162859/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(32641/250000)⟩, ⟨areaIndex (1,5,7),true,(217159/1000000)⟩, ⟨areaIndex (1,7,9),true,(111767/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(368/3125)⟩, ⟨areaIndex (4,5,8),true,(102331/1000000)⟩, ⟨areaIndex (1,5,8),true,(60223/250000)⟩,
   ⟨areaIndex (0,5,8),true,(164673/1000000)⟩, ⟨areaIndex (1,3,9),true,(63699/500000)⟩, ⟨areaIndex (2,4,9),true,(7109/62500)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 48,[13, 16, 38, 189, 10, 7, 162],⟨areaIndex (4,8,9),true,(169203/1000000)⟩⟩, .regular ⟨.polynomial 21,[23, 4, 204],⟨areaIndex (0,1,4),true,(68513/200000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 11, 189],⟨areaIndex (0,3,5),true,(105133/250000)⟩⟩, .regular ⟨.polynomial 42,[216, 12, 10],⟨areaIndex (0,4,5),true,(90001/250000)⟩⟩,
   .regular ⟨.polynomial 43,[165, 20, 11],⟨areaIndex (1,5,8),false,(474093/1000000)⟩⟩, .regular ⟨.polynomial 44,[9, 10, 187],⟨areaIndex (1,5,9),true,(210963/500000)⟩⟩,
   .regular ⟨.polynomial 25,[13, 38, 189],⟨areaIndex (4,5,7),true,(78621/250000)⟩⟩, .regular ⟨.polynomial 49,[22],⟨areaIndex (4,5,9),false,(17337/25000)⟩⟩,
   .support 45 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [25, 31] ⟨areaIndex (1,2,4),true,(21131/125000)⟩, .support 46 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [26, 33] ⟨areaIndex (1,2,3),true,(135083/1000000)⟩,
   .regular ⟨.polynomial 26,[6],⟨areaIndex (0,2,5),true,(90001/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[190, 17, 226, 33, 224, 27, 200],⟨areaIndex (4,7,8),true,(119197/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(119197/1000000)⟩, ⟨areaIndex (0,2,5),true,(90001/250000)⟩, ⟨areaIndex (1,2,3),true,(135083/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(21131/125000)⟩, ⟨areaIndex (4,5,9),false,(17337/25000)⟩, ⟨areaIndex (4,5,7),true,(78621/250000)⟩,
   ⟨areaIndex (1,5,9),true,(210963/500000)⟩, ⟨areaIndex (1,5,8),false,(474093/1000000)⟩, ⟨areaIndex (0,4,5),true,(90001/250000)⟩,
   ⟨areaIndex (0,3,5),true,(105133/250000)⟩, ⟨areaIndex (0,1,4),true,(68513/200000)⟩, ⟨areaIndex (4,8,9),true,(169203/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[182, 19, 21, 225, 227, 84, 26],⟨areaIndex (3,7,8),true,(121079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[34, 193, 224, 14, 234, 30, 220],⟨areaIndex (1,2,7),true,(59649/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[175, 7, 18, 217, 221, 25, 29],⟨areaIndex (2,7,9),true,(60317/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[176, 22, 23, 31, 236, 191, 190],⟨areaIndex (0,2,8),false,(1171/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[177, 23, 24, 32, 6, 216, 36],⟨areaIndex (2,3,8),true,(82213/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[178, 24, 25, 33, 27, 205, 30],⟨areaIndex (3,8,9),true,(195741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[146, 205, 212, 1, 7, 15],⟨areaIndex (0,5,8),true,(2598/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[147, 206, 213, 2, 9, 181],⟨areaIndex (1,3,8),false,(17819/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[148, 207, 214, 3, 11, 226, 181],⟨areaIndex (1,4,8),false,(228181/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[178, 14, 216, 21, 242, 19, 241],⟨areaIndex (0,1,7),true,(119327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[179, 15, 217, 22, 240, 11],⟨areaIndex (0,2,7),true,(40921/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[15, 204, 22, 30, 192, 191],⟨areaIndex (0,8,9),false,(750263/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(750263/1000000)⟩, ⟨areaIndex (0,2,7),true,(40921/250000)⟩, ⟨areaIndex (0,1,7),true,(119327/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(228181/500000)⟩, ⟨areaIndex (1,3,8),false,(17819/31250)⟩, ⟨areaIndex (0,5,8),true,(2598/15625)⟩,
   ⟨areaIndex (3,8,9),true,(195741/1000000)⟩, ⟨areaIndex (2,3,8),true,(82213/250000)⟩, ⟨areaIndex (0,2,8),false,(1171/1600)⟩,
   ⟨areaIndex (2,7,9),true,(60317/500000)⟩, ⟨areaIndex (1,2,7),true,(59649/500000)⟩, ⟨areaIndex (3,7,8),true,(121079/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 28,[216, 11],⟨areaIndex (2,3,5),true,(720929/1000000)⟩⟩, .regular ⟨.polynomial 29,[217, 13],⟨areaIndex (2,4,5),true,(719047/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[28, 7, 213],⟨areaIndex (0,3,5),true,(422131/1000000)⟩⟩, .regular ⟨.polynomial 31,[13, 228, 219],⟨areaIndex (1,2,8),true,(152649/500000)⟩⟩,
   .regular ⟨.polynomial 32,[231, 229, 16],⟨areaIndex (1,4,8),true,(305197/1000000)⟩⟩, .regular ⟨.polynomial 33,[224, 14, 211],⟨areaIndex (2,5,9),true,(153317/500000)⟩⟩,
   .regular ⟨.polynomial 34,[217, 17, 213],⟨areaIndex (3,5,7),true,(307079/1000000)⟩⟩, .regular ⟨.polynomial 35,[218, 13, 212],⟨areaIndex (3,5,9),true,(381741/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[253, 226, 21, 4, 16],⟨areaIndex (1,2,5),true,(92813/500000)⟩⟩, .regular ⟨.polynomial 7,[233, 3, 231, 7, 161],⟨areaIndex (2,4,9),true,(113763/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[24, 2, 239, 232, 162],⟨areaIndex (1,3,9),true,(64007/500000)⟩⟩, .regular ⟨.polynomial 37,[24, 222, 8, 229, 163],⟨areaIndex (0,5,8),true,(166763/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(166763/1000000)⟩, ⟨areaIndex (1,3,9),true,(64007/500000)⟩, ⟨areaIndex (2,4,9),true,(113763/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(92813/500000)⟩, ⟨areaIndex (3,5,9),true,(381741/1000000)⟩, ⟨areaIndex (3,5,7),true,(307079/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(153317/500000)⟩, ⟨areaIndex (1,4,8),true,(305197/1000000)⟩, ⟨areaIndex (1,2,8),true,(152649/500000)⟩,
   ⟨areaIndex (0,3,5),true,(422131/1000000)⟩, ⟨areaIndex (2,4,5),true,(719047/1000000)⟩, ⟨areaIndex (2,3,5),true,(720929/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 10,[3, 43, 240, 230, 193],⟨areaIndex (1,5,8),true,(120591/500000)⟩⟩, .regular ⟨.polynomial 11,[11, 224, 231, 228, 165],⟨areaIndex (4,5,8),true,(20467/200000)⟩⟩,
   .regular ⟨.polynomial 39,[238, 42, 229, 24, 13, 241, 195],⟨areaIndex (1,3,7),true,(117809/1000000)⟩⟩, .regular ⟨.polynomial 41,[7, 25, 9, 0, 237, 43, 167],⟨areaIndex (1,7,9),true,(22461/200000)⟩⟩,
   .regular ⟨.polynomial 14,[14, 241, 2, 26, 234, 243, 153],⟨areaIndex (1,5,7),true,(217187/1000000)⟩⟩, .regular ⟨.polynomial 15,[136, 236, 113, 30, 256, 15, 169],⟨areaIndex (0,4,7),true,(5249/40000)⟩⟩,
   .regular ⟨.polynomial 16,[137, 236, 231, 31, 255, 17, 199],⟨areaIndex (0,3,8),true,(163477/1000000)⟩⟩, .regular ⟨.polynomial 47,[1, 237, 31, 32, 256, 238, 200],⟨areaIndex (0,7,8),true,(6251/62500)⟩⟩,
   .regular ⟨.polynomial 18,[248, 236, 6, 30, 15, 239, 39],⟨areaIndex (2,4,7),true,(221757/1000000)⟩⟩, .regular ⟨.polynomial 48,[13, 16, 39, 234, 10, 7, 207],⟨areaIndex (4,8,9),true,(170521/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[24, 4, 249],⟨areaIndex (0,1,4),true,(5368/15625)⟩⟩, .regular ⟨.polynomial 22,[4, 11, 234],⟨areaIndex (0,3,5),true,(10581/25000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(10581/25000)⟩, ⟨areaIndex (0,1,4),true,(5368/15625)⟩, ⟨areaIndex (4,8,9),true,(170521/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(221757/1000000)⟩, ⟨areaIndex (0,7,8),true,(6251/62500)⟩, ⟨areaIndex (0,3,8),true,(163477/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(5249/40000)⟩, ⟨areaIndex (1,5,7),true,(217187/1000000)⟩, ⟨areaIndex (1,7,9),true,(22461/200000)⟩,
   ⟨areaIndex (1,3,7),true,(117809/1000000)⟩, ⟨areaIndex (4,5,8),true,(20467/200000)⟩, ⟨areaIndex (1,5,8),true,(120591/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 42,[261, 12, 10],⟨areaIndex (0,4,5),true,(181049/500000)⟩⟩, .regular ⟨.polynomial 43,[210, 20, 11],⟨areaIndex (1,5,8),false,(94809/200000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 10, 232],⟨areaIndex (1,5,9),true,(105623/250000)⟩⟩, .regular ⟨.polynomial 25,[13, 39, 234],⟨areaIndex (4,5,7),true,(78633/250000)⟩⟩,
   .regular ⟨.polynomial 49,[22],⟨areaIndex (4,5,9),false,(346683/500000)⟩⟩, .support 45 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [25, 32] ⟨areaIndex (1,2,4),true,(10569/62500)⟩,
   .support 46 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [26, 34] ⟨areaIndex (1,2,3),true,(16891/125000)⟩, .regular ⟨.polynomial 26,[6],⟨areaIndex (0,2,5),true,(181049/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[235, 17, 271, 34, 269, 27, 245],⟨areaIndex (4,7,8),true,(59601/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[41, 249, 13, 34, 152, 257, 246],⟨areaIndex (3,4,7),true,(10451/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[228, 20, 22, 271, 273, 0, 27],⟨areaIndex (3,7,8),true,(121133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[35, 239, 270, 15, 280, 31, 266],⟨areaIndex (1,2,7),true,(23863/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(23863/200000)⟩, ⟨areaIndex (3,7,8),true,(121133/1000000)⟩, ⟨areaIndex (3,4,7),true,(10451/100000)⟩,
   ⟨areaIndex (4,7,8),true,(59601/500000)⟩, ⟨areaIndex (0,2,5),true,(181049/500000)⟩, ⟨areaIndex (1,2,3),true,(16891/125000)⟩,
   ⟨areaIndex (1,2,4),true,(10569/62500)⟩, ⟨areaIndex (4,5,9),false,(346683/500000)⟩, ⟨areaIndex (4,5,7),true,(78633/250000)⟩,
   ⟨areaIndex (1,5,9),true,(105623/250000)⟩, ⟨areaIndex (1,5,8),false,(94809/200000)⟩, ⟨areaIndex (0,4,5),true,(181049/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[221, 8, 19, 263, 267, 26, 30],⟨areaIndex (2,7,9),true,(30163/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[222, 23, 24, 32, 282, 237, 236],⟨areaIndex (0,2,8),false,(146373/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[223, 24, 25, 33, 7, 262, 37],⟨areaIndex (2,3,8),true,(164473/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[224, 25, 26, 34, 28, 251, 31],⟨areaIndex (3,8,9),true,(6157/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[192, 251, 258, 1, 8, 16],⟨areaIndex (0,5,8),true,(167319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[193, 252, 259, 2, 10, 227],⟨areaIndex (1,3,8),false,(142551/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[194, 253, 260, 3, 12, 272, 227],⟨areaIndex (1,4,8),false,(114089/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[224, 15, 262, 22, 288, 20, 287],⟨areaIndex (0,1,7),true,(119431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[225, 16, 263, 23, 286, 12],⟨areaIndex (0,2,7),true,(20537/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[16, 250, 23, 31, 238, 237],⟨areaIndex (0,8,9),false,(750237/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[262, 11],⟨areaIndex (2,3,5),true,(720983/1000000)⟩⟩, .regular ⟨.polynomial 29,[263, 14],⟨areaIndex (2,4,5),true,(179763/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(179763/250000)⟩, ⟨areaIndex (2,3,5),true,(720983/1000000)⟩, ⟨areaIndex (0,8,9),false,(750237/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(20537/125000)⟩, ⟨areaIndex (0,1,7),true,(119431/1000000)⟩, ⟨areaIndex (1,4,8),false,(114089/250000)⟩,
   ⟨areaIndex (1,3,8),false,(142551/250000)⟩, ⟨areaIndex (0,5,8),true,(167319/1000000)⟩, ⟨areaIndex (3,8,9),true,(6157/31250)⟩,
   ⟨areaIndex (2,3,8),true,(164473/500000)⟩, ⟨areaIndex (0,2,8),false,(146373/200000)⟩, ⟨areaIndex (2,7,9),true,(30163/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 30,[29, 7, 259],⟨areaIndex (0,3,5),true,(105949/250000)⟩⟩, .regular ⟨.polynomial 31,[13, 274, 265],⟨areaIndex (1,2,8),true,(61063/200000)⟩⟩,
   .regular ⟨.polynomial 32,[277, 275, 17],⟨areaIndex (1,4,8),true,(152601/500000)⟩⟩, .regular ⟨.polynomial 33,[270, 14, 257],⟨areaIndex (2,5,9),true,(76663/250000)⟩⟩,
   .regular ⟨.polynomial 34,[263, 17, 259],⟨areaIndex (3,5,7),true,(307133/1000000)⟩⟩, .regular ⟨.polynomial 35,[264, 13, 258],⟨areaIndex (3,5,9),true,(23939/62500)⟩⟩,
   .regular ⟨.polynomial 36,[299, 272, 22, 4, 16],⟨areaIndex (1,2,5),true,(186511/1000000)⟩⟩, .regular ⟨.polynomial 7,[279, 3, 277, 7, 207],⟨areaIndex (2,4,9),true,(56883/500000)⟩⟩,
   .regular ⟨.polynomial 8,[25, 2, 285, 278, 208],⟨areaIndex (1,3,9),true,(4007/31250)⟩⟩, .regular ⟨.polynomial 37,[25, 268, 8, 275, 209],⟨areaIndex (0,5,8),true,(16749/100000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 44, 286, 276, 239],⟨areaIndex (1,5,8),true,(120643/500000)⟩⟩, .regular ⟨.polynomial 11,[11, 270, 277, 274, 211],⟨areaIndex (4,5,8),true,(1599/15625)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(1599/15625)⟩, ⟨areaIndex (1,5,8),true,(120643/500000)⟩, ⟨areaIndex (0,5,8),true,(16749/100000)⟩,
   ⟨areaIndex (1,3,9),true,(4007/31250)⟩, ⟨areaIndex (2,4,9),true,(56883/500000)⟩, ⟨areaIndex (1,2,5),true,(186511/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(23939/62500)⟩, ⟨areaIndex (3,5,7),true,(307133/1000000)⟩, ⟨areaIndex (2,5,9),true,(76663/250000)⟩,
   ⟨areaIndex (1,4,8),true,(152601/500000)⟩, ⟨areaIndex (1,2,8),true,(61063/200000)⟩, ⟨areaIndex (0,3,5),true,(105949/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 39,[284, 43, 275, 24, 13, 287, 241],⟨areaIndex (1,3,7),true,(5891/50000)⟩⟩, .regular ⟨.polynomial 14,[13, 286, 1, 25, 279, 288, 198],⟨areaIndex (1,5,7),true,(27149/125000)⟩⟩,
   .regular ⟨.polynomial 15,[181, 281, 28, 30, 301, 14, 214],⟨areaIndex (0,4,7),true,(8217/62500)⟩⟩, .regular ⟨.polynomial 16,[182, 281, 276, 31, 300, 16, 244],⟨areaIndex (0,3,8),true,(20463/125000)⟩⟩,
   .regular ⟨.polynomial 47,[1, 282, 31, 32, 301, 283, 245],⟨areaIndex (0,7,8),true,(100379/1000000)⟩⟩, .regular ⟨.polynomial 18,[293, 281, 5, 29, 14, 284, 39],⟨areaIndex (2,4,7),true,(27723/125000)⟩⟩,
   .regular ⟨.polynomial 48,[12, 15, 39, 279, 9, 6, 252],⟨areaIndex (4,8,9),true,(85497/500000)⟩⟩, .regular ⟨.polynomial 22,[3, 9, 278],⟨areaIndex (0,3,5),true,(212097/500000)⟩⟩,
   .regular ⟨.polynomial 42,[305, 10, 8],⟨areaIndex (0,4,5),true,(181413/500000)⟩⟩, .regular ⟨.polynomial 43,[254, 18, 9],⟨areaIndex (1,5,8),false,(474039/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[10, 37, 277],⟨areaIndex (4,5,7),true,(157269/500000)⟩⟩, .regular ⟨.polynomial 49,[19],⟨areaIndex (4,5,9),false,(173337/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(173337/250000)⟩, ⟨areaIndex (4,5,7),true,(157269/500000)⟩, ⟨areaIndex (1,5,8),false,(474039/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(181413/500000)⟩, ⟨areaIndex (0,3,5),true,(212097/500000)⟩, ⟨areaIndex (4,8,9),true,(85497/500000)⟩,
   ⟨areaIndex (2,4,7),true,(27723/125000)⟩, ⟨areaIndex (0,7,8),true,(100379/1000000)⟩, ⟨areaIndex (0,3,8),true,(20463/125000)⟩,
   ⟨areaIndex (0,4,7),true,(8217/62500)⟩, ⟨areaIndex (1,5,7),true,(27149/125000)⟩, ⟨areaIndex (1,3,7),true,(5891/50000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.support 45 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [22, 29] ⟨areaIndex (1,2,4),true,(33823/200000)⟩, .support 46 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [23, 31] ⟨areaIndex (1,2,3),true,(135137/1000000)⟩,
   .regular ⟨.polynomial 26,[5],⟨areaIndex (0,2,5),true,(181413/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[278, 14, 314, 31, 312, 24, 288],⟨areaIndex (4,7,8),true,(119203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[38, 292, 11, 31, 195, 300, 289],⟨areaIndex (3,4,7),true,(104523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[271, 17, 19, 314, 316, 0, 24],⟨areaIndex (3,7,8),true,(121153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[32, 282, 313, 13, 323, 28, 309],⟨areaIndex (1,2,7),true,(59659/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[264, 8, 17, 306, 310, 23, 27],⟨areaIndex (2,7,9),true,(60327/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[265, 20, 21, 29, 325, 280, 279],⟨areaIndex (0,2,8),false,(731863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[266, 21, 22, 30, 7, 305, 34],⟨areaIndex (2,3,8),true,(328969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[267, 22, 23, 31, 25, 294, 28],⟨areaIndex (3,8,9),true,(39499/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[235, 294, 301, 1, 8, 15],⟨areaIndex (0,5,8),true,(167687/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(167687/1000000)⟩, ⟨areaIndex (3,8,9),true,(39499/200000)⟩, ⟨areaIndex (2,3,8),true,(328969/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(731863/1000000)⟩, ⟨areaIndex (2,7,9),true,(60327/500000)⟩, ⟨areaIndex (1,2,7),true,(59659/500000)⟩,
   ⟨areaIndex (3,7,8),true,(121153/1000000)⟩, ⟨areaIndex (3,4,7),true,(104523/1000000)⟩, ⟨areaIndex (4,7,8),true,(119203/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(181413/500000)⟩, ⟨areaIndex (1,2,3),true,(135137/1000000)⟩, ⟨areaIndex (1,2,4),true,(33823/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[236, 295, 302, 2, 10, 270],⟨areaIndex (1,3,8),false,(570203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[237, 296, 303, 3, 12, 315, 270],⟨areaIndex (1,4,8),false,(91271/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[267, 15, 305, 20, 328, 11],⟨areaIndex (0,2,7),true,(16449/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[15, 292, 20, 27, 280, 279],⟨areaIndex (0,8,9),false,(93779/125000)⟩⟩,
   .regular ⟨.polynomial 28,[304, 10],⟨areaIndex (2,3,5),true,(721003/1000000)⟩⟩, .regular ⟨.polynomial 29,[305, 13],⟨areaIndex (2,4,5),true,(719053/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[26, 6, 301],⟨areaIndex (0,3,5),true,(424391/1000000)⟩⟩, .regular ⟨.polynomial 31,[12, 316, 307],⟨areaIndex (1,2,8),true,(152659/500000)⟩⟩,
   .regular ⟨.polynomial 32,[319, 317, 16],⟨areaIndex (1,4,8),true,(305203/1000000)⟩⟩, .regular ⟨.polynomial 33,[312, 13, 299],⟨areaIndex (2,5,9),true,(153327/500000)⟩⟩,
   .regular ⟨.polynomial 34,[305, 16, 301],⟨areaIndex (3,5,7),true,(307153/1000000)⟩⟩, .regular ⟨.polynomial 35,[306, 12, 300],⟨areaIndex (3,5,9),true,(76699/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(76699/200000)⟩, ⟨areaIndex (3,5,7),true,(307153/1000000)⟩, ⟨areaIndex (2,5,9),true,(153327/500000)⟩,
   ⟨areaIndex (1,4,8),true,(305203/1000000)⟩, ⟨areaIndex (1,2,8),true,(152659/500000)⟩, ⟨areaIndex (0,3,5),true,(424391/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(719053/1000000)⟩, ⟨areaIndex (2,3,5),true,(721003/1000000)⟩, ⟨areaIndex (0,8,9),false,(93779/125000)⟩,
   ⟨areaIndex (0,2,7),true,(16449/100000)⟩, ⟨areaIndex (1,4,8),false,(91271/200000)⟩, ⟨areaIndex (1,3,8),false,(570203/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 50,[36, 20, 303],⟨areaIndex (4,5,7),true,(314539/1000000)⟩⟩, .regular ⟨.polynomial 36,[342, 315, 22, 5, 16],⟨areaIndex (1,2,5),true,(2919/15625)⟩⟩,
   .regular ⟨.polynomial 7,[322, 4, 320, 8, 250],⟨areaIndex (2,4,9),true,(113767/1000000)⟩⟩, .regular ⟨.polynomial 8,[25, 3, 328, 321, 251],⟨areaIndex (1,3,9),true,(64149/500000)⟩⟩,
   .regular ⟨.polynomial 51,[27, 40, 7, 10, 285],⟨areaIndex (2,4,8),true,(33571/125000)⟩⟩, .regular ⟨.polynomial 37,[26, 312, 10, 319, 253],⟨areaIndex (0,5,8),true,(41937/250000)⟩⟩,
   .regular ⟨.polynomial 10,[4, 42, 330, 320, 283],⟨areaIndex (1,5,8),true,(120661/500000)⟩⟩, .regular ⟨.polynomial 39,[327, 41, 318, 24, 14, 330, 284],⟨areaIndex (1,3,7),true,(117823/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[223, 323, 27, 29, 343, 14, 256],⟨areaIndex (0,4,7),true,(131561/1000000)⟩⟩, .regular ⟨.polynomial 16,[224, 323, 318, 30, 342, 16, 286],⟨areaIndex (0,3,8),true,(163783/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[1, 324, 30, 31, 343, 325, 287],⟨areaIndex (0,7,8),true,(50253/500000)⟩⟩, .regular ⟨.polynomial 18,[335, 323, 47, 28, 14, 326, 37],⟨areaIndex (2,4,7),true,(55447/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(55447/250000)⟩, ⟨areaIndex (0,7,8),true,(50253/500000)⟩, ⟨areaIndex (0,3,8),true,(163783/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(131561/1000000)⟩, ⟨areaIndex (1,3,7),true,(117823/1000000)⟩, ⟨areaIndex (1,5,8),true,(120661/500000)⟩,
   ⟨areaIndex (0,5,8),true,(41937/250000)⟩, ⟨areaIndex (2,4,8),true,(33571/125000)⟩, ⟨areaIndex (1,3,9),true,(64149/500000)⟩,
   ⟨areaIndex (2,4,9),true,(113767/1000000)⟩, ⟨areaIndex (1,2,5),true,(2919/15625)⟩, ⟨areaIndex (4,5,7),true,(314539/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 22,[2, 6, 319],⟨areaIndex (0,3,5),true,(424531/1000000)⟩⟩, .regular ⟨.polynomial 42,[346, 7, 49],⟨areaIndex (0,4,5),true,(90771/250000)⟩⟩,
   .regular ⟨.polynomial 43,[295, 17, 50],⟨areaIndex (1,5,8),false,(237019/500000)⟩⟩, .regular ⟨.polynomial 52,[292, 10, 329],⟨areaIndex (4,5,8),false,(334009/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[22],⟨areaIndex (2,4,9),false,(280947/1000000)⟩⟩, .support 45 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [21, 27] ⟨areaIndex (1,2,4),true,(169117/1000000)⟩,
   .support 46 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [22, 29] ⟨areaIndex (1,2,3),true,(67569/500000)⟩, .regular ⟨.polynomial 26,[5],⟨areaIndex (0,2,5),true,(90771/250000)⟩⟩,
   .regular ⟨.polynomial 54,[26],⟨areaIndex (2,3,4),false,(280947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[36, 333, 10, 30, 236, 341, 330],⟨areaIndex (3,4,7),true,(104527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[312, 58, 16, 355, 357, 0, 23],⟨areaIndex (3,7,8),true,(3029/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[31, 323, 354, 12, 364, 27, 350],⟨areaIndex (1,2,7),true,(119319/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(119319/1000000)⟩, ⟨areaIndex (3,7,8),true,(3029/25000)⟩, ⟨areaIndex (3,4,7),true,(104527/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(280947/1000000)⟩, ⟨areaIndex (0,2,5),true,(90771/250000)⟩, ⟨areaIndex (1,2,3),true,(67569/500000)⟩,
   ⟨areaIndex (1,2,4),true,(169117/1000000)⟩, ⟨areaIndex (2,4,9),false,(280947/1000000)⟩, ⟨areaIndex (4,5,8),false,(334009/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(237019/500000)⟩, ⟨areaIndex (0,4,5),true,(90771/250000)⟩, ⟨areaIndex (0,3,5),true,(424531/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[305, 23, 58, 347, 351, 21, 26],⟨areaIndex (2,7,9),true,(24131/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[306, 61, 18, 28, 6, 345, 32],⟨areaIndex (2,3,8),true,(328977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[307, 62, 19, 29, 22, 334, 26],⟨areaIndex (3,8,9),true,(197667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[275, 334, 341, 1, 7, 14],⟨areaIndex (0,5,8),true,(83909/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[305, 27, 343, 16, 366, 8],⟨areaIndex (0,2,7),true,(164557/1000000)⟩⟩, .regular ⟨.polynomial 28,[341, 6],⟨areaIndex (2,3,5),true,(72101/100000)⟩⟩,
   .regular ⟨.polynomial 30,[20, 2, 337],⟨areaIndex (0,3,5),true,(424601/1000000)⟩⟩, .regular ⟨.polynomial 31,[7, 352, 343],⟨areaIndex (1,2,8),true,(305319/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[24, 353, 9],⟨areaIndex (1,3,8),true,(331983/1000000)⟩⟩, .regular ⟨.polynomial 33,[348, 8, 335],⟨areaIndex (2,5,9),true,(61331/200000)⟩⟩,
   .regular ⟨.polynomial 34,[341, 11, 337],⟨areaIndex (3,5,7),true,(7679/25000)⟩⟩, .regular ⟨.polynomial 35,[342, 8, 336],⟨areaIndex (3,5,9),true,(383667/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(383667/1000000)⟩, ⟨areaIndex (3,5,7),true,(7679/25000)⟩, ⟨areaIndex (2,5,9),true,(61331/200000)⟩,
   ⟨areaIndex (1,3,8),true,(331983/1000000)⟩, ⟨areaIndex (1,2,8),true,(305319/1000000)⟩, ⟨areaIndex (0,3,5),true,(424601/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(72101/100000)⟩, ⟨areaIndex (0,2,7),true,(164557/1000000)⟩, ⟨areaIndex (0,5,8),true,(83909/500000)⟩,
   ⟨areaIndex (3,8,9),true,(197667/1000000)⟩, ⟨areaIndex (2,3,8),true,(328977/1000000)⟩, ⟨areaIndex (2,7,9),true,(24131/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 36,[377, 350, 16, 4, 51],⟨areaIndex (1,2,5),true,(46731/250000)⟩⟩, .regular ⟨.polynomial 8,[18, 1, 362, 355, 285],⟨areaIndex (1,3,9),true,(32081/250000)⟩⟩,
   .regular ⟨.polynomial 37,[18, 345, 7, 352, 286],⟨areaIndex (0,5,8),true,(167839/1000000)⟩⟩, .regular ⟨.polynomial 10,[2, 75, 363, 353, 316],⟨areaIndex (1,5,8),true,(120667/500000)⟩⟩,
   .regular ⟨.polynomial 39,[360, 74, 351, 16, 10, 363, 317],⟨areaIndex (1,3,7),true,(1841/15625)⟩⟩, .regular ⟨.polynomial 14,[47, 362, 77, 17, 355, 364, 274],⟨areaIndex (1,5,7),true,(217193/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[257, 357, 20, 22, 377, 48, 290],⟨areaIndex (0,4,7),true,(16449/125000)⟩⟩, .regular ⟨.polynomial 16,[258, 357, 352, 23, 376, 13, 320],⟨areaIndex (0,3,8),true,(163811/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[1, 358, 64, 24, 377, 359, 321],⟨areaIndex (0,7,8),true,(100551/1000000)⟩⟩, .regular ⟨.polynomial 56,[370, 357, 352, 21, 12, 360, 30],⟨areaIndex (2,3,7),true,(224693/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[370, 358, 82, 22, 49, 361, 31],⟨areaIndex (2,4,7),true,(221789/1000000)⟩⟩, .regular ⟨.polynomial 22,[3, 8, 354],⟨areaIndex (0,3,5),true,(8493/20000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(8493/20000)⟩, ⟨areaIndex (2,4,7),true,(221789/1000000)⟩, ⟨areaIndex (2,3,7),true,(224693/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(100551/1000000)⟩, ⟨areaIndex (0,3,8),true,(163811/1000000)⟩, ⟨areaIndex (0,4,7),true,(16449/125000)⟩,
   ⟨areaIndex (1,5,7),true,(217193/1000000)⟩, ⟨areaIndex (1,3,7),true,(1841/15625)⟩, ⟨areaIndex (1,5,8),true,(120667/500000)⟩,
   ⟨areaIndex (0,5,8),true,(167839/1000000)⟩, ⟨areaIndex (1,3,9),true,(32081/250000)⟩, ⟨areaIndex (1,2,5),true,(46731/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 42,[381, 9, 84],⟨areaIndex (0,4,5),true,(14527/40000)⟩⟩, .regular ⟨.polynomial 49,[15],⟨areaIndex (4,5,9),false,(138669/200000)⟩⟩,
   .support 46 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [18, 61] ⟨areaIndex (1,2,3),true,(135139/1000000)⟩, .regular ⟨.polynomial 26,[2],⟨areaIndex (0,2,5),true,(14527/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[67, 364, 7, 23, 267, 372, 361],⟨areaIndex (3,4,7),true,(104529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[343, 89, 14, 386, 388, 0, 18],⟨areaIndex (3,7,8),true,(60581/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[335, 90, 14, 57, 3, 374, 24],⟨areaIndex (2,3,8),true,(328979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[336, 91, 15, 58, 17, 363, 19],⟨areaIndex (3,8,9),true,(197729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[304, 363, 370, 1, 4, 8],⟨areaIndex (0,5,8),true,(167863/1000000)⟩⟩, .regular ⟨.polynomial 28,[369, 3],⟨areaIndex (2,3,5),true,(180253/250000)⟩⟩,
   .regular ⟨.polynomial 30,[14, 1, 365],⟨areaIndex (0,3,5),true,(212337/500000)⟩⟩, .regular ⟨.polynomial 34,[366, 5, 362],⟨areaIndex (3,5,7),true,(153581/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(153581/500000)⟩, ⟨areaIndex (0,3,5),true,(212337/500000)⟩, ⟨areaIndex (2,3,5),true,(180253/250000)⟩,
   ⟨areaIndex (0,5,8),true,(167863/1000000)⟩, ⟨areaIndex (3,8,9),true,(197729/1000000)⟩, ⟨areaIndex (2,3,8),true,(328979/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(60581/500000)⟩, ⟨areaIndex (3,4,7),true,(104529/1000000)⟩, ⟨areaIndex (0,2,5),true,(14527/40000)⟩,
   ⟨areaIndex (1,2,3),true,(135139/1000000)⟩, ⟨areaIndex (4,5,9),false,(138669/200000)⟩, ⟨areaIndex (0,4,5),true,(14527/40000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 35,[367, 4, 361],⟨areaIndex (3,5,9),true,(383729/1000000)⟩⟩, .regular ⟨.polynomial 36,[402, 375, 9, 29, 76],⟨areaIndex (1,2,5),true,(93481/500000)⟩⟩,
   .regular ⟨.polynomial 8,[11, 1, 387, 380, 310],⟨areaIndex (1,3,9),true,(128333/1000000)⟩⟩, .regular ⟨.polynomial 37,[11, 370, 4, 377, 311],⟨areaIndex (0,5,8),true,(167871/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[2, 100, 388, 378, 341],⟨areaIndex (1,5,8),true,(241339/1000000)⟩⟩, .regular ⟨.polynomial 41,[4, 41, 31, 24, 383, 23, 313],⟨areaIndex (1,7,9),true,(112587/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[281, 380, 375, 14, 399, 8, 343],⟨areaIndex (0,3,8),true,(163821/1000000)⟩⟩, .regular ⟨.polynomial 22,[0, 3, 374],⟨areaIndex (0,3,5),true,(106173/250000)⟩⟩,
   .regular ⟨.polynomial 42,[401, 4, 104],⟨areaIndex (0,4,5),true,(363207/1000000)⟩⟩, .regular ⟨.polynomial 44,[27, 3, 371],⟨areaIndex (1,5,9),true,(21139/50000)⟩⟩,
   .regular ⟨.polynomial 26,[1],⟨areaIndex (0,2,5),true,(363207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[361, 107, 7, 404, 406, 18, 11],⟨areaIndex (3,7,8),true,(121163/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(121163/1000000)⟩, ⟨areaIndex (0,2,5),true,(363207/1000000)⟩, ⟨areaIndex (1,5,9),true,(21139/50000)⟩,
   ⟨areaIndex (0,4,5),true,(363207/1000000)⟩, ⟨areaIndex (0,3,5),true,(106173/250000)⟩, ⟨areaIndex (0,3,8),true,(163821/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(112587/1000000)⟩, ⟨areaIndex (1,5,8),true,(241339/1000000)⟩, ⟨areaIndex (0,5,8),true,(167871/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(128333/1000000)⟩, ⟨areaIndex (1,2,5),true,(93481/500000)⟩, ⟨areaIndex (3,5,9),true,(383729/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[353, 108, 7, 75, 21, 392, 14],⟨areaIndex (2,3,8),true,(16449/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[354, 109, 8, 76, 10, 381, 12],⟨areaIndex (3,8,9),true,(24719/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[322, 381, 388, 1, 3, 6],⟨areaIndex (0,5,8),true,(4197/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[352, 74, 390, 28, 413, 4],⟨areaIndex (0,2,7),true,(41147/250000)⟩⟩,
   .regular ⟨.polynomial 28,[388, 4],⟨areaIndex (2,3,5),true,(721013/1000000)⟩⟩, .regular ⟨.polynomial 57,[1, 412, 31],⟨areaIndex (0,2,3),true,(482281/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[11, 3, 385],⟨areaIndex (0,3,5),true,(424701/1000000)⟩⟩, .regular ⟨.polynomial 55,[38, 400, 7],⟨areaIndex (1,3,8),true,(331987/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[387, 6, 381],⟨areaIndex (3,5,9),true,(47969/125000)⟩⟩, .regular ⟨.polynomial 36,[422, 395, 10, 49, 96],⟨areaIndex (1,2,5),true,(5843/31250)⟩⟩,
   .regular ⟨.polynomial 8,[31, 1, 407, 400, 330],⟨areaIndex (1,3,9),true,(128337/1000000)⟩⟩, .regular ⟨.polynomial 37,[12, 390, 4, 397, 331],⟨areaIndex (0,5,8),true,(83941/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(83941/500000)⟩, ⟨areaIndex (1,3,9),true,(128337/1000000)⟩, ⟨areaIndex (1,2,5),true,(5843/31250)⟩,
   ⟨areaIndex (3,5,9),true,(47969/125000)⟩, ⟨areaIndex (1,3,8),true,(331987/1000000)⟩, ⟨areaIndex (0,3,5),true,(424701/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(482281/1000000)⟩, ⟨areaIndex (2,3,5),true,(721013/1000000)⟩, ⟨areaIndex (0,2,7),true,(41147/250000)⟩,
   ⟨areaIndex (0,5,8),true,(4197/25000)⟩, ⟨areaIndex (3,8,9),true,(24719/125000)⟩, ⟨areaIndex (2,3,8),true,(16449/50000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 10,[2, 120, 408, 398, 361],⟨areaIndex (1,5,8),true,(12067/50000)⟩⟩, .regular ⟨.polynomial 58,[4, 67, 51, 411, 403, 409, 333],⟨areaIndex (1,4,9),true,(48403/250000)⟩⟩,
   .regular ⟨.polynomial 41,[5, 62, 52, 45, 404, 44, 334],⟨areaIndex (1,7,9),true,(11259/100000)⟩⟩, .regular ⟨.polynomial 16,[302, 401, 396, 16, 420, 10, 364],⟨areaIndex (0,3,8),true,(10239/62500)⟩⟩,
   .regular ⟨.polynomial 48,[7, 91, 18, 397, 5, 124, 370],⟨areaIndex (4,8,9),true,(171257/1000000)⟩⟩, .regular ⟨.polynomial 22,[1, 5, 396],⟨areaIndex (0,3,5),true,(212353/500000)⟩⟩,
   .regular ⟨.polynomial 42,[423, 6, 126],⟨areaIndex (0,4,5),true,(181609/500000)⟩⟩, .regular ⟨.polynomial 44,[49, 4, 393],⟨areaIndex (1,5,9),true,(422783/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[128, 3, 393],⟨areaIndex (4,5,9),true,(366593/1000000)⟩⟩, .regular ⟨.polynomial 49,[0],⟨areaIndex (2,5,9),false,(633407/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[3],⟨areaIndex (0,2,5),true,(181609/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[376, 131, 10, 98, 13, 372],⟨areaIndex (2,5,8),false,(226167/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(226167/500000)⟩, ⟨areaIndex (0,2,5),true,(181609/500000)⟩, ⟨areaIndex (2,5,9),false,(633407/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(366593/1000000)⟩, ⟨areaIndex (1,5,9),true,(422783/1000000)⟩, ⟨areaIndex (0,4,5),true,(181609/500000)⟩,
   ⟨areaIndex (0,3,5),true,(212353/500000)⟩, ⟨areaIndex (4,8,9),true,(171257/1000000)⟩, ⟨areaIndex (0,3,8),true,(10239/62500)⟩,
   ⟨areaIndex (1,7,9),true,(11259/100000)⟩, ⟨areaIndex (1,4,9),true,(48403/250000)⟩, ⟨areaIndex (1,5,8),true,(12067/50000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[377, 132, 11, 99, 13, 404, 15],⟨areaIndex (3,8,9),true,(618/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, true⟩,[374, 96, 412, 50, 80, 3],⟨areaIndex (2,7,9),false,(370231/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,7,9),false,(370231/1000000)⟩, ⟨areaIndex (3,8,9),true,(618/3125)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(482281/1000000)⟩, ⟨areaIndex (0,2,3),false,(867719446169/1000000000000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,5),true,(181609/500000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,4),true,(78121/500000)⟩,
   ⟨areaIndex (0,3,4),false,(274154961/500000000)⟩, ⟨areaIndex (0,3,5),true,(212353/500000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(10239/62500)⟩, ⟨areaIndex (0,4,5),true,(181609/500000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(169117/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,5),true,(5843/31250)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(119319/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(485139/1000000)⟩, ⟨areaIndex (1,3,4),true,(30109319/200000000)⟩, ⟨areaIndex (1,3,8),true,(331987/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(570203/1000000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(305203/1000000)⟩, ⟨areaIndex (1,4,8),false,(91271/200000)⟩,
   ⟨areaIndex (1,4,9),true,(48403/250000)⟩, ⟨areaIndex (1,4,9),false,(164757799557/200000000000)⟩, ⟨areaIndex (1,5,9),true,(422783/1000000)⟩,
   ⟨areaIndex (1,5,9),false,(190242470129/200000000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(280947/1000000)⟩, ⟨areaIndex (2,3,5),true,(721013/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,8),true,(16449/50000)⟩, ⟨areaIndex (2,3,8),false,(107/200)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(719053/1000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,4,7),true,(221789/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(33571/125000)⟩, ⟨areaIndex (2,4,8),false,(483577/1000000)⟩, ⟨areaIndex (2,4,9),true,(113767/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(280947/1000000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),false,(226167/500000)⟩, ⟨areaIndex (2,5,9),true,(61331/200000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(24131/200000)⟩, ⟨areaIndex (2,7,9),false,(370231/1000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(47969/125000)⟩, ⟨areaIndex (3,8,9),true,(618/3125)⟩, ⟨areaIndex (4,5,8),true,(1599/15625)⟩,
   ⟨areaIndex (4,5,8),false,(334009/1000000)⟩, ⟨areaIndex (4,5,9),true,(366593/1000000)⟩, ⟨areaIndex (4,5,9),false,(138669/200000)⟩,
   ⟨areaIndex (4,7,8),true,(119203/1000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state31.contains) = true := by decide +kernel
  intro e he
  exact hb32 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppppmppmStage2
