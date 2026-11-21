module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmppppmppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppppmppmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(575303/1000000)), ((21139/200000),(268081/500000)), ((347/500),(881577/1000000)), ((299/500),(907/1000)), ((347/500),(881577/1000000)), ((299/500),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((254893/1000000),(659789/1000000)), ((13553/62500),(64321/100000)), ((210423/1000000),(268143/500000)), ((134931/250000),(441959/500000)), ((418487/500000),(1)), ((119863/1000000),(538411/1000000))]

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
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,8),false,(171454016419/250000000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,8,9),false,(152811/200000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,8),false,(737854163553/1000000000000)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,4),false,(146976057149/200000000000)⟩,
   ⟨areaIndex (0,1,3),false,(376573163457/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(30109319/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(78919/500000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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

def terms45 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation46 : Relation := .six 2 5 0 4 7 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 4 8 1 3 5 9

def clause47 : Clause := [(relation47.index facts true).getD []]

def terms48 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48]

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
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   clause48_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 41, 24],⟨areaIndex (1,5,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 34, 27],⟨areaIndex (2,3,8),false,(281729/500000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 35, 26],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 3,[63, 56, 62, 60, 20],⟨areaIndex (0,2,5),true,(61567/500000)⟩⟩,
   .regular ⟨.polynomial 4,[64, 47, 63, 53, 21],⟨areaIndex (1,2,5),true,(107801/1000000)⟩⟩, .regular ⟨.polynomial 5,[65, 40, 62, 51, 12],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 43, 52, 44, 6],⟨areaIndex (1,2,3),true,(109713/1000000)⟩⟩, .regular ⟨.polynomial 7,[46, 39, 44, 43, 9],⟨areaIndex (2,4,9),true,(52157/500000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 33, 52, 45, 10],⟨areaIndex (1,3,9),true,(25429/250000)⟩⟩, .regular ⟨.polynomial 9,[66, 37, 61, 48, 6],⟨areaIndex (0,3,4),true,(14827/100000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 34, 53, 43, 11],⟨areaIndex (1,5,8),true,(7219/31250)⟩⟩, .regular ⟨.polynomial 11,[47, 37, 44, 41, 13],⟨areaIndex (4,5,8),true,(24183/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(24183/250000)⟩, ⟨areaIndex (1,5,8),true,(7219/31250)⟩, ⟨areaIndex (0,3,4),true,(14827/100000)⟩,
   ⟨areaIndex (1,3,9),true,(25429/250000)⟩, ⟨areaIndex (2,4,9),true,(52157/500000)⟩, ⟨areaIndex (1,2,3),true,(109713/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (1,2,5),true,(107801/1000000)⟩, ⟨areaIndex (0,2,5),true,(61567/500000)⟩,
   ⟨areaIndex (2,4,8),false,(509577/1000000)⟩, ⟨areaIndex (2,3,8),false,(281729/500000)⟩, ⟨areaIndex (1,5,8),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[67, 0, 64, 45, 9],⟨areaIndex (0,5,8),true,(2597/25000)⟩⟩, .regular ⟨.polynomial 13,[51, 65, 39, 70, 46, 3, 11],⟨areaIndex (0,4,5),true,(302509/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[50, 54, 2, 62, 47, 56, 11],⟨areaIndex (1,5,7),true,(19523/100000)⟩⟩, .regular ⟨.polynomial 15,[5, 49, 44, 11, 69, 51, 17],⟨areaIndex (0,4,7),true,(95977/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 49, 44, 12, 68, 54, 17],⟨areaIndex (0,3,8),true,(213/1600)⟩⟩, .regular ⟨.polynomial 17,[62, 51, 46, 12, 59, 55, 18],⟨areaIndex (1,3,7),true,(20093/200000)⟩⟩,
   .regular ⟨.polynomial 18,[61, 49, 6, 66, 59, 52, 17],⟨areaIndex (2,4,7),true,(19523/100000)⟩⟩, .regular ⟨.polynomial 19,[7, 10, 8, 46, 60, 44, 22],⟨areaIndex (3,8,9),true,(30957/250000)⟩⟩,
   .regular ⟨.polynomial 20,[59, 42, 50, 51, 58, 43, 21],⟨areaIndex (3,7,8),true,(19103/200000)⟩⟩, .regular ⟨.polynomial 21,[79, 5, 63],⟨areaIndex (0,1,4),true,(281977/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[5, 9, 48],⟨areaIndex (0,3,5),true,(66001/200000)⟩⟩, .regular ⟨.polynomial 23,[49, 2, 45],⟨areaIndex (3,5,7),true,(56303/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(56303/200000)⟩, ⟨areaIndex (0,3,5),true,(66001/200000)⟩, ⟨areaIndex (0,1,4),true,(281977/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(19103/200000)⟩, ⟨areaIndex (3,8,9),true,(30957/250000)⟩, ⟨areaIndex (2,4,7),true,(19523/100000)⟩,
   ⟨areaIndex (1,3,7),true,(20093/200000)⟩, ⟨areaIndex (0,3,8),true,(213/1600)⟩, ⟨areaIndex (0,4,7),true,(95977/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(19523/100000)⟩, ⟨areaIndex (0,4,5),true,(302509/1000000)⟩, ⟨areaIndex (0,5,8),true,(2597/25000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[50, 4, 44],⟨areaIndex (3,5,9),true,(77457/250000)⟩⟩, .regular ⟨.polynomial 25,[13, 48, 47],⟨areaIndex (4,5,7),true,(70683/250000)⟩⟩,
   .regular ⟨.polynomial 26,[12],⟨areaIndex (0,2,5),true,(302509/1000000)⟩⟩, .regular ⟨.polynomial 27,[57],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[46, 10, 82, 86, 80, 69, 56],⟨areaIndex (4,7,8),true,(115967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[43, 60, 80, 85, 19, 68, 57],⟨areaIndex (3,4,7),true,(10317/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[42, 18, 17, 82, 84, 0, 6],⟨areaIndex (3,7,8),true,(29239/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[40, 50, 81, 82, 91, 78, 77],⟨areaIndex (1,2,7),true,(115639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[37, 63, 72, 0, 77, 71, 60],⟨areaIndex (3,4,7),true,(104251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[36, 7, 18, 75, 79, 25, 65],⟨areaIndex (2,7,9),true,(115127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[37, 22, 23, 75, 27, 73, 72],⟨areaIndex (2,3,8),true,(296909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[38, 23, 24, 76, 26, 62, 10],⟨areaIndex (3,8,9),true,(162577/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(162577/1000000)⟩, ⟨areaIndex (2,3,8),true,(296909/1000000)⟩, ⟨areaIndex (2,7,9),true,(115127/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(104251/1000000)⟩, ⟨areaIndex (1,2,7),true,(115639/1000000)⟩, ⟨areaIndex (3,7,8),true,(29239/250000)⟩,
   ⟨areaIndex (3,4,7),true,(10317/100000)⟩, ⟨areaIndex (4,7,8),true,(115967/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(302509/1000000)⟩, ⟨areaIndex (4,5,7),true,(70683/250000)⟩, ⟨areaIndex (3,5,9),true,(77457/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[8, 62, 69, 1, 9, 13],⟨areaIndex (0,5,8),true,(13253/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[9, 63, 70, 2, 31, 50, 47],⟨areaIndex (0,8,9),false,(187903/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[10, 64, 71, 3, 46, 44],⟨areaIndex (1,2,8),false,(671139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[11, 65, 72, 4, 32, 43],⟨areaIndex (1,3,8),false,(57281/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[12, 66, 73, 5, 12],⟨areaIndex (2,3,8),false,(107/200)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[13, 67, 74, 6, 80, 42],⟨areaIndex (2,4,8),false,(483577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[14, 68, 75, 7, 78, 72],⟨areaIndex (4,5,8),true,(99767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[44, 17, 77, 24, 103, 21, 102],⟨areaIndex (0,1,7),true,(22587/200000)⟩⟩,
   .regular ⟨.polynomial 28,[75, 13],⟨areaIndex (2,3,5),true,(358403/500000)⟩⟩, .regular ⟨.polynomial 29,[76, 16],⟨areaIndex (2,4,5),true,(715817/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[29, 9, 72],⟨areaIndex (0,3,5),true,(71731/200000)⟩⟩, .regular ⟨.polynomial 31,[15, 87, 78],⟨areaIndex (1,2,8),true,(301639/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(301639/1000000)⟩, ⟨areaIndex (0,3,5),true,(71731/200000)⟩, ⟨areaIndex (2,4,5),true,(715817/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(358403/500000)⟩, ⟨areaIndex (0,1,7),true,(22587/200000)⟩, ⟨areaIndex (4,5,8),true,(99767/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(483577/1000000)⟩, ⟨areaIndex (2,3,8),false,(107/200)⟩, ⟨areaIndex (1,3,8),false,(57281/100000)⟩,
   ⟨areaIndex (1,2,8),false,(671139/1000000)⟩, ⟨areaIndex (0,8,9),false,(187903/250000)⟩, ⟨areaIndex (0,5,8),true,(13253/100000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 0,[51, 89, 5],⟨areaIndex (1,5,8),false,(50281/100000)⟩⟩, .regular ⟨.polynomial 32,[91, 89, 20],⟨areaIndex (1,4,8),true,(301967/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[84, 16, 71],⟨areaIndex (2,5,9),true,(301127/1000000)⟩⟩, .regular ⟨.polynomial 34,[77, 20, 73],⟨areaIndex (3,5,7),true,(75739/250000)⟩⟩,
   .regular ⟨.polynomial 35,[78, 16, 72],⟨areaIndex (3,5,9),true,(348577/1000000)⟩⟩, .regular ⟨.polynomial 5,[113, 45, 110, 99, 60],⟨areaIndex (0,2,9),true,(11961/125000)⟩⟩,
   .regular ⟨.polynomial 36,[114, 87, 27, 6, 68],⟨areaIndex (1,2,5),true,(9927/62500)⟩⟩, .regular ⟨.polynomial 6,[0, 92, 101, 10, 55],⟨areaIndex (1,2,3),true,(14977/125000)⟩⟩,
   .regular ⟨.polynomial 7,[95, 5, 93, 10, 28],⟨areaIndex (2,4,9),true,(112713/1000000)⟩⟩, .regular ⟨.polynomial 8,[1, 4, 101, 94, 29],⟨areaIndex (1,3,9),true,(117207/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[115, 86, 110, 97, 16],⟨areaIndex (0,3,4),true,(78121/500000)⟩⟩, .regular ⟨.polynomial 37,[32, 85, 12, 92, 31],⟨areaIndex (0,5,8),true,(70671/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(70671/500000)⟩, ⟨areaIndex (0,3,4),true,(78121/500000)⟩, ⟨areaIndex (1,3,9),true,(117207/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(112713/1000000)⟩, ⟨areaIndex (1,2,3),true,(14977/125000)⟩, ⟨areaIndex (1,2,5),true,(9927/62500)⟩,
   ⟨areaIndex (0,2,9),true,(11961/125000)⟩, ⟨areaIndex (3,5,9),true,(348577/1000000)⟩, ⟨areaIndex (3,5,7),true,(75739/250000)⟩,
   ⟨areaIndex (2,5,9),true,(301127/1000000)⟩, ⟨areaIndex (1,4,8),true,(301967/1000000)⟩, ⟨areaIndex (1,5,8),false,(50281/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 11,[14, 86, 93, 90, 32],⟨areaIndex (4,5,8),true,(25501/250000)⟩⟩, .regular ⟨.polynomial 38,[13, 0, 11, 94, 19],⟨areaIndex (1,5,8),true,(118923/500000)⟩⟩,
   .regular ⟨.polynomial 39,[101, 47, 92, 30, 17, 104, 63],⟨areaIndex (1,3,7),true,(57021/500000)⟩⟩, .regular ⟨.polynomial 40,[18, 103, 89, 31, 96, 0, 22],⟨areaIndex (1,5,7),true,(204177/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[11, 32, 13, 1, 101, 0, 36],⟨areaIndex (1,7,9),true,(2581/25000)⟩⟩, .regular ⟨.polynomial 14,[19, 105, 4, 33, 98, 107, 23],⟨areaIndex (1,5,7),true,(6741/31250)⟩⟩,
   .regular ⟨.polynomial 15,[7, 100, 33, 39, 120, 20, 38],⟨areaIndex (0,4,7),true,(124187/1000000)⟩⟩, .regular ⟨.polynomial 16,[8, 100, 95, 40, 119, 22, 68],⟨areaIndex (0,3,8),true,(156977/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[111, 99, 7, 36, 18, 102, 19],⟨areaIndex (2,4,7),true,(103837/500000)⟩⟩, .regular ⟨.polynomial 21,[25, 2, 111],⟨areaIndex (0,1,4),true,(165061/500000)⟩⟩,
   .regular ⟨.polynomial 22,[2, 10, 96],⟨areaIndex (0,3,5),true,(391319/1000000)⟩⟩, .regular ⟨.polynomial 42,[123, 11, 10],⟨areaIndex (0,4,5),true,(168173/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(168173/500000)⟩, ⟨areaIndex (0,3,5),true,(391319/1000000)⟩, ⟨areaIndex (0,1,4),true,(165061/500000)⟩,
   ⟨areaIndex (2,4,7),true,(103837/500000)⟩, ⟨areaIndex (0,3,8),true,(156977/1000000)⟩, ⟨areaIndex (0,4,7),true,(124187/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(6741/31250)⟩, ⟨areaIndex (1,7,9),true,(2581/25000)⟩, ⟨areaIndex (1,5,7),true,(204177/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(57021/500000)⟩, ⟨areaIndex (1,5,8),true,(118923/500000)⟩, ⟨areaIndex (4,5,8),true,(25501/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 43,[75, 22, 11],⟨areaIndex (1,5,8),false,(238803/500000)⟩⟩, .regular ⟨.polynomial 44,[7, 8, 94],⟨areaIndex (1,5,9),true,(25747/62500)⟩⟩,
   .regular ⟨.polynomial 25,[13, 45, 96],⟨areaIndex (4,5,7),true,(310971/1000000)⟩⟩, .support 45 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [27, 35] ⟨areaIndex (1,2,3),true,(132741/1000000)⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (0,2,5),true,(168173/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[95, 14, 131, 33, 129, 27, 105],⟨areaIndex (4,7,8),true,(118803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[90, 17, 18, 130, 132, 45, 26],⟨areaIndex (3,7,8),true,(60107/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[41, 98, 129, 130, 139, 31, 125],⟨areaIndex (1,2,7),true,(23763/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[41, 111, 120, 0, 125, 119, 108],⟨areaIndex (3,4,7),true,(104497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[84, 6, 15, 123, 127, 24, 30],⟨areaIndex (2,7,9),true,(119779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[85, 21, 20, 32, 6, 121, 37],⟨areaIndex (2,3,8),true,(81261/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[86, 22, 21, 33, 25, 110, 30],⟨areaIndex (3,8,9),true,(183343/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(183343/1000000)⟩, ⟨areaIndex (2,3,8),true,(81261/250000)⟩, ⟨areaIndex (2,7,9),true,(119779/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(104497/1000000)⟩, ⟨areaIndex (1,2,7),true,(23763/200000)⟩, ⟨areaIndex (3,7,8),true,(60107/500000)⟩,
   ⟨areaIndex (4,7,8),true,(118803/1000000)⟩, ⟨areaIndex (0,2,5),true,(168173/500000)⟩, ⟨areaIndex (1,2,3),true,(132741/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(310971/1000000)⟩, ⟨areaIndex (1,5,9),true,(25747/62500)⟩, ⟨areaIndex (1,5,8),false,(238803/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[56, 110, 117, 1, 7, 13],⟨areaIndex (0,5,8),true,(7743/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[57, 111, 118, 2, 31, 98, 95],⟨areaIndex (0,8,9),false,(751473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[58, 112, 119, 3, 10, 90],⟨areaIndex (1,3,8),false,(35653/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[88, 12, 121, 18, 147, 17, 146],⟨areaIndex (0,1,7),true,(59007/500000)⟩⟩,
   .regular ⟨.polynomial 28,[119, 9],⟨areaIndex (2,3,5),true,(11251/15625)⟩⟩, .regular ⟨.polynomial 29,[120, 11],⟨areaIndex (2,4,5),true,(718653/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[22, 5, 116],⟨areaIndex (0,3,5),true,(404837/1000000)⟩⟩, .regular ⟨.polynomial 31,[11, 131, 122],⟨areaIndex (1,2,8),true,(60963/200000)⟩⟩,
   .regular ⟨.polynomial 32,[134, 132, 14],⟨areaIndex (1,4,8),true,(304803/1000000)⟩⟩, .regular ⟨.polynomial 33,[127, 11, 114],⟨areaIndex (2,5,9),true,(305779/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[120, 15, 116],⟨areaIndex (3,5,7),true,(153107/500000)⟩⟩, .regular ⟨.polynomial 35,[121, 11, 115],⟨areaIndex (3,5,9),true,(369343/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(369343/1000000)⟩, ⟨areaIndex (3,5,7),true,(153107/500000)⟩, ⟨areaIndex (2,5,9),true,(305779/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(304803/1000000)⟩, ⟨areaIndex (1,2,8),true,(60963/200000)⟩, ⟨areaIndex (0,3,5),true,(404837/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(718653/1000000)⟩, ⟨areaIndex (2,3,5),true,(11251/15625)⟩, ⟨areaIndex (0,1,7),true,(59007/500000)⟩,
   ⟨areaIndex (1,3,8),false,(35653/62500)⟩, ⟨areaIndex (0,8,9),false,(751473/1000000)⟩, ⟨areaIndex (0,5,8),true,(7743/50000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 7,[135, 2, 133, 6, 68],⟨areaIndex (2,4,9),true,(113611/1000000)⟩⟩, .regular ⟨.polynomial 8,[21, 1, 141, 134, 69],⟨areaIndex (1,3,9),true,(125213/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[21, 124, 7, 131, 70],⟨areaIndex (0,5,8),true,(79509/500000)⟩⟩, .regular ⟨.polynomial 11,[9, 125, 132, 129, 71],⟨areaIndex (4,5,8),true,(20459/200000)⟩⟩,
   .regular ⟨.polynomial 38,[8, 0, 7, 133, 58],⟨areaIndex (1,5,8),true,(15021/62500)⟩⟩, .regular ⟨.polynomial 39,[140, 35, 131, 21, 12, 143, 102],⟨areaIndex (1,3,7),true,(3671/31250)⟩⟩,
   .regular ⟨.polynomial 41,[6, 22, 8, 0, 139, 36, 74],⟨areaIndex (1,7,9),true,(13763/125000)⟩⟩, .regular ⟨.polynomial 14,[13, 143, 3, 23, 136, 145, 61],⟨areaIndex (1,5,7),true,(216999/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[45, 138, 23, 27, 158, 14, 76],⟨areaIndex (0,4,7),true,(128459/1000000)⟩⟩, .regular ⟨.polynomial 16,[46, 138, 133, 28, 157, 16, 106],⟨areaIndex (0,3,8),true,(16089/100000)⟩⟩,
   .regular ⟨.polynomial 46,[1, 139, 28, 29, 158, 140, 107],⟨areaIndex (0,7,8),true,(95791/1000000)⟩⟩, .regular ⟨.polynomial 18,[150, 138, 7, 27, 14, 141, 34],⟨areaIndex (2,4,7),true,(6873/31250)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(6873/31250)⟩, ⟨areaIndex (0,7,8),true,(95791/1000000)⟩, ⟨areaIndex (0,3,8),true,(16089/100000)⟩,
   ⟨areaIndex (0,4,7),true,(128459/1000000)⟩, ⟨areaIndex (1,5,7),true,(216999/1000000)⟩, ⟨areaIndex (1,7,9),true,(13763/125000)⟩,
   ⟨areaIndex (1,3,7),true,(3671/31250)⟩, ⟨areaIndex (1,5,8),true,(15021/62500)⟩, ⟨areaIndex (4,5,8),true,(20459/200000)⟩,
   ⟨areaIndex (0,5,8),true,(79509/500000)⟩, ⟨areaIndex (1,3,9),true,(125213/1000000)⟩, ⟨areaIndex (2,4,9),true,(113611/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 47,[12, 15, 34, 136, 10, 8, 112],⟨areaIndex (4,8,9),true,(82661/500000)⟩⟩, .regular ⟨.polynomial 21,[21, 4, 151],⟨areaIndex (0,1,4),true,(339473/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 11, 136],⟨areaIndex (0,3,5),true,(103227/250000)⟩⟩, .regular ⟨.polynomial 42,[163, 12, 11],⟨areaIndex (0,4,5),true,(354313/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[115, 19, 12],⟨areaIndex (1,5,8),false,(474479/1000000)⟩⟩, .regular ⟨.polynomial 44,[9, 10, 134],⟨areaIndex (1,5,9),true,(420103/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 36, 136],⟨areaIndex (4,5,7),true,(157049/500000)⟩⟩, .regular ⟨.polynomial 48,[21],⟨areaIndex (4,5,9),false,(694221/1000000)⟩⟩,
   .support 45 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [24, 29] ⟨areaIndex (1,2,3),true,(134843/1000000)⟩, .regular ⟨.polynomial 26,[5],⟨areaIndex (0,2,5),true,(354313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[136, 16, 172, 30, 170, 25, 146],⟨areaIndex (4,7,8),true,(119153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[131, 19, 20, 171, 173, 38, 24],⟨areaIndex (3,7,8),true,(120911/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(120911/1000000)⟩, ⟨areaIndex (4,7,8),true,(119153/1000000)⟩, ⟨areaIndex (0,2,5),true,(354313/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(134843/1000000)⟩, ⟨areaIndex (4,5,9),false,(694221/1000000)⟩, ⟨areaIndex (4,5,7),true,(157049/500000)⟩,
   ⟨areaIndex (1,5,9),true,(420103/1000000)⟩, ⟨areaIndex (1,5,8),false,(474479/1000000)⟩, ⟨areaIndex (0,4,5),true,(354313/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(103227/250000)⟩, ⟨areaIndex (0,1,4),true,(339473/1000000)⟩, ⟨areaIndex (4,8,9),true,(82661/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[34, 139, 170, 13, 180, 28, 166],⟨areaIndex (1,2,7),true,(119213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[124, 6, 17, 163, 167, 24, 27],⟨areaIndex (2,7,9),true,(3013/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[125, 22, 21, 29, 182, 138, 137],⟨areaIndex (0,2,8),false,(731957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[126, 23, 22, 30, 6, 162, 34],⟨areaIndex (2,3,8),true,(41043/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[127, 24, 23, 31, 26, 151, 28],⟨areaIndex (3,8,9),true,(96141/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[97, 151, 158, 1, 7, 14],⟨areaIndex (0,5,8),true,(163343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[98, 152, 159, 2, 9, 130],⟨areaIndex (1,3,8),false,(570233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[128, 12, 161, 19, 187, 17, 186],⟨areaIndex (0,1,7),true,(119001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[12, 148, 19, 28, 139, 138],⟨areaIndex (0,8,9),false,(750447/1000000)⟩⟩, .regular ⟨.polynomial 28,[160, 9],⟨areaIndex (2,3,5),true,(720761/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[161, 11],⟨areaIndex (2,4,5),true,(719003/1000000)⟩⟩, .regular ⟨.polynomial 30,[25, 5, 157],⟨areaIndex (0,3,5),true,(417233/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(417233/1000000)⟩, ⟨areaIndex (2,4,5),true,(719003/1000000)⟩, ⟨areaIndex (2,3,5),true,(720761/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(750447/1000000)⟩, ⟨areaIndex (0,1,7),true,(119001/1000000)⟩, ⟨areaIndex (1,3,8),false,(570233/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(163343/1000000)⟩, ⟨areaIndex (3,8,9),true,(96141/500000)⟩, ⟨areaIndex (2,3,8),true,(41043/125000)⟩,
   ⟨areaIndex (0,2,8),false,(731957/1000000)⟩, ⟨areaIndex (2,7,9),true,(3013/25000)⟩, ⟨areaIndex (1,2,7),true,(119213/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 31,[11, 172, 163],⟨areaIndex (1,2,8),true,(305213/1000000)⟩⟩, .regular ⟨.polynomial 32,[175, 173, 14],⟨areaIndex (1,4,8),true,(305153/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[168, 12, 155],⟨areaIndex (2,5,9),true,(7663/25000)⟩⟩, .regular ⟨.polynomial 34,[161, 15, 157],⟨areaIndex (3,5,7),true,(306911/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[162, 11, 156],⟨areaIndex (3,5,9),true,(189141/500000)⟩⟩, .regular ⟨.polynomial 36,[197, 170, 19, 4, 14],⟨areaIndex (1,2,5),true,(18319/100000)⟩⟩,
   .regular ⟨.polynomial 7,[177, 3, 175, 7, 110],⟨areaIndex (2,4,9),true,(7109/62500)⟩⟩, .regular ⟨.polynomial 8,[22, 2, 183, 176, 111],⟨areaIndex (1,3,9),true,(63699/500000)⟩⟩,
   .regular ⟨.polynomial 37,[22, 166, 8, 173, 112],⟨areaIndex (0,5,8),true,(164673/1000000)⟩⟩, .regular ⟨.polynomial 10,[3, 41, 184, 174, 142],⟨areaIndex (1,5,8),true,(60223/250000)⟩⟩,
   .regular ⟨.polynomial 11,[11, 168, 175, 172, 114],⟨areaIndex (4,5,8),true,(102331/1000000)⟩⟩, .regular ⟨.polynomial 39,[182, 39, 173, 22, 13, 185, 144],⟨areaIndex (1,3,7),true,(368/3125)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(368/3125)⟩, ⟨areaIndex (4,5,8),true,(102331/1000000)⟩, ⟨areaIndex (1,5,8),true,(60223/250000)⟩,
   ⟨areaIndex (0,5,8),true,(164673/1000000)⟩, ⟨areaIndex (1,3,9),true,(63699/500000)⟩, ⟨areaIndex (2,4,9),true,(7109/62500)⟩,
   ⟨areaIndex (1,2,5),true,(18319/100000)⟩, ⟨areaIndex (3,5,9),true,(189141/500000)⟩, ⟨areaIndex (3,5,7),true,(306911/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(7663/25000)⟩, ⟨areaIndex (1,4,8),true,(305153/1000000)⟩, ⟨areaIndex (1,2,8),true,(305213/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 41,[7, 23, 9, 0, 181, 40, 116],⟨areaIndex (1,7,9),true,(111767/1000000)⟩⟩, .regular ⟨.polynomial 14,[14, 185, 2, 24, 178, 187, 103],⟨areaIndex (1,5,7),true,(217159/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[87, 180, 65, 28, 200, 15, 118],⟨areaIndex (0,4,7),true,(32641/250000)⟩⟩, .regular ⟨.polynomial 16,[88, 180, 175, 29, 199, 17, 148],⟨areaIndex (0,3,8),true,(162859/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[1, 181, 29, 30, 200, 182, 149],⟨areaIndex (0,7,8),true,(4951/50000)⟩⟩, .regular ⟨.polynomial 18,[192, 180, 6, 28, 15, 183, 36],⟨areaIndex (2,4,7),true,(221549/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[13, 16, 36, 178, 10, 7, 154],⟨areaIndex (4,8,9),true,(169203/1000000)⟩⟩, .regular ⟨.polynomial 21,[23, 4, 193],⟨areaIndex (0,1,4),true,(68513/200000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 11, 178],⟨areaIndex (0,3,5),true,(105133/250000)⟩⟩, .regular ⟨.polynomial 42,[205, 12, 10],⟨areaIndex (0,4,5),true,(90001/250000)⟩⟩,
   .regular ⟨.polynomial 43,[157, 20, 11],⟨areaIndex (1,5,8),false,(474093/1000000)⟩⟩, .regular ⟨.polynomial 44,[9, 10, 176],⟨areaIndex (1,5,9),true,(210963/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(210963/500000)⟩, ⟨areaIndex (1,5,8),false,(474093/1000000)⟩, ⟨areaIndex (0,4,5),true,(90001/250000)⟩,
   ⟨areaIndex (0,3,5),true,(105133/250000)⟩, ⟨areaIndex (0,1,4),true,(68513/200000)⟩, ⟨areaIndex (4,8,9),true,(169203/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(221549/1000000)⟩, ⟨areaIndex (0,7,8),true,(4951/50000)⟩, ⟨areaIndex (0,3,8),true,(162859/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(32641/250000)⟩, ⟨areaIndex (1,5,7),true,(217159/1000000)⟩, ⟨areaIndex (1,7,9),true,(111767/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 25,[13, 37, 178],⟨areaIndex (4,5,7),true,(78621/250000)⟩⟩, .regular ⟨.polynomial 48,[22],⟨areaIndex (4,5,9),false,(17337/25000)⟩⟩,
   .support 45 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [25, 31] ⟨areaIndex (1,2,3),true,(135083/1000000)⟩, .regular ⟨.polynomial 26,[5],⟨areaIndex (0,2,5),true,(90001/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[178, 16, 214, 32, 212, 26, 188],⟨areaIndex (4,7,8),true,(119197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[173, 18, 20, 213, 215, 80, 25],⟨areaIndex (3,7,8),true,(121079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[33, 181, 212, 13, 222, 29, 208],⟨areaIndex (1,2,7),true,(59649/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[166, 6, 17, 205, 209, 24, 28],⟨areaIndex (2,7,9),true,(60317/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[167, 21, 22, 30, 224, 180, 179],⟨areaIndex (0,2,8),false,(1171/1600)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[168, 22, 23, 31, 6, 204, 35],⟨areaIndex (2,3,8),true,(82213/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[169, 23, 24, 32, 26, 193, 29],⟨areaIndex (3,8,9),true,(195741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[139, 193, 200, 1, 7, 14],⟨areaIndex (0,5,8),true,(2598/15625)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(2598/15625)⟩, ⟨areaIndex (3,8,9),true,(195741/1000000)⟩, ⟨areaIndex (2,3,8),true,(82213/250000)⟩,
   ⟨areaIndex (0,2,8),false,(1171/1600)⟩, ⟨areaIndex (2,7,9),true,(60317/500000)⟩, ⟨areaIndex (1,2,7),true,(59649/500000)⟩,
   ⟨areaIndex (3,7,8),true,(121079/1000000)⟩, ⟨areaIndex (4,7,8),true,(119197/1000000)⟩, ⟨areaIndex (0,2,5),true,(90001/250000)⟩,
   ⟨areaIndex (1,2,3),true,(135083/1000000)⟩, ⟨areaIndex (4,5,9),false,(17337/25000)⟩, ⟨areaIndex (4,5,7),true,(78621/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[140, 194, 201, 2, 9, 172],⟨areaIndex (1,3,8),false,(17819/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[170, 12, 203, 19, 229, 17, 228],⟨areaIndex (0,1,7),true,(119327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[171, 13, 204, 20, 227, 10],⟨areaIndex (0,2,7),true,(40921/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[13, 191, 20, 28, 182, 181],⟨areaIndex (0,8,9),false,(750263/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[203, 10],⟨areaIndex (2,3,5),true,(720929/1000000)⟩⟩, .regular ⟨.polynomial 29,[204, 12],⟨areaIndex (2,4,5),true,(719047/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[26, 6, 200],⟨areaIndex (0,3,5),true,(422131/1000000)⟩⟩, .regular ⟨.polynomial 31,[12, 215, 206],⟨areaIndex (1,2,8),true,(152649/500000)⟩⟩,
   .regular ⟨.polynomial 32,[218, 216, 15],⟨areaIndex (1,4,8),true,(305197/1000000)⟩⟩, .regular ⟨.polynomial 33,[211, 13, 198],⟨areaIndex (2,5,9),true,(153317/500000)⟩⟩,
   .regular ⟨.polynomial 34,[204, 16, 200],⟨areaIndex (3,5,7),true,(307079/1000000)⟩⟩, .regular ⟨.polynomial 35,[205, 12, 199],⟨areaIndex (3,5,9),true,(381741/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(381741/1000000)⟩, ⟨areaIndex (3,5,7),true,(307079/1000000)⟩, ⟨areaIndex (2,5,9),true,(153317/500000)⟩,
   ⟨areaIndex (1,4,8),true,(305197/1000000)⟩, ⟨areaIndex (1,2,8),true,(152649/500000)⟩, ⟨areaIndex (0,3,5),true,(422131/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(719047/1000000)⟩, ⟨areaIndex (2,3,5),true,(720929/1000000)⟩, ⟨areaIndex (0,8,9),false,(750263/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(40921/250000)⟩, ⟨areaIndex (0,1,7),true,(119327/1000000)⟩, ⟨areaIndex (1,3,8),false,(17819/31250)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 36,[240, 213, 20, 4, 15],⟨areaIndex (1,2,5),true,(92813/500000)⟩⟩, .regular ⟨.polynomial 7,[220, 3, 218, 7, 153],⟨areaIndex (2,4,9),true,(113763/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[23, 2, 226, 219, 154],⟨areaIndex (1,3,9),true,(64007/500000)⟩⟩, .regular ⟨.polynomial 37,[23, 209, 8, 216, 155],⟨areaIndex (0,5,8),true,(166763/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 41, 227, 217, 185],⟨areaIndex (1,5,8),true,(120591/500000)⟩⟩, .regular ⟨.polynomial 11,[11, 211, 218, 215, 157],⟨areaIndex (4,5,8),true,(20467/200000)⟩⟩,
   .regular ⟨.polynomial 39,[225, 40, 216, 23, 13, 228, 187],⟨areaIndex (1,3,7),true,(117809/1000000)⟩⟩, .regular ⟨.polynomial 41,[7, 24, 9, 0, 224, 41, 159],⟨areaIndex (1,7,9),true,(22461/200000)⟩⟩,
   .regular ⟨.polynomial 14,[14, 228, 2, 25, 221, 230, 146],⟨areaIndex (1,5,7),true,(217187/1000000)⟩⟩, .regular ⟨.polynomial 15,[130, 223, 108, 29, 243, 15, 161],⟨areaIndex (0,4,7),true,(5249/40000)⟩⟩,
   .regular ⟨.polynomial 16,[131, 223, 218, 30, 242, 17, 191],⟨areaIndex (0,3,8),true,(163477/1000000)⟩⟩, .regular ⟨.polynomial 46,[1, 224, 30, 31, 243, 225, 192],⟨areaIndex (0,7,8),true,(6251/62500)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(6251/62500)⟩, ⟨areaIndex (0,3,8),true,(163477/1000000)⟩, ⟨areaIndex (0,4,7),true,(5249/40000)⟩,
   ⟨areaIndex (1,5,7),true,(217187/1000000)⟩, ⟨areaIndex (1,7,9),true,(22461/200000)⟩, ⟨areaIndex (1,3,7),true,(117809/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(20467/200000)⟩, ⟨areaIndex (1,5,8),true,(120591/500000)⟩, ⟨areaIndex (0,5,8),true,(166763/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(64007/500000)⟩, ⟨areaIndex (2,4,9),true,(113763/1000000)⟩, ⟨areaIndex (1,2,5),true,(92813/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 18,[235, 223, 6, 29, 15, 226, 37],⟨areaIndex (2,4,7),true,(221757/1000000)⟩⟩, .regular ⟨.polynomial 47,[13, 16, 37, 221, 10, 7, 197],⟨areaIndex (4,8,9),true,(170521/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[24, 4, 236],⟨areaIndex (0,1,4),true,(5368/15625)⟩⟩, .regular ⟨.polynomial 22,[4, 11, 221],⟨areaIndex (0,3,5),true,(10581/25000)⟩⟩,
   .regular ⟨.polynomial 42,[248, 12, 10],⟨areaIndex (0,4,5),true,(181049/500000)⟩⟩, .regular ⟨.polynomial 44,[8, 9, 218],⟨areaIndex (1,5,9),true,(105623/250000)⟩⟩,
   .regular ⟨.polynomial 25,[12, 37, 220],⟨areaIndex (4,5,7),true,(78633/250000)⟩⟩, .regular ⟨.polynomial 48,[21],⟨areaIndex (4,5,9),false,(346683/500000)⟩⟩,
   .support 45 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [24, 31] ⟨areaIndex (1,2,3),true,(16891/125000)⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (0,2,5),true,(181049/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[220, 15, 256, 32, 254, 25, 230],⟨areaIndex (4,7,8),true,(59601/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[38, 234, 11, 32, 144, 242, 231],⟨areaIndex (3,4,7),true,(10451/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(10451/100000)⟩, ⟨areaIndex (4,7,8),true,(59601/500000)⟩, ⟨areaIndex (0,2,5),true,(181049/500000)⟩,
   ⟨areaIndex (1,2,3),true,(16891/125000)⟩, ⟨areaIndex (4,5,9),false,(346683/500000)⟩, ⟨areaIndex (4,5,7),true,(78633/250000)⟩,
   ⟨areaIndex (1,5,9),true,(105623/250000)⟩, ⟨areaIndex (0,4,5),true,(181049/500000)⟩, ⟨areaIndex (0,3,5),true,(10581/25000)⟩,
   ⟨areaIndex (0,1,4),true,(5368/15625)⟩, ⟨areaIndex (4,8,9),true,(170521/1000000)⟩, ⟨areaIndex (2,4,7),true,(221757/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[216, 18, 20, 256, 258, 0, 25],⟨areaIndex (3,7,8),true,(121133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[33, 224, 255, 13, 265, 29, 251],⟨areaIndex (1,2,7),true,(23863/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[209, 7, 17, 248, 252, 24, 28],⟨areaIndex (2,7,9),true,(30163/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[210, 21, 22, 30, 267, 223, 222],⟨areaIndex (0,2,8),false,(146373/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[211, 22, 23, 31, 7, 247, 35],⟨areaIndex (2,3,8),true,(164473/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[212, 23, 24, 32, 26, 236, 29],⟨areaIndex (3,8,9),true,(6157/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[182, 236, 243, 1, 8, 14],⟨areaIndex (0,5,8),true,(167319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[212, 12, 245, 18, 271, 16, 270],⟨areaIndex (0,1,7),true,(119431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[213, 13, 246, 19, 269, 10],⟨areaIndex (0,2,7),true,(20537/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[13, 233, 19, 27, 224, 223],⟨areaIndex (0,8,9),false,(750237/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[245, 9],⟨areaIndex (2,3,5),true,(720983/1000000)⟩⟩, .regular ⟨.polynomial 29,[246, 12],⟨areaIndex (2,4,5),true,(179763/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(179763/250000)⟩, ⟨areaIndex (2,3,5),true,(720983/1000000)⟩, ⟨areaIndex (0,8,9),false,(750237/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(20537/125000)⟩, ⟨areaIndex (0,1,7),true,(119431/1000000)⟩, ⟨areaIndex (0,5,8),true,(167319/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(6157/31250)⟩, ⟨areaIndex (2,3,8),true,(164473/500000)⟩, ⟨areaIndex (0,2,8),false,(146373/200000)⟩,
   ⟨areaIndex (2,7,9),true,(30163/250000)⟩, ⟨areaIndex (1,2,7),true,(23863/200000)⟩, ⟨areaIndex (3,7,8),true,(121133/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 30,[25, 5, 242],⟨areaIndex (0,3,5),true,(105949/250000)⟩⟩, .regular ⟨.polynomial 31,[11, 257, 248],⟨areaIndex (1,2,8),true,(61063/200000)⟩⟩,
   .regular ⟨.polynomial 32,[260, 258, 15],⟨areaIndex (1,4,8),true,(152601/500000)⟩⟩, .regular ⟨.polynomial 33,[253, 12, 240],⟨areaIndex (2,5,9),true,(76663/250000)⟩⟩,
   .regular ⟨.polynomial 35,[246, 10, 240],⟨areaIndex (3,5,9),true,(23939/62500)⟩⟩, .regular ⟨.polynomial 8,[20, 0, 265, 258, 193],⟨areaIndex (1,3,9),true,(4007/31250)⟩⟩,
   .regular ⟨.polynomial 37,[20, 248, 5, 255, 194],⟨areaIndex (0,5,8),true,(16749/100000)⟩⟩, .regular ⟨.polynomial 11,[7, 249, 256, 253, 195],⟨areaIndex (4,5,8),true,(1599/15625)⟩⟩,
   .regular ⟨.polynomial 39,[263, 35, 254, 18, 9, 266, 225],⟨areaIndex (1,3,7),true,(5891/50000)⟩⟩, .regular ⟨.polynomial 15,[166, 259, 21, 23, 279, 9, 197],⟨areaIndex (0,4,7),true,(8217/62500)⟩⟩,
   .regular ⟨.polynomial 46,[0, 259, 23, 24, 278, 260, 227],⟨areaIndex (0,7,8),true,(100379/1000000)⟩⟩, .regular ⟨.polynomial 47,[6, 8, 29, 255, 5, 3, 231],⟨areaIndex (4,8,9),true,(85497/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(85497/500000)⟩, ⟨areaIndex (0,7,8),true,(100379/1000000)⟩, ⟨areaIndex (0,4,7),true,(8217/62500)⟩,
   ⟨areaIndex (1,3,7),true,(5891/50000)⟩, ⟨areaIndex (4,5,8),true,(1599/15625)⟩, ⟨areaIndex (0,5,8),true,(16749/100000)⟩,
   ⟨areaIndex (1,3,9),true,(4007/31250)⟩, ⟨areaIndex (3,5,9),true,(23939/62500)⟩, ⟨areaIndex (2,5,9),true,(76663/250000)⟩,
   ⟨areaIndex (1,4,8),true,(152601/500000)⟩, ⟨areaIndex (1,2,8),true,(61063/200000)⟩, ⟨areaIndex (0,3,5),true,(105949/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 42,[280, 5, 4],⟨areaIndex (0,4,5),true,(181413/500000)⟩⟩, .regular ⟨.polynomial 48,[9],⟨areaIndex (4,5,9),false,(173337/250000)⟩⟩,
   .regular ⟨.polynomial 26,[1],⟨areaIndex (0,2,5),true,(181413/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[249, 6, 285, 19, 283, 12, 259],⟨areaIndex (4,7,8),true,(119203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[24, 263, 5, 19, 173, 271, 260],⟨areaIndex (3,4,7),true,(104523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[19, 252, 283, 6, 293, 15, 279],⟨areaIndex (1,2,7),true,(59659/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[4, 254, 6, 10, 245, 244],⟨areaIndex (0,8,9),false,(93779/125000)⟩⟩, .regular ⟨.polynomial 29,[266, 3],⟨areaIndex (2,4,5),true,(719053/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[2, 276, 267],⟨areaIndex (1,2,8),true,(152659/500000)⟩⟩, .regular ⟨.polynomial 15,[178, 271, 4, 6, 291, 1, 209],⟨areaIndex (0,4,7),true,(131561/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[0, 271, 6, 7, 290, 272, 239],⟨areaIndex (0,7,8),true,(50253/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[4, 258, 289, 0, 299, 2, 285],⟨areaIndex (1,2,7),true,(119319/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(119319/1000000)⟩, ⟨areaIndex (0,7,8),true,(50253/500000)⟩, ⟨areaIndex (0,4,7),true,(131561/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(152659/500000)⟩, ⟨areaIndex (2,4,5),true,(719053/1000000)⟩, ⟨areaIndex (0,8,9),false,(93779/125000)⟩,
   ⟨areaIndex (1,2,7),true,(59659/500000)⟩, ⟨areaIndex (3,4,7),true,(104523/1000000)⟩, ⟨areaIndex (4,7,8),true,(119203/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(181413/500000)⟩, ⟨areaIndex (4,5,9),false,(173337/250000)⟩, ⟨areaIndex (0,4,5),true,(181413/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 14,[4, 280, 16, 0, 273, 282, 198],⟨areaIndex (1,5,7),true,(217193/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(217193/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(217193/1000000)⟩]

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
  have hsub : exported.all (state20.contains) = true := by decide +kernel
  intro e he
  exact hb21 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppppmppmStage1
