module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmmmppmpm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmppmpmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(4352/15625)), ((21139/200000),(328699/1000000)), ((45227/100000),(881577/1000000)), ((84931/200000),(907/1000)), ((47001/250000),(107711/200000)), ((813863/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((23021/50000),(907/1000)), ((442677/1000000),(864189/1000000)), ((46181/200000),(129193/200000)), ((195681/500000),(683529/1000000)), ((840659/1000000),(1)), ((119863/1000000),(114319/200000))]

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
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (0,3,7) true, Bracket.fact (0,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) false,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) false,
   Bracket.fact (1,4,7) false, Bracket.fact (1,5,7) false, Bracket.fact (1,5,8) false,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true, Bracket.fact (5,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(13790677749/25000000000)⟩, ⟨areaIndex (4,5,9),false,(55989417/100000000)⟩, ⟨areaIndex (4,5,8),false,(17388900663/50000000000)⟩,
   ⟨areaIndex (3,4,8),false,(15319432139/31250000000)⟩, ⟨areaIndex (2,4,9),false,(69878312427/100000000000)⟩, ⟨areaIndex (2,4,5),false,(301202043007/500000000000)⟩,
   ⟨areaIndex (2,3,9),false,(43113854901/100000000000)⟩, ⟨areaIndex (2,3,5),false,(95793889/100000000)⟩, ⟨areaIndex (1,5,9),false,(38188789341/40000000000)⟩,
   ⟨areaIndex (1,4,9),false,(884439196333/1000000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(171870414321/200000000000)⟩,
   ⟨areaIndex (1,2,9),false,(44349027179/100000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(94800436407/200000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(25713590151/31250000000)⟩, ⟨areaIndex (0,2,9),false,(536889126659/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(420230677007/500000000000)⟩, ⟨areaIndex (0,1,5),false,(289300151763/1000000000000)⟩, ⟨areaIndex (0,1,2),false,(52759976/244140625)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(279/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩,
   ⟨areaIndex (1,4,5),true,(172683249667/1000000000000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(4944461127/40000000000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(5032256067/50000000000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,5),true,(4842319209/20000000000)⟩, ⟨areaIndex (0,2,4),true,(2958316559/7812500000)⟩, ⟨areaIndex (0,2,3),true,(3221390973/12500000000)⟩,
   ⟨areaIndex (0,1,9),true,(100763909717/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(115560803667/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(3801949761/25000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,8,9) true false
      [((1),[10, 13]), ((-1),[10]), ((-1),[4, 13]), ((-1),[11, 12]), ((1),[4, 11]), ((1),[12])] (13790677749/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (55989417/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,8) true false
      [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10])] (17388900663/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,8) true false
      [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((1),[]), ((1),[3, 10])] (15319432139/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (69878312427/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (301202043007/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (43113854901/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (95793889/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (38188789341/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (884439196333/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (171870414321/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (44349027179/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (94800436407/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (25713590151/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (536889126659/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (420230677007/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (289300151763/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (52759976/244140625) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (172683249667/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (4944461127/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,5) true true
      [((-1),[4, 5]), ((1),[0, 4])] (5032256067/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (4842319209/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (2958316559/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (3221390973/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (100763909717/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (115560803667/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (3801949761/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (0,5,7) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (1,3,4) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,3,4,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,3,7,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 7 1 3 4 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 4 0 3 7 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 3 8 0 4 7 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 3 8 1 4 7 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 4 9 0 3 7 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 4 9 1 3 7 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 7 8 0 1 3 4

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 7 8 0 2 3 5

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 7 8 0 3 4 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,3,4,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,3,5,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,4,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,5,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (1,4,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (3,4,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (4,5,7,9)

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

def terms29 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(3,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(3,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(7,8,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(3,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .fan (0,4,7) 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (1,2,4) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (3,4,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (4,5,9) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨4,1,3,7,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨7,0,3,4,8⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨7,0,3,5,8⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 0 8 4 5 7 9

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 2 5 0 3 7 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (0,4,7,9)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (3,5,7,8)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (0,3,4,5)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .fan (0,3,5) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (1,3,5) 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (1,3,5,8)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (2,5,7,8)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨7,2,4,5,9⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (1,4,7,9)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (2,4,7,9)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (4,7,8,9)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (2,5,9) 8

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨1,0,3,4,9⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 2 8 0 1 3 5

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .affine (0,2,3,8)

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (0,2,5,8)

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .affine (0,3,5,8)

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (0,3,7,9)

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .affine (0,5,8,9)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (1,2,5,8)

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .affine (1,3,4,5)

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (1,3,7,9)

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .affine (1,5,7,8)

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .affine (1,5,8,9)

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .affine (2,3,4,7)

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .affine (2,4,5,8)

def clause81 : Clause := [(relation81.index facts true).getD []]

def terms82 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause82 : Clause := [(terms82.index facts).getD []]

theorem clause82_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause82).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms82 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms82,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms83 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause83 : Clause := [(terms83.index facts).getD []]

theorem clause83_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause83).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms83 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms83,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms84 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause84 : Clause := [(terms84.index facts).getD []]

theorem clause84_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause84).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms84 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms84,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   clause28_holds S hbox hs,
   clause29_holds S hbox hs,
   clause30_holds S hbox hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   clause82_holds S hbox hs,
   clause83_holds S hbox hs,
   clause84_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[19, 60, 37],⟨areaIndex (0,4,7),false,(127367/200000)⟩⟩, .regular ⟨.polynomial 1,[17, 59, 28],⟨areaIndex (0,7,9),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[57, 56, 28],⟨areaIndex (0,5,7),true,(309611/1000000)⟩⟩, .regular ⟨.polynomial 3,[14, 53, 40],⟨areaIndex (1,4,7),false,(673353/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[66, 58, 64, 61, 3],⟨areaIndex (0,3,8),true,(114929/1000000)⟩⟩, .regular ⟨.polynomial 5,[58, 54, 57, 56, 14],⟨areaIndex (1,2,3),true,(12789/125000)⟩⟩,
   .regular ⟨.polynomial 6,[71, 38, 67, 48, 13],⟨areaIndex (0,3,9),true,(71217/500000)⟩⟩, .regular ⟨.polynomial 7,[69, 38, 2, 44, 10],⟨areaIndex (0,3,7),true,(153461/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[77, 44, 70, 54, 19],⟨areaIndex (0,4,8),true,(112623/1000000)⟩⟩, .regular ⟨.polynomial 9,[71, 36, 67, 44, 25],⟨areaIndex (3,4,7),true,(25703/250000)⟩⟩,
   .regular ⟨.polynomial 10,[73, 43, 71, 49, 17],⟨areaIndex (0,5,8),true,(34473/250000)⟩⟩, .regular ⟨.polynomial 11,[69, 36, 8, 38, 9],⟨areaIndex (4,5,7),true,(6733/62500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(6733/62500)⟩, ⟨areaIndex (0,5,8),true,(34473/250000)⟩, ⟨areaIndex (3,4,7),true,(25703/250000)⟩,
   ⟨areaIndex (0,4,8),true,(112623/1000000)⟩, ⟨areaIndex (0,3,7),true,(153461/1000000)⟩, ⟨areaIndex (0,3,9),true,(71217/500000)⟩,
   ⟨areaIndex (1,2,3),true,(12789/125000)⟩, ⟨areaIndex (0,3,8),true,(114929/1000000)⟩, ⟨areaIndex (1,4,7),false,(673353/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(309611/1000000)⟩, ⟨areaIndex (0,7,9),false,(508137/1000000)⟩, ⟨areaIndex (0,4,7),false,(127367/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[63, 66, 48, 79, 58, 4, 11],⟨areaIndex (1,3,8),true,(82251/500000)⟩⟩, .regular ⟨.polynomial 13,[5, 59, 44, 82, 67, 64, 9],⟨areaIndex (0,3,8),true,(133007/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[72, 43, 41, 0, 70, 45, 17],⟨areaIndex (0,7,9),true,(10491/50000)⟩⟩, .regular ⟨.polynomial 15,[62, 44, 42, 2, 60, 46, 18],⟨areaIndex (1,7,9),true,(43159/200000)⟩⟩,
   .regular ⟨.polynomial 16,[47, 72, 70, 51, 2, 43, 16],⟨areaIndex (0,3,7),true,(31021/200000)⟩⟩, .regular ⟨.polynomial 17,[48, 62, 61, 52, 4, 44, 17],⟨areaIndex (1,3,7),true,(32083/200000)⟩⟩,
   .regular ⟨.polynomial 18,[88, 46, 69, 72, 87, 49, 37],⟨areaIndex (1,7,8),true,(6793/62500)⟩⟩, .regular ⟨.polynomial 19,[84, 45, 62, 73, 82, 50, 37],⟨areaIndex (2,7,8),true,(63073/500000)⟩⟩,
   .regular ⟨.polynomial 20,[55, 74, 76, 51, 13, 48, 39],⟨areaIndex (7,8,9),true,(13131/125000)⟩⟩, .regular ⟨.polynomial 21,[40, 4, 11],⟨areaIndex (0,4,7),false,(282459/500000)⟩⟩,
   .regular ⟨.polynomial 22,[40, 5, 56],⟨areaIndex (0,5,7),false,(19751/31250)⟩⟩, .regular ⟨.polynomial 23,[14, 77, 51],⟨areaIndex (0,4,7),true,(298623/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(298623/1000000)⟩, ⟨areaIndex (0,5,7),false,(19751/31250)⟩, ⟨areaIndex (0,4,7),false,(282459/500000)⟩,
   ⟨areaIndex (7,8,9),true,(13131/125000)⟩, ⟨areaIndex (2,7,8),true,(63073/500000)⟩, ⟨areaIndex (1,7,8),true,(6793/62500)⟩,
   ⟨areaIndex (1,3,7),true,(32083/200000)⟩, ⟨areaIndex (0,3,7),true,(31021/200000)⟩, ⟨areaIndex (1,7,9),true,(43159/200000)⟩,
   ⟨areaIndex (0,7,9),true,(10491/50000)⟩, ⟨areaIndex (0,3,8),true,(133007/1000000)⟩, ⟨areaIndex (1,3,8),true,(82251/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[13, 78, 50],⟨areaIndex (0,5,7),true,(80973/250000)⟩⟩, .regular ⟨.polynomial 25,[71, 6, 53],⟨areaIndex (1,4,7),true,(9209/31250)⟩⟩,
   .regular ⟨.polynomial 26,[16, 57, 54],⟨areaIndex (3,4,8),true,(72203/250000)⟩⟩, .regular ⟨.polynomial 27,[15, 54, 52],⟨areaIndex (4,5,9),true,(9179/31250)⟩⟩,
   .regular ⟨.polynomial 28,[90],⟨areaIndex (0,1,3),false,(153/500)⟩⟩, .regular ⟨.polynomial 29,[1],⟨areaIndex (2,5,9),false,(22071/31250)⟩⟩,
   .regular ⟨.polynomial 30,[68],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 31,[69],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 31,[75],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[52, 23, 9, 16, 104, 27, 86],⟨areaIndex (1,2,7),true,(1643/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[52, 68, 9, 17, 99, 77],⟨areaIndex (2,3,7),true,(149533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[13, 63, 89, 26, 97, 18],⟨areaIndex (0,3,8),true,(36293/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(36293/250000)⟩, ⟨areaIndex (2,3,7),true,(149533/1000000)⟩, ⟨areaIndex (1,2,7),true,(1643/12500)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(22071/31250)⟩, ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (4,5,9),true,(9179/31250)⟩,
   ⟨areaIndex (3,4,8),true,(72203/250000)⟩, ⟨areaIndex (1,4,7),true,(9209/31250)⟩, ⟨areaIndex (0,5,7),true,(80973/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[14, 64, 90, 27, 92, 21],⟨areaIndex (0,8,9),true,(1951/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[15, 65, 91, 28, 108, 90, 3],⟨areaIndex (1,2,8),true,(131283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[16, 66, 92, 29, 108, 89, 20],⟨areaIndex (1,3,8),true,(121477/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[55, 66, 24, 15, 102, 44, 9],⟨areaIndex (2,5,7),false,(581299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,3,4, false⟩,[56, 67, 25, 16, 102, 75],⟨areaIndex (3,4,7),true,(20977/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[18, 67, 95, 30, 106, 84, 6],⟨areaIndex (2,3,8),true,(122783/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[53, 15, 88, 3, 111, 104],⟨areaIndex (0,4,8),true,(113943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[54, 16, 89, 4, 111, 104, 102],⟨areaIndex (0,5,8),true,(80101/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[55, 17, 90, 5, 53, 79],⟨areaIndex (4,8,9),false,(264307/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,3, true⟩,[54, 72, 29, 19, 115, 64, 38],⟨areaIndex (0,3,7),false,(199351/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[55, 73, 30, 20, 112, 62],⟨areaIndex (0,7,9),false,(24187/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,4,5, false⟩,[56, 74, 31, 21, 95, 19],⟨areaIndex (4,5,7),true,(4641/40000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(4641/40000)⟩, ⟨areaIndex (0,7,9),false,(24187/50000)⟩, ⟨areaIndex (0,3,7),false,(199351/500000)⟩,
   ⟨areaIndex (4,8,9),false,(264307/500000)⟩, ⟨areaIndex (0,5,8),true,(80101/500000)⟩, ⟨areaIndex (0,4,8),true,(113943/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(122783/500000)⟩, ⟨areaIndex (3,4,7),true,(20977/200000)⟩, ⟨areaIndex (2,5,7),false,(581299/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(121477/500000)⟩, ⟨areaIndex (1,2,8),true,(131283/1000000)⟩, ⟨areaIndex (0,8,9),true,(1951/12500)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[16, 81, 87, 6, 119, 118, 116],⟨areaIndex (0,1,8),true,(99057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,9, true⟩,[9, 75, 29, 88, 91, 81, 79],⟨areaIndex (3,8,9),true,(133363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[53, 78, 81, 9, 112, 14],⟨areaIndex (0,3,7),true,(81359/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[54, 79, 82, 10, 44, 107, 14],⟨areaIndex (0,7,9),true,(249991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[55, 80, 83, 11, 19, 54],⟨areaIndex (4,5,7),false,(68469/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,2,5, false⟩,[54, 78, 80, 5, 58, 23],⟨areaIndex (2,5,7),false,(285853/500000)⟩⟩,
   .regular ⟨.polynomial 32,[108, 33],⟨areaIndex (0,4,9),true,(352449/500000)⟩⟩, .regular ⟨.polynomial 33,[36, 86],⟨areaIndex (1,3,4),true,(354269/500000)⟩⟩,
   .regular ⟨.polynomial 34,[37, 87],⟨areaIndex (1,3,5),true,(354269/500000)⟩⟩, .regular ⟨.polynomial 35,[38, 36],⟨areaIndex (1,4,9),true,(360293/500000)⟩⟩,
   .regular ⟨.polynomial 36,[38, 89],⟨areaIndex (2,3,5),true,(181499/250000)⟩⟩, .regular ⟨.polynomial 37,[16, 113, 87],⟨areaIndex (0,4,7),true,(299943/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(299943/1000000)⟩, ⟨areaIndex (2,3,5),true,(181499/250000)⟩, ⟨areaIndex (1,4,9),true,(360293/500000)⟩,
   ⟨areaIndex (1,3,5),true,(354269/500000)⟩, ⟨areaIndex (1,3,4),true,(354269/500000)⟩, ⟨areaIndex (0,4,9),true,(352449/500000)⟩,
   ⟨areaIndex (2,5,7),false,(285853/500000)⟩, ⟨areaIndex (4,5,7),false,(68469/250000)⟩, ⟨areaIndex (0,7,9),true,(249991/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(81359/500000)⟩, ⟨areaIndex (3,8,9),true,(133363/1000000)⟩, ⟨areaIndex (0,1,8),true,(99057/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 1,[76, 8, 87],⟨areaIndex (0,4,7),false,(268573/500000)⟩⟩, .regular ⟨.polynomial 2,[17, 115, 87],⟨areaIndex (0,5,7),true,(173101/500000)⟩⟩,
   .regular ⟨.polynomial 38,[24, 108, 102],⟨areaIndex (1,2,4),true,(317283/1000000)⟩⟩, .regular ⟨.polynomial 39,[22, 94, 91],⟨areaIndex (3,4,8),true,(58177/200000)⟩⟩,
   .regular ⟨.polynomial 40,[16, 91, 89],⟨areaIndex (4,5,9),true,(12081/40000)⟩⟩, .regular ⟨.polynomial 41,[136, 126, 133, 130, 36],⟨areaIndex (0,2,5),true,(57849/200000)⟩⟩,
   .regular ⟨.polynomial 4,[128, 120, 15, 23, 5],⟨areaIndex (0,3,8),true,(77337/500000)⟩⟩, .regular ⟨.polynomial 42,[138, 10, 135, 61, 38],⟨areaIndex (1,2,5),true,(123217/500000)⟩⟩,
   .regular ⟨.polynomial 43,[0, 110, 120, 9, 38],⟨areaIndex (1,2,3),true,(64023/500000)⟩⟩, .regular ⟨.polynomial 6,[134, 101, 130, 111, 37],⟨areaIndex (0,3,9),true,(150433/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[132, 101, 3, 29, 73],⟨areaIndex (0,3,7),true,(164751/1000000)⟩⟩, .regular ⟨.polynomial 8,[140, 7, 133, 117, 82],⟨areaIndex (0,4,8),true,(114221/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(114221/1000000)⟩, ⟨areaIndex (0,3,7),true,(164751/1000000)⟩, ⟨areaIndex (0,3,9),true,(150433/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(64023/500000)⟩, ⟨areaIndex (1,2,5),true,(123217/500000)⟩, ⟨areaIndex (0,3,8),true,(77337/500000)⟩,
   ⟨areaIndex (0,2,5),true,(57849/200000)⟩, ⟨areaIndex (4,5,9),true,(12081/40000)⟩, ⟨areaIndex (3,4,8),true,(58177/200000)⟩,
   ⟨areaIndex (1,2,4),true,(317283/1000000)⟩, ⟨areaIndex (0,5,7),true,(173101/500000)⟩, ⟨areaIndex (0,4,7),false,(268573/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 44,[16, 99, 46, 107, 81],⟨areaIndex (3,4,7),true,(10549/100000)⟩⟩, .regular ⟨.polynomial 45,[13, 104, 127, 0, 27],⟨areaIndex (4,7,8),true,(9457/100000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 105, 128, 108, 28],⟨areaIndex (5,7,8),true,(51223/500000)⟩⟩, .regular ⟨.polynomial 11,[15, 100, 13, 102, 28],⟨areaIndex (4,5,7),true,(62111/500000)⟩⟩,
   .regular ⟨.polynomial 47,[101, 4, 103, 32, 11, 130, 23],⟨areaIndex (0,8,9),true,(6117/31250)⟩⟩, .regular ⟨.polynomial 48,[6, 116, 108, 11, 131, 18, 23],⟨areaIndex (0,3,8),true,(3839/20000)⟩⟩,
   .regular ⟨.polynomial 14,[18, 28, 105, 0, 23, 109, 81],⟨areaIndex (0,7,9),true,(251739/1000000)⟩⟩, .regular ⟨.polynomial 15,[53, 29, 106, 40, 21, 110, 82],⟨areaIndex (1,7,9),true,(262961/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[111, 25, 134, 115, 2, 107, 35],⟨areaIndex (0,3,7),true,(34829/200000)⟩⟩, .regular ⟨.polynomial 17,[112, 23, 62, 116, 42, 108, 36],⟨areaIndex (1,3,7),true,(94319/500000)⟩⟩,
   .regular ⟨.polynomial 18,[152, 8, 26, 136, 151, 113, 101],⟨areaIndex (1,7,8),true,(110621/1000000)⟩⟩, .regular ⟨.polynomial 19,[148, 8, 24, 137, 17, 114, 101],⟨areaIndex (2,7,8),true,(17159/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(17159/125000)⟩, ⟨areaIndex (1,7,8),true,(110621/1000000)⟩, ⟨areaIndex (1,3,7),true,(94319/500000)⟩,
   ⟨areaIndex (0,3,7),true,(34829/200000)⟩, ⟨areaIndex (1,7,9),true,(262961/1000000)⟩, ⟨areaIndex (0,7,9),true,(251739/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(3839/20000)⟩, ⟨areaIndex (0,8,9),true,(6117/31250)⟩, ⟨areaIndex (4,5,7),true,(62111/500000)⟩,
   ⟨areaIndex (5,7,8),true,(51223/500000)⟩, ⟨areaIndex (4,7,8),true,(9457/100000)⟩, ⟨areaIndex (3,4,7),true,(10549/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 20,[119, 138, 29, 115, 14, 10, 103],⟨areaIndex (7,8,9),true,(107471/1000000)⟩⟩, .regular ⟨.polynomial 22,[103, 4, 119],⟨areaIndex (0,5,7),false,(9578/15625)⟩⟩,
   .regular ⟨.polynomial 23,[14, 140, 12],⟨areaIndex (0,4,7),true,(301791/1000000)⟩⟩, .regular ⟨.polynomial 49,[103, 8, 114],⟨areaIndex (0,4,7),false,(267699/500000)⟩⟩,
   .regular ⟨.polynomial 24,[44, 142, 13],⟨areaIndex (0,5,7),true,(5557/15625)⟩⟩, .regular ⟨.polynomial 25,[135, 6, 15],⟨areaIndex (1,4,7),true,(298191/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[17, 121, 16],⟨areaIndex (3,4,8),true,(14653/50000)⟩⟩, .regular ⟨.polynomial 50,[125, 122, 16],⟨areaIndex (3,5,8),true,(144223/500000)⟩⟩,
   .regular ⟨.polynomial 27,[16, 119, 117],⟨areaIndex (4,5,9),true,(155111/500000)⟩⟩, .regular ⟨.polynomial 29,[0],⟨areaIndex (2,5,9),false,(344889/500000)⟩⟩,
   .regular ⟨.polynomial 31,[35],⟨areaIndex (3,4,5),false,(68501/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[114, 4, 23, 17, 166, 26, 32],⟨areaIndex (1,2,8),true,(30037/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(30037/200000)⟩, ⟨areaIndex (3,4,5),false,(68501/250000)⟩, ⟨areaIndex (2,5,9),false,(344889/500000)⟩,
   ⟨areaIndex (4,5,9),true,(155111/500000)⟩, ⟨areaIndex (3,5,8),true,(144223/500000)⟩, ⟨areaIndex (3,4,8),true,(14653/50000)⟩,
   ⟨areaIndex (1,4,7),true,(298191/1000000)⟩, ⟨areaIndex (0,5,7),true,(5557/15625)⟩, ⟨areaIndex (0,4,7),false,(267699/500000)⟩,
   ⟨areaIndex (0,4,7),true,(301791/1000000)⟩, ⟨areaIndex (0,5,7),false,(9578/15625)⟩, ⟨areaIndex (7,8,9),true,(107471/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[114, 130, 7, 15, 161, 37],⟨areaIndex (2,3,7),true,(170877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[115, 5, 53, 19, 114, 2],⟨areaIndex (4,5,8),false,(20889/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[10, 24, 152, 26, 168, 42, 16],⟨areaIndex (1,3,8),true,(32067/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[115, 126, 20, 12, 33, 104, 5],⟨areaIndex (2,5,7),false,(561339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[14, 25, 154, 56, 165, 41, 3],⟨areaIndex (2,3,8),true,(33701/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[112, 10, 147, 2, 170, 163],⟨areaIndex (0,4,8),true,(57257/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[113, 11, 148, 3, 111, 137],⟨areaIndex (4,8,9),false,(102927/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,3, true⟩,[112, 130, 23, 13, 173, 122, 33],⟨areaIndex (0,3,7),false,(196091/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[113, 131, 24, 14, 170, 120],⟨areaIndex (0,7,9),false,(240127/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,3,4, false⟩,[114, 132, 25, 15, 49, 140],⟨areaIndex (3,4,7),true,(52929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[74, 14, 145, 5, 40, 167],⟨areaIndex (0,5,8),true,(81573/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,9, true⟩,[7, 32, 23, 146, 149, 139, 137],⟨areaIndex (3,8,9),true,(27697/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(27697/200000)⟩, ⟨areaIndex (0,5,8),true,(81573/500000)⟩, ⟨areaIndex (3,4,7),true,(52929/500000)⟩,
   ⟨areaIndex (0,7,9),false,(240127/500000)⟩, ⟨areaIndex (0,3,7),false,(196091/500000)⟩, ⟨areaIndex (4,8,9),false,(102927/200000)⟩,
   ⟨areaIndex (0,4,8),true,(57257/500000)⟩, ⟨areaIndex (2,3,8),true,(33701/125000)⟩, ⟨areaIndex (2,5,7),false,(561339/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(32067/125000)⟩, ⟨areaIndex (4,5,8),false,(20889/62500)⟩, ⟨areaIndex (2,3,7),true,(170877/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[111, 34, 139, 2, 38, 53, 31],⟨areaIndex (0,7,9),true,(66351/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[112, 35, 140, 3, 14, 11],⟨areaIndex (4,5,7),false,(129601/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,2,5, false⟩,[111, 135, 137, 34, 115, 16],⟨areaIndex (2,5,7),false,(560691/1000000)⟩⟩, .regular ⟨.polynomial 32,[165, 26],⟨areaIndex (0,4,9),true,(707321/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[29, 143],⟨areaIndex (1,3,4),true,(710471/1000000)⟩⟩, .regular ⟨.polynomial 34,[30, 144],⟨areaIndex (1,3,5),true,(710471/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[31, 29],⟨areaIndex (1,4,9),true,(362471/500000)⟩⟩, .regular ⟨.polynomial 36,[31, 146],⟨areaIndex (2,3,5),true,(368561/500000)⟩⟩,
   .regular ⟨.polynomial 37,[14, 170, 42],⟨areaIndex (0,4,7),true,(75521/250000)⟩⟩, .regular ⟨.polynomial 1,[133, 8, 144],⟨areaIndex (0,4,7),false,(521733/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 172, 43],⟨areaIndex (0,5,7),true,(5603/15625)⟩⟩, .regular ⟨.polynomial 38,[23, 165, 159],⟨areaIndex (1,2,4),true,(67237/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(67237/200000)⟩, ⟨areaIndex (0,5,7),true,(5603/15625)⟩, ⟨areaIndex (0,4,7),false,(521733/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(75521/250000)⟩, ⟨areaIndex (2,3,5),true,(368561/500000)⟩, ⟨areaIndex (1,4,9),true,(362471/500000)⟩,
   ⟨areaIndex (1,3,5),true,(710471/1000000)⟩, ⟨areaIndex (1,3,4),true,(710471/1000000)⟩, ⟨areaIndex (0,4,9),true,(707321/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(560691/1000000)⟩, ⟨areaIndex (4,5,7),false,(129601/500000)⟩, ⟨areaIndex (0,7,9),true,(66351/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 39,[14, 151, 46],⟨areaIndex (3,4,8),true,(73357/250000)⟩⟩, .regular ⟨.polynomial 42,[192, 7, 189, 52, 92],⟨areaIndex (1,2,5),true,(254843/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[0, 164, 174, 6, 28],⟨areaIndex (1,2,3),true,(66871/500000)⟩⟩, .regular ⟨.polynomial 8,[192, 2, 185, 169, 134],⟨areaIndex (0,4,8),true,(114563/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 151, 34, 159, 133],⟨areaIndex (3,4,7),true,(53031/500000)⟩⟩, .regular ⟨.polynomial 45,[8, 156, 179, 0, 21],⟨areaIndex (4,7,8),true,(19357/200000)⟩⟩,
   .regular ⟨.polynomial 46,[7, 157, 180, 160, 22],⟨areaIndex (5,7,8),true,(6693/62500)⟩⟩, .regular ⟨.polynomial 11,[10, 152, 8, 154, 22],⟨areaIndex (4,5,7),true,(63969/500000)⟩⟩,
   .regular ⟨.polynomial 47,[153, 4, 155, 21, 35, 182, 18],⟨areaIndex (0,8,9),true,(42189/200000)⟩⟩, .regular ⟨.polynomial 48,[48, 168, 160, 63, 183, 13, 18],⟨areaIndex (0,3,8),true,(1593/8000)⟩⟩,
   .regular ⟨.polynomial 15,[40, 22, 157, 31, 15, 161, 133],⟨areaIndex (1,7,9),true,(270433/1000000)⟩⟩, .regular ⟨.polynomial 16,[162, 19, 185, 166, 1, 158, 28],⟨areaIndex (0,3,7),true,(18061/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(18061/100000)⟩, ⟨areaIndex (1,7,9),true,(270433/1000000)⟩, ⟨areaIndex (0,3,8),true,(1593/8000)⟩,
   ⟨areaIndex (0,8,9),true,(42189/200000)⟩, ⟨areaIndex (4,5,7),true,(63969/500000)⟩, ⟨areaIndex (5,7,8),true,(6693/62500)⟩,
   ⟨areaIndex (4,7,8),true,(19357/200000)⟩, ⟨areaIndex (3,4,7),true,(53031/500000)⟩, ⟨areaIndex (0,4,8),true,(114563/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(66871/500000)⟩, ⟨areaIndex (1,2,5),true,(254843/1000000)⟩, ⟨areaIndex (3,4,8),true,(73357/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 17,[163, 17, 49, 167, 33, 159, 29],⟨areaIndex (1,3,7),true,(197353/1000000)⟩⟩, .regular ⟨.polynomial 18,[203, 7, 20, 187, 202, 164, 152],⟨areaIndex (1,7,8),true,(111249/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[199, 7, 18, 188, 68, 165, 152],⟨areaIndex (2,7,8),true,(139807/1000000)⟩⟩, .regular ⟨.polynomial 20,[170, 189, 23, 166, 65, 9, 154],⟨areaIndex (7,8,9),true,(108149/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[198, 154, 41],⟨areaIndex (0,4,5),false,(460141/1000000)⟩⟩, .regular ⟨.polynomial 22,[155, 5, 171],⟨areaIndex (0,5,7),false,(606527/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[14, 192, 12],⟨areaIndex (0,4,7),true,(76087/250000)⟩⟩, .regular ⟨.polynomial 24,[32, 193, 12],⟨areaIndex (0,5,7),true,(181617/500000)⟩⟩,
   .regular ⟨.polynomial 25,[186, 6, 14],⟨areaIndex (1,4,7),true,(150517/500000)⟩⟩, .regular ⟨.polynomial 26,[16, 172, 15],⟨areaIndex (3,4,8),true,(295847/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[176, 173, 15],⟨areaIndex (3,5,8),true,(9159/31250)⟩⟩, .regular ⟨.polynomial 27,[15, 170, 168],⟨areaIndex (4,5,9),true,(156969/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(156969/500000)⟩, ⟨areaIndex (3,5,8),true,(9159/31250)⟩, ⟨areaIndex (3,4,8),true,(295847/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(150517/500000)⟩, ⟨areaIndex (0,5,7),true,(181617/500000)⟩, ⟨areaIndex (0,4,7),true,(76087/250000)⟩,
   ⟨areaIndex (0,5,7),false,(606527/1000000)⟩, ⟨areaIndex (0,4,5),false,(460141/1000000)⟩, ⟨areaIndex (7,8,9),true,(108149/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(139807/1000000)⟩, ⟨areaIndex (1,7,8),true,(111249/1000000)⟩, ⟨areaIndex (1,3,7),true,(197353/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 29,[0],⟨areaIndex (2,5,9),false,(343031/500000)⟩⟩, .regular ⟨.polynomial 31,[29],⟨areaIndex (3,4,5),false,(131439/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[165, 4, 22, 16, 217, 23, 26],⟨areaIndex (1,2,8),true,(78761/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[165, 181, 7, 15, 212, 31],⟨areaIndex (2,3,7),true,(178493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[166, 5, 41, 18, 11, 2],⟨areaIndex (4,5,8),false,(19967/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[31, 23, 203, 25, 219, 36, 16],⟨areaIndex (1,3,8),true,(130777/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[166, 177, 41, 11, 84, 155, 5],⟨areaIndex (2,5,7),false,(557779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[13, 24, 205, 44, 216, 35, 3],⟨areaIndex (2,3,8),true,(55627/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[163, 10, 198, 2, 221, 214],⟨areaIndex (0,4,8),true,(114889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[164, 11, 199, 3, 162, 188],⟨areaIndex (4,8,9),false,(509471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,3, true⟩,[163, 181, 23, 13, 224, 173, 84],⟨areaIndex (0,3,7),false,(194527/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[164, 182, 24, 14, 221, 171],⟨areaIndex (0,7,9),false,(19097/40000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,7,9),false,(19097/40000)⟩, ⟨areaIndex (0,3,7),false,(194527/500000)⟩, ⟨areaIndex (4,8,9),false,(509471/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(114889/1000000)⟩, ⟨areaIndex (2,3,8),true,(55627/200000)⟩, ⟨areaIndex (2,5,7),false,(557779/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(130777/500000)⟩, ⟨areaIndex (4,5,8),false,(19967/62500)⟩, ⟨areaIndex (2,3,7),true,(178493/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(78761/500000)⟩, ⟨areaIndex (3,4,5),false,(131439/500000)⟩, ⟨areaIndex (2,5,9),false,(343031/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,3,4, false⟩,[165, 183, 25, 15, 43, 191],⟨areaIndex (3,4,7),true,(106361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[125, 14, 196, 5, 91, 218],⟨areaIndex (0,5,8),true,(82313/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,9, true⟩,[7, 31, 23, 197, 200, 190, 188],⟨areaIndex (3,8,9),true,(6981/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[162, 33, 190, 2, 89, 47, 30],⟨areaIndex (0,7,9),true,(269209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[163, 34, 191, 3, 14, 11],⟨areaIndex (4,5,7),false,(61923/250000)⟩⟩, .regular ⟨.polynomial 32,[215, 25],⟨areaIndex (0,4,9),true,(707999/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[28, 193],⟨areaIndex (1,3,4),true,(711099/1000000)⟩⟩, .regular ⟨.polynomial 34,[29, 194],⟨areaIndex (1,3,5),true,(711099/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[30, 28],⟨areaIndex (1,4,9),true,(90781/125000)⟩⟩, .regular ⟨.polynomial 36,[30, 196],⟨areaIndex (2,3,5),true,(739657/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[184, 36, 8],⟨areaIndex (3,5,8),false,(258193/500000)⟩⟩, .regular ⟨.polynomial 37,[14, 221, 41],⟨areaIndex (0,4,7),true,(152337/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(152337/500000)⟩, ⟨areaIndex (3,5,8),false,(258193/500000)⟩, ⟨areaIndex (2,3,5),true,(739657/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(90781/125000)⟩, ⟨areaIndex (1,3,5),true,(711099/1000000)⟩, ⟨areaIndex (1,3,4),true,(711099/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(707999/1000000)⟩, ⟨areaIndex (4,5,7),false,(61923/250000)⟩, ⟨areaIndex (0,7,9),true,(269209/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(6981/50000)⟩, ⟨areaIndex (0,5,8),true,(82313/500000)⟩, ⟨areaIndex (3,4,7),true,(106361/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 1,[184, 8, 195],⟨areaIndex (0,4,7),false,(64741/125000)⟩⟩, .regular ⟨.polynomial 2,[11, 223, 42],⟨areaIndex (0,5,7),true,(182357/500000)⟩⟩,
   .regular ⟨.polynomial 38,[23, 216, 210],⟨areaIndex (1,2,4),true,(171761/500000)⟩⟩, .regular ⟨.polynomial 39,[14, 202, 45],⟨areaIndex (3,4,8),true,(148073/500000)⟩⟩,
   .regular ⟨.polynomial 42,[243, 8, 240, 49, 143],⟨areaIndex (1,2,5),true,(51353/200000)⟩⟩, .regular ⟨.polynomial 53,[244, 8, 242, 225, 186],⟨areaIndex (0,1,9),true,(50451/500000)⟩⟩,
   .regular ⟨.polynomial 43,[1, 216, 226, 8, 29],⟨areaIndex (1,2,3),true,(135071/1000000)⟩⟩, .regular ⟨.polynomial 54,[9, 206, 23, 209, 8],⟨areaIndex (2,3,7),true,(91651/500000)⟩⟩,
   .regular ⟨.polynomial 8,[245, 4, 238, 222, 187],⟨areaIndex (0,4,8),true,(114929/1000000)⟩⟩, .regular ⟨.polynomial 44,[14, 204, 36, 212, 186],⟨areaIndex (3,4,7),true,(106427/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[10, 209, 232, 0, 23],⟨areaIndex (4,7,8),true,(9827/100000)⟩⟩, .regular ⟨.polynomial 46,[9, 210, 233, 213, 24],⟨areaIndex (5,7,8),true,(27353/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(27353/250000)⟩, ⟨areaIndex (4,7,8),true,(9827/100000)⟩, ⟨areaIndex (3,4,7),true,(106427/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(114929/1000000)⟩, ⟨areaIndex (2,3,7),true,(91651/500000)⟩, ⟨areaIndex (1,2,3),true,(135071/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(50451/500000)⟩, ⟨areaIndex (1,2,5),true,(51353/200000)⟩, ⟨areaIndex (3,4,8),true,(148073/500000)⟩,
   ⟨areaIndex (1,2,4),true,(171761/500000)⟩, ⟨areaIndex (0,5,7),true,(182357/500000)⟩, ⟨areaIndex (0,4,7),false,(64741/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 11,[12, 205, 10, 207, 24],⟨areaIndex (4,5,7),true,(130393/1000000)⟩⟩, .regular ⟨.polynomial 47,[206, 4, 208, 23, 37, 235, 20],⟨areaIndex (0,8,9),true,(55709/250000)⟩⟩,
   .regular ⟨.polynomial 48,[50, 221, 213, 116, 236, 16, 31],⟨areaIndex (0,3,8),true,(40333/200000)⟩⟩, .regular ⟨.polynomial 15,[42, 24, 210, 33, 18, 214, 186],⟨areaIndex (1,7,9),true,(273133/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[215, 22, 238, 219, 1, 211, 30],⟨areaIndex (0,3,7),true,(45757/250000)⟩⟩, .regular ⟨.polynomial 17,[216, 20, 51, 220, 35, 212, 31],⟨areaIndex (1,3,7),true,(200623/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[256, 7, 23, 240, 255, 217, 205],⟨areaIndex (1,7,8),true,(55797/500000)⟩⟩, .regular ⟨.polynomial 19,[252, 7, 21, 241, 121, 218, 205],⟨areaIndex (2,7,8),true,(35189/250000)⟩⟩,
   .regular ⟨.polynomial 20,[223, 242, 26, 219, 118, 9, 207],⟨areaIndex (7,8,9),true,(54249/500000)⟩⟩, .regular ⟨.polynomial 51,[251, 207, 43],⟨areaIndex (0,4,5),false,(89803/200000)⟩⟩,
   .regular ⟨.polynomial 22,[208, 5, 224],⟨areaIndex (0,5,7),false,(604109/1000000)⟩⟩, .regular ⟨.polynomial 23,[14, 245, 12],⟨areaIndex (0,4,7),true,(306199/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(306199/1000000)⟩, ⟨areaIndex (0,5,7),false,(604109/1000000)⟩, ⟨areaIndex (0,4,5),false,(89803/200000)⟩,
   ⟨areaIndex (7,8,9),true,(54249/500000)⟩, ⟨areaIndex (2,7,8),true,(35189/250000)⟩, ⟨areaIndex (1,7,8),true,(55797/500000)⟩,
   ⟨areaIndex (1,3,7),true,(200623/1000000)⟩, ⟨areaIndex (0,3,7),true,(45757/250000)⟩, ⟨areaIndex (1,7,9),true,(273133/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(40333/200000)⟩, ⟨areaIndex (0,8,9),true,(55709/250000)⟩, ⟨areaIndex (4,5,7),true,(130393/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 25,[238, 5, 13],⟨areaIndex (1,4,7),true,(18929/62500)⟩⟩, .regular ⟨.polynomial 26,[15, 224, 14],⟨areaIndex (3,4,8),true,(297697/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[228, 225, 14],⟨areaIndex (3,5,8),true,(73853/250000)⟩⟩, .regular ⟨.polynomial 27,[14, 222, 220],⟨areaIndex (4,5,9),true,(316393/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[0],⟨areaIndex (2,5,9),false,(683607/1000000)⟩⟩, .regular ⟨.polynomial 31,[31],⟨areaIndex (3,4,5),false,(260343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[217, 4, 21, 15, 269, 23, 27],⟨areaIndex (1,2,8),true,(6411/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[217, 4, 41, 16, 9, 1],⟨areaIndex (4,5,8),false,(310843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[31, 21, 254, 23, 270, 37, 14],⟨areaIndex (1,3,8),true,(65807/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[217, 228, 41, 9, 135, 206, 4],⟨areaIndex (2,5,7),false,(555973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[11, 22, 256, 44, 267, 36, 26],⟨areaIndex (2,3,8),true,(141213/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[214, 9, 249, 2, 272, 265],⟨areaIndex (0,4,8),true,(57569/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(57569/500000)⟩, ⟨areaIndex (2,3,8),true,(141213/500000)⟩, ⟨areaIndex (2,5,7),false,(555973/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(65807/250000)⟩, ⟨areaIndex (4,5,8),false,(310843/1000000)⟩, ⟨areaIndex (1,2,8),true,(6411/40000)⟩,
   ⟨areaIndex (3,4,5),false,(260343/1000000)⟩, ⟨areaIndex (2,5,9),false,(683607/1000000)⟩, ⟨areaIndex (4,5,9),true,(316393/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(73853/250000)⟩, ⟨areaIndex (3,4,8),true,(297697/1000000)⟩, ⟨areaIndex (1,4,7),true,(18929/62500)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[215, 10, 250, 3, 213, 239],⟨areaIndex (4,8,9),false,(126937/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,3, true⟩,[214, 232, 21, 12, 275, 224, 135],⟨areaIndex (0,3,7),false,(2419/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[215, 233, 22, 13, 32, 222],⟨areaIndex (0,7,9),false,(475589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,3,4, false⟩,[216, 234, 23, 14, 44, 242],⟨areaIndex (3,4,7),true,(106619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[176, 13, 247, 5, 142, 269],⟨areaIndex (0,5,8),true,(165367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[177, 14, 248, 6, 36, 45],⟨areaIndex (1,5,8),true,(78271/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,9, true⟩,[8, 30, 22, 249, 252, 242, 240],⟨areaIndex (3,8,9),true,(140089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[214, 32, 242, 3, 141, 49, 29],⟨areaIndex (0,7,9),true,(54391/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[215, 33, 243, 4, 14, 12],⟨areaIndex (4,5,7),false,(967/4000)⟩⟩, .regular ⟨.polynomial 32,[267, 24],⟨areaIndex (0,4,9),true,(177087/250000)⟩⟩,
   .regular ⟨.polynomial 33,[27, 245],⟨areaIndex (1,3,4),true,(177861/250000)⟩⟩, .regular ⟨.polynomial 35,[28, 26],⟨areaIndex (1,4,9),true,(363471/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(363471/500000)⟩, ⟨areaIndex (1,3,4),true,(177861/250000)⟩, ⟨areaIndex (0,4,9),true,(177087/250000)⟩,
   ⟨areaIndex (4,5,7),false,(967/4000)⟩, ⟨areaIndex (0,7,9),true,(54391/200000)⟩, ⟨areaIndex (3,8,9),true,(140089/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(78271/500000)⟩, ⟨areaIndex (0,5,8),true,(165367/1000000)⟩, ⟨areaIndex (3,4,7),true,(106619/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(475589/1000000)⟩, ⟨areaIndex (0,3,7),false,(2419/6250)⟩, ⟨areaIndex (4,8,9),false,(126937/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 36,[28, 247],⟨areaIndex (2,3,5),true,(370303/500000)⟩⟩, .regular ⟨.polynomial 52,[235, 34, 8],⟨areaIndex (3,5,8),false,(102621/200000)⟩⟩,
   .regular ⟨.polynomial 37,[14, 272, 39],⟨areaIndex (0,4,7),true,(38301/125000)⟩⟩, .regular ⟨.polynomial 1,[235, 7, 246],⟨areaIndex (0,4,7),false,(257591/500000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 274, 40],⟨areaIndex (0,5,7),true,(367779/1000000)⟩⟩, .regular ⟨.polynomial 38,[22, 267, 261],⟨areaIndex (1,2,4),true,(13851/40000)⟩⟩,
   .regular ⟨.polynomial 55,[21, 12, 27],⟨areaIndex (1,3,5),true,(357591/500000)⟩⟩, .regular ⟨.polynomial 39,[15, 254, 44],⟨areaIndex (3,4,8),true,(297889/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[295, 1, 292, 49, 195],⟨areaIndex (1,2,5),true,(25841/100000)⟩⟩, .regular ⟨.polynomial 53,[296, 9, 294, 277, 238],⟨areaIndex (0,1,9),true,(20197/200000)⟩⟩,
   .regular ⟨.polynomial 43,[1, 268, 278, 9, 29],⟨areaIndex (1,2,3),true,(135909/1000000)⟩⟩, .regular ⟨.polynomial 54,[10, 258, 24, 261, 9],⟨areaIndex (2,3,7),true,(185423/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(185423/1000000)⟩, ⟨areaIndex (1,2,3),true,(135909/1000000)⟩, ⟨areaIndex (0,1,9),true,(20197/200000)⟩,
   ⟨areaIndex (1,2,5),true,(25841/100000)⟩, ⟨areaIndex (3,4,8),true,(297889/1000000)⟩, ⟨areaIndex (1,3,5),true,(357591/500000)⟩,
   ⟨areaIndex (1,2,4),true,(13851/40000)⟩, ⟨areaIndex (0,5,7),true,(367779/1000000)⟩, ⟨areaIndex (0,4,7),false,(257591/500000)⟩,
   ⟨areaIndex (0,4,7),true,(38301/125000)⟩, ⟨areaIndex (3,5,8),false,(102621/200000)⟩, ⟨areaIndex (2,3,5),true,(370303/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 8,[297, 4, 290, 274, 239],⟨areaIndex (0,4,8),true,(115163/1000000)⟩⟩, .regular ⟨.polynomial 44,[14, 256, 36, 264, 238],⟨areaIndex (3,4,7),true,(21331/200000)⟩⟩,
   .regular ⟨.polynomial 56,[5, 35, 7, 269, 198],⟨areaIndex (1,5,8),true,(19687/125000)⟩⟩, .regular ⟨.polynomial 45,[12, 262, 285, 1, 25],⟨areaIndex (4,7,8),true,(24813/250000)⟩⟩,
   .regular ⟨.polynomial 46,[11, 263, 286, 266, 26],⟨areaIndex (5,7,8),true,(55359/500000)⟩⟩, .regular ⟨.polynomial 11,[14, 258, 12, 260, 26],⟨areaIndex (4,5,7),true,(26367/200000)⟩⟩,
   .regular ⟨.polynomial 47,[259, 5, 261, 25, 38, 288, 21],⟨areaIndex (0,8,9),true,(229633/1000000)⟩⟩, .regular ⟨.polynomial 48,[50, 274, 266, 169, 289, 18, 33],⟨areaIndex (0,3,8),true,(202883/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[43, 25, 263, 35, 20, 267, 239],⟨areaIndex (1,7,9),true,(274393/1000000)⟩⟩, .regular ⟨.polynomial 16,[268, 23, 291, 272, 1, 264, 32],⟨areaIndex (0,3,7),true,(2874/15625)⟩⟩,
   .regular ⟨.polynomial 17,[269, 22, 51, 273, 37, 265, 33],⟨areaIndex (1,3,7),true,(1009/5000)⟩⟩, .regular ⟨.polynomial 18,[309, 7, 24, 293, 308, 270, 258],⟨areaIndex (1,7,8),true,(22363/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(22363/200000)⟩, ⟨areaIndex (1,3,7),true,(1009/5000)⟩, ⟨areaIndex (0,3,7),true,(2874/15625)⟩,
   ⟨areaIndex (1,7,9),true,(274393/1000000)⟩, ⟨areaIndex (0,3,8),true,(202883/1000000)⟩, ⟨areaIndex (0,8,9),true,(229633/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(26367/200000)⟩, ⟨areaIndex (5,7,8),true,(55359/500000)⟩, ⟨areaIndex (4,7,8),true,(24813/250000)⟩,
   ⟨areaIndex (1,5,8),true,(19687/125000)⟩, ⟨areaIndex (3,4,7),true,(21331/200000)⟩, ⟨areaIndex (0,4,8),true,(115163/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 19,[305, 7, 23, 294, 174, 271, 258],⟨areaIndex (2,7,8),true,(70619/500000)⟩⟩, .regular ⟨.polynomial 20,[276, 295, 27, 272, 171, 9, 260],⟨areaIndex (7,8,9),true,(27179/250000)⟩⟩,
   .regular ⟨.polynomial 51,[304, 260, 44],⟨areaIndex (0,4,5),false,(5581/12500)⟩⟩, .regular ⟨.polynomial 22,[261, 5, 277],⟨areaIndex (0,5,7),false,(603201/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[15, 298, 12],⟨areaIndex (0,4,7),true,(61483/200000)⟩⟩, .regular ⟨.polynomial 57,[44, 14, 50],⟨areaIndex (1,3,5),true,(89517/125000)⟩⟩,
   .regular ⟨.polynomial 25,[292, 6, 14],⟨areaIndex (1,4,7),true,(304067/1000000)⟩⟩, .regular ⟨.polynomial 26,[17, 278, 15],⟨areaIndex (3,4,8),true,(298907/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[282, 279, 15],⟨areaIndex (3,5,8),true,(148359/500000)⟩⟩, .regular ⟨.polynomial 27,[15, 276, 274],⟨areaIndex (4,5,9),true,(63567/200000)⟩⟩,
   .regular ⟨.polynomial 29,[0],⟨areaIndex (2,5,9),false,(136433/200000)⟩⟩, .regular ⟨.polynomial 31,[34],⟨areaIndex (3,4,5),false,(129697/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(129697/500000)⟩, ⟨areaIndex (2,5,9),false,(136433/200000)⟩, ⟨areaIndex (4,5,9),true,(63567/200000)⟩,
   ⟨areaIndex (3,5,8),true,(148359/500000)⟩, ⟨areaIndex (3,4,8),true,(298907/1000000)⟩, ⟨areaIndex (1,4,7),true,(304067/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(89517/125000)⟩, ⟨areaIndex (0,4,7),true,(61483/200000)⟩, ⟨areaIndex (0,5,7),false,(603201/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(5581/12500)⟩, ⟨areaIndex (7,8,9),true,(27179/250000)⟩, ⟨areaIndex (2,7,8),true,(70619/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[271, 4, 23, 16, 323, 25, 30],⟨areaIndex (1,2,8),true,(80727/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[271, 4, 44, 17, 10, 1],⟨areaIndex (4,5,8),false,(30841/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[34, 22, 308, 25, 324, 39, 15],⟨areaIndex (1,3,8),true,(33021/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[271, 282, 43, 10, 189, 260, 4],⟨areaIndex (2,5,7),false,(138719/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[12, 23, 310, 47, 321, 39, 28],⟨areaIndex (2,3,8),true,(4442/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[268, 9, 303, 2, 326, 319],⟨areaIndex (0,4,8),true,(1153/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[269, 10, 304, 3, 267, 293],⟨areaIndex (4,8,9),false,(25339/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,3, true⟩,[268, 286, 22, 12, 329, 278, 189],⟨areaIndex (0,3,7),false,(96429/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[269, 287, 23, 13, 34, 276],⟨areaIndex (0,7,9),false,(474383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,3,4, false⟩,[270, 288, 24, 14, 46, 296],⟨areaIndex (3,4,7),true,(53391/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[230, 13, 301, 5, 196, 323],⟨areaIndex (0,5,8),true,(20723/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[231, 14, 302, 6, 38, 17],⟨areaIndex (1,5,8),true,(78983/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(78983/500000)⟩, ⟨areaIndex (0,5,8),true,(20723/125000)⟩, ⟨areaIndex (3,4,7),true,(53391/500000)⟩,
   ⟨areaIndex (0,7,9),false,(474383/1000000)⟩, ⟨areaIndex (0,3,7),false,(96429/250000)⟩, ⟨areaIndex (4,8,9),false,(25339/50000)⟩,
   ⟨areaIndex (0,4,8),true,(1153/10000)⟩, ⟨areaIndex (2,3,8),true,(4442/15625)⟩, ⟨areaIndex (2,5,7),false,(138719/250000)⟩,
   ⟨areaIndex (1,3,8),true,(33021/125000)⟩, ⟨areaIndex (4,5,8),false,(30841/100000)⟩, ⟨areaIndex (1,2,8),true,(80727/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,9, true⟩,[8, 31, 23, 303, 306, 296, 294],⟨areaIndex (3,8,9),true,(17543/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[268, 33, 296, 3, 195, 51, 30],⟨areaIndex (0,7,9),true,(136763/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[269, 34, 297, 4, 14, 12],⟨areaIndex (4,5,7),false,(119989/500000)⟩⟩, .regular ⟨.polynomial 32,[321, 25],⟨areaIndex (0,4,9),true,(354283/500000)⟩⟩,
   .regular ⟨.polynomial 33,[28, 299],⟨areaIndex (1,3,4),true,(142333/200000)⟩⟩, .regular ⟨.polynomial 35,[29, 27],⟨areaIndex (1,4,9),true,(727381/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[29, 301],⟨areaIndex (2,3,5),true,(23159/31250)⟩⟩, .regular ⟨.polynomial 52,[289, 35, 8],⟨areaIndex (3,5,8),false,(51147/100000)⟩⟩,
   .regular ⟨.polynomial 37,[14, 326, 40],⟨areaIndex (0,4,7),true,(9611/31250)⟩⟩, .regular ⟨.polynomial 1,[289, 7, 300],⟨areaIndex (0,4,7),false,(513611/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 328, 41],⟨areaIndex (0,5,7),true,(184751/500000)⟩⟩, .regular ⟨.polynomial 38,[22, 321, 315],⟨areaIndex (1,2,4),true,(173727/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(173727/500000)⟩, ⟨areaIndex (0,5,7),true,(184751/500000)⟩, ⟨areaIndex (0,4,7),false,(513611/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(9611/31250)⟩, ⟨areaIndex (3,5,8),false,(51147/100000)⟩, ⟨areaIndex (2,3,5),true,(23159/31250)⟩,
   ⟨areaIndex (1,4,9),true,(727381/1000000)⟩, ⟨areaIndex (1,3,4),true,(142333/200000)⟩, ⟨areaIndex (0,4,9),true,(354283/500000)⟩,
   ⟨areaIndex (4,5,7),false,(119989/500000)⟩, ⟨areaIndex (0,7,9),true,(136763/500000)⟩, ⟨areaIndex (3,8,9),true,(17543/125000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 55,[21, 12, 27],⟨areaIndex (1,3,5),true,(179713/250000)⟩⟩, .regular ⟨.polynomial 39,[15, 308, 45],⟨areaIndex (3,4,8),true,(149517/500000)⟩⟩,
   .regular ⟨.polynomial 42,[349, 1, 346, 51, 249],⟨areaIndex (1,2,5),true,(12989/50000)⟩⟩, .regular ⟨.polynomial 53,[350, 9, 348, 331, 292],⟨areaIndex (0,1,9),true,(50519/500000)⟩⟩,
   .regular ⟨.polynomial 43,[1, 322, 332, 9, 29],⟨areaIndex (1,2,3),true,(2132/15625)⟩⟩, .regular ⟨.polynomial 54,[10, 312, 24, 315, 9],⟨areaIndex (2,3,7),true,(93221/500000)⟩⟩,
   .regular ⟨.polynomial 8,[351, 4, 344, 328, 293],⟨areaIndex (0,4,8),true,(115317/1000000)⟩⟩, .regular ⟨.polynomial 44,[14, 310, 36, 318, 292],⟨areaIndex (3,4,7),true,(21361/200000)⟩⟩,
   .regular ⟨.polynomial 56,[5, 35, 7, 323, 252],⟨areaIndex (1,5,8),true,(158693/1000000)⟩⟩, .regular ⟨.polynomial 45,[12, 316, 339, 1, 25],⟨areaIndex (4,7,8),true,(19981/200000)⟩⟩,
   .regular ⟨.polynomial 46,[11, 317, 340, 320, 26],⟨areaIndex (5,7,8),true,(111513/1000000)⟩⟩, .regular ⟨.polynomial 11,[14, 312, 12, 314, 26],⟨areaIndex (4,5,7),true,(33183/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(33183/250000)⟩, ⟨areaIndex (5,7,8),true,(111513/1000000)⟩, ⟨areaIndex (4,7,8),true,(19981/200000)⟩,
   ⟨areaIndex (1,5,8),true,(158693/1000000)⟩, ⟨areaIndex (3,4,7),true,(21361/200000)⟩, ⟨areaIndex (0,4,8),true,(115317/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(93221/500000)⟩, ⟨areaIndex (1,2,3),true,(2132/15625)⟩, ⟨areaIndex (0,1,9),true,(50519/500000)⟩,
   ⟨areaIndex (1,2,5),true,(12989/50000)⟩, ⟨areaIndex (3,4,8),true,(149517/500000)⟩, ⟨areaIndex (1,3,5),true,(179713/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 47,[313, 5, 315, 25, 38, 342, 21],⟨areaIndex (0,8,9),true,(58027/250000)⟩⟩, .regular ⟨.polynomial 48,[51, 328, 320, 223, 343, 18, 33],⟨areaIndex (0,3,8),true,(203517/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[43, 25, 317, 35, 20, 321, 293],⟨areaIndex (1,7,9),true,(275157/1000000)⟩⟩, .regular ⟨.polynomial 16,[322, 23, 345, 326, 1, 318, 32],⟨areaIndex (0,3,7),true,(46111/250000)⟩⟩,
   .regular ⟨.polynomial 17,[323, 22, 52, 327, 37, 319, 33],⟨areaIndex (1,3,7),true,(2531/12500)⟩⟩, .regular ⟨.polynomial 18,[363, 7, 24, 347, 362, 324, 312],⟨areaIndex (1,7,8),true,(2799/25000)⟩⟩,
   .regular ⟨.polynomial 19,[359, 7, 23, 348, 228, 325, 312],⟨areaIndex (2,7,8),true,(70761/500000)⟩⟩, .regular ⟨.polynomial 20,[330, 349, 27, 326, 225, 9, 314],⟨areaIndex (7,8,9),true,(108861/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[358, 314, 44],⟨areaIndex (0,4,5),false,(445531/1000000)⟩⟩, .regular ⟨.polynomial 22,[315, 5, 331],⟨areaIndex (0,5,7),false,(602693/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[15, 352, 12],⟨areaIndex (0,4,7),true,(154111/500000)⟩⟩, .regular ⟨.polynomial 57,[44, 14, 50],⟨areaIndex (1,3,5),true,(719579/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(719579/1000000)⟩, ⟨areaIndex (0,4,7),true,(154111/500000)⟩, ⟨areaIndex (0,5,7),false,(602693/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(445531/1000000)⟩, ⟨areaIndex (7,8,9),true,(108861/1000000)⟩, ⟨areaIndex (2,7,8),true,(70761/500000)⟩,
   ⟨areaIndex (1,7,8),true,(2799/25000)⟩, ⟨areaIndex (1,3,7),true,(2531/12500)⟩, ⟨areaIndex (0,3,7),true,(46111/250000)⟩,
   ⟨areaIndex (1,7,9),true,(275157/1000000)⟩, ⟨areaIndex (0,3,8),true,(203517/1000000)⟩, ⟨areaIndex (0,8,9),true,(58027/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 25,[346, 6, 14],⟨areaIndex (1,4,7),true,(60973/200000)⟩⟩, .regular ⟨.polynomial 26,[17, 332, 15],⟨areaIndex (3,4,8),true,(29971/100000)⟩⟩,
   .regular ⟨.polynomial 50,[336, 333, 15],⟨areaIndex (3,5,8),true,(297513/1000000)⟩⟩, .regular ⟨.polynomial 27,[15, 330, 328],⟨areaIndex (4,5,9),true,(79683/250000)⟩⟩,
   .regular ⟨.polynomial 29,[0],⟨areaIndex (2,5,9),false,(170317/250000)⟩⟩, .regular ⟨.polynomial 31,[34],⟨areaIndex (3,4,5),false,(8091/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[325, 4, 23, 16, 377, 25, 30],⟨areaIndex (1,2,8),true,(20253/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[325, 4, 44, 17, 10, 1],⟨areaIndex (4,5,8),false,(153679/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[34, 22, 362, 25, 378, 39, 15],⟨areaIndex (1,3,8),true,(264719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[325, 336, 43, 10, 243, 314, 4],⟨areaIndex (2,5,7),false,(55421/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[12, 23, 364, 47, 375, 39, 28],⟨areaIndex (2,3,8),true,(142607/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[322, 9, 357, 2, 380, 373],⟨areaIndex (0,4,8),true,(7213/62500)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(7213/62500)⟩, ⟨areaIndex (2,3,8),true,(142607/500000)⟩, ⟨areaIndex (2,5,7),false,(55421/100000)⟩,
   ⟨areaIndex (1,3,8),true,(264719/1000000)⟩, ⟨areaIndex (4,5,8),false,(153679/500000)⟩, ⟨areaIndex (1,2,8),true,(20253/125000)⟩,
   ⟨areaIndex (3,4,5),false,(8091/31250)⟩, ⟨areaIndex (2,5,9),false,(170317/250000)⟩, ⟨areaIndex (4,5,9),true,(79683/250000)⟩,
   ⟨areaIndex (3,5,8),true,(297513/1000000)⟩, ⟨areaIndex (3,4,8),true,(29971/100000)⟩, ⟨areaIndex (1,4,7),true,(60973/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[323, 10, 358, 3, 321, 347],⟨areaIndex (4,8,9),false,(506213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,3, true⟩,[322, 340, 22, 12, 383, 332, 243],⟨areaIndex (0,3,7),false,(192419/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[323, 341, 23, 13, 34, 330],⟨areaIndex (0,7,9),false,(29599/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,3,4, false⟩,[324, 342, 24, 14, 46, 350],⟨areaIndex (3,4,7),true,(106889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[284, 13, 355, 5, 250, 377],⟨areaIndex (0,5,8),true,(166037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[285, 14, 356, 6, 38, 17],⟨areaIndex (1,5,8),true,(31799/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,9, true⟩,[8, 31, 23, 357, 360, 350, 348],⟨areaIndex (3,8,9),true,(8781/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[322, 33, 350, 3, 249, 51, 30],⟨areaIndex (0,7,9),true,(2193/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[323, 34, 351, 4, 14, 12],⟨areaIndex (4,5,7),false,(239177/1000000)⟩⟩, .regular ⟨.polynomial 32,[375, 25],⟨areaIndex (0,4,9),true,(708711/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[28, 353],⟨areaIndex (1,3,4),true,(71181/100000)⟩⟩, .regular ⟨.polynomial 35,[29, 27],⟨areaIndex (1,4,9),true,(727671/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(727671/1000000)⟩, ⟨areaIndex (1,3,4),true,(71181/100000)⟩, ⟨areaIndex (0,4,9),true,(708711/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(239177/1000000)⟩, ⟨areaIndex (0,7,9),true,(2193/8000)⟩, ⟨areaIndex (3,8,9),true,(8781/62500)⟩,
   ⟨areaIndex (1,5,8),true,(31799/200000)⟩, ⟨areaIndex (0,5,8),true,(166037/1000000)⟩, ⟨areaIndex (3,4,7),true,(106889/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(29599/62500)⟩, ⟨areaIndex (0,3,7),false,(192419/500000)⟩, ⟨areaIndex (4,8,9),false,(506213/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 36,[29, 355],⟨areaIndex (2,3,5),true,(185343/250000)⟩⟩, .regular ⟨.polynomial 52,[343, 35, 8],⟨areaIndex (3,5,8),false,(510583/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[14, 380, 40],⟨areaIndex (0,4,7),true,(308313/1000000)⟩⟩, .regular ⟨.polynomial 1,[343, 7, 354],⟨areaIndex (0,4,7),false,(128253/250000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 382, 41],⟨areaIndex (0,5,7),true,(7411/20000)⟩⟩, .regular ⟨.polynomial 38,[22, 375, 369],⟨areaIndex (1,2,4),true,(43503/125000)⟩⟩,
   .regular ⟨.polynomial 55,[21, 12, 27],⟨areaIndex (1,3,5),true,(721227/1000000)⟩⟩, .regular ⟨.polynomial 39,[15, 362, 45],⟨areaIndex (3,4,8),true,(149897/500000)⟩⟩,
   .regular ⟨.polynomial 42,[403, 1, 400, 51, 303],⟨areaIndex (1,2,5),true,(52133/200000)⟩⟩, .regular ⟨.polynomial 53,[404, 9, 402, 385, 346],⟨areaIndex (0,1,9),true,(6317/62500)⟩⟩,
   .regular ⟨.polynomial 43,[1, 376, 386, 9, 29],⟨areaIndex (1,2,3),true,(34197/250000)⟩⟩, .regular ⟨.polynomial 54,[10, 366, 24, 369, 9],⟨areaIndex (2,3,7),true,(186987/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(186987/1000000)⟩, ⟨areaIndex (1,2,3),true,(34197/250000)⟩, ⟨areaIndex (0,1,9),true,(6317/62500)⟩,
   ⟨areaIndex (1,2,5),true,(52133/200000)⟩, ⟨areaIndex (3,4,8),true,(149897/500000)⟩, ⟨areaIndex (1,3,5),true,(721227/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(43503/125000)⟩, ⟨areaIndex (0,5,7),true,(7411/20000)⟩, ⟨areaIndex (0,4,7),false,(128253/250000)⟩,
   ⟨areaIndex (0,4,7),true,(308313/1000000)⟩, ⟨areaIndex (3,5,8),false,(510583/1000000)⟩, ⟨areaIndex (2,3,5),true,(185343/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 8,[405, 4, 398, 382, 347],⟨areaIndex (0,4,8),true,(5771/50000)⟩⟩, .regular ⟨.polynomial 44,[14, 364, 36, 372, 346],⟨areaIndex (3,4,7),true,(13363/125000)⟩⟩,
   .regular ⟨.polynomial 56,[5, 35, 7, 377, 306],⟨areaIndex (1,5,8),true,(79727/500000)⟩⟩, .regular ⟨.polynomial 45,[12, 370, 393, 1, 25],⟨areaIndex (4,7,8),true,(100341/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[11, 371, 394, 374, 26],⟨areaIndex (5,7,8),true,(112021/1000000)⟩⟩, .regular ⟨.polynomial 11,[14, 366, 12, 368, 26],⟨areaIndex (4,5,7),true,(133311/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[367, 5, 369, 25, 38, 396, 21],⟨areaIndex (0,8,9),true,(233373/1000000)⟩⟩, .regular ⟨.polynomial 48,[51, 382, 374, 277, 397, 18, 33],⟨areaIndex (0,3,8),true,(40779/200000)⟩⟩,
   .regular ⟨.polynomial 15,[43, 25, 371, 35, 20, 375, 347],⟨areaIndex (1,7,9),true,(275639/1000000)⟩⟩, .regular ⟨.polynomial 16,[376, 23, 399, 380, 1, 372, 32],⟨areaIndex (0,3,7),true,(184747/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[377, 22, 52, 381, 37, 373, 33],⟨areaIndex (1,3,7),true,(25361/125000)⟩⟩, .regular ⟨.polynomial 18,[417, 7, 24, 401, 416, 378, 366],⟨areaIndex (1,7,8),true,(112057/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(112057/1000000)⟩, ⟨areaIndex (1,3,7),true,(25361/125000)⟩, ⟨areaIndex (0,3,7),true,(184747/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(275639/1000000)⟩, ⟨areaIndex (0,3,8),true,(40779/200000)⟩, ⟨areaIndex (0,8,9),true,(233373/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(133311/1000000)⟩, ⟨areaIndex (5,7,8),true,(112021/1000000)⟩, ⟨areaIndex (4,7,8),true,(100341/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(79727/500000)⟩, ⟨areaIndex (3,4,7),true,(13363/125000)⟩, ⟨areaIndex (0,4,8),true,(5771/50000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 19,[413, 7, 23, 402, 282, 379, 366],⟨areaIndex (2,7,8),true,(141701/1000000)⟩⟩, .regular ⟨.polynomial 20,[384, 403, 27, 380, 279, 9, 368],⟨areaIndex (7,8,9),true,(108957/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[412, 368, 44],⟨areaIndex (0,4,5),false,(445049/1000000)⟩⟩, .regular ⟨.polynomial 22,[369, 5, 385],⟨areaIndex (0,5,7),false,(60239/100000)⟩⟩,
   .regular ⟨.polynomial 23,[15, 406, 12],⟨areaIndex (0,4,7),true,(308761/1000000)⟩⟩, .regular ⟨.polynomial 57,[44, 14, 50],⟨areaIndex (1,3,5),true,(360843/500000)⟩⟩,
   .regular ⟨.polynomial 25,[400, 6, 14],⟨areaIndex (1,4,7),true,(152699/500000)⟩⟩, .regular ⟨.polynomial 26,[17, 386, 15],⟨areaIndex (3,4,8),true,(60049/200000)⟩⟩,
   .regular ⟨.polynomial 50,[390, 387, 15],⟨areaIndex (3,5,8),true,(298021/1000000)⟩⟩, .regular ⟨.polynomial 27,[15, 384, 382],⟨areaIndex (4,5,9),true,(319311/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[0],⟨areaIndex (2,5,9),false,(680689/1000000)⟩⟩, .regular ⟨.polynomial 31,[34],⟨areaIndex (3,4,5),false,(64657/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(64657/250000)⟩, ⟨areaIndex (2,5,9),false,(680689/1000000)⟩, ⟨areaIndex (4,5,9),true,(319311/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(298021/1000000)⟩, ⟨areaIndex (3,4,8),true,(60049/200000)⟩, ⟨areaIndex (1,4,7),true,(152699/500000)⟩,
   ⟨areaIndex (1,3,5),true,(360843/500000)⟩, ⟨areaIndex (0,4,7),true,(308761/1000000)⟩, ⟨areaIndex (0,5,7),false,(60239/100000)⟩,
   ⟨areaIndex (0,4,5),false,(445049/1000000)⟩, ⟨areaIndex (7,8,9),true,(108957/1000000)⟩, ⟨areaIndex (2,7,8),true,(141701/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[379, 4, 23, 16, 431, 25, 30],⟨areaIndex (1,2,8),true,(5073/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[379, 4, 44, 17, 10, 1],⟨areaIndex (4,5,8),false,(15339/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[34, 22, 416, 25, 432, 39, 15],⟨areaIndex (1,3,8),true,(132489/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[379, 390, 43, 10, 297, 368, 4],⟨areaIndex (2,5,7),false,(553819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[12, 23, 418, 47, 429, 39, 28],⟨areaIndex (2,3,8),true,(285727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[376, 9, 411, 2, 434, 427],⟨areaIndex (0,4,8),true,(2887/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[377, 10, 412, 3, 375, 401],⟨areaIndex (4,8,9),false,(505947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,3, true⟩,[376, 394, 22, 12, 437, 386, 297],⟨areaIndex (0,3,7),false,(384251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[377, 395, 23, 13, 34, 384],⟨areaIndex (0,7,9),false,(9461/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,3,4, false⟩,[378, 396, 24, 14, 46, 404],⟨areaIndex (3,4,7),true,(1337/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[338, 13, 409, 5, 304, 431],⟨areaIndex (0,5,8),true,(166199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[339, 14, 410, 6, 38, 17],⟨areaIndex (1,5,8),true,(159647/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(159647/1000000)⟩, ⟨areaIndex (0,5,8),true,(166199/1000000)⟩, ⟨areaIndex (3,4,7),true,(1337/12500)⟩,
   ⟨areaIndex (0,7,9),false,(9461/20000)⟩, ⟨areaIndex (0,3,7),false,(384251/1000000)⟩, ⟨areaIndex (4,8,9),false,(505947/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(2887/25000)⟩, ⟨areaIndex (2,3,8),true,(285727/1000000)⟩, ⟨areaIndex (2,5,7),false,(553819/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(132489/500000)⟩, ⟨areaIndex (4,5,8),false,(15339/50000)⟩, ⟨areaIndex (1,2,8),true,(5073/31250)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,9, true⟩,[8, 31, 23, 411, 414, 404, 402],⟨areaIndex (3,8,9),true,(14059/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[376, 33, 404, 3, 303, 51, 30],⟨areaIndex (0,7,9),true,(6861/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[377, 34, 405, 4, 14, 12],⟨areaIndex (4,5,7),false,(9549/40000)⟩⟩, .regular ⟨.polynomial 32,[429, 25],⟨areaIndex (0,4,9),true,(708807/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[28, 407],⟨areaIndex (1,3,4),true,(711907/1000000)⟩⟩, .regular ⟨.polynomial 35,[29, 27],⟨areaIndex (1,4,9),true,(90983/125000)⟩⟩,
   .regular ⟨.polynomial 36,[29, 409],⟨areaIndex (2,3,5),true,(741551/1000000)⟩⟩, .regular ⟨.polynomial 52,[397, 35, 8],⟨areaIndex (3,5,8),false,(510043/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[14, 434, 40],⟨areaIndex (0,4,7),true,(308821/1000000)⟩⟩, .regular ⟨.polynomial 1,[397, 7, 408],⟨areaIndex (0,4,7),false,(512697/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 436, 41],⟨areaIndex (0,5,7),true,(18561/50000)⟩⟩, .regular ⟨.polynomial 38,[22, 429, 423],⟨areaIndex (1,2,4),true,(21771/62500)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(21771/62500)⟩, ⟨areaIndex (0,5,7),true,(18561/50000)⟩, ⟨areaIndex (0,4,7),false,(512697/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(308821/1000000)⟩, ⟨areaIndex (3,5,8),false,(510043/1000000)⟩, ⟨areaIndex (2,3,5),true,(741551/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(90983/125000)⟩, ⟨areaIndex (1,3,4),true,(711907/1000000)⟩, ⟨areaIndex (0,4,9),true,(708807/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(9549/40000)⟩, ⟨areaIndex (0,7,9),true,(6861/25000)⟩, ⟨areaIndex (3,8,9),true,(14059/100000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 55,[21, 12, 27],⟨areaIndex (1,3,5),true,(361323/500000)⟩⟩, .regular ⟨.polynomial 39,[15, 416, 45],⟨areaIndex (3,4,8),true,(300301/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[457, 1, 454, 51, 357],⟨areaIndex (1,2,5),true,(653/2500)⟩⟩, .regular ⟨.polynomial 53,[458, 9, 456, 439, 400],⟨areaIndex (0,1,9),true,(20219/200000)⟩⟩,
   .regular ⟨.polynomial 43,[1, 430, 440, 9, 29],⟨areaIndex (1,2,3),true,(68501/500000)⟩⟩, .regular ⟨.polynomial 54,[10, 420, 24, 423, 9],⟨areaIndex (2,3,7),true,(187311/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[459, 4, 452, 436, 401],⟨areaIndex (0,4,8),true,(3609/31250)⟩⟩, .regular ⟨.polynomial 44,[14, 418, 36, 426, 400],⟨areaIndex (3,4,7),true,(106971/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[5, 35, 7, 431, 360],⟨areaIndex (1,5,8),true,(159921/1000000)⟩⟩, .regular ⟨.polynomial 45,[12, 424, 447, 1, 25],⟨areaIndex (4,7,8),true,(100633/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[11, 425, 448, 428, 26],⟨areaIndex (5,7,8),true,(56177/500000)⟩⟩, .regular ⟨.polynomial 11,[14, 420, 12, 422, 26],⟨areaIndex (4,5,7),true,(133693/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(133693/1000000)⟩, ⟨areaIndex (5,7,8),true,(56177/500000)⟩, ⟨areaIndex (4,7,8),true,(100633/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(159921/1000000)⟩, ⟨areaIndex (3,4,7),true,(106971/1000000)⟩, ⟨areaIndex (0,4,8),true,(3609/31250)⟩,
   ⟨areaIndex (2,3,7),true,(187311/1000000)⟩, ⟨areaIndex (1,2,3),true,(68501/500000)⟩, ⟨areaIndex (0,1,9),true,(20219/200000)⟩,
   ⟨areaIndex (1,2,5),true,(653/2500)⟩, ⟨areaIndex (3,4,8),true,(300301/1000000)⟩, ⟨areaIndex (1,3,5),true,(361323/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 47,[421, 5, 423, 25, 38, 450, 21],⟨areaIndex (0,8,9),true,(23413/100000)⟩⟩, .regular ⟨.polynomial 48,[51, 436, 428, 331, 451, 18, 33],⟨areaIndex (0,3,8),true,(204119/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[43, 25, 425, 35, 20, 429, 401],⟨areaIndex (1,7,9),true,(8623/31250)⟩⟩, .regular ⟨.polynomial 16,[430, 23, 453, 434, 1, 426, 32],⟨areaIndex (0,3,7),true,(92451/500000)⟩⟩,
   .regular ⟨.polynomial 17,[431, 22, 52, 435, 37, 427, 33],⟨areaIndex (1,3,7),true,(40619/200000)⟩⟩, .regular ⟨.polynomial 18,[471, 7, 24, 455, 470, 432, 420],⟨areaIndex (1,7,8),true,(56061/500000)⟩⟩,
   .regular ⟨.polynomial 19,[467, 7, 23, 456, 336, 433, 420],⟨areaIndex (2,7,8),true,(141817/1000000)⟩⟩, .regular ⟨.polynomial 20,[438, 457, 27, 434, 333, 9, 422],⟨areaIndex (7,8,9),true,(109021/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[466, 422, 44],⟨areaIndex (0,4,5),false,(88953/200000)⟩⟩, .regular ⟨.polynomial 22,[423, 5, 439],⟨areaIndex (0,5,7),false,(120447/200000)⟩⟩,
   .regular ⟨.polynomial 23,[15, 460, 12],⟨areaIndex (0,4,7),true,(309121/1000000)⟩⟩, .regular ⟨.polynomial 57,[44, 14, 50],⟨areaIndex (1,3,5),true,(18073/25000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(18073/25000)⟩, ⟨areaIndex (0,4,7),true,(309121/1000000)⟩, ⟨areaIndex (0,5,7),false,(120447/200000)⟩,
   ⟨areaIndex (0,4,5),false,(88953/200000)⟩, ⟨areaIndex (7,8,9),true,(109021/1000000)⟩, ⟨areaIndex (2,7,8),true,(141817/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(56061/500000)⟩, ⟨areaIndex (1,3,7),true,(40619/200000)⟩, ⟨areaIndex (0,3,7),true,(92451/500000)⟩,
   ⟨areaIndex (1,7,9),true,(8623/31250)⟩, ⟨areaIndex (0,3,8),true,(204119/1000000)⟩, ⟨areaIndex (0,8,9),true,(23413/100000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 25,[454, 6, 14],⟨areaIndex (1,4,7),true,(61151/200000)⟩⟩, .regular ⟨.polynomial 58,[448, 6, 14],⟨areaIndex (2,5,7),true,(347171/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[18, 441, 16],⟨areaIndex (3,4,8),true,(75151/250000)⟩⟩, .regular ⟨.polynomial 50,[445, 442, 16],⟨areaIndex (3,5,8),true,(149177/500000)⟩⟩,
   .regular ⟨.polynomial 27,[16, 439, 437],⟨areaIndex (4,5,9),true,(319693/1000000)⟩⟩, .regular ⟨.polynomial 29,[0],⟨areaIndex (2,5,9),false,(680307/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[35],⟨areaIndex (3,4,5),false,(258449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[434, 4, 24, 17, 486, 26, 31],⟨areaIndex (1,2,8),true,(40629/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[434, 4, 45, 18, 11, 1],⟨areaIndex (4,5,8),false,(153217/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[35, 23, 471, 26, 487, 40, 16],⟨areaIndex (1,3,8),true,(265119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[434, 445, 44, 11, 352, 423, 4],⟨areaIndex (2,5,7),false,(17299/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[13, 24, 473, 48, 484, 40, 29],⟨areaIndex (2,3,8),true,(286033/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(286033/1000000)⟩, ⟨areaIndex (2,5,7),false,(17299/31250)⟩, ⟨areaIndex (1,3,8),true,(265119/1000000)⟩,
   ⟨areaIndex (4,5,8),false,(153217/500000)⟩, ⟨areaIndex (1,2,8),true,(40629/250000)⟩, ⟨areaIndex (3,4,5),false,(258449/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(680307/1000000)⟩, ⟨areaIndex (4,5,9),true,(319693/1000000)⟩, ⟨areaIndex (3,5,8),true,(149177/500000)⟩,
   ⟨areaIndex (3,4,8),true,(75151/250000)⟩, ⟨areaIndex (2,5,7),true,(347171/1000000)⟩, ⟨areaIndex (1,4,7),true,(61151/200000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[431, 9, 466, 2, 489, 482],⟨areaIndex (0,4,8),true,(14441/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[432, 10, 467, 3, 430, 456],⟨areaIndex (4,8,9),false,(252901/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,3, true⟩,[431, 449, 23, 13, 492, 441, 352],⟨areaIndex (0,3,7),false,(191929/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[432, 450, 24, 14, 35, 439],⟨areaIndex (0,7,9),false,(118173/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,3,4, false⟩,[433, 451, 25, 15, 47, 459],⟨areaIndex (3,4,7),true,(1672/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[393, 13, 464, 5, 359, 486],⟨areaIndex (0,5,8),true,(33261/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[394, 14, 465, 6, 39, 18],⟨areaIndex (1,5,8),true,(32009/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,9, true⟩,[8, 32, 24, 466, 469, 459, 457],⟨areaIndex (3,8,9),true,(2813/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[431, 34, 459, 3, 358, 52, 31],⟨areaIndex (0,7,9),true,(274631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[432, 35, 460, 4, 14, 12],⟨areaIndex (4,5,7),false,(238451/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[484, 26],⟨areaIndex (0,4,9),true,(708871/1000000)⟩⟩, .regular ⟨.polynomial 33,[29, 462],⟨areaIndex (1,3,4),true,(177993/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(177993/250000)⟩, ⟨areaIndex (0,4,9),true,(708871/1000000)⟩, ⟨areaIndex (4,5,7),false,(238451/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(274631/1000000)⟩, ⟨areaIndex (3,8,9),true,(2813/20000)⟩, ⟨areaIndex (1,5,8),true,(32009/200000)⟩,
   ⟨areaIndex (0,5,8),true,(33261/200000)⟩, ⟨areaIndex (3,4,7),true,(1672/15625)⟩, ⟨areaIndex (0,7,9),false,(118173/250000)⟩,
   ⟨areaIndex (0,3,7),false,(191929/500000)⟩, ⟨areaIndex (4,8,9),false,(252901/500000)⟩, ⟨areaIndex (0,4,8),true,(14441/125000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 35,[30, 28],⟨areaIndex (1,4,9),true,(727993/1000000)⟩⟩, .regular ⟨.polynomial 36,[30, 464],⟨areaIndex (2,3,5),true,(741667/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[452, 36, 8],⟨areaIndex (3,5,8),false,(509713/1000000)⟩⟩, .regular ⟨.polynomial 37,[14, 489, 41],⟨areaIndex (0,4,7),true,(309161/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[452, 7, 463],⟨areaIndex (0,4,7),false,(256253/500000)⟩⟩, .regular ⟨.polynomial 2,[11, 491, 42],⟨areaIndex (0,5,7),true,(371659/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[22, 484, 478],⟨areaIndex (1,2,4),true,(87129/250000)⟩⟩, .regular ⟨.polynomial 55,[21, 12, 27],⟨areaIndex (1,3,5),true,(361759/500000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 471, 46],⟨areaIndex (3,4,8),true,(300641/1000000)⟩⟩, .regular ⟨.polynomial 42,[512, 1, 509, 52, 412],⟨areaIndex (1,2,5),true,(26153/100000)⟩⟩,
   .regular ⟨.polynomial 53,[513, 9, 511, 494, 455],⟨areaIndex (0,1,9),true,(101111/1000000)⟩⟩, .regular ⟨.polynomial 43,[1, 485, 495, 9, 29],⟨areaIndex (1,2,3),true,(6857/50000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(6857/50000)⟩, ⟨areaIndex (0,1,9),true,(101111/1000000)⟩, ⟨areaIndex (1,2,5),true,(26153/100000)⟩,
   ⟨areaIndex (3,4,8),true,(300641/1000000)⟩, ⟨areaIndex (1,3,5),true,(361759/500000)⟩, ⟨areaIndex (1,2,4),true,(87129/250000)⟩,
   ⟨areaIndex (0,5,7),true,(371659/1000000)⟩, ⟨areaIndex (0,4,7),false,(256253/500000)⟩, ⟨areaIndex (0,4,7),true,(309161/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(509713/1000000)⟩, ⟨areaIndex (2,3,5),true,(741667/1000000)⟩, ⟨areaIndex (1,4,9),true,(727993/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 59,[0, 476, 4, 486, 412],⟨areaIndex (1,3,9),true,(116371/1000000)⟩⟩, .regular ⟨.polynomial 54,[11, 476, 25, 479, 10],⟨areaIndex (2,3,7),true,(187509/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[515, 5, 508, 492, 457],⟨areaIndex (0,4,8),true,(115533/1000000)⟩⟩, .regular ⟨.polynomial 44,[15, 474, 38, 482, 456],⟨areaIndex (3,4,7),true,(21403/200000)⟩⟩,
   .regular ⟨.polynomial 56,[6, 36, 8, 487, 416],⟨areaIndex (1,5,8),true,(32043/200000)⟩⟩, .regular ⟨.polynomial 45,[13, 480, 503, 1, 26],⟨areaIndex (4,7,8),true,(100829/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 481, 504, 484, 27],⟨areaIndex (5,7,8),true,(1759/15625)⟩⟩, .regular ⟨.polynomial 11,[15, 476, 13, 478, 27],⟨areaIndex (4,5,7),true,(33487/250000)⟩⟩,
   .regular ⟨.polynomial 60,[493, 477, 42, 479, 22],⟨areaIndex (2,7,9),true,(85837/500000)⟩⟩, .regular ⟨.polynomial 47,[478, 6, 480, 27, 40, 507, 23],⟨areaIndex (0,8,9),true,(234607/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[54, 493, 485, 388, 508, 20, 35],⟨areaIndex (0,3,8),true,(102129/500000)⟩⟩, .regular ⟨.polynomial 15,[46, 27, 482, 37, 22, 486, 458],⟨areaIndex (1,7,9),true,(276127/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(276127/1000000)⟩, ⟨areaIndex (0,3,8),true,(102129/500000)⟩, ⟨areaIndex (0,8,9),true,(234607/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(85837/500000)⟩, ⟨areaIndex (4,5,7),true,(33487/250000)⟩, ⟨areaIndex (5,7,8),true,(1759/15625)⟩,
   ⟨areaIndex (4,7,8),true,(100829/1000000)⟩, ⟨areaIndex (1,5,8),true,(32043/200000)⟩, ⟨areaIndex (3,4,7),true,(21403/200000)⟩,
   ⟨areaIndex (0,4,8),true,(115533/1000000)⟩, ⟨areaIndex (2,3,7),true,(187509/1000000)⟩, ⟨areaIndex (1,3,9),true,(116371/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 16,[487, 25, 510, 491, 1, 483, 34],⟨areaIndex (0,3,7),true,(184993/1000000)⟩⟩, .regular ⟨.polynomial 17,[488, 24, 55, 492, 39, 484, 35],⟨areaIndex (1,3,7),true,(40643/200000)⟩⟩,
   .regular ⟨.polynomial 18,[528, 8, 26, 512, 527, 489, 477],⟨areaIndex (1,7,8),true,(56083/500000)⟩⟩, .regular ⟨.polynomial 19,[524, 8, 25, 513, 393, 490, 477],⟨areaIndex (2,7,8),true,(70947/500000)⟩⟩,
   .regular ⟨.polynomial 20,[495, 514, 29, 491, 390, 10, 479],⟨areaIndex (7,8,9),true,(13633/125000)⟩⟩, .regular ⟨.polynomial 51,[523, 479, 46],⟨areaIndex (0,4,5),false,(222293/500000)⟩⟩,
   .regular ⟨.polynomial 22,[480, 5, 496],⟨areaIndex (0,5,7),false,(18817/31250)⟩⟩, .regular ⟨.polynomial 23,[16, 517, 13],⟨areaIndex (0,4,7),true,(154681/500000)⟩⟩,
   .regular ⟨.polynomial 57,[46, 15, 52],⟨areaIndex (1,3,5),true,(90461/125000)⟩⟩, .regular ⟨.polynomial 25,[511, 6, 15],⟨areaIndex (1,4,7),true,(61199/200000)⟩⟩,
   .regular ⟨.polynomial 61,[0, 475, 493],⟨areaIndex (1,7,9),false,(97089/200000)⟩⟩, .regular ⟨.polynomial 62,[508, 14, 494],⟨areaIndex (2,4,9),true,(178837/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(178837/500000)⟩, ⟨areaIndex (1,7,9),false,(97089/200000)⟩, ⟨areaIndex (1,4,7),true,(61199/200000)⟩,
   ⟨areaIndex (1,3,5),true,(90461/125000)⟩, ⟨areaIndex (0,4,7),true,(154681/500000)⟩, ⟨areaIndex (0,5,7),false,(18817/31250)⟩,
   ⟨areaIndex (0,4,5),false,(222293/500000)⟩, ⟨areaIndex (7,8,9),true,(13633/125000)⟩, ⟨areaIndex (2,7,8),true,(70947/500000)⟩,
   ⟨areaIndex (1,7,8),true,(56083/500000)⟩, ⟨areaIndex (1,3,7),true,(40643/200000)⟩, ⟨areaIndex (0,3,7),true,(184993/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 58,[507, 8, 17],⟨areaIndex (2,5,7),true,(34747/100000)⟩⟩, .regular ⟨.polynomial 26,[472, 500, 19],⟨areaIndex (3,4,7),false,(296393/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[22, 501, 20],⟨areaIndex (3,4,8),true,(75211/250000)⟩⟩, .regular ⟨.polynomial 50,[505, 502, 20],⟨areaIndex (3,5,8),true,(18661/62500)⟩⟩,
   .regular ⟨.polynomial 27,[20, 499, 497],⟨areaIndex (4,5,9),true,(79987/250000)⟩⟩, .regular ⟨.polynomial 63,[23, 500, 12],⟨areaIndex (4,8,9),true,(302893/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[1],⟨areaIndex (2,5,9),false,(170013/250000)⟩⟩, .regular ⟨.polynomial 31,[41],⟨areaIndex (3,4,5),false,(258333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[495, 5, 29, 21, 547, 32, 37],⟨areaIndex (1,2,8),true,(81313/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[496, 6, 30, 22, 34, 32, 44],⟨areaIndex (1,8,9),true,(64717/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[496, 6, 52, 23, 496],⟨areaIndex (0,5,8),false,(377303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[497, 7, 53, 24, 547, 489],⟨areaIndex (1,5,8),false,(98231/250000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(98231/250000)⟩, ⟨areaIndex (0,5,8),false,(377303/1000000)⟩, ⟨areaIndex (1,8,9),true,(64717/250000)⟩,
   ⟨areaIndex (1,2,8),true,(81313/500000)⟩, ⟨areaIndex (3,4,5),false,(258333/1000000)⟩, ⟨areaIndex (2,5,9),false,(170013/250000)⟩,
   ⟨areaIndex (4,8,9),true,(302893/1000000)⟩, ⟨areaIndex (4,5,9),true,(79987/250000)⟩, ⟨areaIndex (3,5,8),true,(18661/62500)⟩,
   ⟨areaIndex (3,4,8),true,(75211/250000)⟩, ⟨areaIndex (3,4,7),false,(296393/1000000)⟩, ⟨areaIndex (2,5,7),true,(34747/100000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[498, 8, 54, 25, 18, 4],⟨areaIndex (4,5,8),false,(38277/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[44, 31, 535, 34, 551, 49, 23],⟨areaIndex (1,3,8),true,(66301/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[498, 509, 53, 18, 416, 487, 7],⟨areaIndex (2,5,7),false,(553403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[20, 32, 537, 57, 548, 49, 37],⟨areaIndex (2,3,8),true,(143111/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[495, 13, 530, 2, 553, 546],⟨areaIndex (0,4,8),true,(115561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[496, 14, 531, 3, 537, 527, 17],⟨areaIndex (2,8,9),true,(4367/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[497, 15, 532, 4, 495, 521],⟨areaIndex (4,8,9),false,(252857/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,3, true⟩,[496, 514, 31, 21, 557, 506, 417],⟨areaIndex (0,3,7),false,(191797/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[497, 515, 32, 22, 45, 504],⟨areaIndex (0,7,9),false,(472451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,3,4, false⟩,[498, 516, 33, 23, 57, 524],⟨areaIndex (3,4,7),true,(669/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[499, 16, 12, 536, 561, 511, 510],⟨areaIndex (0,2,8),false,(488859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,2, true⟩,[500, 17, 13, 537, 504, 503],⟨areaIndex (1,2,8),false,(29701/62500)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(29701/62500)⟩, ⟨areaIndex (0,2,8),false,(488859/1000000)⟩, ⟨areaIndex (3,4,7),true,(669/6250)⟩,
   ⟨areaIndex (0,7,9),false,(472451/1000000)⟩, ⟨areaIndex (0,3,7),false,(191797/500000)⟩, ⟨areaIndex (4,8,9),false,(252857/500000)⟩,
   ⟨areaIndex (2,8,9),true,(4367/25000)⟩, ⟨areaIndex (0,4,8),true,(115561/1000000)⟩, ⟨areaIndex (2,3,8),true,(143111/500000)⟩,
   ⟨areaIndex (2,5,7),false,(553403/1000000)⟩, ⟨areaIndex (1,3,8),true,(66301/250000)⟩, ⟨areaIndex (4,5,8),false,(38277/125000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[501, 18, 14, 538, 501],⟨areaIndex (1,8,9),false,(488547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[461, 21, 532, 9, 427, 554],⟨areaIndex (0,5,8),true,(20797/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[462, 22, 533, 10, 52, 29],⟨areaIndex (1,5,8),true,(160297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[463, 23, 534, 11, 463],⟨areaIndex (2,3,8),false,(16107/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,9, true⟩,[13, 45, 36, 535, 538, 528, 526],⟨areaIndex (3,8,9),true,(14069/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[500, 47, 528, 7, 427, 66, 43],⟨areaIndex (0,7,9),true,(274753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[501, 48, 529, 8, 22, 17],⟨areaIndex (4,5,7),false,(59569/250000)⟩⟩, .regular ⟨.polynomial 32,[553, 38],⟨areaIndex (0,4,9),true,(354457/500000)⟩⟩,
   .regular ⟨.polynomial 33,[41, 531],⟨areaIndex (1,3,4),true,(44501/62500)⟩⟩, .regular ⟨.polynomial 35,[42, 40],⟨areaIndex (1,4,9),true,(9101/12500)⟩⟩,
   .regular ⟨.polynomial 36,[42, 533],⟨areaIndex (2,3,5),true,(46359/62500)⟩⟩, .regular ⟨.polynomial 52,[521, 48, 9],⟨areaIndex (3,5,8),false,(509503/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(509503/1000000)⟩, ⟨areaIndex (2,3,5),true,(46359/62500)⟩, ⟨areaIndex (1,4,9),true,(9101/12500)⟩,
   ⟨areaIndex (1,3,4),true,(44501/62500)⟩, ⟨areaIndex (0,4,9),true,(354457/500000)⟩, ⟨areaIndex (4,5,7),false,(59569/250000)⟩,
   ⟨areaIndex (0,7,9),true,(274753/1000000)⟩, ⟨areaIndex (3,8,9),true,(14069/100000)⟩, ⟨areaIndex (2,3,8),false,(16107/31250)⟩,
   ⟨areaIndex (1,5,8),true,(160297/1000000)⟩, ⟨areaIndex (0,5,8),true,(20797/125000)⟩, ⟨areaIndex (1,8,9),false,(488547/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 37,[19, 558, 54],⟨areaIndex (0,4,7),true,(30939/100000)⟩⟩, .regular ⟨.polynomial 1,[521, 7, 532],⟨areaIndex (0,4,7),false,(8006/15625)⟩⟩,
   .regular ⟨.polynomial 2,[12, 560, 55],⟨areaIndex (0,5,7),true,(23247/62500)⟩⟩, .regular ⟨.polynomial 38,[30, 553, 547],⟨areaIndex (1,2,4),true,(174313/500000)⟩⟩,
   .regular ⟨.polynomial 55,[26, 13, 36],⟨areaIndex (1,3,5),true,(724077/1000000)⟩⟩, .regular ⟨.polynomial 64,[548, 23, 533],⟨areaIndex (2,5,9),true,(9017/25000)⟩⟩,
   .regular ⟨.polynomial 39,[20, 541, 60],⟨areaIndex (3,4,8),true,(300869/1000000)⟩⟩, .regular ⟨.polynomial 42,[582, 2, 579, 67, 482],⟨areaIndex (1,2,5),true,(130871/500000)⟩⟩,
   .regular ⟨.polynomial 53,[583, 10, 581, 564, 525],⟨areaIndex (0,1,9),true,(101121/1000000)⟩⟩, .regular ⟨.polynomial 65,[484, 522, 582, 68, 12],⟨areaIndex (0,1,9),false,(72243/200000)⟩⟩,
   .regular ⟨.polynomial 43,[2, 556, 566, 11, 39],⟨areaIndex (1,2,3),true,(13723/100000)⟩⟩, .regular ⟨.polynomial 59,[0, 547, 6, 557, 483],⟨areaIndex (1,3,9),true,(14557/125000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(14557/125000)⟩, ⟨areaIndex (1,2,3),true,(13723/100000)⟩, ⟨areaIndex (0,1,9),false,(72243/200000)⟩,
   ⟨areaIndex (0,1,9),true,(101121/1000000)⟩, ⟨areaIndex (1,2,5),true,(130871/500000)⟩, ⟨areaIndex (3,4,8),true,(300869/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(9017/25000)⟩, ⟨areaIndex (1,3,5),true,(724077/1000000)⟩, ⟨areaIndex (1,2,4),true,(174313/500000)⟩,
   ⟨areaIndex (0,5,7),true,(23247/62500)⟩, ⟨areaIndex (0,4,7),false,(8006/15625)⟩, ⟨areaIndex (0,4,7),true,(30939/100000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 54,[13, 547, 32, 550, 12],⟨areaIndex (2,3,7),true,(37527/200000)⟩⟩, .regular ⟨.polynomial 8,[586, 6, 579, 563, 528],⟨areaIndex (0,4,8),true,(28891/250000)⟩⟩,
   .regular ⟨.polynomial 44,[17, 545, 52, 553, 527],⟨areaIndex (3,4,7),true,(21409/200000)⟩⟩, .regular ⟨.polynomial 56,[7, 47, 10, 558, 487],⟨areaIndex (1,5,8),true,(80203/500000)⟩⟩,
   .regular ⟨.polynomial 45,[15, 551, 574, 1, 32],⟨areaIndex (4,7,8),true,(50481/500000)⟩⟩, .regular ⟨.polynomial 66,[32, 51, 64, 548, 16],⟨areaIndex (3,7,9),false,(396997/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[15, 553, 576, 556, 34],⟨areaIndex (5,7,8),true,(28181/250000)⟩⟩, .regular ⟨.polynomial 11,[18, 548, 16, 550, 34],⟨areaIndex (4,5,7),true,(134119/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[35, 25, 19, 549, 17],⟨areaIndex (4,7,9),false,(2253/10000)⟩⟩, .regular ⟨.polynomial 60,[566, 550, 56, 552, 26],⟨areaIndex (2,7,9),true,(171917/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[566, 54, 565, 15, 30],⟨areaIndex (4,5,8),true,(338/3125)⟩⟩, .regular ⟨.polynomial 68,[14, 59, 27, 579, 536],⟨areaIndex (0,2,9),true,(115437/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(115437/1000000)⟩, ⟨areaIndex (4,5,8),true,(338/3125)⟩, ⟨areaIndex (2,7,9),true,(171917/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(2253/10000)⟩, ⟨areaIndex (4,5,7),true,(134119/1000000)⟩, ⟨areaIndex (5,7,8),true,(28181/250000)⟩,
   ⟨areaIndex (3,7,9),false,(396997/1000000)⟩, ⟨areaIndex (4,7,8),true,(50481/500000)⟩, ⟨areaIndex (1,5,8),true,(80203/500000)⟩,
   ⟨areaIndex (3,4,7),true,(21409/200000)⟩, ⟨areaIndex (0,4,8),true,(28891/250000)⟩, ⟨areaIndex (2,3,7),true,(37527/200000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 47,[553, 10, 555, 34, 55, 582, 29],⟨areaIndex (0,8,9),true,(234919/1000000)⟩⟩, .regular ⟨.polynomial 48,[72, 568, 560, 463, 583, 26, 46],⟨areaIndex (0,3,8),true,(204347/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[600, 569, 591, 53, 598, 46, 540],⟨areaIndex (0,2,8),true,(155149/1000000)⟩⟩, .regular ⟨.polynomial 14,[42, 534, 558, 1, 31, 562, 26],⟨areaIndex (3,8,9),false,(474071/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[66, 35, 559, 50, 30, 563, 535],⟨areaIndex (1,7,9),true,(138127/500000)⟩⟩, .regular ⟨.polynomial 16,[564, 33, 587, 568, 3, 560, 46],⟨areaIndex (0,3,7),true,(185049/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[565, 32, 75, 569, 52, 561, 47],⟨areaIndex (1,3,7),true,(20329/100000)⟩⟩, .regular ⟨.polynomial 18,[605, 14, 34, 589, 604, 566, 554],⟨areaIndex (1,7,8),true,(22439/200000)⟩⟩,
   .regular ⟨.polynomial 19,[601, 13, 33, 590, 470, 567, 554],⟨areaIndex (2,7,8),true,(70973/500000)⟩⟩, .regular ⟨.polynomial 20,[572, 591, 37, 568, 467, 16, 556],⟨areaIndex (7,8,9),true,(109093/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[47, 8, 42],⟨areaIndex (0,2,3),false,(12499/15625)⟩⟩, .regular ⟨.polynomial 71,[48, 60, 578],⟨areaIndex (0,2,5),false,(386581/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,2,5),false,(386581/500000)⟩, ⟨areaIndex (0,2,3),false,(12499/15625)⟩, ⟨areaIndex (7,8,9),true,(109093/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(70973/500000)⟩, ⟨areaIndex (1,7,8),true,(22439/200000)⟩, ⟨areaIndex (1,3,7),true,(20329/100000)⟩,
   ⟨areaIndex (0,3,7),true,(185049/1000000)⟩, ⟨areaIndex (1,7,9),true,(138127/500000)⟩, ⟨areaIndex (3,8,9),false,(474071/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(155149/1000000)⟩, ⟨areaIndex (0,3,8),true,(204347/1000000)⟩, ⟨areaIndex (0,8,9),true,(234919/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 51,[602, 558, 64],⟨areaIndex (0,4,5),false,(44447/100000)⟩⟩, .regular ⟨.polynomial 22,[559, 7, 575],⟨areaIndex (0,5,7),false,(75261/125000)⟩⟩,
   .regular ⟨.polynomial 72,[560, 12, 48],⟨areaIndex (3,5,8),false,(254707/500000)⟩⟩, .regular ⟨.polynomial 73,[9, 54, 21],⟨areaIndex (0,3,9),false,(684399/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[26, 598, 23],⟨areaIndex (0,4,7),true,(154763/500000)⟩⟩, .regular ⟨.polynomial 24,[51, 599, 22],⟨areaIndex (0,5,7),true,(3721/10000)⟩⟩,
   .regular ⟨.polynomial 74,[52, 17, 570],⟨areaIndex (0,5,9),true,(98859/200000)⟩⟩, .regular ⟨.polynomial 75,[55, 67, 586],⟨areaIndex (1,2,5),false,(38757/50000)⟩⟩,
   .regular ⟨.polynomial 76,[47, 558, 72],⟨areaIndex (1,4,5),false,(67061/125000)⟩⟩, .regular ⟨.polynomial 57,[67, 29, 77],⟨areaIndex (1,3,5),true,(362093/500000)⟩⟩,
   .regular ⟨.polynomial 77,[15, 83, 28],⟨areaIndex (1,3,9),false,(42447/62500)⟩⟩, .regular ⟨.polynomial 25,[597, 15, 30],⟨areaIndex (1,4,7),true,(306157/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(306157/1000000)⟩, ⟨areaIndex (1,3,9),false,(42447/62500)⟩, ⟨areaIndex (1,3,5),true,(362093/500000)⟩,
   ⟨areaIndex (1,4,5),false,(67061/125000)⟩, ⟨areaIndex (1,2,5),false,(38757/50000)⟩, ⟨areaIndex (0,5,9),true,(98859/200000)⟩,
   ⟨areaIndex (0,5,7),true,(3721/10000)⟩, ⟨areaIndex (0,4,7),true,(154763/500000)⟩, ⟨areaIndex (0,3,9),false,(684399/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(254707/500000)⟩, ⟨areaIndex (0,5,7),false,(75261/125000)⟩, ⟨areaIndex (0,4,5),false,(44447/100000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 61,[0, 561, 579],⟨areaIndex (1,7,9),false,(485283/1000000)⟩⟩, .regular ⟨.polynomial 78,[33, 17, 30],⟨areaIndex (1,5,7),true,(15413/40000)⟩⟩,
   .regular ⟨.polynomial 79,[34, 76, 578],⟨areaIndex (1,5,9),true,(256137/500000)⟩⟩, .regular ⟨.polynomial 80,[38, 596, 36],⟨areaIndex (2,3,4),true,(2423/6250)⟩⟩,
   .regular ⟨.polynomial 81,[596, 595, 29],⟨areaIndex (2,4,5),true,(3677/12500)⟩⟩, .regular ⟨.polynomial 62,[598, 31, 584],⟨areaIndex (2,4,9),true,(357917/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[597, 21, 35],⟨areaIndex (2,5,7),true,(34767/100000)⟩⟩, .regular ⟨.polynomial 26,[562, 590, 38],⟨areaIndex (3,4,7),false,(14813/50000)⟩⟩,
   .regular ⟨.polynomial 26,[41, 591, 39],⟨areaIndex (3,4,8),true,(301007/1000000)⟩⟩, .regular ⟨.polynomial 50,[595, 592, 38],⟨areaIndex (3,5,8),true,(74681/250000)⟩⟩,
   .regular ⟨.polynomial 27,[38, 589, 587],⟨areaIndex (4,5,9),true,(320119/1000000)⟩⟩, .regular ⟨.polynomial 63,[42, 590, 25],⟨areaIndex (4,8,9),true,(60611/200000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(60611/200000)⟩, ⟨areaIndex (4,5,9),true,(320119/1000000)⟩, ⟨areaIndex (3,5,8),true,(74681/250000)⟩,
   ⟨areaIndex (3,4,8),true,(301007/1000000)⟩, ⟨areaIndex (3,4,7),false,(14813/50000)⟩, ⟨areaIndex (2,5,7),true,(34767/100000)⟩,
   ⟨areaIndex (2,4,9),true,(357917/1000000)⟩, ⟨areaIndex (2,4,5),true,(3677/12500)⟩, ⟨areaIndex (2,3,4),true,(2423/6250)⟩,
   ⟨areaIndex (1,5,9),true,(256137/500000)⟩, ⟨areaIndex (1,5,7),true,(15413/40000)⟩, ⟨areaIndex (1,7,9),false,(485283/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 82,[63],⟨areaIndex (0,1,4),false,(17999/62500)⟩⟩, .regular ⟨.polynomial 29,[2],⟨areaIndex (2,5,9),false,(679881/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[3],⟨areaIndex (3,4,9),false,(280009/500000)⟩⟩, .regular ⟨.polynomial 31,[64],⟨areaIndex (3,4,5),false,(16141/62500)⟩⟩,
   .regular ⟨.polynomial 84,[11],⟨areaIndex (2,3,4),false,(8823/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,1, true⟩,[588, 50, 24, 35, 540, 4],⟨areaIndex (0,1,7),false,(13107/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[589, 9, 52, 40, 541, 5],⟨areaIndex (0,1,8),false,(94793/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[590, 10, 53, 41, 590],⟨areaIndex (0,4,8),false,(317481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[591, 11, 54, 42, 643, 57, 64],⟨areaIndex (1,2,8),true,(32539/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[592, 12, 55, 43, 60, 57, 71],⟨areaIndex (1,8,9),true,(8093/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,5, false⟩,[592, 608, 28, 40, 642, 584],⟨areaIndex (1,5,7),false,(333767/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[593, 13, 81, 45, 593],⟨areaIndex (0,5,8),false,(188533/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(188533/500000)⟩, ⟨areaIndex (1,5,7),false,(333767/500000)⟩, ⟨areaIndex (1,8,9),true,(8093/31250)⟩,
   ⟨areaIndex (1,2,8),true,(32539/200000)⟩, ⟨areaIndex (0,4,8),false,(317481/1000000)⟩, ⟨areaIndex (0,1,8),false,(94793/500000)⟩,
   ⟨areaIndex (0,1,7),false,(13107/50000)⟩, ⟨areaIndex (2,3,4),false,(8823/12500)⟩, ⟨areaIndex (3,4,5),false,(16141/62500)⟩,
   ⟨areaIndex (3,4,9),false,(280009/500000)⟩, ⟨areaIndex (2,5,9),false,(679881/1000000)⟩, ⟨areaIndex (0,1,4),false,(17999/62500)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[594, 14, 82, 46, 644, 586],⟨areaIndex (1,5,8),false,(196321/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[595, 15, 83, 47, 511, 545],⟨areaIndex (2,5,8),false,(72601/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[596, 16, 84, 48, 37, 10],⟨areaIndex (4,5,8),false,(153037/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[73, 58, 633, 61, 649, 78, 44],⟨areaIndex (1,3,8),true,(265259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[596, 607, 82, 35, 649, 589],⟨areaIndex (1,4,7),false,(251339/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,8, false⟩,[597, 608, 83, 36, 532, 627, 88],⟨areaIndex (1,7,8),false,(61229/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,2,4, false⟩,[598, 609, 84, 37, 646, 586],⟨areaIndex (2,4,7),false,(73359/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[599, 610, 85, 38, 517, 588, 17],⟨areaIndex (2,5,7),false,(138323/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,5,9, true⟩,[600, 611, 86, 39, 37, 585],⟨areaIndex (5,7,9),false,(629/2500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,4, false⟩,[43, 62, 639, 91, 654, 633, 4],⟨areaIndex (1,4,8),false,(282613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[44, 63, 640, 92, 651, 83, 69],⟨areaIndex (2,3,8),true,(286343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[598, 26, 633, 7, 656, 649],⟨areaIndex (0,4,8),true,(115583/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(115583/1000000)⟩, ⟨areaIndex (2,3,8),true,(286343/1000000)⟩, ⟨areaIndex (1,4,8),false,(282613/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(629/2500)⟩, ⟨areaIndex (2,5,7),false,(138323/250000)⟩, ⟨areaIndex (2,4,7),false,(73359/200000)⟩,
   ⟨areaIndex (1,7,8),false,(61229/250000)⟩, ⟨areaIndex (1,4,7),false,(251339/500000)⟩, ⟨areaIndex (1,3,8),true,(265259/1000000)⟩,
   ⟨areaIndex (4,5,8),false,(153037/500000)⟩, ⟨areaIndex (2,5,8),false,(72601/250000)⟩, ⟨areaIndex (1,5,8),false,(196321/500000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[599, 27, 634, 8, 640, 630, 30],⟨areaIndex (2,8,9),true,(43693/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[600, 28, 635, 9, 598, 624],⟨areaIndex (4,8,9),false,(505657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,7,9, false⟩,[601, 29, 636, 10, 37, 620, 617],⟨areaIndex (7,8,9),false,(244201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,2, true⟩,[600, 618, 58, 39, 662, 612, 611],⟨areaIndex (0,2,7),false,(637223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,3, true⟩,[601, 619, 59, 40, 662, 611, 522],⟨areaIndex (0,3,7),false,(47927/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[602, 620, 60, 41, 80, 609],⟨areaIndex (0,7,9),false,(472289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,1,2, true⟩,[603, 621, 61, 42, 607, 606],⟨areaIndex (1,2,7),false,(579237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,3, true⟩,[604, 622, 62, 43, 606, 79],⟨areaIndex (1,3,7),false,(86241/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,2,3, true⟩,[605, 623, 63, 44, 610, 27, 638],⟨areaIndex (2,3,7),false,(428069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,9, true⟩,[606, 624, 64, 45, 609, 601],⟨areaIndex (2,7,9),false,(430049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,3,4, false⟩,[607, 625, 65, 46, 97, 633],⟨areaIndex (3,4,7),true,(53531/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,3,8, false⟩,[608, 626, 66, 47, 19, 602, 102],⟨areaIndex (3,7,8),false,(96193/500000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(96193/500000)⟩, ⟨areaIndex (3,4,7),true,(53531/500000)⟩, ⟨areaIndex (2,7,9),false,(430049/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(428069/1000000)⟩, ⟨areaIndex (1,3,7),false,(86241/200000)⟩, ⟨areaIndex (1,2,7),false,(579237/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(472289/1000000)⟩, ⟨areaIndex (0,3,7),false,(47927/125000)⟩, ⟨areaIndex (0,2,7),false,(637223/1000000)⟩,
   ⟨areaIndex (7,8,9),false,(244201/1000000)⟩, ⟨areaIndex (4,8,9),false,(505657/1000000)⟩, ⟨areaIndex (2,8,9),true,(43693/250000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[609, 36, 26, 646, 671, 621, 620],⟨areaIndex (0,2,8),false,(30543/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[610, 37, 27, 647, 671, 620, 531],⟨areaIndex (0,3,8),false,(386439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[611, 38, 28, 648, 89, 618],⟨areaIndex (0,8,9),false,(2821/6250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,2, true⟩,[612, 39, 29, 649, 616, 615],⟨areaIndex (1,2,8),false,(475073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[613, 40, 30, 650, 615, 88],⟨areaIndex (1,3,8),false,(231143/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[614, 41, 31, 651, 614],⟨areaIndex (1,8,9),false,(97677/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[574, 640, 47, 89, 677, 676, 674],⟨areaIndex (0,1,7),true,(23129/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[575, 45, 646, 20, 541, 668],⟨areaIndex (0,5,8),true,(166423/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[576, 46, 647, 21, 96, 58],⟨areaIndex (1,5,8),true,(8023/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[577, 47, 648, 22, 577],⟨areaIndex (2,3,8),false,(128819/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[578, 48, 649, 23, 54, 615],⟨areaIndex (2,4,8),false,(302481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,7, true⟩,[579, 49, 650, 24, 94, 27],⟨areaIndex (2,7,8),false,(73773/250000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (2,7,8),false,(73773/250000)⟩, ⟨areaIndex (2,4,8),false,(302481/1000000)⟩, ⟨areaIndex (2,3,8),false,(128819/250000)⟩,
   ⟨areaIndex (1,5,8),true,(8023/50000)⟩, ⟨areaIndex (0,5,8),true,(166423/1000000)⟩, ⟨areaIndex (0,1,7),true,(23129/200000)⟩,
   ⟨areaIndex (1,8,9),false,(97677/200000)⟩, ⟨areaIndex (1,3,8),false,(231143/500000)⟩, ⟨areaIndex (1,2,8),false,(475073/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(2821/6250)⟩, ⟨areaIndex (0,3,8),false,(386439/1000000)⟩, ⟨areaIndex (0,2,8),false,(30543/62500)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[580, 50, 651, 25, 618, 46],⟨areaIndex (2,8,9),false,(86091/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,5,9, false⟩,[581, 51, 652, 26, 47, 645],⟨areaIndex (5,8,9),false,(366921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,9, true⟩,[30, 91, 77, 653, 656, 646, 644],⟨areaIndex (3,8,9),true,(140717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,7, false⟩,[49, 639, 26, 654, 32, 116, 642],⟨areaIndex (4,7,8),false,(270863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,2, false⟩,[619, 95, 647, 17, 681, 680, 85],⟨areaIndex (0,2,7),true,(8747/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,8, false⟩,[620, 96, 648, 18, 15, 29],⟨areaIndex (0,7,8),false,(41361/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[621, 97, 649, 19, 548, 118, 89],⟨areaIndex (0,7,9),true,(274833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,2, false⟩,[622, 98, 650, 20, 104, 111, 46],⟨areaIndex (1,2,7),true,(36579/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,3,5, true⟩,[623, 99, 651, 21, 658, 77],⟨areaIndex (3,5,7),false,(36277/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[624, 100, 652, 22, 53, 42],⟨areaIndex (4,5,7),false,(238161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,2,3, false⟩,[79, 99, 653, 656, 119, 35],⟨areaIndex (2,3,7),true,(18769/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,5,8, true⟩,[33, 85, 650, 102, 44, 9],⟨areaIndex (5,7,8),false,(28631/100000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (5,7,8),false,(28631/100000)⟩, ⟨areaIndex (2,3,7),true,(18769/100000)⟩, ⟨areaIndex (4,5,7),false,(238161/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(36277/125000)⟩, ⟨areaIndex (1,2,7),true,(36579/200000)⟩, ⟨areaIndex (0,7,9),true,(274833/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(41361/200000)⟩, ⟨areaIndex (0,2,7),true,(8747/40000)⟩, ⟨areaIndex (4,7,8),false,(270863/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(140717/1000000)⟩, ⟨areaIndex (5,8,9),false,(366921/1000000)⟩, ⟨areaIndex (2,8,9),false,(86091/200000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(52759976/244140625)⟩, ⟨areaIndex (0,1,3),true,(3801949761/25000000000)⟩,
   ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (0,1,4),true,(115560803667/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(17999/62500)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(289300151763/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(23129/200000)⟩,
   ⟨areaIndex (0,1,7),false,(13107/50000)⟩, ⟨areaIndex (0,1,8),true,(99057/1000000)⟩, ⟨areaIndex (0,1,8),false,(94793/500000)⟩,
   ⟨areaIndex (0,1,9),true,(101121/1000000)⟩, ⟨areaIndex (0,1,9),false,(72243/200000)⟩, ⟨areaIndex (0,2,3),true,(3221390973/12500000000)⟩,
   ⟨areaIndex (0,2,3),false,(12499/15625)⟩, ⟨areaIndex (0,2,4),true,(2958316559/7812500000)⟩, ⟨areaIndex (0,2,4),false,(420230677007/500000000000)⟩,
   ⟨areaIndex (0,2,5),true,(57849/200000)⟩, ⟨areaIndex (0,2,5),false,(386581/500000)⟩, ⟨areaIndex (0,2,7),true,(8747/40000)⟩,
   ⟨areaIndex (0,2,7),false,(637223/1000000)⟩, ⟨areaIndex (0,2,8),true,(155149/1000000)⟩, ⟨areaIndex (0,2,8),false,(30543/62500)⟩,
   ⟨areaIndex (0,2,9),true,(115437/1000000)⟩, ⟨areaIndex (0,2,9),false,(536889126659/1000000000000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),false,(25713590151/31250000000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(185049/1000000)⟩, ⟨areaIndex (0,3,7),false,(47927/125000)⟩, ⟨areaIndex (0,3,8),true,(204347/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(386439/1000000)⟩, ⟨areaIndex (0,3,9),true,(150433/1000000)⟩, ⟨areaIndex (0,3,9),false,(684399/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(5032256067/50000000000)⟩, ⟨areaIndex (0,4,5),false,(44447/100000)⟩, ⟨areaIndex (0,4,7),true,(154763/500000)⟩,
   ⟨areaIndex (0,4,7),false,(8006/15625)⟩, ⟨areaIndex (0,4,8),true,(115583/1000000)⟩, ⟨areaIndex (0,4,8),false,(317481/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(354457/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),true,(3721/10000)⟩,
   ⟨areaIndex (0,5,7),false,(75261/125000)⟩, ⟨areaIndex (0,5,8),true,(166423/1000000)⟩, ⟨areaIndex (0,5,8),false,(188533/500000)⟩,
   ⟨areaIndex (0,5,9),true,(98859/200000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),false,(41361/200000)⟩, ⟨areaIndex (0,7,9),true,(274833/1000000)⟩, ⟨areaIndex (0,7,9),false,(472289/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(234919/1000000)⟩, ⟨areaIndex (0,8,9),false,(2821/6250)⟩, ⟨areaIndex (1,2,3),true,(13723/100000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(174313/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,5),true,(130871/500000)⟩, ⟨areaIndex (1,2,5),false,(38757/50000)⟩, ⟨areaIndex (1,2,7),true,(36579/200000)⟩,
   ⟨areaIndex (1,2,7),false,(579237/1000000)⟩, ⟨areaIndex (1,2,8),true,(32539/200000)⟩, ⟨areaIndex (1,2,8),false,(475073/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(44349027179/100000000000)⟩, ⟨areaIndex (1,3,4),true,(44501/62500)⟩,
   ⟨areaIndex (1,3,4),false,(171870414321/200000000000)⟩, ⟨areaIndex (1,3,5),true,(362093/500000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(20329/100000)⟩, ⟨areaIndex (1,3,7),false,(86241/200000)⟩, ⟨areaIndex (1,3,8),true,(265259/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(231143/500000)⟩, ⟨areaIndex (1,3,9),true,(14557/125000)⟩, ⟨areaIndex (1,3,9),false,(42447/62500)⟩,
   ⟨areaIndex (1,4,5),true,(172683249667/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(67061/125000)⟩, ⟨areaIndex (1,4,7),true,(306157/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(251339/500000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),false,(282613/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(9101/12500)⟩, ⟨areaIndex (1,4,9),false,(884439196333/1000000000000)⟩, ⟨areaIndex (1,5,7),true,(15413/40000)⟩,
   ⟨areaIndex (1,5,7),false,(333767/500000)⟩, ⟨areaIndex (1,5,8),true,(8023/50000)⟩, ⟨areaIndex (1,5,8),false,(196321/500000)⟩,
   ⟨areaIndex (1,5,9),true,(256137/500000)⟩, ⟨areaIndex (1,5,9),false,(38188789341/40000000000)⟩, ⟨areaIndex (1,7,8),true,(22439/200000)⟩,
   ⟨areaIndex (1,7,8),false,(61229/250000)⟩, ⟨areaIndex (1,7,9),true,(138127/500000)⟩, ⟨areaIndex (1,7,9),false,(485283/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(8093/31250)⟩, ⟨areaIndex (1,8,9),false,(97677/200000)⟩, ⟨areaIndex (2,3,4),true,(2423/6250)⟩,
   ⟨areaIndex (2,3,4),false,(8823/12500)⟩, ⟨areaIndex (2,3,5),true,(46359/62500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,7),true,(18769/100000)⟩, ⟨areaIndex (2,3,7),false,(428069/1000000)⟩, ⟨areaIndex (2,3,8),true,(286343/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(128819/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(43113854901/100000000000)⟩,
   ⟨areaIndex (2,4,5),true,(3677/12500)⟩, ⟨areaIndex (2,4,5),false,(301202043007/500000000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),false,(73359/200000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),false,(302481/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(357917/1000000)⟩, ⟨areaIndex (2,4,9),false,(69878312427/100000000000)⟩, ⟨areaIndex (2,5,7),true,(34767/100000)⟩,
   ⟨areaIndex (2,5,7),false,(138323/250000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),false,(72601/250000)⟩,
   ⟨areaIndex (2,5,9),true,(9017/25000)⟩, ⟨areaIndex (2,5,9),false,(679881/1000000)⟩, ⟨areaIndex (2,7,8),true,(70973/500000)⟩,
   ⟨areaIndex (2,7,8),false,(73773/250000)⟩, ⟨areaIndex (2,7,9),true,(171917/1000000)⟩, ⟨areaIndex (2,7,9),false,(430049/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(43693/250000)⟩, ⟨areaIndex (2,8,9),false,(86091/200000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(16141/62500)⟩, ⟨areaIndex (3,4,7),true,(53531/500000)⟩, ⟨areaIndex (3,4,7),false,(14813/50000)⟩,
   ⟨areaIndex (3,4,8),true,(301007/1000000)⟩, ⟨areaIndex (3,4,8),false,(15319432139/31250000000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),false,(280009/500000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(36277/125000)⟩,
   ⟨areaIndex (3,5,8),true,(74681/250000)⟩, ⟨areaIndex (3,5,8),false,(254707/500000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),false,(96193/500000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),false,(396997/1000000)⟩, ⟨areaIndex (3,8,9),true,(140717/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(474071/1000000)⟩, ⟨areaIndex (4,5,7),true,(134119/1000000)⟩, ⟨areaIndex (4,5,7),false,(238161/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(338/3125)⟩, ⟨areaIndex (4,5,8),false,(153037/500000)⟩, ⟨areaIndex (4,5,9),true,(320119/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(55989417/100000000)⟩, ⟨areaIndex (4,7,8),true,(50481/500000)⟩, ⟨areaIndex (4,7,8),false,(270863/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),false,(2253/10000)⟩, ⟨areaIndex (4,8,9),true,(60611/200000)⟩,
   ⟨areaIndex (4,8,9),false,(505657/1000000)⟩, ⟨areaIndex (5,7,8),true,(28181/250000)⟩, ⟨areaIndex (5,7,8),false,(28631/100000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),false,(629/2500)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),false,(366921/1000000)⟩, ⟨areaIndex (7,8,9),true,(109093/1000000)⟩, ⟨areaIndex (7,8,9),false,(244201/1000000)⟩]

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
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hsub : exported.all (state51.contains) = true := by decide +kernel
  intro e he
  exact hb52 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmppmpmStage2
