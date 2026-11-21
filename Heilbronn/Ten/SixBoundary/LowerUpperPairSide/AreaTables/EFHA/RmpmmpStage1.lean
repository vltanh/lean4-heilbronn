module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmpmmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmpmmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(73001/125000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((79249/250000),(881577/1000000)), ((107171/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((415111/1000000),(907/1000)), ((260057/500000),(907/1000)), ((21133/200000),(166757/250000)), ((190571/500000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(119149/157000))]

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
   Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) true,
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,7) false, Bracket.fact (4,7,9) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true,
   Bracket.fact (1,5,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,5,8) false,
   Bracket.fact (5,7,9) false, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(103859247423/125000000000)⟩, ⟨areaIndex (3,4,9),false,(141146929887/250000000000)⟩, ⟨areaIndex (3,4,7),false,(41157751261/125000000000)⟩,
   ⟨areaIndex (3,4,5),false,(56983726653/100000000000)⟩, ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩, ⟨areaIndex (2,3,4),false,(169472157/250000000)⟩,
   ⟨areaIndex (1,5,9),false,(30599867711/31400000000)⟩, ⟨areaIndex (1,4,9),false,(868977828237/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(161282235907/200000000000)⟩,
   ⟨areaIndex (1,2,9),false,(46222782209/78500000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(98284231301/125000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,9),false,(3371455569269/4906250000000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩,
   ⟨areaIndex (0,1,2),false,(28320080941/62500000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,5,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(43016273347/100000000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(46513704427/100000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(3722013281/20000000000)⟩, ⟨areaIndex (0,2,4),true,(10621163249/31250000000)⟩, ⟨areaIndex (0,2,3),true,(14375809/62500000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(131022171763/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (103859247423/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (141146929887/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,7) true false
      [((1),[4, 9]), ((-1),[3, 4]), ((-1),[9]), ((-1),[8]), ((1),[]), ((1),[3, 8])] (41157751261/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (56983726653/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (123580509/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (169472157/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (30599867711/31400000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (868977828237/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (161282235907/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (46222782209/78500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (98284231301/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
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
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (3371455569269/4906250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (519154970409/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (28320080941/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (43016273347/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (46513704427/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (3722013281/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (10621163249/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (14375809/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (131022171763/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (2,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,2,4,5,7⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,2,5,7,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 3 5 1 4 7 9

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 3 5 2 4 7 9

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 4 9 0 3 5 7

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 7 8 0 2 3 4

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (0,3,4,7)

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (1,4,7,9)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (2,3,4,7)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (2,4,5,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (2,4,7,9)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,5,7,8)

def clause13 : Clause := [(relation13.index facts false).getD []]

def terms14 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[(1,3,5),(3,5,9)]), ((-1023/1000),[(1,3,5)]), ((-1023/1000),[(1,5,9)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms18 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation21 : Relation := .fan (1,4,9) 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .fan (1,5,7) 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .fan (2,3,5) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,4,9) 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (2,5,7) 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 2 5 0 3 4 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 2 7 0 3 4 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 3 5 0 1 4 8

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 3 7 0 2 4 5

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 4 7 0 2 3 5

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 4 8 0 2 3 5

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 4 9 1 3 5 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 4 9 2 3 5 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,3,5,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (1,3,4,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (1,4,5,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,3,4) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 2 4 3 5 7 9

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 4 8 0 2 5 9

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 7 9 0 2 4 5

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (0,4,7,9)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (4,5,7,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def terms46 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((1),[(0,2,3),(0,2,8)]), ((-1156/625),[(0,2,3)]), ((1156/625),[(2,3,8)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 3)
        (c := 4) (d := 8) (e := 0) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,8) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 8) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,4,8) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 8) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation50 : Relation := .fan (0,4,9) 7

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (0,5,7) 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 2 5 0 4 8 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   clause14_holds S hbox hs,
   clause15_holds S hbox hs,
   clause16_holds S hbox hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   clause46_holds S hbox hs,
   clause47_holds S hbox hs,
   clause48_holds S hbox hs,
   clause49_holds S hs,
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 46, 41],⟨areaIndex (2,3,7),false,(491889/1000000)⟩⟩, .regular ⟨.polynomial 1,[50, 39, 49, 42, 4],⟨areaIndex (2,3,7),true,(57869/500000)⟩⟩,
   .regular ⟨.polynomial 2,[50, 37, 49, 40, 1],⟨areaIndex (3,5,9),true,(3091/31250)⟩⟩, .regular ⟨.polynomial 3,[76, 43, 69, 52, 24],⟨areaIndex (2,4,8),true,(153601/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[57, 1, 35, 59, 56, 42, 7],⟨areaIndex (1,7,9),true,(137589/1000000)⟩⟩, .regular ⟨.polynomial 5,[51, 2, 36, 53, 50, 43, 8],⟨areaIndex (2,7,9),true,(131881/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[76, 37, 44, 71, 70, 45, 6],⟨areaIndex (0,3,7),true,(18737/200000)⟩⟩, .regular ⟨.polynomial 7,[81, 39, 56, 69, 80, 43, 28],⟨areaIndex (2,7,8),true,(50203/500000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 75, 49],⟨areaIndex (0,3,4),true,(55937/200000)⟩⟩, .regular ⟨.polynomial 9,[62, 4, 40],⟨areaIndex (1,4,9),true,(323589/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[8, 56, 51],⟨areaIndex (2,3,4),true,(150869/500000)⟩⟩, .regular ⟨.polynomial 11,[7, 55, 44],⟨areaIndex (2,4,5),true,(339601/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(339601/1000000)⟩, ⟨areaIndex (2,3,4),true,(150869/500000)⟩, ⟨areaIndex (1,4,9),true,(323589/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(55937/200000)⟩, ⟨areaIndex (2,7,8),true,(50203/500000)⟩, ⟨areaIndex (0,3,7),true,(18737/200000)⟩,
   ⟨areaIndex (2,7,9),true,(131881/1000000)⟩, ⟨areaIndex (1,7,9),true,(137589/1000000)⟩, ⟨areaIndex (2,4,8),true,(153601/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(3091/31250)⟩, ⟨areaIndex (2,3,7),true,(57869/500000)⟩, ⟨areaIndex (2,3,7),false,(491889/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[58, 6, 43],⟨areaIndex (2,4,9),true,(317881/1000000)⟩⟩, .regular ⟨.polynomial 13,[57, 5, 42],⟨areaIndex (2,5,7),true,(143203/500000)⟩⟩,
   .regular ⟨.polynomial 14,[2],⟨areaIndex (2,4,9),false,(660399/1000000)⟩⟩, .regular ⟨.polynomial 14,[2],⟨areaIndex (2,4,5),false,(682119/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[55],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 16,[59],⟨areaIndex (3,5,9),false,(601137/1000000)⟩⟩,
   .support 17 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [73, 0] ⟨areaIndex (1,5,9),true,(47953/250000)⟩, .regular ⟨.polynomial 18,[87],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 19,[62],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 20,[9],⟨areaIndex (2,3,4),false,(660399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[40, 55, 85, 88, 98, 75, 73],⟨areaIndex (1,7,8),true,(115293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[41, 56, 86, 89, 97, 12, 71],⟨areaIndex (2,3,8),true,(262599/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(262599/1000000)⟩, ⟨areaIndex (1,7,8),true,(115293/1000000)⟩, ⟨areaIndex (2,3,4),false,(660399/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,5,9),true,(47953/250000)⟩,
   ⟨areaIndex (3,5,9),false,(601137/1000000)⟩, ⟨areaIndex (4,5,9),false,(787137/1000000)⟩, ⟨areaIndex (2,4,5),false,(682119/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(660399/1000000)⟩, ⟨areaIndex (2,5,7),true,(143203/500000)⟩, ⟨areaIndex (2,4,9),true,(317881/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[42, 57, 87, 90, 96, 70, 10],⟨areaIndex (2,7,8),true,(6367/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[43, 58, 88, 91, 96, 12, 68],⟨areaIndex (2,8,9),true,(59977/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[5, 63, 70, 2, 106, 105, 103],⟨areaIndex (0,1,8),true,(100501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[6, 64, 71, 3, 101, 47],⟨areaIndex (0,3,8),false,(124683/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[7, 65, 72, 4, 89, 38],⟨areaIndex (1,3,8),false,(45171/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[8, 66, 73, 5, 8],⟨areaIndex (2,3,8),false,(107/200)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[9, 67, 74, 6, 8, 33],⟨areaIndex (3,4,8),false,(67779/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[10, 68, 75, 7, 35, 13],⟨areaIndex (3,8,9),false,(509821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,3, true⟩,[17, 63, 26, 78, 10, 79],⟨areaIndex (2,3,7),false,(461303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[36, 67, 71, 74, 107, 106, 13],⟨areaIndex (0,2,7),true,(127969/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[37, 68, 72, 75, 88, 24, 15],⟨areaIndex (1,7,9),true,(146759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[38, 69, 73, 76, 24, 83],⟨areaIndex (2,3,7),true,(119449/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(119449/1000000)⟩, ⟨areaIndex (1,7,9),true,(146759/1000000)⟩, ⟨areaIndex (0,2,7),true,(127969/500000)⟩,
   ⟨areaIndex (2,3,7),false,(461303/1000000)⟩, ⟨areaIndex (3,8,9),false,(509821/1000000)⟩, ⟨areaIndex (3,4,8),false,(67779/125000)⟩,
   ⟨areaIndex (2,3,8),false,(107/200)⟩, ⟨areaIndex (1,3,8),false,(45171/62500)⟩, ⟨areaIndex (0,3,8),false,(124683/200000)⟩,
   ⟨areaIndex (0,1,8),true,(100501/1000000)⟩, ⟨areaIndex (2,8,9),true,(59977/500000)⟩, ⟨areaIndex (2,7,8),true,(6367/50000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[5, 68, 72, 77, 115, 114, 9],⟨areaIndex (0,1,7),true,(14303/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,2,9, false⟩,[6, 69, 73, 78, 84, 24, 11],⟨areaIndex (2,7,9),true,(136193/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[91, 3, 69],⟨areaIndex (1,4,9),true,(332759/1000000)⟩⟩, .regular ⟨.polynomial 22,[89, 16, 68],⟨areaIndex (1,5,7),true,(301293/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[4, 86, 81],⟨areaIndex (2,3,4),true,(305449/1000000)⟩⟩, .regular ⟨.polynomial 23,[17, 85, 78],⟨areaIndex (2,3,5),true,(448599/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[88, 4, 73],⟨areaIndex (2,4,9),true,(322193/1000000)⟩⟩, .regular ⟨.polynomial 25,[87, 18, 72],⟨areaIndex (2,5,7),true,(15667/50000)⟩⟩,
   .regular ⟨.polynomial 1,[3, 82, 2, 85, 47],⟨areaIndex (2,3,7),true,(15383/125000)⟩⟩, .regular ⟨.polynomial 2,[3, 80, 92, 83, 12],⟨areaIndex (3,5,9),true,(109187/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[26, 88, 114, 4, 30],⟨areaIndex (0,3,5),true,(148801/500000)⟩⟩, .regular ⟨.polynomial 27,[38, 91, 87, 27, 113, 5, 31],⟨areaIndex (0,3,8),true,(21341/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(21341/100000)⟩, ⟨areaIndex (0,3,5),true,(148801/500000)⟩, ⟨areaIndex (3,5,9),true,(109187/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(15383/125000)⟩, ⟨areaIndex (2,5,7),true,(15667/50000)⟩, ⟨areaIndex (2,4,9),true,(322193/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(448599/1000000)⟩, ⟨areaIndex (2,3,4),true,(305449/1000000)⟩, ⟨areaIndex (1,5,7),true,(301293/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(332759/1000000)⟩, ⟨areaIndex (2,7,9),true,(136193/1000000)⟩, ⟨areaIndex (0,1,7),true,(14303/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 28,[88, 14, 114, 3, 0, 94, 69],⟨areaIndex (2,7,8),true,(65307/500000)⟩⟩, .regular ⟨.polynomial 29,[127, 86, 115, 104, 22, 91, 69],⟨areaIndex (1,4,8),true,(94851/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[103, 4, 81, 105, 11, 88, 53],⟨areaIndex (1,7,9),true,(3701/25000)⟩⟩, .regular ⟨.polynomial 5,[97, 5, 82, 9, 8, 89, 54],⟨areaIndex (2,7,9),true,(2244/15625)⟩⟩,
   .regular ⟨.polynomial 30,[125, 90, 120, 7, 32, 93, 36],⟨areaIndex (0,3,7),true,(134713/1000000)⟩⟩, .regular ⟨.polynomial 31,[127, 87, 6, 99, 33, 94, 32],⟨areaIndex (0,4,7),true,(104043/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[128, 87, 12, 120, 34, 94, 74],⟨areaIndex (2,4,8),true,(160147/1000000)⟩⟩, .regular ⟨.polynomial 33,[110, 86, 93, 16, 15, 94, 38],⟨areaIndex (1,3,7),true,(32467/250000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 87, 94, 13, 12, 95, 39],⟨areaIndex (2,3,7),true,(128089/1000000)⟩⟩, .regular ⟨.polynomial 8,[4, 3, 98],⟨areaIndex (0,3,4),true,(82939/250000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 121, 95],⟨areaIndex (0,3,5),true,(39941/100000)⟩⟩, .regular ⟨.polynomial 36,[3, 112, 100],⟨areaIndex (1,3,4),true,(78967/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(78967/250000)⟩, ⟨areaIndex (0,3,5),true,(39941/100000)⟩, ⟨areaIndex (0,3,4),true,(82939/250000)⟩,
   ⟨areaIndex (2,3,7),true,(128089/1000000)⟩, ⟨areaIndex (1,3,7),true,(32467/250000)⟩, ⟨areaIndex (2,4,8),true,(160147/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(104043/1000000)⟩, ⟨areaIndex (0,3,7),true,(134713/1000000)⟩, ⟨areaIndex (2,7,9),true,(2244/15625)⟩,
   ⟨areaIndex (1,7,9),true,(3701/25000)⟩, ⟨areaIndex (1,4,8),true,(94851/1000000)⟩, ⟨areaIndex (2,7,8),true,(65307/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[10, 110, 93],⟨areaIndex (1,4,5),true,(280851/1000000)⟩⟩, .regular ⟨.polynomial 9,[114, 10, 92],⟨areaIndex (1,4,9),true,(8351/25000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 108, 103],⟨areaIndex (2,3,4),true,(314089/1000000)⟩⟩, .regular ⟨.polynomial 11,[8, 107, 96],⟨areaIndex (2,4,5),true,(346147/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[110, 12, 95],⟨areaIndex (2,4,9),true,(20601/62500)⟩⟩, .regular ⟨.polynomial 13,[109, 16, 94],⟨areaIndex (2,5,7),true,(158307/500000)⟩⟩,
   .regular ⟨.polynomial 14,[2],⟨areaIndex (2,4,9),false,(653853/1000000)⟩⟩, .regular ⟨.polynomial 14,[2],⟨areaIndex (2,4,5),false,(41899/62500)⟩⟩,
   .regular ⟨.polynomial 19,[26],⟨areaIndex (3,4,5),false,(551401/1000000)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (2,3,4),false,(653853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,5, false⟩,[91, 111, 16, 17, 50, 49, 2],⟨areaIndex (2,5,7),false,(594049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[89, 104, 134, 137, 34, 124, 31],⟨areaIndex (1,7,8),true,(120533/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(120533/1000000)⟩, ⟨areaIndex (2,5,7),false,(594049/1000000)⟩, ⟨areaIndex (2,3,4),false,(653853/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(551401/1000000)⟩, ⟨areaIndex (2,4,5),false,(41899/62500)⟩, ⟨areaIndex (2,4,9),false,(653853/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(158307/500000)⟩, ⟨areaIndex (2,4,9),true,(20601/62500)⟩, ⟨areaIndex (2,4,5),true,(346147/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(314089/1000000)⟩, ⟨areaIndex (1,4,9),true,(8351/25000)⟩, ⟨areaIndex (1,4,5),true,(280851/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[90, 105, 135, 138, 146, 9, 30],⟨areaIndex (2,3,8),true,(266289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[91, 106, 136, 139, 39, 119, 7],⟨areaIndex (2,7,8),true,(139331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[53, 111, 118, 1, 4, 5],⟨areaIndex (3,4,8),false,(132919/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,3, true⟩,[8, 106, 23, 121, 5, 122],⟨areaIndex (2,3,7),false,(227313/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[5, 105, 2, 120, 8, 122],⟨areaIndex (2,4,8),false,(111481/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[8, 111, 115, 118, 151, 150, 57],⟨areaIndex (0,2,7),true,(51361/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,3, false⟩,[9, 112, 116, 119, 18, 133],⟨areaIndex (1,3,7),true,(5269/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[10, 113, 117, 120, 133, 17, 60],⟨areaIndex (1,7,9),true,(150319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[11, 114, 118, 121, 17, 38],⟨areaIndex (2,3,7),true,(25727/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[12, 115, 119, 122, 60, 13],⟨areaIndex (2,5,7),false,(590859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[7, 114, 118, 123, 161, 160, 55],⟨areaIndex (0,1,7),true,(1147/10000)⟩⟩, .regular ⟨.polynomial 38,[4, 136, 124],⟨areaIndex (1,3,4),true,(12709/40000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(12709/40000)⟩, ⟨areaIndex (0,1,7),true,(1147/10000)⟩, ⟨areaIndex (2,5,7),false,(590859/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(25727/200000)⟩, ⟨areaIndex (1,7,9),true,(150319/1000000)⟩, ⟨areaIndex (1,3,7),true,(5269/40000)⟩,
   ⟨areaIndex (0,2,7),true,(51361/200000)⟩, ⟨areaIndex (2,4,8),false,(111481/250000)⟩, ⟨areaIndex (2,3,7),false,(227313/500000)⟩,
   ⟨areaIndex (3,4,8),false,(132919/250000)⟩, ⟨areaIndex (2,7,8),true,(139331/1000000)⟩, ⟨areaIndex (2,3,8),true,(266289/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 21,[137, 4, 115],⟨areaIndex (1,4,9),true,(336319/1000000)⟩⟩, .regular ⟨.polynomial 22,[135, 13, 114],⟨areaIndex (1,5,7),true,(306533/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[5, 132, 127],⟨areaIndex (2,3,4),true,(62927/200000)⟩⟩, .regular ⟨.polynomial 23,[14, 131, 124],⟨areaIndex (2,3,5),true,(452289/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[132, 14, 117],⟨areaIndex (2,5,7),true,(325331/1000000)⟩⟩, .regular ⟨.polynomial 39,[69, 24, 160, 25, 113],⟨areaIndex (2,5,9),true,(4401/31250)⟩⟩,
   .regular ⟨.polynomial 40,[6, 128, 145, 131, 21],⟨areaIndex (1,3,7),true,(66019/500000)⟩⟩, .regular ⟨.polynomial 1,[4, 129, 3, 132, 22],⟨areaIndex (2,3,7),true,(2587/20000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 127, 139, 130, 16],⟨areaIndex (3,5,9),true,(55773/500000)⟩⟩, .regular ⟨.polynomial 41,[131, 28, 128, 29, 0, 139, 23],⟨areaIndex (5,7,9),true,(111981/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[36, 138, 134, 74, 160, 6, 26],⟨areaIndex (0,3,8),true,(224881/1000000)⟩⟩, .regular ⟨.polynomial 4,[148, 2, 126, 150, 10, 133, 26],⟨areaIndex (1,7,9),true,(38497/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(38497/250000)⟩, ⟨areaIndex (0,3,8),true,(224881/1000000)⟩, ⟨areaIndex (5,7,9),true,(111981/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(55773/500000)⟩, ⟨areaIndex (2,3,7),true,(2587/20000)⟩, ⟨areaIndex (1,3,7),true,(66019/500000)⟩,
   ⟨areaIndex (2,5,9),true,(4401/31250)⟩, ⟨areaIndex (2,5,7),true,(325331/1000000)⟩, ⟨areaIndex (2,3,5),true,(452289/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(62927/200000)⟩, ⟨areaIndex (1,5,7),true,(306533/1000000)⟩, ⟨areaIndex (1,4,9),true,(336319/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 5,[142, 3, 127, 8, 31, 134, 27],⟨areaIndex (2,7,9),true,(15069/100000)⟩⟩, .regular ⟨.polynomial 30,[170, 135, 165, 5, 77, 138, 29],⟨areaIndex (0,3,7),true,(139687/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[172, 132, 39, 144, 78, 139, 77],⟨areaIndex (0,4,7),true,(4687/40000)⟩⟩, .regular ⟨.polynomial 32,[173, 132, 11, 165, 79, 139, 119],⟨areaIndex (2,4,8),true,(160537/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[80, 130, 10, 166, 171, 133, 23],⟨areaIndex (0,5,9),true,(6979/31250)⟩⟩, .regular ⟨.polynomial 34,[13, 132, 139, 36, 12, 140, 84],⟨areaIndex (2,3,7),true,(130819/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[175, 8, 170, 5, 82, 133, 34],⟨areaIndex (0,7,9),true,(158191/1000000)⟩⟩, .regular ⟨.polynomial 8,[5, 4, 144],⟨areaIndex (0,3,4),true,(174931/500000)⟩⟩,
   .regular ⟨.polynomial 35,[9, 167, 141],⟨areaIndex (0,3,5),true,(410881/1000000)⟩⟩, .regular ⟨.polynomial 44,[6, 2, 136],⟨areaIndex (0,4,9),true,(184183/500000)⟩⟩,
   .regular ⟨.polynomial 36,[15, 159, 147],⟨areaIndex (1,3,4),true,(159019/500000)⟩⟩, .regular ⟨.polynomial 9,[160, 11, 138],⟨areaIndex (1,4,9),true,(84997/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(84997/250000)⟩, ⟨areaIndex (1,3,4),true,(159019/500000)⟩, ⟨areaIndex (0,4,9),true,(184183/500000)⟩,
   ⟨areaIndex (0,3,5),true,(410881/1000000)⟩, ⟨areaIndex (0,3,4),true,(174931/500000)⟩, ⟨areaIndex (0,7,9),true,(158191/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(130819/1000000)⟩, ⟨areaIndex (0,5,9),true,(6979/31250)⟩, ⟨areaIndex (2,4,8),true,(160537/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(4687/40000)⟩, ⟨areaIndex (0,3,7),true,(139687/1000000)⟩, ⟨areaIndex (2,7,9),true,(15069/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 10,[6, 154, 149],⟨areaIndex (2,3,4),true,(316819/1000000)⟩⟩, .regular ⟨.polynomial 11,[9, 153, 142],⟨areaIndex (2,4,5),true,(346537/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[156, 13, 141],⟨areaIndex (2,4,9),true,(33669/100000)⟩⟩, .regular ⟨.polynomial 14,[1],⟨areaIndex (2,4,9),false,(653463/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[1],⟨areaIndex (2,4,5),false,(66331/100000)⟩⟩, .regular ⟨.polynomial 19,[25],⟨areaIndex (3,4,5),false,(547711/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (2,3,4),false,(653463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[133, 148, 178, 181, 32, 168, 29],⟨areaIndex (1,7,8),true,(60597/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[134, 149, 179, 182, 190, 7, 28],⟨areaIndex (2,3,8),true,(267059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[135, 150, 180, 183, 39, 163, 28],⟨areaIndex (2,7,8),true,(439/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[97, 155, 162, 1, 3, 4],⟨areaIndex (3,4,8),false,(132501/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,3, true⟩,[7, 150, 22, 165, 4, 166],⟨areaIndex (2,3,7),false,(113557/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(113557/250000)⟩, ⟨areaIndex (3,4,8),false,(132501/250000)⟩, ⟨areaIndex (2,7,8),true,(439/3125)⟩,
   ⟨areaIndex (2,3,8),true,(267059/1000000)⟩, ⟨areaIndex (1,7,8),true,(60597/500000)⟩, ⟨areaIndex (2,3,4),false,(653463/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(547711/1000000)⟩, ⟨areaIndex (2,4,5),false,(66331/100000)⟩, ⟨areaIndex (2,4,9),false,(653463/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(33669/100000)⟩, ⟨areaIndex (2,4,5),true,(346537/1000000)⟩, ⟨areaIndex (2,3,4),true,(316819/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[38, 149, 2, 164, 7, 166],⟨areaIndex (2,4,8),false,(87973/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[7, 155, 159, 162, 195, 194, 101],⟨areaIndex (0,2,7),true,(51397/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[8, 156, 160, 163, 191, 16, 21],⟨areaIndex (0,7,9),true,(32377/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,3, false⟩,[9, 157, 161, 164, 16, 178],⟨areaIndex (1,3,7),true,(132981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[10, 158, 162, 165, 103, 11],⟨areaIndex (2,5,7),false,(588781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[6, 157, 161, 166, 204, 203, 98],⟨areaIndex (0,1,7),true,(22949/200000)⟩⟩,
   .regular ⟨.polynomial 38,[2, 179, 167],⟨areaIndex (1,3,4),true,(318981/1000000)⟩⟩, .regular ⟨.polynomial 22,[177, 11, 156],⟨areaIndex (1,5,7),true,(153597/500000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 172, 165],⟨areaIndex (2,3,5),true,(453059/1000000)⟩⟩, .regular ⟨.polynomial 25,[173, 11, 158],⟨areaIndex (2,5,7),true,(4081/12500)⟩⟩,
   .regular ⟨.polynomial 39,[110, 19, 201, 20, 154],⟨areaIndex (2,5,9),true,(17889/125000)⟩⟩, .regular ⟨.polynomial 40,[4, 169, 186, 172, 17],⟨areaIndex (1,3,7),true,(133141/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(133141/1000000)⟩, ⟨areaIndex (2,5,9),true,(17889/125000)⟩, ⟨areaIndex (2,5,7),true,(4081/12500)⟩,
   ⟨areaIndex (2,3,5),true,(453059/1000000)⟩, ⟨areaIndex (1,5,7),true,(153597/500000)⟩, ⟨areaIndex (1,3,4),true,(318981/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(22949/200000)⟩, ⟨areaIndex (2,5,7),false,(588781/1000000)⟩, ⟨areaIndex (1,3,7),true,(132981/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(32377/200000)⟩, ⟨areaIndex (0,2,7),true,(51397/200000)⟩, ⟨areaIndex (2,4,8),false,(87973/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 2,[3, 167, 179, 170, 12],⟨areaIndex (3,5,9),true,(111801/1000000)⟩⟩, .regular ⟨.polynomial 27,[29, 177, 173, 113, 199, 4, 20],⟨areaIndex (0,3,8),true,(114963/500000)⟩⟩,
   .regular ⟨.polynomial 4,[187, 1, 165, 189, 26, 172, 20],⟨areaIndex (1,7,9),true,(155691/1000000)⟩⟩, .regular ⟨.polynomial 5,[181, 2, 166, 6, 24, 173, 21],⟨areaIndex (2,7,9),true,(153081/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[209, 174, 204, 34, 116, 177, 23],⟨areaIndex (0,3,7),true,(28359/200000)⟩⟩, .regular ⟨.polynomial 31,[211, 171, 32, 183, 117, 178, 116],⟨areaIndex (0,4,7),true,(59327/500000)⟩⟩,
   .regular ⟨.polynomial 32,[212, 171, 9, 204, 118, 178, 158],⟨areaIndex (2,4,8),true,(80309/500000)⟩⟩, .regular ⟨.polynomial 42,[119, 169, 8, 205, 210, 172, 18],⟨areaIndex (0,5,9),true,(113443/500000)⟩⟩,
   .regular ⟨.polynomial 34,[11, 171, 178, 29, 10, 179, 123],⟨areaIndex (2,3,7),true,(65941/500000)⟩⟩, .regular ⟨.polynomial 8,[4, 3, 182],⟨areaIndex (0,3,4),true,(353449/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 205, 179],⟨areaIndex (0,3,5),true,(207963/500000)⟩⟩, .regular ⟨.polynomial 44,[5, 20, 174],⟨areaIndex (0,4,9),true,(373539/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(373539/1000000)⟩, ⟨areaIndex (0,3,5),true,(207963/500000)⟩, ⟨areaIndex (0,3,4),true,(353449/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(65941/500000)⟩, ⟨areaIndex (0,5,9),true,(113443/500000)⟩, ⟨areaIndex (2,4,8),true,(80309/500000)⟩,
   ⟨areaIndex (0,4,7),true,(59327/500000)⟩, ⟨areaIndex (0,3,7),true,(28359/200000)⟩, ⟨areaIndex (2,7,9),true,(153081/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(155691/1000000)⟩, ⟨areaIndex (0,3,8),true,(114963/500000)⟩, ⟨areaIndex (3,5,9),true,(111801/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 36,[12, 197, 185],⟨areaIndex (1,3,4),true,(319141/1000000)⟩⟩, .regular ⟨.polynomial 9,[198, 10, 176],⟨areaIndex (1,4,9),true,(341691/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 192, 187],⟨areaIndex (2,3,4),true,(158941/500000)⟩⟩, .regular ⟨.polynomial 11,[8, 191, 180],⟨areaIndex (2,4,5),true,(173309/500000)⟩⟩,
   .regular ⟨.polynomial 12,[194, 12, 179],⟨areaIndex (2,4,9),true,(339081/1000000)⟩⟩, .regular ⟨.polynomial 14,[1],⟨areaIndex (2,4,9),false,(326691/500000)⟩⟩,
   .regular ⟨.polynomial 14,[1],⟨areaIndex (2,4,5),false,(660919/1000000)⟩⟩, .regular ⟨.polynomial 19,[22],⟨areaIndex (3,4,5),false,(546941/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (2,3,4),false,(326691/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[171, 186, 216, 219, 27, 206, 25],⟨areaIndex (1,7,8),true,(121279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[172, 187, 217, 220, 228, 7, 25],⟨areaIndex (2,3,8),true,(267279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[173, 188, 218, 221, 33, 201, 25],⟨areaIndex (2,7,8),true,(140639/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(140639/1000000)⟩, ⟨areaIndex (2,3,8),true,(267279/1000000)⟩, ⟨areaIndex (1,7,8),true,(121279/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(326691/500000)⟩, ⟨areaIndex (3,4,5),false,(546941/1000000)⟩, ⟨areaIndex (2,4,5),false,(660919/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(326691/500000)⟩, ⟨areaIndex (2,4,9),true,(339081/1000000)⟩, ⟨areaIndex (2,4,5),true,(173309/500000)⟩,
   ⟨areaIndex (2,3,4),true,(158941/500000)⟩, ⟨areaIndex (1,4,9),true,(341691/1000000)⟩, ⟨areaIndex (1,3,4),true,(319141/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[135, 193, 200, 1, 3, 4],⟨areaIndex (3,4,8),false,(264823/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,3, true⟩,[7, 188, 21, 203, 4, 204],⟨areaIndex (2,3,7),false,(90829/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[33, 187, 2, 202, 7, 204],⟨areaIndex (2,4,8),false,(437441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[7, 193, 197, 200, 233, 232, 139],⟨areaIndex (0,2,7),true,(257023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[8, 194, 198, 201, 229, 16, 20],⟨areaIndex (0,7,9),true,(163467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,3, false⟩,[9, 195, 199, 202, 16, 216],⟨areaIndex (1,3,7),true,(26671/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[10, 196, 200, 203, 141, 11],⟨areaIndex (2,5,7),false,(147047/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[6, 195, 199, 204, 242, 241, 136],⟨areaIndex (0,1,7),true,(22951/200000)⟩⟩,
   .regular ⟨.polynomial 38,[2, 217, 205],⟨areaIndex (1,3,4),true,(63871/200000)⟩⟩, .regular ⟨.polynomial 22,[215, 11, 194],⟨areaIndex (1,5,7),true,(307279/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 210, 203],⟨areaIndex (2,3,5),true,(453279/1000000)⟩⟩, .regular ⟨.polynomial 25,[211, 11, 196],⟨areaIndex (2,5,7),true,(326639/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(326639/1000000)⟩, ⟨areaIndex (2,3,5),true,(453279/1000000)⟩, ⟨areaIndex (1,5,7),true,(307279/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(63871/200000)⟩, ⟨areaIndex (0,1,7),true,(22951/200000)⟩, ⟨areaIndex (2,5,7),false,(147047/250000)⟩,
   ⟨areaIndex (1,3,7),true,(26671/200000)⟩, ⟨areaIndex (0,7,9),true,(163467/1000000)⟩, ⟨areaIndex (0,2,7),true,(257023/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(437441/1000000)⟩, ⟨areaIndex (2,3,7),false,(90829/200000)⟩, ⟨areaIndex (3,4,8),false,(264823/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 39,[148, 19, 239, 20, 192],⟨areaIndex (2,5,9),true,(143877/1000000)⟩⟩, .regular ⟨.polynomial 40,[4, 207, 224, 210, 17],⟨areaIndex (1,3,7),true,(8337/62500)⟩⟩,
   .regular ⟨.polynomial 2,[3, 205, 217, 208, 12],⟨areaIndex (3,5,9),true,(111867/1000000)⟩⟩, .regular ⟨.polynomial 27,[29, 215, 211, 151, 237, 4, 20],⟨areaIndex (0,3,8),true,(115647/500000)⟩⟩,
   .regular ⟨.polynomial 4,[225, 1, 203, 227, 26, 210, 20],⟨areaIndex (1,7,9),true,(156211/1000000)⟩⟩, .regular ⟨.polynomial 5,[219, 2, 204, 6, 24, 211, 21],⟨areaIndex (2,7,9),true,(153751/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[247, 212, 242, 33, 154, 215, 23],⟨areaIndex (0,3,7),true,(35689/250000)⟩⟩, .regular ⟨.polynomial 31,[249, 209, 32, 221, 155, 216, 154],⟨areaIndex (0,4,7),true,(23861/200000)⟩⟩,
   .regular ⟨.polynomial 32,[250, 209, 9, 242, 156, 216, 196],⟨areaIndex (2,4,8),true,(80321/500000)⟩⟩, .regular ⟨.polynomial 42,[157, 207, 8, 243, 248, 210, 18],⟨areaIndex (0,5,9),true,(114153/500000)⟩⟩,
   .regular ⟨.polynomial 34,[11, 209, 216, 29, 10, 217, 161],⟨areaIndex (2,3,7),true,(132209/1000000)⟩⟩, .regular ⟨.polynomial 8,[4, 3, 220],⟨areaIndex (0,3,4),true,(355061/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(355061/1000000)⟩, ⟨areaIndex (2,3,7),true,(132209/1000000)⟩, ⟨areaIndex (0,5,9),true,(114153/500000)⟩,
   ⟨areaIndex (2,4,8),true,(80321/500000)⟩, ⟨areaIndex (0,4,7),true,(23861/200000)⟩, ⟨areaIndex (0,3,7),true,(35689/250000)⟩,
   ⟨areaIndex (2,7,9),true,(153751/1000000)⟩, ⟨areaIndex (1,7,9),true,(156211/1000000)⟩, ⟨areaIndex (0,3,8),true,(115647/500000)⟩,
   ⟨areaIndex (3,5,9),true,(111867/1000000)⟩, ⟨areaIndex (1,3,7),true,(8337/62500)⟩, ⟨areaIndex (2,5,9),true,(143877/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 35,[8, 243, 217],⟨areaIndex (0,3,5),true,(208647/500000)⟩⟩, .regular ⟨.polynomial 44,[5, 20, 212],⟨areaIndex (0,4,9),true,(93943/250000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 235, 223],⟨areaIndex (1,3,4),true,(9981/31250)⟩⟩, .regular ⟨.polynomial 9,[236, 10, 214],⟨areaIndex (1,4,9),true,(342211/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 230, 225],⟨areaIndex (2,3,4),true,(318209/1000000)⟩⟩, .regular ⟨.polynomial 11,[8, 229, 218],⟨areaIndex (2,4,5),true,(173321/500000)⟩⟩,
   .regular ⟨.polynomial 12,[232, 12, 217],⟨areaIndex (2,4,9),true,(339751/1000000)⟩⟩, .regular ⟨.polynomial 14,[1],⟨areaIndex (2,4,9),false,(326679/500000)⟩⟩,
   .regular ⟨.polynomial 14,[1],⟨areaIndex (2,4,5),false,(660249/1000000)⟩⟩, .regular ⟨.polynomial 19,[22],⟨areaIndex (3,4,5),false,(546721/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (2,3,4),false,(326679/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[209, 224, 254, 257, 27, 244, 25],⟨areaIndex (1,7,8),true,(12129/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(12129/100000)⟩, ⟨areaIndex (2,3,4),false,(326679/500000)⟩, ⟨areaIndex (3,4,5),false,(546721/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(660249/1000000)⟩, ⟨areaIndex (2,4,9),false,(326679/500000)⟩, ⟨areaIndex (2,4,9),true,(339751/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(173321/500000)⟩, ⟨areaIndex (2,3,4),true,(318209/1000000)⟩, ⟨areaIndex (1,4,9),true,(342211/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(9981/31250)⟩, ⟨areaIndex (0,4,9),true,(93943/250000)⟩, ⟨areaIndex (0,3,5),true,(208647/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[210, 225, 255, 258, 266, 7, 25],⟨areaIndex (2,3,8),true,(16709/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[211, 226, 256, 259, 33, 239, 25],⟨areaIndex (2,7,8),true,(140663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[173, 231, 238, 1, 3, 4],⟨areaIndex (3,4,8),false,(529543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,3, true⟩,[7, 226, 21, 241, 4, 242],⟨areaIndex (2,3,7),false,(454121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[33, 225, 2, 240, 7, 242],⟨areaIndex (2,4,8),false,(436757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[7, 231, 235, 238, 271, 270, 177],⟨areaIndex (0,2,7),true,(128517/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[8, 232, 236, 239, 267, 16, 20],⟨areaIndex (0,7,9),true,(164117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,3, false⟩,[9, 233, 237, 240, 16, 254],⟨areaIndex (1,3,7),true,(33363/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[10, 234, 238, 241, 179, 11],⟨areaIndex (2,5,7),false,(588021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[6, 233, 237, 242, 280, 279, 174],⟨areaIndex (0,1,7),true,(57379/500000)⟩⟩,
   .regular ⟨.polynomial 38,[2, 255, 243],⟨areaIndex (1,3,4),true,(79863/250000)⟩⟩, .regular ⟨.polynomial 22,[253, 11, 232],⟨areaIndex (1,5,7),true,(30729/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(30729/100000)⟩, ⟨areaIndex (1,3,4),true,(79863/250000)⟩, ⟨areaIndex (0,1,7),true,(57379/500000)⟩,
   ⟨areaIndex (2,5,7),false,(588021/1000000)⟩, ⟨areaIndex (1,3,7),true,(33363/250000)⟩, ⟨areaIndex (0,7,9),true,(164117/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(128517/500000)⟩, ⟨areaIndex (2,4,8),false,(436757/1000000)⟩, ⟨areaIndex (2,3,7),false,(454121/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(529543/1000000)⟩, ⟨areaIndex (2,7,8),true,(140663/1000000)⟩, ⟨areaIndex (2,3,8),true,(16709/62500)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 23,[11, 248, 241],⟨areaIndex (2,3,5),true,(14167/31250)⟩⟩, .regular ⟨.polynomial 25,[249, 11, 234],⟨areaIndex (2,5,7),true,(326663/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[186, 19, 277, 20, 230],⟨areaIndex (2,5,9),true,(36023/250000)⟩⟩, .regular ⟨.polynomial 40,[4, 245, 262, 248, 17],⟨areaIndex (1,3,7),true,(66731/500000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 243, 255, 246, 12],⟨areaIndex (3,5,9),true,(55943/500000)⟩⟩, .regular ⟨.polynomial 27,[29, 253, 249, 189, 275, 4, 20],⟨areaIndex (0,3,8),true,(46353/200000)⟩⟩,
   .regular ⟨.polynomial 4,[263, 1, 241, 265, 26, 248, 20],⟨areaIndex (1,7,9),true,(78183/500000)⟩⟩, .regular ⟨.polynomial 5,[257, 2, 242, 6, 24, 249, 21],⟨areaIndex (2,7,9),true,(153941/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[285, 250, 280, 33, 192, 253, 23],⟨areaIndex (0,3,7),true,(143039/1000000)⟩⟩, .regular ⟨.polynomial 31,[287, 247, 32, 259, 193, 254, 192],⟨areaIndex (0,4,7),true,(59741/500000)⟩⟩,
   .regular ⟨.polynomial 32,[288, 247, 9, 280, 194, 254, 234],⟨areaIndex (2,4,8),true,(160649/1000000)⟩⟩, .regular ⟨.polynomial 42,[195, 245, 8, 281, 286, 248, 18],⟨areaIndex (0,5,9),true,(228709/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(228709/1000000)⟩, ⟨areaIndex (2,4,8),true,(160649/1000000)⟩, ⟨areaIndex (0,4,7),true,(59741/500000)⟩,
   ⟨areaIndex (0,3,7),true,(143039/1000000)⟩, ⟨areaIndex (2,7,9),true,(153941/1000000)⟩, ⟨areaIndex (1,7,9),true,(78183/500000)⟩,
   ⟨areaIndex (0,3,8),true,(46353/200000)⟩, ⟨areaIndex (3,5,9),true,(55943/500000)⟩, ⟨areaIndex (1,3,7),true,(66731/500000)⟩,
   ⟨areaIndex (2,5,9),true,(36023/250000)⟩, ⟨areaIndex (2,5,7),true,(326663/1000000)⟩, ⟨areaIndex (2,3,5),true,(14167/31250)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 34,[11, 247, 254, 29, 10, 255, 199],⟨areaIndex (2,3,7),true,(132299/1000000)⟩⟩, .regular ⟨.polynomial 8,[4, 3, 258],⟨areaIndex (0,3,4),true,(355521/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 281, 255],⟨areaIndex (0,3,5),true,(83553/200000)⟩⟩, .regular ⟨.polynomial 44,[5, 20, 250],⟨areaIndex (0,4,9),true,(376599/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 273, 261],⟨areaIndex (1,3,4),true,(159731/500000)⟩⟩, .regular ⟨.polynomial 9,[274, 10, 252],⟨areaIndex (1,4,9),true,(171183/500000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 268, 263],⟨areaIndex (2,3,4),true,(318299/1000000)⟩⟩, .regular ⟨.polynomial 11,[8, 267, 256],⟨areaIndex (2,4,5),true,(346649/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[270, 12, 255],⟨areaIndex (2,4,9),true,(339941/1000000)⟩⟩, .regular ⟨.polynomial 14,[1],⟨areaIndex (2,4,9),false,(653351/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[1],⟨areaIndex (2,4,5),false,(660059/1000000)⟩⟩, .regular ⟨.polynomial 19,[22],⟨areaIndex (3,4,5),false,(17083/31250)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(17083/31250)⟩, ⟨areaIndex (2,4,5),false,(660059/1000000)⟩, ⟨areaIndex (2,4,9),false,(653351/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(339941/1000000)⟩, ⟨areaIndex (2,4,5),true,(346649/1000000)⟩, ⟨areaIndex (2,3,4),true,(318299/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(171183/500000)⟩, ⟨areaIndex (1,3,4),true,(159731/500000)⟩, ⟨areaIndex (0,4,9),true,(376599/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(83553/200000)⟩, ⟨areaIndex (0,3,4),true,(355521/1000000)⟩, ⟨areaIndex (2,3,7),true,(132299/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 20,[4],⟨areaIndex (2,3,4),false,(653351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[247, 262, 292, 295, 27, 282, 25],⟨areaIndex (1,7,8),true,(30323/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[248, 263, 293, 296, 304, 7, 25],⟨areaIndex (2,3,8),true,(267363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[249, 264, 294, 297, 33, 277, 25],⟨areaIndex (2,7,8),true,(140667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[211, 269, 276, 1, 6, 271, 215],⟨areaIndex (4,8,9),false,(328177/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,3, true⟩,[7, 264, 21, 279, 307, 254, 302],⟨areaIndex (0,3,7),false,(258227/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,9, true⟩,[8, 265, 22, 280, 290, 241],⟨areaIndex (1,7,9),false,(304177/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,3, true⟩,[9, 266, 23, 281, 6, 282],⟨areaIndex (2,3,7),false,(227057/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[35, 265, 4, 280, 9, 282],⟨areaIndex (2,4,8),false,(109141/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[9, 271, 275, 278, 311, 310, 217],⟨areaIndex (0,2,7),true,(257037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[10, 272, 276, 279, 307, 18, 22],⟨areaIndex (0,7,9),true,(82167/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,3, false⟩,[11, 273, 277, 280, 18, 294],⟨areaIndex (1,3,7),true,(3337/25000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(3337/25000)⟩, ⟨areaIndex (0,7,9),true,(82167/500000)⟩, ⟨areaIndex (0,2,7),true,(257037/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(109141/250000)⟩, ⟨areaIndex (2,3,7),false,(227057/500000)⟩, ⟨areaIndex (1,7,9),false,(304177/500000)⟩,
   ⟨areaIndex (0,3,7),false,(258227/500000)⟩, ⟨areaIndex (4,8,9),false,(328177/500000)⟩, ⟨areaIndex (2,7,8),true,(140667/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(267363/1000000)⟩, ⟨areaIndex (1,7,8),true,(30323/250000)⟩, ⟨areaIndex (2,3,4),false,(653351/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[12, 274, 278, 281, 219, 13],⟨areaIndex (2,5,7),false,(587973/1000000)⟩⟩, .regular ⟨.polynomial 38,[1, 294, 282],⟨areaIndex (1,3,4),true,(7987/25000)⟩⟩,
   .regular ⟨.polynomial 22,[292, 12, 271],⟨areaIndex (1,5,7),true,(76823/250000)⟩⟩, .regular ⟨.polynomial 23,[12, 287, 280],⟨areaIndex (2,3,5),true,(453363/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[288, 12, 273],⟨areaIndex (2,5,7),true,(326667/1000000)⟩⟩, .regular ⟨.polynomial 39,[225, 20, 316, 21, 269],⟨areaIndex (2,5,9),true,(18019/125000)⟩⟩,
   .regular ⟨.polynomial 40,[4, 284, 301, 287, 18],⟨areaIndex (1,3,7),true,(133483/1000000)⟩⟩, .regular ⟨.polynomial 2,[3, 282, 294, 285, 11],⟨areaIndex (3,5,9),true,(27973/250000)⟩⟩,
   .regular ⟨.polynomial 27,[30, 292, 288, 228, 314, 4, 21],⟨areaIndex (0,3,8),true,(231899/1000000)⟩⟩, .regular ⟨.polynomial 4,[302, 1, 280, 304, 27, 287, 21],⟨areaIndex (1,7,9),true,(39103/250000)⟩⟩,
   .regular ⟨.polynomial 5,[296, 2, 281, 6, 25, 288, 22],⟨areaIndex (2,7,9),true,(38499/250000)⟩⟩, .regular ⟨.polynomial 30,[324, 289, 319, 34, 231, 292, 24],⟨areaIndex (0,3,7),true,(143119/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(143119/1000000)⟩, ⟨areaIndex (2,7,9),true,(38499/250000)⟩, ⟨areaIndex (1,7,9),true,(39103/250000)⟩,
   ⟨areaIndex (0,3,8),true,(231899/1000000)⟩, ⟨areaIndex (3,5,9),true,(27973/250000)⟩, ⟨areaIndex (1,3,7),true,(133483/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(18019/125000)⟩, ⟨areaIndex (2,5,7),true,(326667/1000000)⟩, ⟨areaIndex (2,3,5),true,(453363/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(76823/250000)⟩, ⟨areaIndex (1,3,4),true,(7987/25000)⟩, ⟨areaIndex (2,5,7),false,(587973/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 31,[326, 286, 33, 298, 232, 293, 231],⟨areaIndex (0,4,7),true,(59771/500000)⟩⟩, .regular ⟨.polynomial 32,[327, 286, 9, 319, 233, 293, 273],⟨areaIndex (2,4,8),true,(160651/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[234, 284, 8, 320, 325, 287, 17],⟨areaIndex (0,5,9),true,(228823/1000000)⟩⟩, .regular ⟨.polynomial 34,[11, 286, 293, 30, 10, 294, 238],⟨areaIndex (2,3,7),true,(33081/250000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 3, 297],⟨areaIndex (0,3,4),true,(355661/1000000)⟩⟩, .regular ⟨.polynomial 35,[8, 320, 294],⟨areaIndex (0,3,5),true,(417899/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[5, 19, 289],⟨areaIndex (0,4,9),true,(94219/250000)⟩⟩, .regular ⟨.polynomial 36,[12, 312, 300],⟨areaIndex (1,3,4),true,(319483/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[313, 10, 291],⟨areaIndex (1,4,9),true,(85603/250000)⟩⟩, .regular ⟨.polynomial 10,[5, 307, 302],⟨areaIndex (2,3,4),true,(79581/250000)⟩⟩,
   .regular ⟨.polynomial 11,[8, 306, 295],⟨areaIndex (2,4,5),true,(346651/1000000)⟩⟩, .regular ⟨.polynomial 12,[309, 12, 294],⟨areaIndex (2,4,9),true,(84999/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(84999/250000)⟩, ⟨areaIndex (2,4,5),true,(346651/1000000)⟩, ⟨areaIndex (2,3,4),true,(79581/250000)⟩,
   ⟨areaIndex (1,4,9),true,(85603/250000)⟩, ⟨areaIndex (1,3,4),true,(319483/1000000)⟩, ⟨areaIndex (0,4,9),true,(94219/250000)⟩,
   ⟨areaIndex (0,3,5),true,(417899/1000000)⟩, ⟨areaIndex (0,3,4),true,(355661/1000000)⟩, ⟨areaIndex (2,3,7),true,(33081/250000)⟩,
   ⟨areaIndex (0,5,9),true,(228823/1000000)⟩, ⟨areaIndex (2,4,8),true,(160651/1000000)⟩, ⟨areaIndex (0,4,7),true,(59771/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 14,[1],⟨areaIndex (2,4,9),false,(653349/1000000)⟩⟩, .regular ⟨.polynomial 14,[1],⟨areaIndex (2,4,5),false,(165001/250000)⟩⟩,
   .regular ⟨.polynomial 19,[22],⟨areaIndex (3,4,5),false,(546637/1000000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (2,3,4),false,(653349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[286, 301, 331, 334, 342, 6, 24],⟨areaIndex (2,3,8),true,(33421/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[287, 302, 332, 335, 31, 315, 24],⟨areaIndex (2,7,8),true,(35167/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[249, 307, 314, 1, 344, 250],⟨areaIndex (0,2,8),true,(13313/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[250, 308, 315, 2, 3, 4],⟨areaIndex (3,4,8),false,(16547/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,2, true⟩,[7, 303, 21, 318, 296, 294],⟨areaIndex (0,2,7),false,(72939/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,9, true⟩,[8, 304, 22, 319, 344, 290],⟨areaIndex (0,7,9),false,(38521/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,2, true⟩,[9, 305, 23, 320, 288, 286],⟨areaIndex (1,2,7),false,(319407/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,3, true⟩,[10, 306, 24, 321, 336, 286, 329],⟨areaIndex (1,3,7),false,(550361/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(550361/1000000)⟩, ⟨areaIndex (1,2,7),false,(319407/500000)⟩, ⟨areaIndex (0,7,9),false,(38521/62500)⟩,
   ⟨areaIndex (0,2,7),false,(72939/100000)⟩, ⟨areaIndex (3,4,8),false,(16547/31250)⟩, ⟨areaIndex (0,2,8),true,(13313/100000)⟩,
   ⟨areaIndex (2,7,8),true,(35167/250000)⟩, ⟨areaIndex (2,3,8),true,(33421/125000)⟩, ⟨areaIndex (2,3,4),false,(653349/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(546637/1000000)⟩, ⟨areaIndex (2,4,5),false,(165001/250000)⟩, ⟨areaIndex (2,4,9),false,(653349/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,2,3, true⟩,[11, 307, 25, 322, 8, 323],⟨areaIndex (2,3,7),false,(14191/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,9, true⟩,[12, 308, 26, 323, 12],⟨areaIndex (2,7,9),false,(467349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[37, 307, 8, 322, 12, 324],⟨areaIndex (2,4,8),false,(109127/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[12, 313, 317, 320, 353, 352, 259],⟨areaIndex (0,2,7),true,(128519/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[13, 314, 318, 321, 349, 21, 25],⟨areaIndex (0,7,9),true,(164403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,3, false⟩,[14, 315, 319, 322, 21, 336],⟨areaIndex (1,3,7),true,(8343/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[15, 316, 320, 323, 261, 16],⟨areaIndex (2,5,7),false,(587959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[11, 315, 319, 324, 362, 361, 256],⟨areaIndex (0,1,7),true,(114759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,3,9, false⟩,[12, 316, 320, 325, 285, 252],⟨areaIndex (3,7,9),false,(455807/1000000)⟩⟩, .regular ⟨.polynomial 38,[3, 338, 326],⟨areaIndex (1,3,4),true,(4992/15625)⟩⟩,
   .regular ⟨.polynomial 23,[17, 330, 323],⟨areaIndex (2,3,5),true,(56671/125000)⟩⟩, .regular ⟨.polynomial 25,[331, 17, 316],⟨areaIndex (2,5,7),true,(81667/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(81667/250000)⟩, ⟨areaIndex (2,3,5),true,(56671/125000)⟩, ⟨areaIndex (1,3,4),true,(4992/15625)⟩,
   ⟨areaIndex (3,7,9),false,(455807/1000000)⟩, ⟨areaIndex (0,1,7),true,(114759/1000000)⟩, ⟨areaIndex (2,5,7),false,(587959/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(8343/62500)⟩, ⟨areaIndex (0,7,9),true,(164403/1000000)⟩, ⟨areaIndex (0,2,7),true,(128519/500000)⟩,
   ⟨areaIndex (2,4,8),false,(109127/250000)⟩, ⟨areaIndex (2,7,9),false,(467349/1000000)⟩, ⟨areaIndex (2,3,7),false,(14191/31250)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 39,[268, 24, 359, 25, 312],⟨areaIndex (2,5,9),true,(14417/100000)⟩⟩, .regular ⟨.polynomial 40,[3, 327, 344, 330, 22],⟨areaIndex (1,3,7),true,(133489/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 325, 337, 328, 13],⟨areaIndex (3,5,9),true,(111893/1000000)⟩⟩, .regular ⟨.polynomial 27,[34, 335, 331, 271, 357, 4, 25],⟨areaIndex (0,3,8),true,(231939/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[345, 1, 323, 347, 31, 330, 25],⟨areaIndex (1,7,9),true,(6257/40000)⟩⟩, .regular ⟨.polynomial 5,[339, 2, 324, 6, 29, 331, 26],⟨areaIndex (2,7,9),true,(38503/250000)⟩⟩,
   .regular ⟨.polynomial 30,[367, 332, 362, 38, 274, 335, 28],⟨areaIndex (0,3,7),true,(143141/1000000)⟩⟩, .regular ⟨.polynomial 31,[369, 329, 37, 341, 275, 336, 274],⟨areaIndex (0,4,7),true,(2989/25000)⟩⟩,
   .regular ⟨.polynomial 42,[276, 326, 7, 362, 367, 329, 17],⟨areaIndex (0,5,9),true,(28607/125000)⟩⟩, .regular ⟨.polynomial 34,[10, 328, 335, 33, 9, 336, 280],⟨areaIndex (2,3,7),true,(132331/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 2, 339],⟨areaIndex (0,3,4),true,(355701/1000000)⟩⟩, .regular ⟨.polynomial 35,[7, 362, 336],⟨areaIndex (0,3,5),true,(417939/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(417939/1000000)⟩, ⟨areaIndex (0,3,4),true,(355701/1000000)⟩, ⟨areaIndex (2,3,7),true,(132331/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(28607/125000)⟩, ⟨areaIndex (0,4,7),true,(2989/25000)⟩, ⟨areaIndex (0,3,7),true,(143141/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(38503/250000)⟩, ⟨areaIndex (1,7,9),true,(6257/40000)⟩, ⟨areaIndex (0,3,8),true,(231939/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(111893/1000000)⟩, ⟨areaIndex (1,3,7),true,(133489/1000000)⟩, ⟨areaIndex (2,5,9),true,(14417/100000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 44,[4, 19, 331],⟨areaIndex (0,4,9),true,(376963/1000000)⟩⟩, .regular ⟨.polynomial 36,[11, 354, 342],⟨areaIndex (1,3,4),true,(319489/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[355, 9, 333],⟨areaIndex (1,4,9),true,(13697/40000)⟩⟩, .regular ⟨.polynomial 10,[5, 349, 344],⟨areaIndex (2,3,4),true,(318331/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[350, 10, 335],⟨areaIndex (2,4,9),true,(85003/250000)⟩⟩, .regular ⟨.polynomial 14,[0],⟨areaIndex (2,4,5),false,(164997/250000)⟩⟩,
   .regular ⟨.polynomial 19,[19],⟨areaIndex (3,4,5),false,(68329/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[325, 340, 370, 373, 386, 5, 362],⟨areaIndex (1,3,8),true,(26121/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[326, 341, 371, 374, 382, 4, 21],⟨areaIndex (2,3,8),true,(267369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[41, 350, 355, 11, 38, 17, 375],⟨areaIndex (0,7,8),true,(118489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[27, 339, 40, 354, 4, 356],⟨areaIndex (2,4,8),false,(109123/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,5, false⟩,[4, 345, 349, 352, 331, 329],⟨areaIndex (0,5,7),false,(142533/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(142533/200000)⟩, ⟨areaIndex (2,4,8),false,(109123/250000)⟩, ⟨areaIndex (0,7,8),true,(118489/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(267369/1000000)⟩, ⟨areaIndex (1,3,8),true,(26121/125000)⟩, ⟨areaIndex (3,4,5),false,(68329/125000)⟩,
   ⟨areaIndex (2,4,5),false,(164997/250000)⟩, ⟨areaIndex (2,4,9),true,(85003/250000)⟩, ⟨areaIndex (2,3,4),true,(318331/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(13697/40000)⟩, ⟨areaIndex (1,3,4),true,(319489/1000000)⟩, ⟨areaIndex (0,4,9),true,(376963/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[5, 346, 350, 353, 381, 11, 15],⟨areaIndex (0,7,9),true,(20553/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,3, false⟩,[6, 347, 351, 354, 11, 368],⟨areaIndex (1,3,7),true,(13349/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,5, false⟩,[7, 348, 352, 355, 324, 322],⟨areaIndex (1,5,7),false,(160647/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[8, 349, 353, 356, 294, 9],⟨areaIndex (2,5,7),false,(117591/200000)⟩⟩,
   .regular ⟨.polynomial 38,[2, 369, 357],⟨areaIndex (1,3,4),true,(31949/100000)⟩⟩, .regular ⟨.polynomial 23,[8, 361, 354],⟨areaIndex (2,3,5),true,(453369/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[298, 13, 389, 55, 342],⟨areaIndex (2,5,9),true,(5767/40000)⟩⟩, .regular ⟨.polynomial 41,[357, 14, 354, 56, 28, 365, 51],⟨areaIndex (5,7,9),true,(113669/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[21, 364, 360, 300, 386, 2, 14],⟨areaIndex (0,3,8),true,(4639/20000)⟩⟩, .regular ⟨.polynomial 4,[374, 30, 352, 376, 18, 359, 14],⟨areaIndex (1,7,9),true,(156429/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[368, 31, 353, 4, 17, 360, 15],⟨areaIndex (2,7,9),true,(4813/31250)⟩⟩, .regular ⟨.polynomial 30,[396, 361, 391, 25, 303, 364, 17],⟨areaIndex (0,3,7),true,(143147/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(143147/1000000)⟩, ⟨areaIndex (2,7,9),true,(4813/31250)⟩, ⟨areaIndex (1,7,9),true,(156429/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(4639/20000)⟩, ⟨areaIndex (5,7,9),true,(113669/1000000)⟩, ⟨areaIndex (2,5,9),true,(5767/40000)⟩,
   ⟨areaIndex (2,3,5),true,(453369/1000000)⟩, ⟨areaIndex (1,3,4),true,(31949/100000)⟩, ⟨areaIndex (2,5,7),false,(117591/200000)⟩,
   ⟨areaIndex (1,5,7),false,(160647/200000)⟩, ⟨areaIndex (1,3,7),true,(13349/100000)⟩, ⟨areaIndex (0,7,9),true,(20553/125000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 31,[398, 358, 24, 370, 304, 365, 303],⟨areaIndex (0,4,7),true,(23913/200000)⟩⟩, .regular ⟨.polynomial 42,[305, 355, 6, 391, 396, 358, 14],⟨areaIndex (0,5,9),true,(114433/500000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 357, 364, 21, 38, 365, 309],⟨areaIndex (2,3,7),true,(132333/1000000)⟩⟩, .regular ⟨.polynomial 8,[3, 2, 368],⟨areaIndex (0,3,4),true,(5558/15625)⟩⟩,
   .regular ⟨.polynomial 35,[7, 391, 365],⟨areaIndex (0,3,5),true,(8359/20000)⟩⟩, .regular ⟨.polynomial 44,[4, 16, 360],⟨areaIndex (0,4,9),true,(376989/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[383, 8, 361],⟨areaIndex (1,4,9),true,(342429/1000000)⟩⟩, .regular ⟨.polynomial 10,[4, 377, 372],⟨areaIndex (2,3,4),true,(318333/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[378, 9, 363],⟨areaIndex (2,4,9),true,(21251/62500)⟩⟩, .regular ⟨.polynomial 45,[367, 364, 13],⟨areaIndex (4,5,9),true,(299669/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[6],⟨areaIndex (0,1,3),false,(10067/15625)⟩⟩, .regular ⟨.polynomial 47,[18],⟨areaIndex (0,1,4),false,(68051/100000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(68051/100000)⟩, ⟨areaIndex (0,1,3),false,(10067/15625)⟩, ⟨areaIndex (4,5,9),true,(299669/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(21251/62500)⟩, ⟨areaIndex (2,3,4),true,(318333/1000000)⟩, ⟨areaIndex (1,4,9),true,(342429/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(376989/1000000)⟩, ⟨areaIndex (0,3,5),true,(8359/20000)⟩, ⟨areaIndex (0,3,4),true,(5558/15625)⟩,
   ⟨areaIndex (2,3,7),true,(132333/1000000)⟩, ⟨areaIndex (0,5,9),true,(114433/500000)⟩, ⟨areaIndex (0,4,7),true,(23913/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 14,[3],⟨areaIndex (2,4,5),false,(41249/62500)⟩⟩, .regular ⟨.polynomial 48,[3],⟨areaIndex (2,5,9),false,(700331/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[20],⟨areaIndex (3,4,5),false,(546631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,1, true⟩,[360, 380, 14, 15, 4, 3],⟨areaIndex (0,1,7),false,(37157/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[358, 373, 403, 406, 414, 8, 22],⟨areaIndex (2,3,8),true,(26737/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[359, 374, 404, 407, 412, 8, 22],⟨areaIndex (2,8,9),true,(128741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,0,1, true⟩,[30, 371, 32, 405, 368, 2],⟨areaIndex (0,1,8),false,(252201/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[75, 384, 389, 16, 72, 22, 409],⟨areaIndex (0,7,8),true,(11849/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[323, 381, 388, 3, 76, 5],⟨areaIndex (3,4,8),false,(529501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[324, 382, 389, 4, 324],⟨areaIndex (3,5,8),false,(36063/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, true⟩,[81, 377, 23, 392, 27, 329],⟨areaIndex (5,7,9),false,(542527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[31, 376, 77, 391, 370, 74],⟨areaIndex (0,2,8),false,(645821/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(645821/1000000)⟩, ⟨areaIndex (5,7,9),false,(542527/1000000)⟩, ⟨areaIndex (3,5,8),false,(36063/100000)⟩,
   ⟨areaIndex (3,4,8),false,(529501/1000000)⟩, ⟨areaIndex (0,7,8),true,(11849/100000)⟩, ⟨areaIndex (0,1,8),false,(252201/500000)⟩,
   ⟨areaIndex (2,8,9),true,(128741/1000000)⟩, ⟨areaIndex (2,3,8),true,(26737/100000)⟩, ⟨areaIndex (0,1,7),false,(37157/62500)⟩,
   ⟨areaIndex (3,4,5),false,(546631/1000000)⟩, ⟨areaIndex (2,5,9),false,(700331/1000000)⟩, ⟨areaIndex (2,4,5),false,(41249/62500)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,0,4, true⟩,[32, 377, 78, 392, 421, 366, 23],⟨areaIndex (0,4,8),false,(457777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,9, true⟩,[33, 378, 79, 393, 420, 365, 75],⟨areaIndex (0,8,9),false,(171121/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[34, 379, 80, 394, 363, 75],⟨areaIndex (1,2,8),false,(157869/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,4, true⟩,[35, 380, 81, 395, 411, 359, 404],⟨areaIndex (1,4,8),false,(573269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,7, true⟩,[36, 381, 82, 396, 410, 37],⟨areaIndex (1,7,8),false,(534421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,9, true⟩,[37, 382, 83, 397, 409, 359, 118],⟨areaIndex (1,8,9),false,(149549/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[38, 383, 84, 398, 17, 400],⟨areaIndex (2,4,8),false,(54561/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,9, true⟩,[39, 384, 85, 399, 17, 77],⟨areaIndex (2,8,9),false,(8636/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,5, false⟩,[17, 390, 394, 397, 376, 374],⟨areaIndex (0,5,7),false,(89083/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[18, 391, 395, 398, 426, 27, 31],⟨areaIndex (0,7,9),true,(164431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[19, 392, 396, 399, 369, 297],⟨areaIndex (1,4,7),false,(96847/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,4, false⟩,[20, 393, 397, 400, 91, 96],⟨areaIndex (2,4,7),false,(18603/50000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(18603/50000)⟩, ⟨areaIndex (1,4,7),false,(96847/200000)⟩, ⟨areaIndex (0,7,9),true,(164431/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(89083/125000)⟩, ⟨areaIndex (2,8,9),false,(8636/15625)⟩, ⟨areaIndex (2,4,8),false,(54561/125000)⟩,
   ⟨areaIndex (1,8,9),false,(149549/200000)⟩, ⟨areaIndex (1,7,8),false,(534421/1000000)⟩, ⟨areaIndex (1,4,8),false,(573269/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(157869/250000)⟩, ⟨areaIndex (0,8,9),false,(171121/250000)⟩, ⟨areaIndex (0,4,8),false,(457777/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[21, 394, 398, 401, 339, 23],⟨areaIndex (2,5,7),false,(293977/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,4,5, true⟩,[22, 395, 399, 402, 22],⟨areaIndex (4,5,7),false,(360631/1000000)⟩⟩,
   .support 49 ⟨areaIndex (0,2,3), areaIndex (0,2,8), areaIndex (2,3,8), (1156/625)⟩ [332, 14] ⟨areaIndex (0,2,3),false,(32881/40000)⟩, .regular ⟨.polynomial 50,[38, 5, 394],⟨areaIndex (0,4,9),true,(94249/250000)⟩⟩,
   .regular ⟨.polynomial 51,[427, 20, 393],⟨areaIndex (0,5,7),true,(30449/100000)⟩⟩, .regular ⟨.polynomial 51,[8, 21, 394],⟨areaIndex (0,5,8),false,(250587/500000)⟩⟩,
   .regular ⟨.polynomial 23,[25, 410, 403],⟨areaIndex (2,3,5),true,(45337/100000)⟩⟩, .regular ⟨.polynomial 25,[6, 97, 396],⟨areaIndex (2,5,8),false,(177143/500000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 412, 397],⟨areaIndex (2,7,8),false,(200977/500000)⟩⟩, .regular ⟨.polynomial 39,[349, 36, 440, 106, 393],⟨areaIndex (2,5,9),true,(9011/62500)⟩⟩,
   .regular ⟨.polynomial 2,[3, 405, 417, 408, 93],⟨areaIndex (3,5,9),true,(55947/500000)⟩⟩, .regular ⟨.polynomial 27,[43, 415, 411, 351, 437, 4, 34],⟨areaIndex (0,3,8),true,(231953/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(231953/1000000)⟩, ⟨areaIndex (3,5,9),true,(55947/500000)⟩, ⟨areaIndex (2,5,9),true,(9011/62500)⟩,
   ⟨areaIndex (2,7,8),false,(200977/500000)⟩, ⟨areaIndex (2,5,8),false,(177143/500000)⟩, ⟨areaIndex (2,3,5),true,(45337/100000)⟩,
   ⟨areaIndex (0,5,8),false,(250587/500000)⟩, ⟨areaIndex (0,5,7),true,(30449/100000)⟩, ⟨areaIndex (0,4,9),true,(94249/250000)⟩,
   ⟨areaIndex (0,2,3),false,(32881/40000)⟩, ⟨areaIndex (4,5,7),false,(360631/1000000)⟩, ⟨areaIndex (2,5,7),false,(293977/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 52,[438, 2, 402, 352, 8, 416, 35],⟨areaIndex (0,8,9),true,(191383/1000000)⟩⟩, .regular ⟨.polynomial 4,[426, 2, 404, 428, 42, 411, 34],⟨areaIndex (1,7,9),true,(15643/100000)⟩⟩,
   .regular ⟨.polynomial 5,[420, 3, 405, 7, 41, 412, 35],⟨areaIndex (2,7,9),true,(77009/500000)⟩⟩, .regular ⟨.polynomial 30,[448, 413, 443, 48, 355, 416, 38],⟨areaIndex (0,3,7),true,(143149/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[450, 410, 47, 422, 356, 417, 355],⟨areaIndex (0,4,7),true,(59783/500000)⟩⟩, .regular ⟨.polynomial 42,[357, 407, 7, 443, 448, 410, 22],⟨areaIndex (0,5,9),true,(57217/250000)⟩⟩,
   .regular ⟨.polynomial 34,[11, 409, 416, 45, 90, 417, 361],⟨areaIndex (2,3,7),true,(66167/500000)⟩⟩, .regular ⟨.polynomial 8,[3, 2, 420],⟨areaIndex (0,3,4),true,(71143/200000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 443, 417],⟨areaIndex (0,3,5),true,(417953/1000000)⟩⟩, .regular ⟨.polynomial 44,[4, 23, 412],⟨areaIndex (0,4,9),true,(376997/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[435, 8, 413],⟨areaIndex (1,4,9),true,(34243/100000)⟩⟩, .regular ⟨.polynomial 10,[4, 429, 424],⟨areaIndex (2,3,4),true,(159167/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(159167/500000)⟩, ⟨areaIndex (1,4,9),true,(34243/100000)⟩, ⟨areaIndex (0,4,9),true,(376997/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(417953/1000000)⟩, ⟨areaIndex (0,3,4),true,(71143/200000)⟩, ⟨areaIndex (2,3,7),true,(66167/500000)⟩,
   ⟨areaIndex (0,5,9),true,(57217/250000)⟩, ⟨areaIndex (0,4,7),true,(59783/500000)⟩, ⟨areaIndex (0,3,7),true,(143149/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(77009/500000)⟩, ⟨areaIndex (1,7,9),true,(15643/100000)⟩, ⟨areaIndex (0,8,9),true,(191383/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 12,[430, 9, 415],⟨areaIndex (2,4,9),true,(170009/500000)⟩⟩, .regular ⟨.polynomial 12,[431, 120, 10],⟨areaIndex (4,7,9),false,(406331/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[6],⟨areaIndex (0,1,3),false,(128857/200000)⟩⟩, .regular ⟨.polynomial 14,[2],⟨areaIndex (2,4,5),false,(329991/500000)⟩⟩,
   .regular ⟨.polynomial 19,[21],⟨areaIndex (3,4,5),false,(54663/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,9, false⟩,[407, 422, 452, 455, 464, 6, 370],⟨areaIndex (1,8,9),true,(6737/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,5, false⟩,[33, 419, 46, 453, 467, 75],⟨areaIndex (1,5,8),false,(138183/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[123, 432, 437, 12, 120, 19, 457],⟨areaIndex (0,7,8),true,(118491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, true⟩,[371, 429, 436, 51, 4, 3],⟨areaIndex (4,5,8),false,(400619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,7, false⟩,[372, 430, 437, 52, 33, 434, 31],⟨areaIndex (4,7,8),false,(61567/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[6, 427, 438, 140, 441, 433, 23],⟨areaIndex (3,8,9),true,(97599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, false⟩,[7, 428, 439, 141, 117, 426, 48],⟨areaIndex (7,8,9),false,(22119/50000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (7,8,9),false,(22119/50000)⟩, ⟨areaIndex (3,8,9),true,(97599/1000000)⟩, ⟨areaIndex (4,7,8),false,(61567/200000)⟩,
   ⟨areaIndex (4,5,8),false,(400619/1000000)⟩, ⟨areaIndex (0,7,8),true,(118491/1000000)⟩, ⟨areaIndex (1,5,8),false,(138183/250000)⟩,
   ⟨areaIndex (1,8,9),true,(6737/50000)⟩, ⟨areaIndex (3,4,5),false,(54663/100000)⟩, ⟨areaIndex (2,4,5),false,(329991/500000)⟩,
   ⟨areaIndex (0,1,3),false,(128857/200000)⟩, ⟨areaIndex (4,7,9),false,(406331/1000000)⟩, ⟨areaIndex (2,4,9),true,(170009/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,3,5, false⟩,[131, 427, 21, 442, 29, 7, 25],⟨areaIndex (3,5,7),false,(6211/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,3,8, false⟩,[132, 428, 22, 443, 56, 52, 2],⟨areaIndex (3,7,8),false,(40851/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,7, true⟩,[37, 427, 128, 442, 118, 41],⟨areaIndex (0,7,8),false,(89311/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[38, 428, 129, 443, 11, 445],⟨areaIndex (2,4,8),false,(218243/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,4, false⟩,[11, 434, 438, 441, 421, 468],⟨areaIndex (0,4,7),false,(14727/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[12, 435, 439, 442, 470, 19, 23],⟨areaIndex (0,7,9),true,(164433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,3, false⟩,[13, 436, 440, 443, 85, 457],⟨areaIndex (1,3,7),true,(133491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,5, false⟩,[14, 437, 441, 444, 413, 411],⟨areaIndex (1,5,7),false,(401617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[15, 438, 442, 445, 383, 16],⟨areaIndex (2,5,7),false,(587953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,4,5, true⟩,[16, 439, 443, 446, 16],⟨areaIndex (4,5,7),false,(36063/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,5,8, true⟩,[61, 438, 442, 447, 60, 13],⟨areaIndex (5,7,8),false,(10101/31250)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (5,7,8),false,(10101/31250)⟩, ⟨areaIndex (4,5,7),false,(36063/100000)⟩, ⟨areaIndex (2,5,7),false,(587953/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(401617/500000)⟩, ⟨areaIndex (1,3,7),true,(133491/1000000)⟩, ⟨areaIndex (0,7,9),true,(164433/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(14727/31250)⟩, ⟨areaIndex (2,4,8),false,(218243/500000)⟩, ⟨areaIndex (0,7,8),false,(89311/200000)⟩,
   ⟨areaIndex (3,7,8),false,(40851/125000)⟩, ⟨areaIndex (3,5,7),false,(6211/20000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(28320080941/62500000000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(128857/200000)⟩, ⟨areaIndex (0,1,4),true,(131022171763/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(68051/100000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(114759/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(37157/62500)⟩, ⟨areaIndex (0,1,8),true,(100501/1000000)⟩, ⟨areaIndex (0,1,8),false,(252201/500000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,9),false,(3371455569269/4906250000000)⟩, ⟨areaIndex (0,2,3),true,(14375809/62500000)⟩,
   ⟨areaIndex (0,2,3),false,(32881/40000)⟩, ⟨areaIndex (0,2,4),true,(10621163249/31250000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(128519/500000)⟩,
   ⟨areaIndex (0,2,7),false,(72939/100000)⟩, ⟨areaIndex (0,2,8),true,(13313/100000)⟩, ⟨areaIndex (0,2,8),false,(645821/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,3,4),true,(71143/200000)⟩,
   ⟨areaIndex (0,3,4),false,(98284231301/125000000000)⟩, ⟨areaIndex (0,3,5),true,(417953/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(143149/1000000)⟩, ⟨areaIndex (0,3,7),false,(258227/500000)⟩, ⟨areaIndex (0,3,8),true,(231953/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(124683/200000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,4,7),true,(59783/500000)⟩,
   ⟨areaIndex (0,4,7),false,(14727/31250)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),false,(457777/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(376997/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),true,(30449/100000)⟩,
   ⟨areaIndex (0,5,7),false,(89083/125000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),false,(250587/500000)⟩,
   ⟨areaIndex (0,5,9),true,(57217/250000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,8),true,(118491/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(89311/200000)⟩, ⟨areaIndex (0,7,9),true,(164433/1000000)⟩, ⟨areaIndex (0,7,9),false,(38521/62500)⟩,
   ⟨areaIndex (0,8,9),true,(191383/1000000)⟩, ⟨areaIndex (0,8,9),false,(171121/250000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),false,(319407/500000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,8),false,(157869/250000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(46222782209/78500000000)⟩, ⟨areaIndex (1,3,4),true,(31949/100000)⟩,
   ⟨areaIndex (1,3,4),false,(161282235907/200000000000)⟩, ⟨areaIndex (1,3,5),true,(46513704427/100000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(133491/1000000)⟩, ⟨areaIndex (1,3,7),false,(550361/1000000)⟩, ⟨areaIndex (1,3,8),true,(26121/125000)⟩,
   ⟨areaIndex (1,3,8),false,(45171/62500)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,4,5),true,(280851/1000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),false,(96847/200000)⟩, ⟨areaIndex (1,4,8),true,(94851/1000000)⟩, ⟨areaIndex (1,4,8),false,(573269/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(34243/100000)⟩, ⟨areaIndex (1,4,9),false,(868977828237/1000000000000)⟩, ⟨areaIndex (1,5,7),true,(76823/250000)⟩,
   ⟨areaIndex (1,5,7),false,(401617/500000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),false,(138183/250000)⟩,
   ⟨areaIndex (1,5,9),true,(47953/250000)⟩, ⟨areaIndex (1,5,9),false,(30599867711/31400000000)⟩, ⟨areaIndex (1,7,8),true,(30323/250000)⟩,
   ⟨areaIndex (1,7,8),false,(534421/1000000)⟩, ⟨areaIndex (1,7,9),true,(15643/100000)⟩, ⟨areaIndex (1,7,9),false,(304177/500000)⟩,
   ⟨areaIndex (1,8,9),true,(6737/50000)⟩, ⟨areaIndex (1,8,9),false,(149549/200000)⟩, ⟨areaIndex (2,3,4),true,(159167/500000)⟩,
   ⟨areaIndex (2,3,4),false,(653349/1000000)⟩, ⟨areaIndex (2,3,5),true,(45337/100000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (2,3,7),true,(66167/500000)⟩, ⟨areaIndex (2,3,7),false,(14191/31250)⟩, ⟨areaIndex (2,3,8),true,(26737/100000)⟩,
   ⟨areaIndex (2,3,8),false,(107/200)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩,
   ⟨areaIndex (2,4,5),true,(346651/1000000)⟩, ⟨areaIndex (2,4,5),false,(329991/500000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),false,(18603/50000)⟩, ⟨areaIndex (2,4,8),true,(160651/1000000)⟩, ⟨areaIndex (2,4,8),false,(218243/500000)⟩,
   ⟨areaIndex (2,4,9),true,(170009/500000)⟩, ⟨areaIndex (2,4,9),false,(653349/1000000)⟩, ⟨areaIndex (2,5,7),true,(81667/250000)⟩,
   ⟨areaIndex (2,5,7),false,(587953/1000000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),false,(177143/500000)⟩,
   ⟨areaIndex (2,5,9),true,(9011/62500)⟩, ⟨areaIndex (2,5,9),false,(700331/1000000)⟩, ⟨areaIndex (2,7,8),true,(35167/250000)⟩,
   ⟨areaIndex (2,7,8),false,(200977/500000)⟩, ⟨areaIndex (2,7,9),true,(77009/500000)⟩, ⟨areaIndex (2,7,9),false,(467349/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(128741/1000000)⟩, ⟨areaIndex (2,8,9),false,(8636/15625)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),false,(54663/100000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,7),false,(41157751261/125000000000)⟩,
   ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,8),false,(529501/1000000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),false,(141146929887/250000000000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(6211/20000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),false,(36063/100000)⟩, ⟨areaIndex (3,5,9),true,(55947/500000)⟩,
   ⟨areaIndex (3,5,9),false,(601137/1000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),false,(40851/125000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),false,(455807/1000000)⟩, ⟨areaIndex (3,8,9),true,(97599/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(509821/1000000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (4,5,7),false,(36063/100000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),false,(400619/1000000)⟩, ⟨areaIndex (4,5,9),true,(299669/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),false,(61567/200000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),false,(406331/1000000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩,
   ⟨areaIndex (4,8,9),false,(328177/500000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,8),false,(10101/31250)⟩,
   ⟨areaIndex (5,7,9),true,(113669/1000000)⟩, ⟨areaIndex (5,7,9),false,(542527/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (7,8,9),false,(22119/50000)⟩]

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
  have hsub : exported.all (state33.contains) = true := by decide +kernel
  intro e he
  exact hb34 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmpmmpStage1
