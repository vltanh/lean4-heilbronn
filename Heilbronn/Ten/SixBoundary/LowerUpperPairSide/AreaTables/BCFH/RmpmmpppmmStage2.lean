module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpmmpppmm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmpppmmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((38843/250000),(337107/500000)), ((22021/200000),(201211/500000)), ((14563/25000),(881577/1000000)), ((121813/200000),(907/1000)), ((14563/25000),(881577/1000000)), ((121813/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((68823/200000),(187093/250000)), ((67001/500000),(535533/1000000)), ((62057/250000),(183239/250000)), ((419117/1000000),(441959/500000)), ((370271/500000),(1)), ((24109/200000),(541463/1000000))]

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
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(688721929321/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(23645641/25000000)⟩,
   ⟨areaIndex (1,5,9),false,(189902556723/200000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(197952047/200000000)⟩,
   ⟨areaIndex (1,2,5),false,(48217/62500)⟩, ⟨areaIndex (1,2,4),false,(48217/62500)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,3,5),false,(211157/250000)⟩, ⟨areaIndex (0,3,4),false,(14508568841/25000000000)⟩, ⟨areaIndex (0,2,9),false,(14922097187/25000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(439716391761/500000000000)⟩, ⟨areaIndex (0,1,9),false,(131919490229/200000000000)⟩,
   ⟨areaIndex (0,1,5),false,(42487111127/125000000000)⟩, ⟨areaIndex (0,1,4),false,(72547500917/100000000000)⟩, ⟨areaIndex (0,1,3),false,(191973051923/250000000000)⟩,
   ⟨areaIndex (0,1,2),false,(16254288219/31250000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(121813/200000)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(10969138837/100000000000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(10491431159/25000000000)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (688721929321/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (23645641/25000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (189902556723/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (197952047/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (48217/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (48217/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (211157/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (14508568841/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (14922097187/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (439716391761/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (131919490229/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (42487111127/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (72547500917/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (191973051923/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (16254288219/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (121813/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (32596883/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (10969138837/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (10491431159/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 0 1 2 4 5 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 2 1 3 4 8

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 3 2 5 7 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 7 0 2 3 4

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 8 0 2 3 4

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 7 1 3 5 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 7 9 0 1 3 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,1,4,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (1,2,3,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,2,4,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,5,7,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (4,5,7,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (4,5,8,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def terms19 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,1,4) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,3,5) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (1,2,8) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,3,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (2,3,5) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (3,5,7) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (3,5,9) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 2 5 0 1 4 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 2 5 1 3 4 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 2 5 1 3 4 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 3 5 2 4 7 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (0,3,5,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (2,4,5,7)

def clause41 : Clause := [(relation41.index facts true).getD []]

def terms42 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation43 : Relation := .fan (1,2,4) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨4,0,1,2,3⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (1,2,7,8)

def clause47 : Clause := [(relation47.index facts false).getD []]

def terms48 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation50 : Relation := .fan (0,1,9) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (2,4,5) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 0 7 2 3 4 9

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (0,2,3,7)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (1,3,4,8)

def clause55 : Clause := [(relation55.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   clause19_holds S hbox hs,
   clause20_holds S hbox hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   clause48_holds S hbox hs,
   clause49_holds S hs,
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 39, 22],⟨areaIndex (1,5,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[65, 53, 63, 59, 17],⟨areaIndex (0,2,5),true,(100887/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[36, 32, 35, 34, 2],⟨areaIndex (2,4,7),true,(10627/100000)⟩⟩, .regular ⟨.polynomial 3,[61, 42, 54, 51, 19],⟨areaIndex (2,4,8),true,(12473/100000)⟩⟩,
   .regular ⟨.polynomial 4,[51, 29, 46, 35, 6],⟨areaIndex (1,5,8),true,(190447/1000000)⟩⟩, .regular ⟨.polynomial 5,[39, 30, 36, 33, 7],⟨areaIndex (4,5,8),true,(95671/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 70, 37, 69, 2, 68, 7],⟨areaIndex (0,1,8),true,(27887/250000)⟩⟩, .regular ⟨.polynomial 7,[50, 63, 34, 71, 46, 66, 19],⟨areaIndex (1,3,8),true,(52831/500000)⟩⟩,
   .regular ⟨.polynomial 8,[40, 0, 38, 50, 39, 49, 16],⟨areaIndex (5,7,8),true,(26633/200000)⟩⟩, .regular ⟨.polynomial 9,[46, 70, 64, 55, 67, 50, 22],⟨areaIndex (1,4,7),true,(115417/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[69, 49, 47, 3, 65, 55, 22],⟨areaIndex (1,3,8),true,(4611/31250)⟩⟩, .regular ⟨.polynomial 11,[53, 41, 36, 57, 0, 43, 10],⟨areaIndex (2,3,7),true,(22719/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(22719/200000)⟩, ⟨areaIndex (1,3,8),true,(4611/31250)⟩, ⟨areaIndex (1,4,7),true,(115417/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(26633/200000)⟩, ⟨areaIndex (1,3,8),true,(52831/500000)⟩, ⟨areaIndex (0,1,8),true,(27887/250000)⟩,
   ⟨areaIndex (4,5,8),true,(95671/1000000)⟩, ⟨areaIndex (1,5,8),true,(190447/1000000)⟩, ⟨areaIndex (2,4,8),true,(12473/100000)⟩,
   ⟨areaIndex (2,4,7),true,(10627/100000)⟩, ⟨areaIndex (0,2,5),true,(100887/1000000)⟩, ⟨areaIndex (1,5,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[54, 61, 66, 50, 74, 35, 29],⟨areaIndex (5,7,9),true,(118817/1000000)⟩⟩, .regular ⟨.polynomial 13,[6, 64, 52],⟨areaIndex (0,1,4),true,(74387/250000)⟩⟩,
   .regular ⟨.polynomial 14,[60, 55, 2],⟨areaIndex (1,2,3),true,(59919/200000)⟩⟩, .regular ⟨.polynomial 15,[61, 5, 12],⟨areaIndex (1,2,4),true,(314687/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[48, 46, 7],⟨areaIndex (2,5,8),true,(63833/200000)⟩⟩, .regular ⟨.polynomial 17,[11, 38, 8],⟨areaIndex (4,5,7),true,(80459/250000)⟩⟩,
   .regular ⟨.polynomial 18,[12, 38, 37],⟨areaIndex (4,5,9),true,(281671/1000000)⟩⟩, .regular ⟨.polynomial 19,[74],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 20,[1],⟨areaIndex (2,5,9),false,(718329/1000000)⟩⟩, .regular ⟨.polynomial 21,[6],⟨areaIndex (1,2,5),true,(59919/200000)⟩⟩,
   .regular ⟨.polynomial 22,[50],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[39, 62, 74, 16, 87, 35],⟨areaIndex (0,2,8),false,(321817/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(321817/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(59919/200000)⟩,
   ⟨areaIndex (2,5,9),false,(718329/1000000)⟩, ⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (4,5,9),true,(281671/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(80459/250000)⟩, ⟨areaIndex (2,5,8),true,(63833/200000)⟩, ⟨areaIndex (1,2,4),true,(314687/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(59919/200000)⟩, ⟨areaIndex (0,1,4),true,(74387/250000)⟩, ⟨areaIndex (5,7,9),true,(118817/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[40, 63, 75, 17, 42, 31],⟨areaIndex (1,2,8),false,(640357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[41, 64, 76, 18, 87, 29],⟨areaIndex (1,5,8),false,(321817/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[42, 65, 77, 19, 84, 10],⟨areaIndex (2,4,8),true,(25861/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[43, 66, 78, 20, 25, 5, 28],⟨areaIndex (2,5,8),false,(604217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[42, 66, 77, 89, 83, 71, 54],⟨areaIndex (3,4,7),true,(32273/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,2,4, false⟩,[5, 59, 79, 86, 87, 2],⟨areaIndex (2,4,7),true,(118961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[41, 59, 79, 87, 84, 66, 54],⟨areaIndex (3,5,7),true,(17183/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[41, 58, 82, 84, 92, 72, 21],⟨areaIndex (1,7,8),true,(6037/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[40, 20, 73, 78, 71, 5, 59],⟨areaIndex (4,7,8),true,(19573/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[37, 27, 28, 72, 18, 70, 69],⟨areaIndex (2,3,8),true,(198803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[38, 28, 29, 73, 75, 5, 3],⟨areaIndex (3,7,8),true,(127239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[39, 29, 30, 74, 75, 61, 59],⟨areaIndex (3,8,9),true,(66403/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(66403/500000)⟩, ⟨areaIndex (3,7,8),true,(127239/1000000)⟩, ⟨areaIndex (2,3,8),true,(198803/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(19573/200000)⟩, ⟨areaIndex (1,7,8),true,(6037/62500)⟩, ⟨areaIndex (3,5,7),true,(17183/50000)⟩,
   ⟨areaIndex (2,4,7),true,(118961/1000000)⟩, ⟨areaIndex (3,4,7),true,(32273/250000)⟩, ⟨areaIndex (2,5,8),false,(604217/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(25861/200000)⟩, ⟨areaIndex (1,5,8),false,(321817/500000)⟩, ⟨areaIndex (1,2,8),false,(640357/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[13, 61, 19, 2, 34, 90],⟨areaIndex (0,5,8),true,(54261/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[14, 62, 20, 3, 15, 79],⟨areaIndex (1,5,8),true,(245043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[15, 63, 21, 4, 72, 66],⟨areaIndex (4,5,8),true,(20777/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[40, 21, 71, 9, 40],⟨areaIndex (4,5,7),false,(41851/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[41, 1, 23, 13, 104, 26, 102],⟨areaIndex (0,1,8),true,(83527/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[13, 32, 71, 73, 77, 7],⟨areaIndex (2,3,7),true,(68709/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[14, 33, 72, 74, 77, 66, 6],⟨areaIndex (3,7,9),true,(25551/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[22, 30, 72, 75, 107, 105, 103],⟨areaIndex (0,1,7),true,(2927/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[4, 35, 11, 5, 81, 80, 2],⟨areaIndex (2,3,8),true,(205491/1000000)⟩⟩, .regular ⟨.polynomial 23,[75, 10],⟨areaIndex (2,3,5),true,(727089/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[76, 13],⟨areaIndex (2,4,5),true,(139543/200000)⟩⟩, .regular ⟨.polynomial 25,[6, 98, 86],⟨areaIndex (0,1,4),true,(176527/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(176527/500000)⟩, ⟨areaIndex (2,4,5),true,(139543/200000)⟩, ⟨areaIndex (2,3,5),true,(727089/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(205491/1000000)⟩, ⟨areaIndex (0,1,7),true,(2927/25000)⟩, ⟨areaIndex (3,7,9),true,(25551/200000)⟩,
   ⟨areaIndex (2,3,7),true,(68709/500000)⟩, ⟨areaIndex (0,1,8),true,(83527/500000)⟩, ⟨areaIndex (4,5,7),false,(41851/62500)⟩,
   ⟨areaIndex (4,5,8),true,(20777/200000)⟩, ⟨areaIndex (1,5,8),true,(245043/1000000)⟩, ⟨areaIndex (0,5,8),true,(54261/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 26,[101, 11, 73],⟨areaIndex (0,3,5),true,(147261/500000)⟩⟩, .regular ⟨.polynomial 27,[95, 17, 79],⟨areaIndex (1,2,8),true,(8831/31250)⟩⟩,
   .regular ⟨.polynomial 28,[91, 88, 7],⟨areaIndex (1,3,9),true,(62751/200000)⟩⟩, .regular ⟨.polynomial 29,[28, 9, 83],⟨areaIndex (3,5,7),false,(338291/500000)⟩⟩,
   .regular ⟨.polynomial 30,[77, 17, 43],⟨areaIndex (3,5,7),true,(88351/250000)⟩⟩, .regular ⟨.polynomial 31,[78, 17, 72],⟨areaIndex (3,5,9),true,(159403/500000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 84, 9, 86, 26],⟨areaIndex (2,3,7),true,(143541/1000000)⟩⟩, .regular ⟨.polynomial 2,[8, 85, 28, 87, 27],⟨areaIndex (2,4,7),true,(127293/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[118, 10, 7, 34, 61],⟨areaIndex (0,2,5),true,(157469/1000000)⟩⟩, .regular ⟨.polynomial 34,[0, 82, 8, 40, 34],⟨areaIndex (0,5,8),true,(23957/200000)⟩⟩,
   .regular ⟨.polynomial 35,[36, 5, 100, 90, 35],⟨areaIndex (1,5,7),true,(35837/200000)⟩⟩, .regular ⟨.polynomial 5,[12, 84, 42, 87, 36],⟨areaIndex (4,5,8),true,(52133/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(52133/500000)⟩, ⟨areaIndex (1,5,7),true,(35837/200000)⟩, ⟨areaIndex (0,5,8),true,(23957/200000)⟩,
   ⟨areaIndex (0,2,5),true,(157469/1000000)⟩, ⟨areaIndex (2,4,7),true,(127293/1000000)⟩, ⟨areaIndex (2,3,7),true,(143541/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(159403/500000)⟩, ⟨areaIndex (3,5,7),true,(88351/250000)⟩, ⟨areaIndex (3,5,7),false,(338291/500000)⟩,
   ⟨areaIndex (1,3,9),true,(62751/200000)⟩, ⟨areaIndex (1,2,8),true,(8831/31250)⟩, ⟨areaIndex (0,3,5),true,(147261/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 8,[92, 49, 90, 102, 43, 101, 68],⟨areaIndex (5,7,8),true,(901/6250)⟩⟩, .regular ⟨.polynomial 36,[13, 44, 100, 4, 112, 39, 62],⟨areaIndex (0,1,8),true,(44009/250000)⟩⟩,
   .regular ⟨.polynomial 37,[105, 94, 33, 40, 103, 15, 39],⟨areaIndex (1,4,7),true,(130893/1000000)⟩⟩, .regular ⟨.polynomial 38,[106, 46, 90, 41, 102, 17, 64],⟨areaIndex (1,3,8),true,(83657/500000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 89, 31, 18, 94, 92, 12],⟨areaIndex (2,4,8),true,(135451/1000000)⟩⟩, .regular ⟨.polynomial 13,[3, 116, 104],⟨areaIndex (0,1,4),true,(90509/250000)⟩⟩,
   .regular ⟨.polynomial 40,[119, 8, 91],⟨areaIndex (0,3,5),true,(61157/200000)⟩⟩, .regular ⟨.polynomial 14,[113, 108, 12],⟨areaIndex (1,2,3),true,(329541/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[69, 12, 100],⟨areaIndex (4,5,7),false,(165321/250000)⟩⟩, .regular ⟨.polynomial 16,[101, 99, 8],⟨areaIndex (2,5,8),true,(4127/12500)⟩⟩,
   .regular ⟨.polynomial 17,[10, 37, 9],⟨areaIndex (4,5,7),true,(346291/1000000)⟩⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (1,2,5),true,(329541/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(329541/1000000)⟩, ⟨areaIndex (4,5,7),true,(346291/1000000)⟩, ⟨areaIndex (2,5,8),true,(4127/12500)⟩,
   ⟨areaIndex (4,5,7),false,(165321/250000)⟩, ⟨areaIndex (1,2,3),true,(329541/1000000)⟩, ⟨areaIndex (0,3,5),true,(61157/200000)⟩,
   ⟨areaIndex (0,1,4),true,(90509/250000)⟩, ⟨areaIndex (2,4,8),true,(135451/1000000)⟩, ⟨areaIndex (1,3,8),true,(83657/500000)⟩,
   ⟨areaIndex (1,4,7),true,(130893/1000000)⟩, ⟨areaIndex (0,1,8),true,(44009/250000)⟩, ⟨areaIndex (5,7,8),true,(901/6250)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[88, 111, 123, 10, 15, 0, 73],⟨areaIndex (2,5,8),false,(949/1600)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[84, 102, 122, 130, 6, 27, 19],⟨areaIndex (3,5,7),true,(23341/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[83, 99, 16, 127, 30, 115, 15],⟨areaIndex (1,7,8),true,(105141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[83, 20, 116, 121, 114, 10, 102],⟨areaIndex (4,7,8),true,(1542/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[80, 16, 38, 115, 8, 113, 30],⟨areaIndex (2,3,8),true,(103801/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[81, 17, 39, 116, 118, 48, 3],⟨areaIndex (3,7,8),true,(66309/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[82, 18, 40, 117, 27, 104, 24],⟨areaIndex (3,8,9),true,(14293/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[56, 5, 111, 24, 7, 121],⟨areaIndex (1,5,7),true,(198139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[57, 105, 10, 3, 23, 13],⟨areaIndex (0,5,8),true,(3983/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[58, 106, 11, 4, 9, 123],⟨areaIndex (1,5,8),true,(255497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[59, 107, 12, 5, 35, 110],⟨areaIndex (4,5,8),true,(52697/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[84, 12, 115, 27, 147, 17, 145],⟨areaIndex (0,1,7),true,(121381/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(121381/1000000)⟩, ⟨areaIndex (4,5,8),true,(52697/500000)⟩, ⟨areaIndex (1,5,8),true,(255497/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(3983/31250)⟩, ⟨areaIndex (1,5,7),true,(198139/1000000)⟩, ⟨areaIndex (3,8,9),true,(14293/100000)⟩,
   ⟨areaIndex (3,7,8),true,(66309/500000)⟩, ⟨areaIndex (2,3,8),true,(103801/500000)⟩, ⟨areaIndex (4,7,8),true,(1542/15625)⟩,
   ⟨areaIndex (1,7,8),true,(105141/1000000)⟩, ⟨areaIndex (3,5,7),true,(23341/62500)⟩, ⟨areaIndex (2,5,8),false,(949/1600)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[85, 1, 14, 19, 148, 18, 146],⟨areaIndex (0,1,8),true,(48439/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[12, 24, 115, 117, 13, 35],⟨areaIndex (1,2,7),true,(4799/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[13, 25, 116, 118, 40, 9],⟨areaIndex (2,3,7),true,(36639/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[14, 26, 117, 119, 40, 22],⟨areaIndex (2,4,7),true,(130637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[15, 27, 118, 120, 123, 34, 9],⟨areaIndex (3,7,9),true,(68117/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[20, 28, 13, 6, 126, 43, 2],⟨areaIndex (2,3,8),true,(106871/500000)⟩⟩,
   .regular ⟨.polynomial 42,[120, 14],⟨areaIndex (0,2,4),true,(349269/500000)⟩⟩, .regular ⟨.polynomial 23,[121, 13],⟨areaIndex (2,3,5),true,(183117/250000)⟩⟩,
   .regular ⟨.polynomial 24,[122, 16],⟨areaIndex (2,4,5),true,(349269/500000)⟩⟩, .regular ⟨.polynomial 25,[8, 144, 132],⟨areaIndex (0,1,4),true,(94939/250000)⟩⟩,
   .regular ⟨.polynomial 26,[147, 13, 119],⟨areaIndex (0,3,5),true,(19591/62500)⟩⟩, .regular ⟨.polynomial 43,[9, 32, 7],⟨areaIndex (1,2,4),true,(35751/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(35751/100000)⟩, ⟨areaIndex (0,3,5),true,(19591/62500)⟩, ⟨areaIndex (0,1,4),true,(94939/250000)⟩,
   ⟨areaIndex (2,4,5),true,(349269/500000)⟩, ⟨areaIndex (2,3,5),true,(183117/250000)⟩, ⟨areaIndex (0,2,4),true,(349269/500000)⟩,
   ⟨areaIndex (2,3,8),true,(106871/500000)⟩, ⟨areaIndex (3,7,9),true,(68117/500000)⟩, ⟨areaIndex (2,4,7),true,(130637/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(36639/250000)⟩, ⟨areaIndex (1,2,7),true,(4799/50000)⟩, ⟨areaIndex (0,1,8),true,(48439/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 27,[10, 21, 126],⟨areaIndex (1,2,8),true,(294121/1000000)⟩⟩, .regular ⟨.polynomial 28,[138, 135, 8],⟨areaIndex (1,3,9),true,(161117/500000)⟩⟩,
   .regular ⟨.polynomial 29,[75, 11, 130],⟨areaIndex (3,5,7),false,(166861/250000)⟩⟩, .regular ⟨.polynomial 31,[124, 20, 118],⟨areaIndex (3,5,9),true,(32893/100000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 132, 43, 12, 101],⟨areaIndex (0,2,7),true,(3881/40000)⟩⟩, .regular ⟨.polynomial 45,[29, 131, 4, 133, 28],⟨areaIndex (1,2,7),true,(24447/250000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 132, 12, 134, 29],⟨areaIndex (2,3,7),true,(74181/500000)⟩⟩, .regular ⟨.polynomial 2,[10, 133, 38, 135, 30],⟨areaIndex (2,4,7),true,(65383/500000)⟩⟩,
   .regular ⟨.polynomial 46,[10, 141, 159, 8, 116],⟨areaIndex (1,3,4),true,(164157/1000000)⟩⟩, .regular ⟨.polynomial 33,[167, 13, 10, 33, 110],⟨areaIndex (0,2,5),true,(173189/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[0, 131, 11, 36, 83],⟨areaIndex (0,5,8),true,(6593/50000)⟩⟩, .regular ⟨.polynomial 5,[14, 132, 37, 135, 84],⟨areaIndex (4,5,8),true,(52739/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(52739/500000)⟩, ⟨areaIndex (0,5,8),true,(6593/50000)⟩, ⟨areaIndex (0,2,5),true,(173189/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(164157/1000000)⟩, ⟨areaIndex (2,4,7),true,(65383/500000)⟩, ⟨areaIndex (2,3,7),true,(74181/500000)⟩,
   ⟨areaIndex (1,2,7),true,(24447/250000)⟩, ⟨areaIndex (0,2,7),true,(3881/40000)⟩, ⟨areaIndex (3,5,9),true,(32893/100000)⟩,
   ⟨areaIndex (3,5,7),false,(166861/250000)⟩, ⟨areaIndex (1,3,9),true,(161117/500000)⟩, ⟨areaIndex (1,2,8),true,(294121/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 8,[140, 44, 138, 150, 38, 149, 116],⟨areaIndex (5,7,8),true,(74141/500000)⟩⟩, .regular ⟨.polynomial 36,[15, 39, 148, 3, 160, 37, 110],⟨areaIndex (0,1,8),true,(195257/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 142, 81, 38, 151, 17, 87],⟨areaIndex (1,4,7),true,(423/3125)⟩⟩, .regular ⟨.polynomial 38,[6, 41, 138, 39, 150, 19, 112],⟨areaIndex (1,3,8),true,(21689/125000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 137, 36, 20, 142, 140, 13],⟨areaIndex (2,4,8),true,(139481/1000000)⟩⟩, .regular ⟨.polynomial 13,[3, 164, 152],⟨areaIndex (0,1,4),true,(381257/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[167, 7, 139],⟨areaIndex (0,3,5),true,(15893/50000)⟩⟩, .regular ⟨.polynomial 14,[13, 156, 12],⟨areaIndex (1,2,3),true,(6783/20000)⟩⟩,
   .regular ⟨.polynomial 47,[14, 41, 146],⟨areaIndex (1,2,8),true,(295929/1000000)⟩⟩, .regular ⟨.polynomial 41,[118, 13, 149],⟨areaIndex (4,5,7),false,(657811/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[150, 148, 9],⟨areaIndex (2,5,8),true,(167141/500000)⟩⟩, .regular ⟨.polynomial 17,[11, 43, 10],⟨areaIndex (4,5,7),true,(5507/15625)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(5507/15625)⟩, ⟨areaIndex (2,5,8),true,(167141/500000)⟩, ⟨areaIndex (4,5,7),false,(657811/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(295929/1000000)⟩, ⟨areaIndex (1,2,3),true,(6783/20000)⟩, ⟨areaIndex (0,3,5),true,(15893/50000)⟩,
   ⟨areaIndex (0,1,4),true,(381257/1000000)⟩, ⟨areaIndex (2,4,8),true,(139481/1000000)⟩, ⟨areaIndex (1,3,8),true,(21689/125000)⟩,
   ⟨areaIndex (1,4,7),true,(423/3125)⟩, ⟨areaIndex (0,1,8),true,(195257/1000000)⟩, ⟨areaIndex (5,7,8),true,(74141/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 21,[4],⟨areaIndex (1,2,5),true,(6783/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[137, 160, 172, 11, 15, 0, 122],⟨areaIndex (2,5,8),false,(294939/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[136, 160, 171, 38, 177, 17, 148],⟨areaIndex (3,4,7),true,(129257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[134, 152, 172, 22, 8, 31, 23],⟨areaIndex (3,5,7),true,(384259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[133, 149, 17, 177, 40, 165, 44],⟨areaIndex (1,7,8),true,(107701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[133, 22, 166, 23, 164, 12, 152],⟨areaIndex (4,7,8),true,(24807/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[130, 18, 44, 165, 167, 3, 2],⟨areaIndex (3,7,8),true,(134233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[131, 19, 45, 166, 29, 153, 27],⟨areaIndex (3,8,9),true,(36329/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[105, 4, 160, 25, 7, 170],⟨areaIndex (1,5,7),true,(41227/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[106, 154, 10, 39, 23, 14],⟨areaIndex (0,5,8),true,(134907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[107, 155, 11, 40, 9, 172],⟨areaIndex (1,5,8),true,(1037/4000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[108, 156, 12, 41, 38, 159],⟨areaIndex (4,5,8),true,(105901/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(105901/1000000)⟩, ⟨areaIndex (1,5,8),true,(1037/4000)⟩, ⟨areaIndex (0,5,8),true,(134907/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(41227/200000)⟩, ⟨areaIndex (3,8,9),true,(36329/250000)⟩, ⟨areaIndex (3,7,8),true,(134233/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(24807/250000)⟩, ⟨areaIndex (1,7,8),true,(107701/1000000)⟩, ⟨areaIndex (3,5,7),true,(384259/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(129257/1000000)⟩, ⟨areaIndex (2,5,8),false,(294939/500000)⟩, ⟨areaIndex (1,2,5),true,(6783/20000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[133, 12, 164, 28, 196, 18, 194],⟨areaIndex (0,1,7),true,(123409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[134, 1, 14, 20, 197, 19, 195],⟨areaIndex (0,1,8),true,(202303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[12, 25, 164, 166, 13, 17],⟨areaIndex (1,2,7),true,(50063/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[13, 26, 165, 167, 43, 45],⟨areaIndex (2,3,7),true,(149179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[14, 27, 166, 168, 43, 23],⟨areaIndex (2,4,7),true,(132121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[15, 28, 167, 169, 172, 37, 9],⟨areaIndex (3,7,9),true,(34611/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[20, 29, 12, 6, 175, 46, 2],⟨areaIndex (2,3,8),true,(27/125)⟩⟩, .regular ⟨.polynomial 42,[169, 13],⟨areaIndex (0,2,4),true,(349539/500000)⟩⟩,
   .regular ⟨.polynomial 23,[170, 13],⟨areaIndex (2,3,5),true,(734083/1000000)⟩⟩, .regular ⟨.polynomial 24,[171, 15],⟨areaIndex (2,4,5),true,(349539/500000)⟩⟩,
   .regular ⟨.polynomial 25,[8, 193, 181],⟨areaIndex (0,1,4),true,(388303/1000000)⟩⟩, .regular ⟨.polynomial 26,[196, 13, 168],⟨areaIndex (0,3,5),true,(320907/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(320907/1000000)⟩, ⟨areaIndex (0,1,4),true,(388303/1000000)⟩, ⟨areaIndex (2,4,5),true,(349539/500000)⟩,
   ⟨areaIndex (2,3,5),true,(734083/1000000)⟩, ⟨areaIndex (0,2,4),true,(349539/500000)⟩, ⟨areaIndex (2,3,8),true,(27/125)⟩,
   ⟨areaIndex (3,7,9),true,(34611/250000)⟩, ⟨areaIndex (2,4,7),true,(132121/1000000)⟩, ⟨areaIndex (2,3,7),true,(149179/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(50063/500000)⟩, ⟨areaIndex (0,1,8),true,(202303/1000000)⟩, ⟨areaIndex (0,1,7),true,(123409/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 43,[9, 33, 7],⟨areaIndex (1,2,4),true,(367607/1000000)⟩⟩, .regular ⟨.polynomial 27,[10, 20, 175],⟨areaIndex (1,2,8),true,(300827/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[187, 184, 8],⟨areaIndex (1,3,9),true,(81111/250000)⟩⟩, .regular ⟨.polynomial 29,[124, 11, 179],⟨areaIndex (3,5,7),false,(664821/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[173, 20, 167],⟨areaIndex (3,5,9),true,(82829/250000)⟩⟩, .regular ⟨.polynomial 44,[9, 181, 43, 12, 150],⟨areaIndex (0,2,7),true,(99703/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[29, 180, 4, 182, 28],⟨areaIndex (1,2,7),true,(50449/500000)⟩⟩, .regular ⟨.polynomial 32,[10, 181, 12, 183, 29],⟨areaIndex (2,3,7),true,(149789/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 182, 39, 184, 30],⟨areaIndex (2,4,7),true,(66103/500000)⟩⟩, .regular ⟨.polynomial 46,[10, 190, 208, 8, 165],⟨areaIndex (1,3,4),true,(337/2000)⟩⟩,
   .regular ⟨.polynomial 33,[216, 13, 10, 33, 159],⟨areaIndex (0,2,5),true,(178937/1000000)⟩⟩, .regular ⟨.polynomial 34,[0, 180, 11, 36, 132],⟨areaIndex (0,5,8),true,(6831/50000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(6831/50000)⟩, ⟨areaIndex (0,2,5),true,(178937/1000000)⟩, ⟨areaIndex (1,3,4),true,(337/2000)⟩,
   ⟨areaIndex (2,4,7),true,(66103/500000)⟩, ⟨areaIndex (2,3,7),true,(149789/1000000)⟩, ⟨areaIndex (1,2,7),true,(50449/500000)⟩,
   ⟨areaIndex (0,2,7),true,(99703/1000000)⟩, ⟨areaIndex (3,5,9),true,(82829/250000)⟩, ⟨areaIndex (3,5,7),false,(664821/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(81111/250000)⟩, ⟨areaIndex (1,2,8),true,(300827/1000000)⟩, ⟨areaIndex (1,2,4),true,(367607/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 5,[14, 181, 37, 184, 133],⟨areaIndex (4,5,8),true,(26489/250000)⟩⟩, .regular ⟨.polynomial 8,[189, 45, 187, 199, 38, 198, 165],⟨areaIndex (5,7,8),true,(29933/200000)⟩⟩,
   .regular ⟨.polynomial 37,[4, 190, 35, 37, 199, 16, 135],⟨areaIndex (1,4,7),true,(13729/100000)⟩⟩, .regular ⟨.polynomial 38,[5, 40, 186, 38, 198, 18, 160],⟨areaIndex (1,3,8),true,(177111/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 185, 34, 19, 190, 188, 12],⟨areaIndex (2,4,8),true,(141069/1000000)⟩⟩, .regular ⟨.polynomial 40,[214, 5, 186],⟨areaIndex (0,3,5),true,(16131/50000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 203, 10],⟨areaIndex (1,2,3),true,(343687/1000000)⟩⟩, .regular ⟨.polynomial 47,[12, 38, 193],⟨areaIndex (1,2,8),true,(301599/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[165, 11, 196],⟨areaIndex (4,5,7),false,(656371/1000000)⟩⟩, .regular ⟨.polynomial 16,[197, 195, 7],⟨areaIndex (2,5,8),true,(67133/200000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 40, 8],⟨areaIndex (4,5,7),true,(354849/1000000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (1,2,5),true,(343687/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(343687/1000000)⟩, ⟨areaIndex (4,5,7),true,(354849/1000000)⟩, ⟨areaIndex (2,5,8),true,(67133/200000)⟩,
   ⟨areaIndex (4,5,7),false,(656371/1000000)⟩, ⟨areaIndex (1,2,8),true,(301599/1000000)⟩, ⟨areaIndex (1,2,3),true,(343687/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(16131/50000)⟩, ⟨areaIndex (2,4,8),true,(141069/1000000)⟩, ⟨areaIndex (1,3,8),true,(177111/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(13729/100000)⟩, ⟨areaIndex (5,7,8),true,(29933/200000)⟩, ⟨areaIndex (4,5,8),true,(26489/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[184, 207, 219, 34, 13, 0, 169],⟨areaIndex (2,5,8),false,(588559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[183, 207, 218, 36, 224, 15, 195],⟨areaIndex (3,4,7),true,(12987/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[181, 199, 219, 20, 8, 29, 21],⟨areaIndex (3,5,7),true,(194091/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[180, 196, 15, 224, 38, 212, 42],⟨areaIndex (1,7,8),true,(21761/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[180, 20, 213, 21, 211, 11, 199],⟨areaIndex (4,7,8),true,(99441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[177, 16, 42, 212, 214, 3, 2],⟨areaIndex (3,7,8),true,(67491/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[178, 17, 43, 213, 27, 200, 25],⟨areaIndex (3,8,9),true,(145957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[152, 4, 207, 23, 7, 217],⟨areaIndex (1,5,7),true,(209543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[153, 201, 10, 37, 21, 14],⟨areaIndex (0,5,8),true,(137743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[154, 202, 11, 38, 9, 219],⟨areaIndex (1,5,8),true,(65161/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[155, 203, 12, 39, 36, 206],⟨areaIndex (4,5,8),true,(53049/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[180, 12, 211, 26, 243, 36, 241],⟨areaIndex (0,1,7),true,(15519/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(15519/125000)⟩, ⟨areaIndex (4,5,8),true,(53049/500000)⟩, ⟨areaIndex (1,5,8),true,(65161/250000)⟩,
   ⟨areaIndex (0,5,8),true,(137743/1000000)⟩, ⟨areaIndex (1,5,7),true,(209543/1000000)⟩, ⟨areaIndex (3,8,9),true,(145957/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(67491/500000)⟩, ⟨areaIndex (4,7,8),true,(99441/1000000)⟩, ⟨areaIndex (1,7,8),true,(21761/200000)⟩,
   ⟨areaIndex (3,5,7),true,(194091/500000)⟩, ⟨areaIndex (3,4,7),true,(12987/100000)⟩, ⟨areaIndex (2,5,8),false,(588559/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[181, 1, 14, 19, 244, 37, 242],⟨areaIndex (0,1,8),true,(102719/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[12, 23, 211, 213, 13, 17],⟨areaIndex (1,2,7),true,(101963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[13, 24, 212, 214, 41, 43],⟨areaIndex (2,3,7),true,(1201/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[14, 25, 213, 215, 41, 22],⟨areaIndex (2,4,7),true,(66377/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[15, 26, 214, 216, 219, 35, 9],⟨areaIndex (3,7,9),true,(8689/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[20, 27, 12, 6, 222, 44, 2],⟨areaIndex (2,3,8),true,(10841/50000)⟩⟩,
   .regular ⟨.polynomial 42,[216, 13],⟨areaIndex (0,2,4),true,(699291/1000000)⟩⟩, .regular ⟨.polynomial 23,[217, 13],⟨areaIndex (2,3,5),true,(45927/62500)⟩⟩,
   .regular ⟨.polynomial 24,[218, 15],⟨areaIndex (2,4,5),true,(699291/1000000)⟩⟩, .regular ⟨.polynomial 25,[8, 240, 228],⟨areaIndex (0,1,4),true,(195719/500000)⟩⟩,
   .regular ⟨.polynomial 26,[243, 13, 215],⟨areaIndex (0,3,5),true,(323743/1000000)⟩⟩, .regular ⟨.polynomial 43,[9, 32, 7],⟨areaIndex (1,2,4),true,(372007/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(372007/1000000)⟩, ⟨areaIndex (0,3,5),true,(323743/1000000)⟩, ⟨areaIndex (0,1,4),true,(195719/500000)⟩,
   ⟨areaIndex (2,4,5),true,(699291/1000000)⟩, ⟨areaIndex (2,3,5),true,(45927/62500)⟩, ⟨areaIndex (0,2,4),true,(699291/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(10841/50000)⟩, ⟨areaIndex (3,7,9),true,(8689/62500)⟩, ⟨areaIndex (2,4,7),true,(66377/500000)⟩,
   ⟨areaIndex (2,3,7),true,(1201/8000)⟩, ⟨areaIndex (1,2,7),true,(101963/1000000)⟩, ⟨areaIndex (0,1,8),true,(102719/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 27,[10, 20, 222],⟨areaIndex (1,2,8),true,(37971/125000)⟩⟩, .regular ⟨.polynomial 28,[234, 231, 8],⟨areaIndex (1,3,9),true,(10157/31250)⟩⟩,
   .regular ⟨.polynomial 29,[171, 11, 226],⟨areaIndex (3,5,7),false,(5311/8000)⟩⟩, .regular ⟨.polynomial 31,[220, 20, 214],⟨areaIndex (3,5,9),true,(331957/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 228, 41, 12, 197],⟨areaIndex (0,2,7),true,(20143/200000)⟩⟩, .regular ⟨.polynomial 45,[29, 227, 4, 229, 28],⟨areaIndex (1,2,7),true,(51153/500000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 228, 12, 230, 29],⟨areaIndex (2,3,7),true,(150373/1000000)⟩⟩, .regular ⟨.polynomial 2,[10, 229, 38, 231, 30],⟨areaIndex (2,4,7),true,(132787/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[10, 237, 255, 8, 212],⟨areaIndex (1,3,4),true,(85157/500000)⟩⟩, .regular ⟨.polynomial 33,[263, 13, 10, 33, 206],⟨areaIndex (0,2,5),true,(181463/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[0, 227, 11, 36, 179],⟨areaIndex (0,5,8),true,(69209/500000)⟩⟩, .regular ⟨.polynomial 5,[14, 228, 37, 231, 180],⟨areaIndex (4,5,8),true,(2653/25000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(2653/25000)⟩, ⟨areaIndex (0,5,8),true,(69209/500000)⟩, ⟨areaIndex (0,2,5),true,(181463/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(85157/500000)⟩, ⟨areaIndex (2,4,7),true,(132787/1000000)⟩, ⟨areaIndex (2,3,7),true,(150373/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(51153/500000)⟩, ⟨areaIndex (0,2,7),true,(20143/200000)⟩, ⟨areaIndex (3,5,9),true,(331957/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(5311/8000)⟩, ⟨areaIndex (1,3,9),true,(10157/31250)⟩, ⟨areaIndex (1,2,8),true,(37971/125000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 8,[236, 44, 234, 246, 38, 245, 212],⟨areaIndex (5,7,8),true,(150333/1000000)⟩⟩, .regular ⟨.polynomial 37,[4, 237, 35, 37, 246, 16, 182],⟨areaIndex (1,4,7),true,(17297/125000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 40, 233, 38, 245, 18, 207],⟨areaIndex (1,3,8),true,(178623/1000000)⟩⟩, .regular ⟨.polynomial 39,[7, 232, 34, 19, 237, 235, 12],⟨areaIndex (2,4,8),true,(141699/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[261, 5, 233],⟨areaIndex (0,3,5),true,(162209/500000)⟩⟩, .regular ⟨.polynomial 14,[11, 250, 10],⟨areaIndex (1,2,3),true,(345679/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[12, 38, 240],⟨areaIndex (1,2,8),true,(304111/1000000)⟩⟩, .regular ⟨.polynomial 41,[212, 11, 243],⟨areaIndex (4,5,7),false,(65579/100000)⟩⟩,
   .regular ⟨.polynomial 16,[244, 242, 7],⟨areaIndex (2,5,8),true,(336333/1000000)⟩⟩, .regular ⟨.polynomial 17,[9, 40, 8],⟨areaIndex (4,5,7),true,(177947/500000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (1,2,5),true,(345679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[231, 254, 266, 34, 13, 0, 216],⟨areaIndex (2,5,8),false,(29399/50000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(29399/50000)⟩, ⟨areaIndex (1,2,5),true,(345679/1000000)⟩, ⟨areaIndex (4,5,7),true,(177947/500000)⟩,
   ⟨areaIndex (2,5,8),true,(336333/1000000)⟩, ⟨areaIndex (4,5,7),false,(65579/100000)⟩, ⟨areaIndex (1,2,8),true,(304111/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(345679/1000000)⟩, ⟨areaIndex (0,3,5),true,(162209/500000)⟩, ⟨areaIndex (2,4,8),true,(141699/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(178623/1000000)⟩, ⟨areaIndex (1,4,7),true,(17297/125000)⟩, ⟨areaIndex (5,7,8),true,(150333/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[230, 254, 265, 36, 271, 15, 242],⟨areaIndex (3,4,7),true,(1041/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[228, 246, 266, 20, 8, 29, 21],⟨areaIndex (3,5,7),true,(97409/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[227, 243, 15, 271, 38, 259, 42],⟨areaIndex (1,7,8),true,(54631/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[227, 20, 260, 21, 258, 11, 246],⟨areaIndex (4,7,8),true,(3981/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[224, 16, 42, 259, 261, 3, 2],⟨areaIndex (3,7,8),true,(135269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[225, 17, 43, 260, 27, 247, 25],⟨areaIndex (3,8,9),true,(73069/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[199, 4, 254, 23, 7, 264],⟨areaIndex (1,5,7),true,(4219/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[200, 248, 10, 37, 21, 14],⟨areaIndex (0,5,8),true,(69453/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[201, 249, 11, 38, 9, 266],⟨areaIndex (1,5,8),true,(261297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[202, 250, 12, 39, 36, 253],⟨areaIndex (4,5,8),true,(26547/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[227, 12, 258, 26, 290, 36, 288],⟨areaIndex (0,1,7),true,(124483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[228, 1, 14, 19, 291, 37, 289],⟨areaIndex (0,1,8),true,(206857/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(206857/1000000)⟩, ⟨areaIndex (0,1,7),true,(124483/1000000)⟩, ⟨areaIndex (4,5,8),true,(26547/250000)⟩,
   ⟨areaIndex (1,5,8),true,(261297/1000000)⟩, ⟨areaIndex (0,5,8),true,(69453/500000)⟩, ⟨areaIndex (1,5,7),true,(4219/20000)⟩,
   ⟨areaIndex (3,8,9),true,(73069/500000)⟩, ⟨areaIndex (3,7,8),true,(135269/1000000)⟩, ⟨areaIndex (4,7,8),true,(3981/40000)⟩,
   ⟨areaIndex (1,7,8),true,(54631/500000)⟩, ⟨areaIndex (3,5,7),true,(97409/250000)⟩, ⟨areaIndex (3,4,7),true,(1041/8000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[12, 23, 258, 260, 13, 17],⟨areaIndex (1,2,7),true,(12847/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[13, 24, 259, 261, 41, 43],⟨areaIndex (2,3,7),true,(150521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[14, 25, 260, 262, 41, 22],⟨areaIndex (2,4,7),true,(66509/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[15, 26, 261, 263, 266, 35, 9],⟨areaIndex (3,7,9),true,(87/625)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[20, 27, 12, 6, 269, 44, 2],⟨areaIndex (2,3,8),true,(13573/62500)⟩⟩, .regular ⟨.polynomial 42,[263, 13],⟨areaIndex (0,2,4),true,(1119/1600)⟩⟩,
   .regular ⟨.polynomial 23,[264, 13],⟨areaIndex (2,3,5),true,(735119/1000000)⟩⟩, .regular ⟨.polynomial 24,[265, 15],⟨areaIndex (2,4,5),true,(1119/1600)⟩⟩,
   .regular ⟨.polynomial 25,[8, 287, 275],⟨areaIndex (0,1,4),true,(392857/1000000)⟩⟩, .regular ⟨.polynomial 26,[290, 13, 262],⟨areaIndex (0,3,5),true,(162453/500000)⟩⟩,
   .regular ⟨.polynomial 43,[9, 32, 7],⟨areaIndex (1,2,4),true,(37417/100000)⟩⟩, .regular ⟨.polynomial 27,[10, 20, 269],⟨areaIndex (1,2,8),true,(152519/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(152519/500000)⟩, ⟨areaIndex (1,2,4),true,(37417/100000)⟩, ⟨areaIndex (0,3,5),true,(162453/500000)⟩,
   ⟨areaIndex (0,1,4),true,(392857/1000000)⟩, ⟨areaIndex (2,4,5),true,(1119/1600)⟩, ⟨areaIndex (2,3,5),true,(735119/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(1119/1600)⟩, ⟨areaIndex (2,3,8),true,(13573/62500)⟩, ⟨areaIndex (3,7,9),true,(87/625)⟩,
   ⟨areaIndex (2,4,7),true,(66509/500000)⟩, ⟨areaIndex (2,3,7),true,(150521/1000000)⟩, ⟨areaIndex (1,2,7),true,(12847/125000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 28,[281, 278, 8],⟨areaIndex (1,3,9),true,(813/2500)⟩⟩, .regular ⟨.polynomial 29,[218, 11, 273],⟨areaIndex (3,5,7),false,(663479/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[267, 20, 261],⟨areaIndex (3,5,9),true,(166069/500000)⟩⟩, .regular ⟨.polynomial 44,[9, 275, 41, 12, 244],⟨areaIndex (0,2,7),true,(101159/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[29, 274, 4, 276, 28],⟨areaIndex (1,2,7),true,(102923/1000000)⟩⟩, .regular ⟨.polynomial 32,[10, 275, 12, 277, 29],⟨areaIndex (2,3,7),true,(150621/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 276, 38, 278, 30],⟨areaIndex (2,4,7),true,(133031/1000000)⟩⟩, .regular ⟨.polynomial 46,[10, 284, 302, 8, 259],⟨areaIndex (1,3,4),true,(171189/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[310, 13, 10, 33, 253],⟨areaIndex (0,2,5),true,(45637/250000)⟩⟩, .regular ⟨.polynomial 34,[0, 274, 11, 36, 226],⟨areaIndex (0,5,8),true,(139199/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[14, 275, 37, 278, 227],⟨areaIndex (4,5,8),true,(106197/1000000)⟩⟩, .regular ⟨.polynomial 8,[283, 44, 281, 293, 38, 292, 259],⟨areaIndex (5,7,8),true,(241/1600)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(241/1600)⟩, ⟨areaIndex (4,5,8),true,(106197/1000000)⟩, ⟨areaIndex (0,5,8),true,(139199/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(45637/250000)⟩, ⟨areaIndex (1,3,4),true,(171189/1000000)⟩, ⟨areaIndex (2,4,7),true,(133031/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(150621/1000000)⟩, ⟨areaIndex (1,2,7),true,(102923/1000000)⟩, ⟨areaIndex (0,2,7),true,(101159/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(166069/500000)⟩, ⟨areaIndex (3,5,7),false,(663479/1000000)⟩, ⟨areaIndex (1,3,9),true,(813/2500)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 37,[4, 284, 35, 37, 293, 16, 229],⟨areaIndex (1,4,7),true,(138857/1000000)⟩⟩, .regular ⟨.polynomial 38,[5, 40, 280, 38, 292, 18, 254],⟨areaIndex (1,3,8),true,(179327/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 279, 34, 19, 284, 282, 12],⟨areaIndex (2,4,8),true,(70977/500000)⟩⟩, .regular ⟨.polynomial 40,[308, 5, 280],⟨areaIndex (0,3,5),true,(325199/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 297, 10],⟨areaIndex (1,2,3),true,(21659/62500)⟩⟩, .regular ⟨.polynomial 47,[12, 38, 287],⟨areaIndex (1,2,8),true,(61037/200000)⟩⟩,
   .regular ⟨.polynomial 41,[259, 11, 290],⟨areaIndex (4,5,7),false,(327773/500000)⟩⟩, .regular ⟨.polynomial 16,[291, 289, 7],⟨areaIndex (2,5,8),true,(2693/8000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 40, 8],⟨areaIndex (4,5,7),true,(356347/1000000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (1,2,5),true,(21659/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[278, 301, 313, 34, 13, 0, 263],⟨areaIndex (2,5,8),false,(58773/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[277, 301, 312, 36, 318, 15, 289],⟨areaIndex (3,4,7),true,(130249/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(130249/1000000)⟩, ⟨areaIndex (2,5,8),false,(58773/100000)⟩, ⟨areaIndex (1,2,5),true,(21659/62500)⟩,
   ⟨areaIndex (4,5,7),true,(356347/1000000)⟩, ⟨areaIndex (2,5,8),true,(2693/8000)⟩, ⟨areaIndex (4,5,7),false,(327773/500000)⟩,
   ⟨areaIndex (1,2,8),true,(61037/200000)⟩, ⟨areaIndex (1,2,3),true,(21659/62500)⟩, ⟨areaIndex (0,3,5),true,(325199/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(70977/500000)⟩, ⟨areaIndex (1,3,8),true,(179327/1000000)⟩, ⟨areaIndex (1,4,7),true,(138857/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[275, 293, 313, 20, 8, 29, 21],⟨areaIndex (3,5,7),true,(97561/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[274, 290, 15, 318, 38, 306, 42],⟨areaIndex (1,7,8),true,(109453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[274, 20, 307, 21, 305, 11, 293],⟨areaIndex (4,7,8),true,(2489/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[271, 16, 42, 306, 308, 3, 2],⟨areaIndex (3,7,8),true,(135397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[272, 17, 43, 307, 27, 294, 25],⟨areaIndex (3,8,9),true,(73099/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[246, 4, 301, 23, 7, 311],⟨areaIndex (1,5,7),true,(105777/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[247, 295, 10, 37, 21, 14],⟨areaIndex (0,5,8),true,(34853/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[248, 296, 11, 38, 9, 313],⟨areaIndex (1,5,8),true,(130791/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[249, 297, 12, 39, 36, 300],⟨areaIndex (4,5,8),true,(106227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[274, 12, 305, 26, 337, 36, 335],⟨areaIndex (0,1,7),true,(15579/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[275, 1, 14, 19, 338, 37, 336],⟨areaIndex (0,1,8),true,(103749/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[12, 23, 305, 307, 13, 17],⟨areaIndex (1,2,7),true,(51563/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(51563/500000)⟩, ⟨areaIndex (0,1,8),true,(103749/500000)⟩, ⟨areaIndex (0,1,7),true,(15579/125000)⟩,
   ⟨areaIndex (4,5,8),true,(106227/1000000)⟩, ⟨areaIndex (1,5,8),true,(130791/500000)⟩, ⟨areaIndex (0,5,8),true,(34853/250000)⟩,
   ⟨areaIndex (1,5,7),true,(105777/500000)⟩, ⟨areaIndex (3,8,9),true,(73099/500000)⟩, ⟨areaIndex (3,7,8),true,(135397/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(2489/25000)⟩, ⟨areaIndex (1,7,8),true,(109453/1000000)⟩, ⟨areaIndex (3,5,7),true,(97561/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[13, 24, 306, 308, 41, 43],⟨areaIndex (2,3,7),true,(75343/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[14, 25, 307, 309, 41, 22],⟨areaIndex (2,4,7),true,(16641/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[15, 26, 308, 310, 313, 35, 9],⟨areaIndex (3,7,9),true,(69629/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[20, 27, 12, 6, 316, 44, 2],⟨areaIndex (2,3,8),true,(21731/100000)⟩⟩,
   .regular ⟨.polynomial 42,[310, 13],⟨areaIndex (0,2,4),true,(69941/100000)⟩⟩, .regular ⟨.polynomial 23,[311, 13],⟨areaIndex (2,3,5),true,(735247/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[312, 15],⟨areaIndex (2,4,5),true,(69941/100000)⟩⟩, .regular ⟨.polynomial 25,[8, 334, 322],⟨areaIndex (0,1,4),true,(196749/500000)⟩⟩,
   .regular ⟨.polynomial 26,[337, 13, 309],⟨areaIndex (0,3,5),true,(81353/250000)⟩⟩, .regular ⟨.polynomial 43,[9, 32, 7],⟨areaIndex (1,2,4),true,(375111/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 20, 316],⟨areaIndex (1,2,8),true,(305579/1000000)⟩⟩, .regular ⟨.polynomial 28,[328, 325, 8],⟨areaIndex (1,3,9),true,(162629/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(162629/500000)⟩, ⟨areaIndex (1,2,8),true,(305579/1000000)⟩, ⟨areaIndex (1,2,4),true,(375111/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(81353/250000)⟩, ⟨areaIndex (0,1,4),true,(196749/500000)⟩, ⟨areaIndex (2,4,5),true,(69941/100000)⟩,
   ⟨areaIndex (2,3,5),true,(735247/1000000)⟩, ⟨areaIndex (0,2,4),true,(69941/100000)⟩, ⟨areaIndex (2,3,8),true,(21731/100000)⟩,
   ⟨areaIndex (3,7,9),true,(69629/500000)⟩, ⟨areaIndex (2,4,7),true,(16641/125000)⟩, ⟨areaIndex (2,3,7),true,(75343/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 29,[265, 11, 320],⟨areaIndex (3,5,7),false,(331657/500000)⟩⟩, .regular ⟨.polynomial 31,[314, 20, 308],⟨areaIndex (3,5,9),true,(166099/500000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 322, 41, 12, 291],⟨areaIndex (0,2,7),true,(101349/1000000)⟩⟩, .regular ⟨.polynomial 45,[29, 321, 4, 323, 28],⟨areaIndex (1,2,7),true,(103189/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 322, 12, 324, 29],⟨areaIndex (2,3,7),true,(18841/125000)⟩⟩, .regular ⟨.polynomial 2,[10, 323, 38, 325, 30],⟨areaIndex (2,4,7),true,(66567/500000)⟩⟩,
   .regular ⟨.polynomial 46,[10, 331, 349, 8, 306],⟨areaIndex (1,3,4),true,(171573/1000000)⟩⟩, .regular ⟨.polynomial 33,[357, 13, 10, 33, 300],⟨areaIndex (0,2,5),true,(183021/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[0, 321, 11, 36, 273],⟨areaIndex (0,5,8),true,(139539/1000000)⟩⟩, .regular ⟨.polynomial 5,[14, 322, 37, 325, 274],⟨areaIndex (4,5,8),true,(10623/100000)⟩⟩,
   .regular ⟨.polynomial 8,[330, 44, 328, 340, 38, 339, 306],⟨areaIndex (5,7,8),true,(75379/500000)⟩⟩, .regular ⟨.polynomial 37,[4, 331, 35, 37, 340, 16, 276],⟨areaIndex (1,4,7),true,(2173/15625)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(2173/15625)⟩, ⟨areaIndex (5,7,8),true,(75379/500000)⟩, ⟨areaIndex (4,5,8),true,(10623/100000)⟩,
   ⟨areaIndex (0,5,8),true,(139539/1000000)⟩, ⟨areaIndex (0,2,5),true,(183021/1000000)⟩, ⟨areaIndex (1,3,4),true,(171573/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(66567/500000)⟩, ⟨areaIndex (2,3,7),true,(18841/125000)⟩, ⟨areaIndex (1,2,7),true,(103189/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(101349/1000000)⟩, ⟨areaIndex (3,5,9),true,(166099/500000)⟩, ⟨areaIndex (3,5,7),false,(331657/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 38,[5, 40, 327, 38, 339, 18, 301],⟨areaIndex (1,3,8),true,(35927/200000)⟩⟩, .regular ⟨.polynomial 39,[7, 326, 34, 19, 331, 329, 12],⟨areaIndex (2,4,8),true,(142061/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[355, 5, 327],⟨areaIndex (0,3,5),true,(325539/1000000)⟩⟩, .regular ⟨.polynomial 14,[11, 344, 10],⟨areaIndex (1,2,3),true,(346917/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[12, 38, 334],⟨areaIndex (1,2,8),true,(152821/500000)⟩⟩, .regular ⟨.polynomial 41,[306, 11, 337],⟨areaIndex (4,5,7),false,(655443/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[338, 336, 7],⟨areaIndex (2,5,8),true,(168379/500000)⟩⟩, .regular ⟨.polynomial 17,[9, 40, 8],⟨areaIndex (4,5,7),true,(89137/250000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (1,2,5),true,(346917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[325, 348, 360, 34, 13, 0, 310],⟨areaIndex (2,5,8),false,(293811/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[324, 348, 359, 36, 365, 15, 336],⟨areaIndex (3,4,7),true,(130303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[322, 340, 360, 20, 8, 29, 21],⟨areaIndex (3,5,7),true,(78101/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(78101/200000)⟩, ⟨areaIndex (3,4,7),true,(130303/1000000)⟩, ⟨areaIndex (2,5,8),false,(293811/500000)⟩,
   ⟨areaIndex (1,2,5),true,(346917/1000000)⟩, ⟨areaIndex (4,5,7),true,(89137/250000)⟩, ⟨areaIndex (2,5,8),true,(168379/500000)⟩,
   ⟨areaIndex (4,5,7),false,(655443/1000000)⟩, ⟨areaIndex (1,2,8),true,(152821/500000)⟩, ⟨areaIndex (1,2,3),true,(346917/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(325539/1000000)⟩, ⟨areaIndex (2,4,8),true,(142061/1000000)⟩, ⟨areaIndex (1,3,8),true,(35927/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[321, 337, 15, 365, 38, 353, 42],⟨areaIndex (1,7,8),true,(3423/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[321, 20, 354, 21, 352, 11, 340],⟨areaIndex (4,7,8),true,(49787/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[318, 16, 42, 353, 355, 3, 2],⟨areaIndex (3,7,8),true,(135453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[319, 17, 43, 354, 27, 341, 25],⟨areaIndex (3,8,9),true,(7311/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[293, 4, 348, 23, 7, 358],⟨areaIndex (1,5,7),true,(105907/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[294, 342, 10, 37, 21, 14],⟨areaIndex (0,5,8),true,(69817/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[295, 343, 11, 38, 9, 360],⟨areaIndex (1,5,8),true,(261709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[296, 344, 12, 39, 36, 347],⟨areaIndex (4,5,8),true,(26561/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[321, 12, 352, 26, 384, 36, 382],⟨areaIndex (0,1,7),true,(1247/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[322, 1, 14, 19, 385, 37, 383],⟨areaIndex (0,1,8),true,(51947/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[12, 23, 352, 354, 13, 17],⟨areaIndex (1,2,7),true,(103277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[13, 24, 353, 355, 41, 43],⟨areaIndex (2,3,7),true,(37689/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(37689/250000)⟩, ⟨areaIndex (1,2,7),true,(103277/1000000)⟩, ⟨areaIndex (0,1,8),true,(51947/250000)⟩,
   ⟨areaIndex (0,1,7),true,(1247/10000)⟩, ⟨areaIndex (4,5,8),true,(26561/250000)⟩, ⟨areaIndex (1,5,8),true,(261709/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(69817/500000)⟩, ⟨areaIndex (1,5,7),true,(105907/500000)⟩, ⟨areaIndex (3,8,9),true,(7311/50000)⟩,
   ⟨areaIndex (3,7,8),true,(135453/1000000)⟩, ⟨areaIndex (4,7,8),true,(49787/500000)⟩, ⟨areaIndex (1,7,8),true,(3423/31250)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[14, 25, 354, 356, 41, 22],⟨areaIndex (2,4,7),true,(5327/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[15, 26, 355, 357, 360, 35, 9],⟨areaIndex (3,7,9),true,(139279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[20, 27, 12, 6, 363, 44, 2],⟨areaIndex (2,3,8),true,(217371/1000000)⟩⟩, .regular ⟨.polynomial 42,[357, 13],⟨areaIndex (0,2,4),true,(21857/31250)⟩⟩,
   .regular ⟨.polynomial 23,[358, 13],⟨areaIndex (2,3,5),true,(735303/1000000)⟩⟩, .regular ⟨.polynomial 24,[359, 15],⟨areaIndex (2,4,5),true,(21857/31250)⟩⟩,
   .regular ⟨.polynomial 25,[8, 381, 369],⟨areaIndex (0,1,4),true,(98447/250000)⟩⟩, .regular ⟨.polynomial 26,[384, 13, 356],⟨areaIndex (0,3,5),true,(162817/500000)⟩⟩,
   .regular ⟨.polynomial 43,[9, 32, 7],⟨areaIndex (1,2,4),true,(93881/250000)⟩⟩, .regular ⟨.polynomial 27,[10, 20, 363],⟨areaIndex (1,2,8),true,(305813/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[375, 372, 8],⟨areaIndex (1,3,9),true,(325279/1000000)⟩⟩, .regular ⟨.polynomial 29,[312, 11, 367],⟨areaIndex (3,5,7),false,(165811/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(165811/250000)⟩, ⟨areaIndex (1,3,9),true,(325279/1000000)⟩, ⟨areaIndex (1,2,8),true,(305813/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(93881/250000)⟩, ⟨areaIndex (0,3,5),true,(162817/500000)⟩, ⟨areaIndex (0,1,4),true,(98447/250000)⟩,
   ⟨areaIndex (2,4,5),true,(21857/31250)⟩, ⟨areaIndex (2,3,5),true,(735303/1000000)⟩, ⟨areaIndex (0,2,4),true,(21857/31250)⟩,
   ⟨areaIndex (2,3,8),true,(217371/1000000)⟩, ⟨areaIndex (3,7,9),true,(139279/1000000)⟩, ⟨areaIndex (2,4,7),true,(5327/40000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 31,[361, 20, 355],⟨areaIndex (3,5,9),true,(16611/50000)⟩⟩, .regular ⟨.polynomial 44,[9, 369, 41, 12, 338],⟨areaIndex (0,2,7),true,(12679/125000)⟩⟩,
   .regular ⟨.polynomial 45,[29, 368, 4, 370, 28],⟨areaIndex (1,2,7),true,(12913/125000)⟩⟩, .regular ⟨.polynomial 32,[10, 369, 12, 371, 29],⟨areaIndex (2,3,7),true,(75387/500000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 370, 38, 372, 30],⟨areaIndex (2,4,7),true,(133177/1000000)⟩⟩, .regular ⟨.polynomial 46,[10, 378, 396, 8, 353],⟨areaIndex (1,3,4),true,(171743/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[404, 13, 10, 33, 347],⟨areaIndex (0,2,5),true,(183227/1000000)⟩⟩, .regular ⟨.polynomial 34,[0, 368, 11, 36, 320],⟨areaIndex (0,5,8),true,(139691/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[14, 369, 37, 372, 321],⟨areaIndex (4,5,8),true,(21249/200000)⟩⟩, .regular ⟨.polynomial 8,[377, 44, 375, 387, 38, 386, 353],⟨areaIndex (5,7,8),true,(150817/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[4, 378, 35, 37, 387, 16, 323],⟨areaIndex (1,4,7),true,(27833/200000)⟩⟩, .regular ⟨.polynomial 38,[5, 40, 374, 38, 386, 18, 348],⟨areaIndex (1,3,8),true,(179771/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(179771/1000000)⟩, ⟨areaIndex (1,4,7),true,(27833/200000)⟩, ⟨areaIndex (5,7,8),true,(150817/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(21249/200000)⟩, ⟨areaIndex (0,5,8),true,(139691/1000000)⟩, ⟨areaIndex (0,2,5),true,(183227/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(171743/1000000)⟩, ⟨areaIndex (2,4,7),true,(133177/1000000)⟩, ⟨areaIndex (2,3,7),true,(75387/500000)⟩,
   ⟨areaIndex (1,2,7),true,(12913/125000)⟩, ⟨areaIndex (0,2,7),true,(12679/125000)⟩, ⟨areaIndex (3,5,9),true,(16611/50000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 39,[7, 373, 34, 19, 378, 376, 12],⟨areaIndex (2,4,8),true,(71053/500000)⟩⟩, .regular ⟨.polynomial 40,[402, 5, 374],⟨areaIndex (0,3,5),true,(325691/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 391, 10],⟨areaIndex (1,2,3),true,(173539/500000)⟩⟩, .regular ⟨.polynomial 47,[12, 38, 381],⟨areaIndex (1,2,8),true,(3823/12500)⟩⟩,
   .regular ⟨.polynomial 41,[353, 11, 384],⟨areaIndex (4,5,7),false,(3277/5000)⟩⟩, .regular ⟨.polynomial 16,[385, 383, 7],⟨areaIndex (2,5,8),true,(336817/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 40, 8],⟨areaIndex (4,5,7),true,(89159/250000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (1,2,5),true,(173539/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[372, 395, 407, 34, 13, 0, 357],⟨areaIndex (2,5,8),false,(23503/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[371, 395, 406, 36, 412, 15, 383],⟨areaIndex (3,4,7),true,(130327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[369, 387, 407, 20, 8, 29, 21],⟨areaIndex (3,5,7),true,(390621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[368, 384, 15, 412, 38, 400, 42],⟨areaIndex (1,7,8),true,(27393/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(27393/250000)⟩, ⟨areaIndex (3,5,7),true,(390621/1000000)⟩, ⟨areaIndex (3,4,7),true,(130327/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(23503/40000)⟩, ⟨areaIndex (1,2,5),true,(173539/500000)⟩, ⟨areaIndex (4,5,7),true,(89159/250000)⟩,
   ⟨areaIndex (2,5,8),true,(336817/1000000)⟩, ⟨areaIndex (4,5,7),false,(3277/5000)⟩, ⟨areaIndex (1,2,8),true,(3823/12500)⟩,
   ⟨areaIndex (1,2,3),true,(173539/500000)⟩, ⟨areaIndex (0,3,5),true,(325691/1000000)⟩, ⟨areaIndex (2,4,8),true,(71053/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[368, 20, 401, 21, 399, 11, 387],⟨areaIndex (4,7,8),true,(4979/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[365, 16, 42, 400, 402, 3, 2],⟨areaIndex (3,7,8),true,(135477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[366, 17, 43, 401, 27, 388, 25],⟨areaIndex (3,8,9),true,(146229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[340, 4, 395, 23, 7, 405],⟨areaIndex (1,5,7),true,(26491/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[341, 389, 10, 37, 21, 14],⟨areaIndex (0,5,8),true,(139733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[342, 390, 11, 38, 9, 407],⟨areaIndex (1,5,8),true,(52353/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[343, 391, 12, 39, 36, 394],⟨areaIndex (4,5,8),true,(106251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[368, 12, 399, 26, 431, 36, 429],⟨areaIndex (0,1,7),true,(12473/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[369, 1, 14, 19, 432, 37, 430],⟨areaIndex (0,1,8),true,(207919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[12, 23, 399, 401, 13, 17],⟨areaIndex (1,2,7),true,(51671/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[13, 24, 400, 402, 41, 43],⟨areaIndex (2,3,7),true,(150787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[14, 25, 401, 403, 41, 22],⟨areaIndex (2,4,7),true,(26639/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(26639/200000)⟩, ⟨areaIndex (2,3,7),true,(150787/1000000)⟩, ⟨areaIndex (1,2,7),true,(51671/500000)⟩,
   ⟨areaIndex (0,1,8),true,(207919/1000000)⟩, ⟨areaIndex (0,1,7),true,(12473/100000)⟩, ⟨areaIndex (4,5,8),true,(106251/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(52353/200000)⟩, ⟨areaIndex (0,5,8),true,(139733/1000000)⟩, ⟨areaIndex (1,5,7),true,(26491/125000)⟩,
   ⟨areaIndex (3,8,9),true,(146229/1000000)⟩, ⟨areaIndex (3,7,8),true,(135477/1000000)⟩, ⟨areaIndex (4,7,8),true,(4979/50000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[15, 26, 402, 404, 407, 35, 9],⟨areaIndex (3,7,9),true,(17411/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[20, 27, 12, 6, 410, 44, 2],⟨areaIndex (2,3,8),true,(217397/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[404, 13],⟨areaIndex (0,2,4),true,(69943/100000)⟩⟩, .regular ⟨.polynomial 23,[405, 13],⟨areaIndex (2,3,5),true,(735327/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[406, 15],⟨areaIndex (2,4,5),true,(69943/100000)⟩⟩, .regular ⟨.polynomial 25,[8, 428, 416],⟨areaIndex (0,1,4),true,(393919/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[431, 13, 403],⟨areaIndex (0,3,5),true,(325733/1000000)⟩⟩, .regular ⟨.polynomial 43,[9, 32, 7],⟨areaIndex (1,2,4),true,(187851/500000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 20, 410],⟨areaIndex (1,2,8),true,(152957/500000)⟩⟩, .regular ⟨.polynomial 28,[422, 419, 8],⟨areaIndex (1,3,9),true,(40661/125000)⟩⟩,
   .regular ⟨.polynomial 29,[359, 11, 414],⟨areaIndex (3,5,7),false,(663213/1000000)⟩⟩, .regular ⟨.polynomial 31,[408, 20, 402],⟨areaIndex (3,5,9),true,(332229/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(332229/1000000)⟩, ⟨areaIndex (3,5,7),false,(663213/1000000)⟩, ⟨areaIndex (1,3,9),true,(40661/125000)⟩,
   ⟨areaIndex (1,2,8),true,(152957/500000)⟩, ⟨areaIndex (1,2,4),true,(187851/500000)⟩, ⟨areaIndex (0,3,5),true,(325733/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(393919/1000000)⟩, ⟨areaIndex (2,4,5),true,(69943/100000)⟩, ⟨areaIndex (2,3,5),true,(735327/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(69943/100000)⟩, ⟨areaIndex (2,3,8),true,(217397/1000000)⟩, ⟨areaIndex (3,7,9),true,(17411/125000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 44,[9, 416, 41, 12, 385],⟨areaIndex (0,2,7),true,(25367/250000)⟩⟩, .regular ⟨.polynomial 45,[29, 415, 4, 417, 28],⟨areaIndex (1,2,7),true,(51677/500000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 416, 12, 418, 29],⟨areaIndex (2,3,7),true,(75397/500000)⟩⟩, .regular ⟨.polynomial 2,[10, 417, 38, 419, 30],⟨areaIndex (2,4,7),true,(33299/250000)⟩⟩,
   .regular ⟨.polynomial 46,[10, 425, 443, 8, 400],⟨areaIndex (1,3,4),true,(171817/1000000)⟩⟩, .regular ⟨.polynomial 33,[451, 13, 10, 33, 394],⟨areaIndex (0,2,5),true,(183317/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[0, 415, 11, 36, 367],⟨areaIndex (0,5,8),true,(69879/500000)⟩⟩, .regular ⟨.polynomial 5,[14, 416, 37, 419, 368],⟨areaIndex (4,5,8),true,(26563/250000)⟩⟩,
   .regular ⟨.polynomial 8,[424, 44, 422, 434, 38, 433, 400],⟨areaIndex (5,7,8),true,(150843/1000000)⟩⟩, .regular ⟨.polynomial 37,[4, 425, 35, 37, 434, 16, 370],⟨areaIndex (1,4,7),true,(27841/200000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 40, 421, 38, 433, 18, 395],⟨areaIndex (1,3,8),true,(17983/100000)⟩⟩, .regular ⟨.polynomial 39,[7, 420, 34, 19, 425, 423, 12],⟨areaIndex (2,4,8),true,(71063/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(71063/500000)⟩, ⟨areaIndex (1,3,8),true,(17983/100000)⟩, ⟨areaIndex (1,4,7),true,(27841/200000)⟩,
   ⟨areaIndex (5,7,8),true,(150843/1000000)⟩, ⟨areaIndex (4,5,8),true,(26563/250000)⟩, ⟨areaIndex (0,5,8),true,(69879/500000)⟩,
   ⟨areaIndex (0,2,5),true,(183317/1000000)⟩, ⟨areaIndex (1,3,4),true,(171817/1000000)⟩, ⟨areaIndex (2,4,7),true,(33299/250000)⟩,
   ⟨areaIndex (2,3,7),true,(75397/500000)⟩, ⟨areaIndex (1,2,7),true,(51677/500000)⟩, ⟨areaIndex (0,2,7),true,(25367/250000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 40,[449, 5, 421],⟨areaIndex (0,3,5),true,(162879/500000)⟩⟩, .regular ⟨.polynomial 14,[11, 438, 10],⟨areaIndex (1,2,3),true,(86787/250000)⟩⟩,
   .regular ⟨.polynomial 47,[12, 38, 428],⟨areaIndex (1,2,8),true,(152963/500000)⟩⟩, .regular ⟨.polynomial 41,[400, 11, 431],⟨areaIndex (4,5,7),false,(655381/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[432, 430, 7],⟨areaIndex (2,5,8),true,(336843/1000000)⟩⟩, .regular ⟨.polynomial 17,[9, 40, 8],⟨areaIndex (4,5,7),true,(14267/40000)⟩⟩,
   .regular ⟨.polynomial 48,[25],⟨areaIndex (2,4,9),false,(30057/100000)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (1,2,5),true,(86787/250000)⟩⟩,
   .regular ⟨.polynomial 22,[28],⟨areaIndex (3,4,5),false,(264673/1000000)⟩⟩, .regular ⟨.polynomial 49,[28],⟨areaIndex (2,3,4),false,(30057/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[422, 445, 457, 37, 16, 2, 407],⟨areaIndex (2,5,8),false,(293777/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[421, 445, 456, 39, 462, 18, 433],⟨areaIndex (3,4,7),true,(130337/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(130337/1000000)⟩, ⟨areaIndex (2,5,8),false,(293777/500000)⟩, ⟨areaIndex (2,3,4),false,(30057/100000)⟩,
   ⟨areaIndex (3,4,5),false,(264673/1000000)⟩, ⟨areaIndex (1,2,5),true,(86787/250000)⟩, ⟨areaIndex (2,4,9),false,(30057/100000)⟩,
   ⟨areaIndex (4,5,7),true,(14267/40000)⟩, ⟨areaIndex (2,5,8),true,(336843/1000000)⟩, ⟨areaIndex (4,5,7),false,(655381/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(152963/500000)⟩, ⟨areaIndex (1,2,3),true,(86787/250000)⟩, ⟨areaIndex (0,3,5),true,(162879/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[419, 437, 457, 23, 11, 32, 24],⟨areaIndex (3,5,7),true,(24417/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[418, 434, 18, 462, 41, 450, 45],⟨areaIndex (1,7,8),true,(27397/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[418, 23, 451, 24, 32, 35, 465],⟨areaIndex (0,4,7),true,(360309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[419, 24, 452, 25, 450, 15, 438],⟨areaIndex (4,7,8),true,(99583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[416, 20, 46, 451, 453, 4, 3],⟨areaIndex (3,7,8),true,(2117/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[417, 21, 47, 452, 31, 439, 29],⟨areaIndex (3,8,9),true,(146233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[391, 439, 13, 40, 24, 17],⟨areaIndex (0,5,8),true,(139777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[392, 440, 14, 41, 17, 420],⟨areaIndex (1,3,8),false,(485101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[393, 441, 15, 42, 39, 444],⟨areaIndex (4,5,8),true,(21251/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[418, 15, 449, 29, 481, 39, 479],⟨areaIndex (0,1,7),true,(15593/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[419, 1, 17, 22, 482, 40, 480],⟨areaIndex (0,1,8),true,(103989/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[420, 2, 18, 23, 13, 14],⟨areaIndex (3,4,8),false,(89969/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(89969/500000)⟩, ⟨areaIndex (0,1,8),true,(103989/500000)⟩, ⟨areaIndex (0,1,7),true,(15593/125000)⟩,
   ⟨areaIndex (4,5,8),true,(21251/200000)⟩, ⟨areaIndex (1,3,8),false,(485101/1000000)⟩, ⟨areaIndex (0,5,8),true,(139777/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(146233/1000000)⟩, ⟨areaIndex (3,7,8),true,(2117/15625)⟩, ⟨areaIndex (4,7,8),true,(99583/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(360309/1000000)⟩, ⟨areaIndex (1,7,8),true,(27397/250000)⟩, ⟨areaIndex (3,5,7),true,(24417/62500)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[13, 27, 450, 452, 16, 21],⟨areaIndex (1,2,7),true,(10337/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[14, 28, 451, 453, 45, 47],⟨areaIndex (2,3,7),true,(377/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[15, 29, 452, 454, 45, 26],⟨areaIndex (2,4,7),true,(33301/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[16, 30, 453, 455, 458, 39, 9],⟨areaIndex (3,7,9),true,(139291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[24, 31, 12, 7, 461, 48, 2],⟨areaIndex (2,3,8),true,(3397/15625)⟩⟩, .regular ⟨.polynomial 42,[455, 13],⟨areaIndex (0,2,4),true,(699433/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[456, 13],⟨areaIndex (2,3,5),true,(367669/500000)⟩⟩, .regular ⟨.polynomial 24,[457, 15],⟨areaIndex (2,4,5),true,(699433/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[9, 479, 467],⟨areaIndex (0,1,4),true,(196989/500000)⟩⟩, .regular ⟨.polynomial 50,[11, 478, 467],⟨areaIndex (0,1,9),true,(38843/125000)⟩⟩,
   .regular ⟨.polynomial 26,[483, 15, 455],⟨areaIndex (0,3,5),true,(325777/1000000)⟩⟩, .regular ⟨.polynomial 43,[10, 37, 8],⟨areaIndex (1,2,4),true,(375779/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(375779/1000000)⟩, ⟨areaIndex (0,3,5),true,(325777/1000000)⟩, ⟨areaIndex (0,1,9),true,(38843/125000)⟩,
   ⟨areaIndex (0,1,4),true,(196989/500000)⟩, ⟨areaIndex (2,4,5),true,(699433/1000000)⟩, ⟨areaIndex (2,3,5),true,(367669/500000)⟩,
   ⟨areaIndex (0,2,4),true,(699433/1000000)⟩, ⟨areaIndex (2,3,8),true,(3397/15625)⟩, ⟨areaIndex (3,7,9),true,(139291/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(33301/250000)⟩, ⟨areaIndex (2,3,7),true,(377/2500)⟩, ⟨areaIndex (1,2,7),true,(10337/100000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 27,[11, 22, 462],⟨areaIndex (1,2,8),true,(152979/500000)⟩⟩, .regular ⟨.polynomial 28,[474, 471, 9],⟨areaIndex (1,3,9),true,(325291/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[411, 12, 466],⟨areaIndex (3,5,7),false,(829/1250)⟩⟩, .regular ⟨.polynomial 51,[436, 12, 467],⟨areaIndex (4,5,7),false,(655373/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[461, 22, 455],⟨areaIndex (3,5,9),true,(332233/1000000)⟩⟩, .regular ⟨.polynomial 52,[499, 3, 7, 479, 440],⟨areaIndex (0,1,3),true,(231187/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[12, 470, 48, 15, 439],⟨areaIndex (0,2,7),true,(101483/1000000)⟩⟩, .regular ⟨.polynomial 45,[35, 469, 6, 471, 32],⟨areaIndex (1,2,7),true,(827/8000)⟩⟩,
   .regular ⟨.polynomial 32,[13, 470, 15, 472, 33],⟨areaIndex (2,3,7),true,(150803/1000000)⟩⟩, .regular ⟨.polynomial 46,[12, 478, 496, 9, 453],⟨areaIndex (1,3,4),true,(171849/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[504, 15, 11, 38, 447],⟨areaIndex (0,2,5),true,(45839/250000)⟩⟩, .regular ⟨.polynomial 34,[0, 468, 12, 42, 420],⟨areaIndex (0,5,8),true,(34947/250000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(34947/250000)⟩, ⟨areaIndex (0,2,5),true,(45839/250000)⟩, ⟨areaIndex (1,3,4),true,(171849/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(150803/1000000)⟩, ⟨areaIndex (1,2,7),true,(827/8000)⟩, ⟨areaIndex (0,2,7),true,(101483/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(231187/1000000)⟩, ⟨areaIndex (3,5,9),true,(332233/1000000)⟩, ⟨areaIndex (4,5,7),false,(655373/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(829/1250)⟩, ⟨areaIndex (1,3,9),true,(325291/1000000)⟩, ⟨areaIndex (1,2,8),true,(152979/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 53,[481, 493, 470, 5, 479, 33, 41],⟨areaIndex (0,3,7),true,(7181/40000)⟩⟩, .regular ⟨.polynomial 8,[477, 50, 475, 487, 44, 486, 453],⟨areaIndex (5,7,8),true,(30171/200000)⟩⟩,
   .regular ⟨.polynomial 37,[4, 478, 38, 42, 487, 18, 423],⟨areaIndex (1,4,7),true,(139223/1000000)⟩⟩, .regular ⟨.polynomial 38,[5, 46, 474, 43, 486, 20, 448],⟨areaIndex (1,3,8),true,(11241/62500)⟩⟩,
   .regular ⟨.polynomial 39,[25, 473, 36, 21, 478, 476, 13],⟨areaIndex (2,4,8),true,(28427/200000)⟩⟩, .regular ⟨.polynomial 54,[10, 4, 8],⟨areaIndex (0,2,3),true,(431811/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[503, 6, 475],⟨areaIndex (0,3,5),true,(81447/250000)⟩⟩, .regular ⟨.polynomial 14,[11, 492, 10],⟨areaIndex (1,2,3),true,(173589/500000)⟩⟩,
   .regular ⟨.polynomial 15,[12, 5, 29],⟨areaIndex (1,2,4),true,(187901/500000)⟩⟩, .regular ⟨.polynomial 47,[13, 43, 483],⟨areaIndex (1,2,8),true,(305963/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[38, 493, 34],⟨areaIndex (1,3,4),false,(572039/1000000)⟩⟩, .regular ⟨.polynomial 16,[487, 485, 9],⟨areaIndex (2,5,8),true,(67371/200000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(67371/200000)⟩, ⟨areaIndex (1,3,4),false,(572039/1000000)⟩, ⟨areaIndex (1,2,8),true,(305963/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(187901/500000)⟩, ⟨areaIndex (1,2,3),true,(173589/500000)⟩, ⟨areaIndex (0,3,5),true,(81447/250000)⟩,
   ⟨areaIndex (0,2,3),true,(431811/1000000)⟩, ⟨areaIndex (2,4,8),true,(28427/200000)⟩, ⟨areaIndex (1,3,8),true,(11241/62500)⟩,
   ⟨areaIndex (1,4,7),true,(139223/1000000)⟩, ⟨areaIndex (5,7,8),true,(30171/200000)⟩, ⟨areaIndex (0,3,7),true,(7181/40000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 17,[39, 44, 10],⟨areaIndex (4,5,7),true,(356693/1000000)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (1,2,5),true,(173589/500000)⟩⟩,
   .regular ⟨.polynomial 22,[31],⟨areaIndex (3,4,5),false,(132331/500000)⟩⟩, .regular ⟨.polynomial 49,[31],⟨areaIndex (2,3,4),false,(300567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[476, 499, 511, 41, 17, 2, 461],⟨areaIndex (2,5,8),false,(117509/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[472, 490, 510, 22, 10, 34, 24],⟨areaIndex (3,5,7),true,(78139/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[470, 21, 503, 22, 33, 36, 517],⟨areaIndex (0,4,7),true,(90081/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[471, 22, 504, 23, 502, 14, 490],⟨areaIndex (4,7,8),true,(1556/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[441, 2, 496, 23, 6, 506],⟨areaIndex (1,5,7),true,(211999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[442, 490, 9, 40, 442],⟨areaIndex (2,3,8),false,(95429/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[443, 491, 10, 41, 503, 467],⟨areaIndex (2,4,8),false,(41979/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[444, 492, 11, 42, 39, 495],⟨areaIndex (4,5,8),true,(6641/62500)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(6641/62500)⟩, ⟨areaIndex (2,4,8),false,(41979/100000)⟩, ⟨areaIndex (2,3,8),false,(95429/200000)⟩,
   ⟨areaIndex (1,5,7),true,(211999/1000000)⟩, ⟨areaIndex (4,7,8),true,(1556/15625)⟩, ⟨areaIndex (0,4,7),true,(90081/250000)⟩,
   ⟨areaIndex (3,5,7),true,(78139/200000)⟩, ⟨areaIndex (2,5,8),false,(117509/200000)⟩, ⟨areaIndex (2,3,4),false,(300567/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(132331/500000)⟩, ⟨areaIndex (1,2,5),true,(173589/500000)⟩, ⟨areaIndex (4,5,7),true,(356693/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[469, 11, 500, 45, 480, 520],⟨areaIndex (0,4,7),false,(641321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[470, 1, 13, 20, 533, 40, 531],⟨areaIndex (0,1,8),true,(41601/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[471, 2, 14, 21, 10, 11],⟨areaIndex (3,4,8),false,(17993/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[10, 25, 501, 503, 13, 17],⟨areaIndex (1,2,7),true,(51691/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[11, 26, 502, 504, 45, 47],⟨areaIndex (2,3,7),true,(75403/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,5,8, false⟩,[12, 27, 503, 505, 12],⟨areaIndex (5,7,8),false,(80309/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[38, 28, 10, 6, 526, 5],⟨areaIndex (0,4,8),false,(382121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[39, 29, 11, 7, 512, 48, 2],⟨areaIndex (2,3,8),true,(217413/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(217413/1000000)⟩, ⟨areaIndex (0,4,8),false,(382121/1000000)⟩, ⟨areaIndex (5,7,8),false,(80309/200000)⟩,
   ⟨areaIndex (2,3,7),true,(75403/500000)⟩, ⟨areaIndex (1,2,7),true,(51691/500000)⟩, ⟨areaIndex (3,4,8),false,(17993/100000)⟩,
   ⟨areaIndex (0,1,8),true,(41601/200000)⟩, ⟨areaIndex (0,4,7),false,(641321/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(231187/1000000)⟩, ⟨areaIndex (0,1,3),false,(721/1000)⟩,
   ⟨areaIndex (0,1,4),true,(196989/500000)⟩, ⟨areaIndex (0,1,4),false,(72547500917/100000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),false,(42487111127/125000000000)⟩, ⟨areaIndex (0,1,8),true,(41601/200000)⟩, ⟨areaIndex (0,2,3),true,(431811/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(699433/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,5),true,(45839/250000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(81447/250000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(90081/250000)⟩, ⟨areaIndex (0,4,7),false,(641321/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),false,(382121/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(173589/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(187901/500000)⟩,
   ⟨areaIndex (1,2,4),false,(48217/62500)⟩, ⟨areaIndex (1,2,5),true,(173589/500000)⟩, ⟨areaIndex (1,2,5),false,(48217/62500)⟩,
   ⟨areaIndex (1,2,7),true,(51691/500000)⟩, ⟨areaIndex (1,2,8),true,(305963/1000000)⟩, ⟨areaIndex (1,2,8),false,(640357/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(171849/1000000)⟩, ⟨areaIndex (1,3,4),false,(572039/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(121813/200000)⟩, ⟨areaIndex (1,3,5),false,(197952047/200000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(11241/62500)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(211999/1000000)⟩, ⟨areaIndex (1,5,8),false,(321817/500000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (2,3,5),true,(367669/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,7),true,(75403/500000)⟩, ⟨areaIndex (2,3,8),true,(217413/1000000)⟩, ⟨areaIndex (2,3,8),false,(95429/200000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,4,8),true,(28427/200000)⟩,
   ⟨areaIndex (2,4,8),false,(41979/100000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(67371/200000)⟩,
   ⟨areaIndex (2,5,8),false,(117509/200000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),false,(17993/100000)⟩, ⟨areaIndex (3,5,7),true,(78139/200000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(6641/62500)⟩, ⟨areaIndex (4,7,8),true,(1556/15625)⟩,
   ⟨areaIndex (5,7,8),true,(30171/200000)⟩, ⟨areaIndex (5,7,8),false,(80309/200000)⟩]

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
  have hsub : exported.all (state39.contains) = true := by decide +kernel
  intro e he
  exact hb40 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmpppmmStage2
