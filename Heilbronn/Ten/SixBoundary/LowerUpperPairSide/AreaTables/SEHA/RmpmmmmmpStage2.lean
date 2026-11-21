module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmmmmmp-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmmmpStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(51297/100000)), ((21139/200000),(60941/250000)), ((64071/125000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(60941/250000)), ((645393/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((115523/200000),(881851/1000000)), ((120813/500000),(683183/1000000)), ((312009/1000000),(636061/1000000)), ((364561/1000000),(721481/1000000)), ((71/100),(1)), ((119863/1000000),(15671/31250))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) false, Bracket.fact (4,7,9) false, Bracket.fact (5,8,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) false, Bracket.fact (5,7,9) false, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(541543171767/1000000000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,9),false,(2908087891/3906250000)⟩,
   ⟨areaIndex (2,4,9),false,(21608356783/31250000000)⟩, ⟨areaIndex (2,3,5),false,(119041397/125000000)⟩, ⟨areaIndex (2,3,4),false,(856465811/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(5920675519/6250000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(60941/250000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,9),false,(6079423411/15625000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(53636428917/250000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(805126820381/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(86033778531/100000000000)⟩,
   ⟨areaIndex (0,1,4),false,(60941/250000)⟩, ⟨areaIndex (0,1,2),false,(19900209477/50000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,5,8),true,(132911692889/1000000000000)⟩, ⟨areaIndex (1,4,9),true,(116559/250000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(39737829647/62500000000)⟩,
   ⟨areaIndex (1,3,4),true,(189059/250000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(67201/250000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(50565133933/500000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(9774491777/25000000000)⟩,
   ⟨areaIndex (0,2,4),true,(30385435719/100000000000)⟩, ⟨areaIndex (0,2,3),true,(23067033529/62500000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,8,9) true false
      [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12])] (541543171767/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (2908087891/3906250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (21608356783/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (119041397/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (856465811/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (5920675519/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (60941/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (6079423411/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[0, 4])] (53636428917/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (82874830239/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (805126820381/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (86033778531/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (60941/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (19900209477/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (132911692889/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (116559/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (39737829647/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (189059/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (67201/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,8) false true
      [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10])] (50565133933/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (9774491777/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (30385435719/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (23067033529/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,4,7) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (1,2,3) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,3,4) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (2,3,4) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,1,3,4,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 4 0 3 8 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 4 0 5 8 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 4 1 3 8 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 4 3 5 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 3 5 1 2 4 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 4 9 1 2 3 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 7 9 0 2 3 4

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 7 9 1 2 3 4

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 7 9 2 3 4 5

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 8 9 1 3 4 5

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,3,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,5,8,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,2,3,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,3,4,7)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (1,3,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,4,8,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (3,4,7,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def terms30 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[(3,4,9),(3,8,9)]), ((-1023/1000),[(3,4,9)]), ((1023/1000),[(3,4,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 5) (d := 8) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms32 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def relation35 : Relation := .fan (0,4,9) 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (0,5,7) 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (2,4,7) 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (2,4,9) 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (2,5,9) 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 0 8 1 2 3 4

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 1 3 2 4 5 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 1 3 2 4 7 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 2 3 0 4 7 9

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 2 5 1 3 8 9

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 4 8 1 2 3 5

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 5 7 0 2 4 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 5 8 1 3 4 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 8 9 2 3 4 5

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (0,3,5,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (0,4,7,8)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (1,4,7,8)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (2,3,7,8)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (2,4,7,8)

def clause56 : Clause := [(relation56.index facts false).getD []]

def terms57 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation58 : Relation := .fan (0,3,5) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 4 8 0 2 3 5

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (0,4,8,9)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (2,5,7,8)

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨4,3,5,8,9⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (0,3,4,8)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (1,4,8,9)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (2,3,4,7)

def clause67 : Clause := [(relation67.index facts true).getD []]

def terms68 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause68 : Clause := [(terms68.index facts).getD []]

theorem clause68_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause68).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms68 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms68,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   clause30_holds S hbox hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   clause57_holds S hs,
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   clause68_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 34],⟨areaIndex (4,7,8),false,(32077/125000)⟩⟩, .regular ⟨.polynomial 1,[61, 59, 31],⟨areaIndex (0,4,7),true,(28713/100000)⟩⟩,
   .regular ⟨.polynomial 2,[17, 54, 47],⟨areaIndex (1,2,7),false,(127/250)⟩⟩, .regular ⟨.polynomial 3,[8, 48, 45],⟨areaIndex (3,4,7),false,(242233/500000)⟩⟩,
   .regular ⟨.polynomial 4,[9, 48, 45],⟨areaIndex (3,4,8),false,(242233/500000)⟩⟩, .regular ⟨.polynomial 5,[79, 66, 76, 71, 29],⟨areaIndex (0,2,5),true,(75703/500000)⟩⟩,
   .regular ⟨.polynomial 6,[73, 48, 72, 51, 11],⟨areaIndex (0,2,7),true,(76611/500000)⟩⟩, .regular ⟨.polynomial 7,[64, 48, 63, 51, 12],⟨areaIndex (1,2,8),true,(5893/50000)⟩⟩,
   .regular ⟨.polynomial 8,[81, 44, 71, 62, 28],⟨areaIndex (1,3,8),true,(1301/12500)⟩⟩, .regular ⟨.polynomial 9,[63, 54, 61, 56, 24],⟨areaIndex (3,4,7),true,(194339/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[63, 55, 62, 56, 25],⟨areaIndex (3,5,7),true,(178201/1000000)⟩⟩, .regular ⟨.polynomial 11,[77, 48, 72, 58, 31],⟨areaIndex (2,4,5),true,(13997/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(13997/125000)⟩, ⟨areaIndex (3,5,7),true,(178201/1000000)⟩, ⟨areaIndex (3,4,7),true,(194339/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(1301/12500)⟩, ⟨areaIndex (1,2,8),true,(5893/50000)⟩, ⟨areaIndex (0,2,7),true,(76611/500000)⟩,
   ⟨areaIndex (0,2,5),true,(75703/500000)⟩, ⟨areaIndex (3,4,8),false,(242233/500000)⟩, ⟨areaIndex (3,4,7),false,(242233/500000)⟩,
   ⟨areaIndex (1,2,7),false,(127/250)⟩, ⟨areaIndex (0,4,7),true,(28713/100000)⟩, ⟨areaIndex (4,7,8),false,(32077/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[56, 40, 53, 44, 7],⟨areaIndex (2,8,9),true,(21423/200000)⟩⟩, .regular ⟨.polynomial 13,[76, 53, 45, 79, 75, 54, 18],⟨areaIndex (0,8,9),true,(159573/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[41, 80, 0, 2, 73, 55, 17],⟨areaIndex (0,5,8),true,(104233/1000000)⟩⟩, .regular ⟨.polynomial 15,[6, 55, 47, 71, 66, 56, 20],⟨areaIndex (1,8,9),true,(30353/200000)⟩⟩,
   .regular ⟨.polynomial 16,[43, 63, 48, 4, 51, 57, 19],⟨areaIndex (3,5,8),true,(88023/500000)⟩⟩, .regular ⟨.polynomial 17,[73, 0, 58, 70, 9, 54, 21],⟨areaIndex (1,4,8),true,(123289/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[75, 47, 63, 67, 70, 58, 19],⟨areaIndex (1,2,7),true,(137253/1000000)⟩⟩, .regular ⟨.polynomial 19,[86, 48, 84, 57, 85, 52, 24],⟨areaIndex (0,7,9),true,(4621/40000)⟩⟩,
   .regular ⟨.polynomial 20,[77, 49, 74, 58, 76, 53, 25],⟨areaIndex (1,7,9),true,(177/1250)⟩⟩, .regular ⟨.polynomial 21,[58, 59, 9, 54, 67, 50, 26],⟨areaIndex (5,7,9),true,(6101/62500)⟩⟩,
   .regular ⟨.polynomial 22,[76, 49, 59, 6, 72, 54, 32],⟨areaIndex (4,8,9),true,(14383/125000)⟩⟩, .regular ⟨.polynomial 23,[87, 3, 56],⟨areaIndex (0,3,9),true,(12061/40000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(12061/40000)⟩, ⟨areaIndex (4,8,9),true,(14383/125000)⟩, ⟨areaIndex (5,7,9),true,(6101/62500)⟩,
   ⟨areaIndex (1,7,9),true,(177/1250)⟩, ⟨areaIndex (0,7,9),true,(4621/40000)⟩, ⟨areaIndex (1,2,7),true,(137253/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(123289/1000000)⟩, ⟨areaIndex (3,5,8),true,(88023/500000)⟩, ⟨areaIndex (1,8,9),true,(30353/200000)⟩,
   ⟨areaIndex (0,5,8),true,(104233/1000000)⟩, ⟨areaIndex (0,8,9),true,(159573/1000000)⟩, ⟨areaIndex (2,8,9),true,(21423/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[9, 10, 51],⟨areaIndex (0,5,9),true,(178403/500000)⟩⟩, .regular ⟨.polynomial 25,[6, 77, 70],⟨areaIndex (1,2,3),true,(323253/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[80, 78, 22],⟨areaIndex (1,4,7),true,(36477/100000)⟩⟩, .regular ⟨.polynomial 27,[79, 6, 60],⟨areaIndex (1,3,9),true,(819/2500)⟩⟩,
   .regular ⟨.polynomial 28,[69, 15, 5],⟨areaIndex (2,4,9),true,(315179/1000000)⟩⟩, .regular ⟨.polynomial 29,[19, 62, 58],⟨areaIndex (3,4,9),true,(380339/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[67],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .support 31 ⟨areaIndex (3,4,9), areaIndex (3,8,9), areaIndex (3,4,8), (1023/1000)⟩ [1, 31] ⟨areaIndex (3,4,8),true,(178999/1000000)⟩,
   .regular ⟨.polynomial 32,[6],⟨areaIndex (1,2,5),true,(323253/1000000)⟩⟩, .regular ⟨.polynomial 33,[70],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 34,[81],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[58, 80, 99, 28, 96, 23, 72],⟨areaIndex (4,5,7),true,(95051/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(95051/1000000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(323253/1000000)⟩, ⟨areaIndex (3,4,8),true,(178999/1000000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(380339/1000000)⟩, ⟨areaIndex (2,4,9),true,(315179/1000000)⟩, ⟨areaIndex (1,3,9),true,(819/2500)⟩,
   ⟨areaIndex (1,4,7),true,(36477/100000)⟩, ⟨areaIndex (1,2,3),true,(323253/1000000)⟩, ⟨areaIndex (0,5,9),true,(178403/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[56, 4, 96, 99, 106, 88, 9],⟨areaIndex (1,7,8),true,(123497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[57, 5, 97, 100, 105, 9, 86],⟨areaIndex (1,8,9),true,(163511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[54, 65, 24, 23, 36, 2, 67],⟨areaIndex (4,7,8),true,(28471/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,4, false⟩,[54, 84, 91, 20, 53, 50],⟨areaIndex (1,4,7),false,(379297/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[55, 85, 92, 21, 53, 50],⟨areaIndex (1,5,7),false,(414383/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[56, 86, 93, 22, 8, 7],⟨areaIndex (2,5,7),false,(155149/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[57, 87, 94, 23, 92, 30, 79],⟨areaIndex (4,5,7),true,(24311/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[52, 76, 22, 95, 112, 106, 29],⟨areaIndex (0,7,8),true,(20359/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[4, 5, 7, 26, 99, 15, 82],⟨areaIndex (2,8,9),true,(12917/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[51, 72, 7, 93, 99, 82, 15],⟨areaIndex (3,4,8),true,(99213/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[52, 73, 8, 94, 19, 3, 75],⟨areaIndex (4,7,8),true,(30103/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[52, 37, 89, 92, 121, 120, 119],⟨areaIndex (0,1,7),true,(119869/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(119869/1000000)⟩, ⟨areaIndex (4,7,8),true,(30103/250000)⟩, ⟨areaIndex (3,4,8),true,(99213/500000)⟩,
   ⟨areaIndex (2,8,9),true,(12917/100000)⟩, ⟨areaIndex (0,7,8),true,(20359/200000)⟩, ⟨areaIndex (4,5,7),true,(24311/250000)⟩,
   ⟨areaIndex (2,5,7),false,(155149/250000)⟩, ⟨areaIndex (1,5,7),false,(414383/500000)⟩, ⟨areaIndex (1,4,7),false,(379297/500000)⟩,
   ⟨areaIndex (4,7,8),true,(28471/250000)⟩, ⟨areaIndex (1,8,9),true,(163511/1000000)⟩, ⟨areaIndex (1,7,8),true,(123497/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[53, 2, 89, 92, 122, 121, 120],⟨areaIndex (0,1,8),true,(3301/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[54, 3, 90, 93, 115, 114],⟨areaIndex (0,4,8),true,(112851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[55, 4, 91, 94, 17, 103, 100],⟨areaIndex (1,5,8),true,(213661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, true⟩,[56, 5, 92, 95, 97, 39],⟨areaIndex (2,5,8),true,(22367/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,5, true⟩,[55, 29, 7, 93, 46, 113, 27],⟨areaIndex (0,5,8),true,(691/5000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[55, 80, 8, 1, 100, 90, 23],⟨areaIndex (3,4,8),true,(211241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[55, 83, 87, 44, 37, 85, 81],⟨areaIndex (5,7,8),true,(1627/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[24, 33, 88, 44, 29, 22, 110],⟨areaIndex (1,2,7),true,(74379/500000)⟩⟩,
   .regular ⟨.polynomial 0,[90, 9],⟨areaIndex (2,3,4),true,(360131/500000)⟩⟩, .regular ⟨.polynomial 1,[7, 13, 10],⟨areaIndex (0,4,7),true,(167529/500000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 44, 35],⟨areaIndex (0,4,9),true,(12109/31250)⟩⟩, .regular ⟨.polynomial 36,[6, 15, 4],⟨areaIndex (0,5,7),true,(344123/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(344123/1000000)⟩, ⟨areaIndex (0,4,9),true,(12109/31250)⟩, ⟨areaIndex (0,4,7),true,(167529/500000)⟩,
   ⟨areaIndex (2,3,4),true,(360131/500000)⟩, ⟨areaIndex (1,2,7),true,(74379/500000)⟩, ⟨areaIndex (5,7,8),true,(1627/15625)⟩,
   ⟨areaIndex (3,4,8),true,(211241/1000000)⟩, ⟨areaIndex (0,5,8),true,(691/5000)⟩, ⟨areaIndex (2,5,8),true,(22367/200000)⟩,
   ⟨areaIndex (1,5,8),true,(213661/1000000)⟩, ⟨areaIndex (0,4,8),true,(112851/1000000)⟩, ⟨areaIndex (0,1,8),true,(3301/31250)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 2,[4, 112, 105],⟨areaIndex (1,2,3),true,(167379/500000)⟩⟩, .regular ⟨.polynomial 37,[102, 100, 14],⟨areaIndex (2,4,7),true,(76603/250000)⟩⟩,
   .regular ⟨.polynomial 38,[103, 17, 39],⟨areaIndex (2,4,9),true,(168617/500000)⟩⟩, .regular ⟨.polynomial 39,[11, 18, 90],⟨areaIndex (2,5,9),true,(66801/200000)⟩⟩,
   .regular ⟨.polynomial 40,[3, 52, 31, 7, 30],⟨areaIndex (1,2,4),true,(74507/250000)⟩⟩, .regular ⟨.polynomial 8,[138, 11, 128, 119, 85],⟨areaIndex (1,3,8),true,(128513/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[120, 111, 118, 9, 81],⟨areaIndex (3,4,7),true,(197859/1000000)⟩⟩, .regular ⟨.polynomial 41,[133, 98, 128, 108, 32],⟨areaIndex (0,4,8),true,(30153/250000)⟩⟩,
   .regular ⟨.polynomial 42,[3, 105, 118, 11, 79],⟨areaIndex (2,4,5),true,(116117/1000000)⟩⟩, .regular ⟨.polynomial 43,[8, 1, 12, 20, 4, 132, 80],⟨areaIndex (0,2,8),true,(80607/500000)⟩⟩,
   .regular ⟨.polynomial 44,[1, 4, 101, 9, 111, 123, 81],⟨areaIndex (2,5,8),true,(7351/62500)⟩⟩, .regular ⟨.polynomial 45,[9, 5, 24, 10, 112, 123, 82],⟨areaIndex (2,7,8),true,(3951/40000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(3951/40000)⟩, ⟨areaIndex (2,5,8),true,(7351/62500)⟩, ⟨areaIndex (0,2,8),true,(80607/500000)⟩,
   ⟨areaIndex (2,4,5),true,(116117/1000000)⟩, ⟨areaIndex (0,4,8),true,(30153/250000)⟩, ⟨areaIndex (3,4,7),true,(197859/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(128513/1000000)⟩, ⟨areaIndex (1,2,4),true,(74507/250000)⟩, ⟨areaIndex (2,5,9),true,(66801/200000)⟩,
   ⟨areaIndex (2,4,9),true,(168617/500000)⟩, ⟨areaIndex (2,4,7),true,(76603/250000)⟩, ⟨areaIndex (1,2,3),true,(167379/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[14, 115, 101, 139, 13, 117, 77],⟨areaIndex (0,7,9),true,(59267/500000)⟩⟩, .regular ⟨.polynomial 13,[136, 10, 105, 139, 49, 114, 78],⟨areaIndex (0,8,9),true,(84171/500000)⟩⟩,
   .regular ⟨.polynomial 47,[8, 10, 106, 41, 46, 3, 40],⟨areaIndex (1,8,9),true,(94621/500000)⟩⟩, .regular ⟨.polynomial 48,[14, 106, 128, 116, 42, 21, 41],⟨areaIndex (1,4,8),true,(174803/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[15, 105, 121, 125, 128, 13, 77],⟨areaIndex (1,2,7),true,(152529/1000000)⟩⟩, .regular ⟨.polynomial 49,[143, 22, 118, 17, 7, 34, 35],⟨areaIndex (0,4,8),true,(127813/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[132, 105, 48, 27, 50, 109, 85],⟨areaIndex (3,5,8),true,(203577/1000000)⟩⟩, .regular ⟨.polynomial 20,[18, 108, 133, 117, 14, 112, 84],⟨areaIndex (1,7,9),true,(37707/250000)⟩⟩,
   .regular ⟨.polynomial 51,[23, 107, 117, 35, 11, 112, 46],⟨areaIndex (4,8,9),true,(24563/200000)⟩⟩, .regular ⟨.polynomial 52,[144, 28, 2],⟨areaIndex (0,3,5),true,(434777/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[146, 9, 115],⟨areaIndex (0,3,9),true,(152267/500000)⟩⟩, .regular ⟨.polynomial 53,[5, 39, 36],⟨areaIndex (0,4,7),true,(17501/50000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(17501/50000)⟩, ⟨areaIndex (0,3,9),true,(152267/500000)⟩, ⟨areaIndex (0,3,5),true,(434777/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(24563/200000)⟩, ⟨areaIndex (1,7,9),true,(37707/250000)⟩, ⟨areaIndex (3,5,8),true,(203577/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(127813/1000000)⟩, ⟨areaIndex (1,2,7),true,(152529/1000000)⟩, ⟨areaIndex (1,4,8),true,(174803/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(94621/500000)⟩, ⟨areaIndex (0,8,9),true,(84171/500000)⟩, ⟨areaIndex (0,7,9),true,(59267/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 25,[7, 136, 129],⟨areaIndex (1,2,3),true,(338529/1000000)⟩⟩, .regular ⟨.polynomial 27,[137, 5, 118],⟨areaIndex (1,3,9),true,(84207/250000)⟩⟩,
   .regular ⟨.polynomial 54,[10, 49, 39],⟨areaIndex (1,4,7),true,(52339/125000)⟩⟩, .regular ⟨.polynomial 55,[132, 15, 121],⟨areaIndex (2,3,8),true,(11391/40000)⟩⟩,
   .regular ⟨.polynomial 56,[129, 16, 41],⟨areaIndex (2,4,7),true,(312187/1000000)⟩⟩, .regular ⟨.polynomial 28,[130, 44, 8],⟨areaIndex (2,4,9),true,(68997/200000)⟩⟩,
   .regular ⟨.polynomial 29,[23, 123, 119],⟨areaIndex (3,4,9),true,(383859/1000000)⟩⟩, .regular ⟨.polynomial 32,[6],⟨areaIndex (1,2,5),true,(338529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[112, 38, 14, 155, 44, 144, 5],⟨areaIndex (1,7,8),true,(136399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[109, 120, 19, 40, 9, 50, 122],⟨areaIndex (4,7,8),true,(120969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[109, 139, 146, 17, 144, 25, 131],⟨areaIndex (4,5,7),true,(97799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[106, 41, 19, 29, 166, 13, 156],⟨areaIndex (0,5,8),true,(39951/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(39951/250000)⟩, ⟨areaIndex (4,5,7),true,(97799/1000000)⟩, ⟨areaIndex (4,7,8),true,(120969/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(136399/1000000)⟩, ⟨areaIndex (1,2,5),true,(338529/1000000)⟩, ⟨areaIndex (3,4,9),true,(383859/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(68997/200000)⟩, ⟨areaIndex (2,4,7),true,(312187/1000000)⟩, ⟨areaIndex (2,3,8),true,(11391/40000)⟩,
   ⟨areaIndex (1,4,7),true,(52339/125000)⟩, ⟨areaIndex (1,3,9),true,(84207/250000)⟩, ⟨areaIndex (1,2,3),true,(338529/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[56, 2, 3, 20, 151, 6, 134],⟨areaIndex (2,8,9),true,(34577/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[103, 124, 22, 46, 151, 134, 6],⟨areaIndex (3,4,8),true,(223713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[104, 125, 23, 47, 11, 3, 127],⟨areaIndex (4,7,8),true,(62967/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[104, 32, 10, 144, 173, 172, 171],⟨areaIndex (0,1,7),true,(122901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[105, 33, 11, 145, 15, 35],⟨areaIndex (1,2,7),true,(155757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[106, 3, 142, 13, 175, 174, 173],⟨areaIndex (0,1,8),true,(52859/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[107, 4, 143, 14, 10, 155, 152],⟨areaIndex (1,5,8),true,(112037/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[104, 132, 136, 36, 24, 134, 130],⟨areaIndex (5,7,8),true,(107817/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[138, 5],⟨areaIndex (2,3,4),true,(90723/125000)⟩⟩, .regular ⟨.polynomial 57,[139, 1],⟨areaIndex (2,3,5),true,(707667/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[169, 10, 27],⟨areaIndex (0,3,5),true,(456381/1000000)⟩⟩, .regular ⟨.polynomial 2,[6, 159, 152],⟨areaIndex (1,2,3),true,(341757/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(341757/1000000)⟩, ⟨areaIndex (0,3,5),true,(456381/1000000)⟩, ⟨areaIndex (2,3,5),true,(707667/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(90723/125000)⟩, ⟨areaIndex (5,7,8),true,(107817/1000000)⟩, ⟨areaIndex (1,5,8),true,(112037/500000)⟩,
   ⟨areaIndex (0,1,8),true,(52859/500000)⟩, ⟨areaIndex (1,2,7),true,(155757/1000000)⟩, ⟨areaIndex (0,1,7),true,(122901/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(62967/500000)⟩, ⟨areaIndex (3,4,8),true,(223713/1000000)⟩, ⟨areaIndex (2,8,9),true,(34577/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 37,[149, 36, 9],⟨areaIndex (2,4,7),true,(317709/1000000)⟩⟩, .regular ⟨.polynomial 38,[150, 12, 28],⟨areaIndex (2,4,9),true,(354123/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[39, 13, 137],⟨areaIndex (2,5,9),true,(87231/250000)⟩⟩, .regular ⟨.polynomial 40,[3, 42, 19, 6, 77],⟨areaIndex (1,2,4),true,(78661/250000)⟩⟩,
   .regular ⟨.polynomial 59,[4, 3, 0, 157, 117],⟨areaIndex (1,2,7),true,(160941/1000000)⟩⟩, .regular ⟨.polynomial 8,[186, 15, 176, 167, 133],⟨areaIndex (1,3,8),true,(13109/100000)⟩⟩,
   .regular ⟨.polynomial 9,[168, 159, 166, 9, 129],⟨areaIndex (3,4,7),true,(198599/1000000)⟩⟩, .regular ⟨.polynomial 42,[3, 152, 165, 10, 126],⟨areaIndex (2,4,5),true,(59249/500000)⟩⟩,
   .regular ⟨.polynomial 60,[187, 10, 9, 24, 126],⟨areaIndex (0,2,5),true,(111249/500000)⟩⟩, .regular ⟨.polynomial 44,[1, 3, 148, 9, 158, 170, 128],⟨areaIndex (2,5,8),true,(119027/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[9, 4, 19, 10, 159, 170, 129],⟨areaIndex (2,7,8),true,(104367/1000000)⟩⟩, .regular ⟨.polynomial 13,[182, 9, 151, 185, 36, 160, 124],⟨areaIndex (0,8,9),true,(170503/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(170503/1000000)⟩, ⟨areaIndex (2,7,8),true,(104367/1000000)⟩, ⟨areaIndex (2,5,8),true,(119027/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(111249/500000)⟩, ⟨areaIndex (2,4,5),true,(59249/500000)⟩, ⟨areaIndex (3,4,7),true,(198599/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(13109/100000)⟩, ⟨areaIndex (1,2,7),true,(160941/1000000)⟩, ⟨areaIndex (1,2,4),true,(78661/250000)⟩,
   ⟨areaIndex (2,5,9),true,(87231/250000)⟩, ⟨areaIndex (2,4,9),true,(354123/1000000)⟩, ⟨areaIndex (2,4,7),true,(317709/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 47,[6, 9, 152, 28, 34, 2, 86],⟨areaIndex (1,8,9),true,(99383/500000)⟩⟩, .regular ⟨.polynomial 61,[188, 152, 14, 162, 4, 23, 87],⟨areaIndex (0,4,8),true,(69759/500000)⟩⟩,
   .regular ⟨.polynomial 48,[14, 153, 175, 163, 30, 24, 88],⟨areaIndex (1,4,8),true,(183733/1000000)⟩⟩, .regular ⟨.polynomial 50,[177, 150, 32, 20, 37, 154, 130],⟨areaIndex (3,5,8),true,(209847/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[16, 153, 178, 162, 12, 157, 129],⟨areaIndex (1,7,9),true,(9587/62500)⟩⟩, .regular ⟨.polynomial 51,[20, 152, 162, 28, 9, 157, 91],⟨areaIndex (4,8,9),true,(125051/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[189, 30, 2],⟨areaIndex (0,3,5),true,(462651/1000000)⟩⟩, .regular ⟨.polynomial 62,[5, 7, 1],⟨areaIndex (0,4,9),true,(6798/15625)⟩⟩,
   .regular ⟨.polynomial 25,[15, 180, 173],⟨areaIndex (1,2,3),true,(346941/1000000)⟩⟩, .regular ⟨.polynomial 27,[181, 4, 162],⟨areaIndex (1,3,9),true,(5303/15625)⟩⟩,
   .regular ⟨.polynomial 54,[7, 37, 31],⟨areaIndex (1,4,7),true,(223033/500000)⟩⟩, .regular ⟨.polynomial 55,[176, 12, 165],⟨areaIndex (2,3,8),true,(290367/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(290367/1000000)⟩, ⟨areaIndex (1,4,7),true,(223033/500000)⟩, ⟨areaIndex (1,3,9),true,(5303/15625)⟩,
   ⟨areaIndex (1,2,3),true,(346941/1000000)⟩, ⟨areaIndex (0,4,9),true,(6798/15625)⟩, ⟨areaIndex (0,3,5),true,(462651/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(125051/1000000)⟩, ⟨areaIndex (1,7,9),true,(9587/62500)⟩, ⟨areaIndex (3,5,8),true,(209847/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(183733/1000000)⟩, ⟨areaIndex (0,4,8),true,(69759/500000)⟩, ⟨areaIndex (1,8,9),true,(99383/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 56,[173, 13, 33],⟨areaIndex (2,4,7),true,(323301/1000000)⟩⟩, .regular ⟨.polynomial 28,[174, 36, 7],⟨areaIndex (2,4,9),true,(356359/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[19, 167, 163],⟨areaIndex (3,4,9),true,(384599/1000000)⟩⟩, .regular ⟨.polynomial 32,[6],⟨areaIndex (1,2,5),true,(346941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[156, 38, 14, 199, 36, 188, 5],⟨areaIndex (1,7,8),true,(140691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[152, 182, 189, 24, 187, 21, 174],⟨areaIndex (4,5,7),true,(49059/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[149, 40, 15, 24, 209, 11, 199],⟨areaIndex (0,5,8),true,(168943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[148, 172, 14, 191, 37, 202, 19],⟨areaIndex (0,7,8),true,(104919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[100, 41, 3, 17, 195, 6, 178],⟨areaIndex (2,8,9),true,(141843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[147, 168, 20, 38, 195, 178, 6],⟨areaIndex (3,4,8),true,(45417/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[148, 169, 21, 39, 11, 4, 171],⟨areaIndex (4,7,8),true,(25747/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[148, 28, 10, 188, 217, 216, 215],⟨areaIndex (0,1,7),true,(123917/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(123917/1000000)⟩, ⟨areaIndex (4,7,8),true,(25747/200000)⟩, ⟨areaIndex (3,4,8),true,(45417/200000)⟩,
   ⟨areaIndex (2,8,9),true,(141843/1000000)⟩, ⟨areaIndex (0,7,8),true,(104919/1000000)⟩, ⟨areaIndex (0,5,8),true,(168943/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(49059/500000)⟩, ⟨areaIndex (1,7,8),true,(140691/1000000)⟩, ⟨areaIndex (1,2,5),true,(346941/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(384599/1000000)⟩, ⟨areaIndex (2,4,9),true,(356359/1000000)⟩, ⟨areaIndex (2,4,7),true,(323301/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[149, 29, 11, 189, 15, 32],⟨areaIndex (1,2,7),true,(16513/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[150, 3, 186, 13, 9, 198, 195],⟨areaIndex (1,5,8),true,(227221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[147, 175, 179, 31, 22, 177, 173],⟨areaIndex (5,7,8),true,(54329/500000)⟩⟩, .regular ⟨.polynomial 0,[181, 4],⟨areaIndex (2,3,4),true,(145717/200000)⟩⟩,
   .regular ⟨.polynomial 57,[182, 1],⟨areaIndex (2,3,5),true,(177127/250000)⟩⟩, .regular ⟨.polynomial 58,[212, 10, 25],⟨areaIndex (0,3,5),true,(47179/100000)⟩⟩,
   .regular ⟨.polynomial 1,[28, 10, 7],⟨areaIndex (0,4,7),true,(93293/250000)⟩⟩, .regular ⟨.polynomial 2,[6, 203, 196],⟨areaIndex (1,2,3),true,(35113/100000)⟩⟩,
   .regular ⟨.polynomial 37,[193, 33, 9],⟨areaIndex (2,4,7),true,(163051/500000)⟩⟩, .regular ⟨.polynomial 39,[35, 12, 180],⟨areaIndex (2,5,9),true,(35387/100000)⟩⟩,
   .regular ⟨.polynomial 40,[2, 38, 18, 6, 120],⟨areaIndex (1,2,4),true,(324569/1000000)⟩⟩, .regular ⟨.polynomial 59,[3, 2, 0, 200, 160],⟨areaIndex (1,2,7),true,(168937/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(168937/1000000)⟩, ⟨areaIndex (1,2,4),true,(324569/1000000)⟩, ⟨areaIndex (2,5,9),true,(35387/100000)⟩,
   ⟨areaIndex (2,4,7),true,(163051/500000)⟩, ⟨areaIndex (1,2,3),true,(35113/100000)⟩, ⟨areaIndex (0,4,7),true,(93293/250000)⟩,
   ⟨areaIndex (0,3,5),true,(47179/100000)⟩, ⟨areaIndex (2,3,5),true,(177127/250000)⟩, ⟨areaIndex (2,3,4),true,(145717/200000)⟩,
   ⟨areaIndex (5,7,8),true,(54329/500000)⟩, ⟨areaIndex (1,5,8),true,(227221/1000000)⟩, ⟨areaIndex (1,2,7),true,(16513/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 8,[229, 14, 219, 210, 176],⟨areaIndex (1,3,8),true,(131787/1000000)⟩⟩, .regular ⟨.polynomial 9,[211, 202, 209, 9, 172],⟨areaIndex (3,4,7),true,(99487/500000)⟩⟩,
   .regular ⟨.polynomial 42,[3, 195, 208, 10, 169],⟨areaIndex (2,4,5),true,(119861/1000000)⟩⟩, .regular ⟨.polynomial 60,[230, 10, 9, 23, 169],⟨areaIndex (0,2,5),true,(231853/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[1, 3, 191, 8, 201, 213, 171],⟨areaIndex (2,5,8),true,(24059/200000)⟩⟩, .regular ⟨.polynomial 45,[8, 4, 18, 9, 202, 213, 172],⟨areaIndex (2,7,8),true,(108271/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[11, 205, 191, 229, 34, 207, 167],⟨areaIndex (0,7,9),true,(127839/1000000)⟩⟩, .regular ⟨.polynomial 47,[6, 9, 195, 27, 33, 2, 129],⟨areaIndex (1,8,9),true,(12697/62500)⟩⟩,
   .regular ⟨.polynomial 61,[231, 195, 14, 205, 4, 22, 130],⟨areaIndex (0,4,8),true,(144267/1000000)⟩⟩, .regular ⟨.polynomial 48,[13, 196, 218, 206, 29, 23, 131],⟨areaIndex (1,4,8),true,(188059/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[220, 193, 31, 20, 36, 197, 173],⟨areaIndex (3,5,8),true,(211653/1000000)⟩⟩, .regular ⟨.polynomial 20,[15, 196, 221, 205, 12, 200, 172],⟨areaIndex (1,7,9),true,(155487/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(155487/1000000)⟩, ⟨areaIndex (3,5,8),true,(211653/1000000)⟩, ⟨areaIndex (1,4,8),true,(188059/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(144267/1000000)⟩, ⟨areaIndex (1,8,9),true,(12697/62500)⟩, ⟨areaIndex (0,7,9),true,(127839/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(108271/1000000)⟩, ⟨areaIndex (2,5,8),true,(24059/200000)⟩, ⟨areaIndex (0,2,5),true,(231853/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(119861/1000000)⟩, ⟨areaIndex (3,4,7),true,(99487/500000)⟩, ⟨areaIndex (1,3,8),true,(131787/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 51,[20, 195, 205, 27, 9, 200, 134],⟨areaIndex (4,8,9),true,(3153/25000)⟩⟩, .regular ⟨.polynomial 52,[232, 30, 2],⟨areaIndex (0,3,5),true,(118399/250000)⟩⟩,
   .regular ⟨.polynomial 23,[234, 7, 203],⟨areaIndex (0,3,9),true,(313839/1000000)⟩⟩, .regular ⟨.polynomial 25,[15, 223, 216],⟨areaIndex (1,2,3),true,(354937/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[224, 4, 205],⟨areaIndex (1,3,9),true,(341487/1000000)⟩⟩, .regular ⟨.polynomial 54,[7, 36, 30],⟨areaIndex (1,4,7),true,(91497/200000)⟩⟩,
   .regular ⟨.polynomial 55,[219, 12, 208],⟨areaIndex (2,3,8),true,(294271/1000000)⟩⟩, .regular ⟨.polynomial 56,[216, 13, 32],⟨areaIndex (2,4,7),true,(165003/500000)⟩⟩,
   .regular ⟨.polynomial 28,[217, 35, 7],⟨areaIndex (2,4,9),true,(360963/1000000)⟩⟩, .regular ⟨.polynomial 29,[19, 210, 206],⟨areaIndex (3,4,9),true,(192487/500000)⟩⟩,
   .regular ⟨.polynomial 32,[6],⟨areaIndex (1,2,5),true,(354937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[199, 37, 14, 242, 35, 231, 5],⟨areaIndex (1,7,8),true,(142373/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(142373/1000000)⟩, ⟨areaIndex (1,2,5),true,(354937/1000000)⟩, ⟨areaIndex (3,4,9),true,(192487/500000)⟩,
   ⟨areaIndex (2,4,9),true,(360963/1000000)⟩, ⟨areaIndex (2,4,7),true,(165003/500000)⟩, ⟨areaIndex (2,3,8),true,(294271/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(91497/200000)⟩, ⟨areaIndex (1,3,9),true,(341487/1000000)⟩, ⟨areaIndex (1,2,3),true,(354937/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(313839/1000000)⟩, ⟨areaIndex (0,3,5),true,(118399/250000)⟩, ⟨areaIndex (4,8,9),true,(3153/25000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[195, 225, 232, 24, 230, 21, 217],⟨areaIndex (4,5,7),true,(983/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[192, 39, 15, 24, 252, 11, 242],⟨areaIndex (0,5,8),true,(173033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[142, 39, 2, 16, 237, 5, 220],⟨areaIndex (2,8,9),true,(143291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[189, 210, 19, 37, 237, 220, 5],⟨areaIndex (3,4,8),true,(14259/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[190, 211, 20, 38, 10, 3, 213],⟨areaIndex (4,7,8),true,(129919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[190, 27, 9, 230, 259, 258, 257],⟨areaIndex (0,1,7),true,(124529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[191, 28, 10, 231, 14, 31],⟨areaIndex (1,2,7),true,(43001/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[192, 3, 228, 12, 261, 260, 259],⟨areaIndex (0,1,8),true,(52929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[193, 4, 229, 13, 9, 241, 238],⟨areaIndex (1,5,8),true,(4593/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[190, 218, 222, 31, 22, 220, 216],⟨areaIndex (5,7,8),true,(1089/10000)⟩⟩,
   .regular ⟨.polynomial 0,[224, 5],⟨areaIndex (2,3,4),true,(729769/1000000)⟩⟩, .regular ⟨.polynomial 57,[225, 1],⟨areaIndex (2,3,5),true,(567/800)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(567/800)⟩, ⟨areaIndex (2,3,4),true,(729769/1000000)⟩, ⟨areaIndex (5,7,8),true,(1089/10000)⟩,
   ⟨areaIndex (1,5,8),true,(4593/20000)⟩, ⟨areaIndex (0,1,8),true,(52929/500000)⟩, ⟨areaIndex (1,2,7),true,(43001/250000)⟩,
   ⟨areaIndex (0,1,7),true,(124529/1000000)⟩, ⟨areaIndex (4,7,8),true,(129919/1000000)⟩, ⟨areaIndex (3,4,8),true,(14259/62500)⟩,
   ⟨areaIndex (2,8,9),true,(143291/1000000)⟩, ⟨areaIndex (0,5,8),true,(173033/1000000)⟩, ⟨areaIndex (4,5,7),true,(983/10000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 58,[255, 10, 25],⟨areaIndex (0,3,5),true,(238843/500000)⟩⟩, .regular ⟨.polynomial 2,[6, 245, 238],⟨areaIndex (1,2,3),true,(89501/250000)⟩⟩,
   .regular ⟨.polynomial 37,[235, 32, 9],⟨areaIndex (2,4,7),true,(33119/100000)⟩⟩, .regular ⟨.polynomial 38,[236, 12, 26],⟨areaIndex (2,4,9),true,(362411/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[35, 13, 223],⟨areaIndex (2,5,9),true,(178293/500000)⟩⟩, .regular ⟨.polynomial 40,[3, 38, 18, 6, 163],⟨areaIndex (1,2,4),true,(332891/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[4, 3, 0, 243, 203],⟨areaIndex (1,2,7),true,(34917/200000)⟩⟩, .regular ⟨.polynomial 8,[272, 15, 262, 253, 219],⟨areaIndex (1,3,8),true,(66003/500000)⟩⟩,
   .regular ⟨.polynomial 9,[254, 245, 252, 9, 215],⟨areaIndex (3,4,7),true,(199133/1000000)⟩⟩, .regular ⟨.polynomial 42,[3, 238, 251, 10, 212],⟨areaIndex (2,4,5),true,(60433/500000)⟩⟩,
   .regular ⟨.polynomial 60,[273, 10, 9, 23, 212],⟨areaIndex (0,2,5),true,(237799/1000000)⟩⟩, .regular ⟨.polynomial 43,[9, 38, 12, 15, 5, 266, 214],⟨areaIndex (0,2,8),true,(2793/15625)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(2793/15625)⟩, ⟨areaIndex (0,2,5),true,(237799/1000000)⟩, ⟨areaIndex (2,4,5),true,(60433/500000)⟩,
   ⟨areaIndex (3,4,7),true,(199133/1000000)⟩, ⟨areaIndex (1,3,8),true,(66003/500000)⟩, ⟨areaIndex (1,2,7),true,(34917/200000)⟩,
   ⟨areaIndex (1,2,4),true,(332891/1000000)⟩, ⟨areaIndex (2,5,9),true,(178293/500000)⟩, ⟨areaIndex (2,4,9),true,(362411/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(33119/100000)⟩, ⟨areaIndex (1,2,3),true,(89501/250000)⟩, ⟨areaIndex (0,3,5),true,(238843/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 44,[2, 4, 235, 10, 245, 257, 215],⟨areaIndex (2,5,8),true,(30297/250000)⟩⟩, .regular ⟨.polynomial 45,[10, 5, 20, 11, 246, 257, 216],⟨areaIndex (2,7,8),true,(22113/200000)⟩⟩,
   .regular ⟨.polynomial 13,[269, 10, 238, 272, 35, 247, 211],⟨areaIndex (0,8,9),true,(172413/1000000)⟩⟩, .regular ⟨.polynomial 47,[7, 10, 239, 28, 34, 2, 173],⟨areaIndex (1,8,9),true,(103353/500000)⟩⟩,
   .regular ⟨.polynomial 61,[275, 239, 15, 249, 5, 24, 174],⟨areaIndex (0,4,8),true,(73319/500000)⟩⟩, .regular ⟨.polynomial 48,[15, 240, 262, 250, 30, 25, 175],⟨areaIndex (1,4,8),true,(9559/50000)⟩⟩,
   .regular ⟨.polynomial 50,[264, 237, 32, 21, 37, 241, 217],⟨areaIndex (3,5,8),true,(213011/1000000)⟩⟩, .regular ⟨.polynomial 20,[17, 240, 265, 249, 13, 244, 216],⟨areaIndex (1,7,9),true,(157137/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[21, 239, 249, 29, 10, 244, 178],⟨areaIndex (4,8,9),true,(126699/1000000)⟩⟩, .regular ⟨.polynomial 52,[276, 31, 2],⟨areaIndex (0,3,5),true,(119761/250000)⟩⟩,
   .regular ⟨.polynomial 62,[5, 7, 1],⟨areaIndex (0,4,9),true,(1783/4000)⟩⟩, .regular ⟨.polynomial 25,[16, 267, 260],⟨areaIndex (1,2,3),true,(72117/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(72117/200000)⟩, ⟨areaIndex (0,4,9),true,(1783/4000)⟩, ⟨areaIndex (0,3,5),true,(119761/250000)⟩,
   ⟨areaIndex (4,8,9),true,(126699/1000000)⟩, ⟨areaIndex (1,7,9),true,(157137/1000000)⟩, ⟨areaIndex (3,5,8),true,(213011/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(9559/50000)⟩, ⟨areaIndex (0,4,8),true,(73319/500000)⟩, ⟨areaIndex (1,8,9),true,(103353/500000)⟩,
   ⟨areaIndex (0,8,9),true,(172413/1000000)⟩, ⟨areaIndex (2,7,8),true,(22113/200000)⟩, ⟨areaIndex (2,5,8),true,(30297/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 27,[268, 4, 249],⟨areaIndex (1,3,9),true,(343137/1000000)⟩⟩, .regular ⟨.polynomial 54,[7, 37, 32],⟨areaIndex (1,4,7),true,(28967/62500)⟩⟩,
   .regular ⟨.polynomial 55,[263, 12, 252],⟨areaIndex (2,3,8),true,(59313/200000)⟩⟩, .regular ⟨.polynomial 56,[260, 13, 34],⟨areaIndex (2,4,7),true,(83371/250000)⟩⟩,
   .regular ⟨.polynomial 28,[261, 37, 7],⟨areaIndex (2,4,9),true,(36299/100000)⟩⟩, .regular ⟨.polynomial 29,[20, 254, 250],⟨areaIndex (3,4,9),true,(385133/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[6],⟨areaIndex (1,2,5),true,(72117/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[243, 39, 14, 286, 37, 275, 5],⟨areaIndex (1,7,8),true,(35813/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[239, 269, 276, 25, 36, 20, 287],⟨areaIndex (0,7,8),true,(53107/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[240, 270, 277, 26, 275, 23, 262],⟨areaIndex (4,5,7),true,(19687/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[237, 42, 16, 26, 297, 12, 287],⟨areaIndex (0,5,8),true,(87763/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[187, 42, 3, 17, 282, 6, 265],⟨areaIndex (2,8,9),true,(8999/62500)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(8999/62500)⟩, ⟨areaIndex (0,5,8),true,(87763/500000)⟩, ⟨areaIndex (4,5,7),true,(19687/200000)⟩,
   ⟨areaIndex (0,7,8),true,(53107/500000)⟩, ⟨areaIndex (1,7,8),true,(35813/250000)⟩, ⟨areaIndex (1,2,5),true,(72117/200000)⟩,
   ⟨areaIndex (3,4,9),true,(385133/1000000)⟩, ⟨areaIndex (2,4,9),true,(36299/100000)⟩, ⟨areaIndex (2,4,7),true,(83371/250000)⟩,
   ⟨areaIndex (2,3,8),true,(59313/200000)⟩, ⟨areaIndex (1,4,7),true,(28967/62500)⟩, ⟨areaIndex (1,3,9),true,(343137/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[234, 255, 20, 39, 282, 265, 6],⟨areaIndex (3,4,8),true,(228931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[235, 256, 21, 40, 11, 3, 258],⟨areaIndex (4,7,8),true,(32639/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[235, 29, 10, 275, 304, 303, 302],⟨areaIndex (0,1,7),true,(124847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[236, 30, 11, 276, 15, 33],⟨areaIndex (1,2,7),true,(176549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[237, 3, 273, 13, 9, 285, 282],⟨areaIndex (1,5,8),true,(57847/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[234, 262, 266, 32, 22, 264, 260],⟨areaIndex (5,7,8),true,(54541/500000)⟩⟩,
   .regular ⟨.polynomial 0,[268, 4],⟨areaIndex (2,3,4),true,(365203/500000)⟩⟩, .regular ⟨.polynomial 57,[269, 1],⟨areaIndex (2,3,5),true,(177233/250000)⟩⟩,
   .regular ⟨.polynomial 58,[299, 9, 25],⟨areaIndex (0,3,5),true,(481537/1000000)⟩⟩, .regular ⟨.polynomial 1,[28, 12, 7],⟨areaIndex (0,4,7),true,(23963/62500)⟩⟩,
   .regular ⟨.polynomial 2,[6, 290, 283],⟨areaIndex (1,2,3),true,(362549/1000000)⟩⟩, .regular ⟨.polynomial 37,[280, 33, 9],⟨areaIndex (2,4,7),true,(334121/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(334121/1000000)⟩, ⟨areaIndex (1,2,3),true,(362549/1000000)⟩, ⟨areaIndex (0,4,7),true,(23963/62500)⟩,
   ⟨areaIndex (0,3,5),true,(481537/1000000)⟩, ⟨areaIndex (2,3,5),true,(177233/250000)⟩, ⟨areaIndex (2,3,4),true,(365203/500000)⟩,
   ⟨areaIndex (5,7,8),true,(54541/500000)⟩, ⟨areaIndex (1,5,8),true,(57847/250000)⟩, ⟨areaIndex (1,2,7),true,(176549/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(124847/1000000)⟩, ⟨areaIndex (4,7,8),true,(32639/250000)⟩, ⟨areaIndex (3,4,8),true,(228931/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 39,[35, 12, 267],⟨areaIndex (2,5,9),true,(89543/250000)⟩⟩, .regular ⟨.polynomial 40,[2, 39, 18, 6, 207],⟨areaIndex (1,2,4),true,(338691/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[3, 2, 0, 287, 247],⟨areaIndex (1,2,7),true,(178213/1000000)⟩⟩, .regular ⟨.polynomial 8,[316, 14, 306, 297, 263],⟨areaIndex (1,3,8),true,(16521/125000)⟩⟩,
   .regular ⟨.polynomial 9,[298, 289, 296, 9, 259],⟨areaIndex (3,4,7),true,(99609/500000)⟩⟩, .regular ⟨.polynomial 10,[298, 290, 297, 9, 260],⟨areaIndex (3,5,7),true,(90101/500000)⟩⟩,
   .regular ⟨.polynomial 42,[4, 283, 296, 11, 257],⟨areaIndex (2,4,5),true,(24309/200000)⟩⟩, .regular ⟨.polynomial 60,[318, 11, 10, 24, 257],⟨areaIndex (0,2,5),true,(241943/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[1, 4, 279, 9, 289, 301, 259],⟨areaIndex (2,5,8),true,(121783/1000000)⟩⟩, .regular ⟨.polynomial 45,[9, 5, 19, 10, 290, 301, 260],⟨areaIndex (2,7,8),true,(111977/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 293, 279, 317, 35, 295, 255],⟨areaIndex (0,7,9),true,(13011/100000)⟩⟩, .regular ⟨.polynomial 47,[7, 10, 283, 28, 34, 2, 217],⟨areaIndex (1,8,9),true,(6537/31250)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(6537/31250)⟩, ⟨areaIndex (0,7,9),true,(13011/100000)⟩, ⟨areaIndex (2,7,8),true,(111977/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(121783/1000000)⟩, ⟨areaIndex (0,2,5),true,(241943/1000000)⟩, ⟨areaIndex (2,4,5),true,(24309/200000)⟩,
   ⟨areaIndex (3,5,7),true,(90101/500000)⟩, ⟨areaIndex (3,4,7),true,(99609/500000)⟩, ⟨areaIndex (1,3,8),true,(16521/125000)⟩,
   ⟨areaIndex (1,2,7),true,(178213/1000000)⟩, ⟨areaIndex (1,2,4),true,(338691/1000000)⟩, ⟨areaIndex (2,5,9),true,(89543/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 61,[319, 283, 15, 293, 4, 23, 218],⟨areaIndex (0,4,8),true,(29657/200000)⟩⟩, .regular ⟨.polynomial 48,[14, 284, 306, 294, 30, 24, 219],⟨areaIndex (1,4,8),true,(9669/50000)⟩⟩,
   .regular ⟨.polynomial 50,[308, 281, 32, 21, 37, 285, 261],⟨areaIndex (3,5,8),true,(53493/250000)⟩⟩, .regular ⟨.polynomial 20,[16, 284, 309, 293, 13, 288, 260],⟨areaIndex (1,7,9),true,(158261/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[21, 283, 293, 28, 9, 288, 222],⟨areaIndex (4,8,9),true,(31761/250000)⟩⟩, .regular ⟨.polynomial 52,[320, 30, 2],⟨areaIndex (0,3,5),true,(241249/500000)⟩⟩,
   .regular ⟨.polynomial 23,[322, 7, 291],⟨areaIndex (0,3,9),true,(31611/100000)⟩⟩, .regular ⟨.polynomial 25,[16, 311, 304],⟨areaIndex (1,2,3),true,(364213/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[312, 4, 293],⟨areaIndex (1,3,9),true,(344261/1000000)⟩⟩, .regular ⟨.polynomial 54,[7, 37, 31],⟨areaIndex (1,4,7),true,(116797/250000)⟩⟩,
   .regular ⟨.polynomial 55,[307, 12, 296],⟨areaIndex (2,3,8),true,(297977/1000000)⟩⟩, .regular ⟨.polynomial 56,[304, 13, 33],⟨areaIndex (2,4,7),true,(335533/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(335533/1000000)⟩, ⟨areaIndex (2,3,8),true,(297977/1000000)⟩, ⟨areaIndex (1,4,7),true,(116797/250000)⟩,
   ⟨areaIndex (1,3,9),true,(344261/1000000)⟩, ⟨areaIndex (1,2,3),true,(364213/1000000)⟩, ⟨areaIndex (0,3,9),true,(31611/100000)⟩,
   ⟨areaIndex (0,3,5),true,(241249/500000)⟩, ⟨areaIndex (4,8,9),true,(31761/250000)⟩, ⟨areaIndex (1,7,9),true,(158261/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(53493/250000)⟩, ⟨areaIndex (1,4,8),true,(9669/50000)⟩, ⟨areaIndex (0,4,8),true,(29657/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 28,[305, 36, 7],⟨areaIndex (2,4,9),true,(91007/250000)⟩⟩, .regular ⟨.polynomial 63,[16, 15, 31],⟨areaIndex (2,5,7),true,(171421/500000)⟩⟩,
   .regular ⟨.polynomial 29,[21, 299, 295],⟨areaIndex (3,4,9),true,(192609/500000)⟩⟩, .regular ⟨.polynomial 32,[7],⟨areaIndex (1,2,5),true,(364213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[288, 39, 15, 331, 37, 320, 6],⟨areaIndex (1,7,8),true,(143787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[284, 314, 321, 26, 319, 22, 306],⟨areaIndex (4,5,7),true,(49263/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[281, 41, 16, 26, 341, 12, 331],⟨areaIndex (0,5,8),true,(177223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[231, 41, 2, 17, 326, 6, 309],⟨areaIndex (2,8,9),true,(144371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[278, 299, 20, 39, 326, 309, 5],⟨areaIndex (3,4,8),true,(14343/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[279, 300, 21, 40, 11, 3, 302],⟨areaIndex (4,7,8),true,(26191/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[279, 29, 10, 319, 348, 347, 346],⟨areaIndex (0,1,7),true,(62517/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[280, 30, 11, 320, 15, 33],⟨areaIndex (1,2,7),true,(89731/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(89731/500000)⟩, ⟨areaIndex (0,1,7),true,(62517/500000)⟩, ⟨areaIndex (4,7,8),true,(26191/200000)⟩,
   ⟨areaIndex (3,4,8),true,(14343/62500)⟩, ⟨areaIndex (2,8,9),true,(144371/1000000)⟩, ⟨areaIndex (0,5,8),true,(177223/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(49263/500000)⟩, ⟨areaIndex (1,7,8),true,(143787/1000000)⟩, ⟨areaIndex (1,2,5),true,(364213/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(192609/500000)⟩, ⟨areaIndex (2,5,7),true,(171421/500000)⟩, ⟨areaIndex (2,4,9),true,(91007/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[281, 3, 317, 13, 350, 349, 348],⟨areaIndex (0,1,8),true,(105913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[282, 4, 318, 14, 9, 330, 327],⟨areaIndex (1,5,8),true,(116263/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,4, false⟩,[244, 32, 12, 323, 300, 298, 339],⟨areaIndex (0,4,7),false,(729543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[280, 308, 312, 34, 24, 310, 306],⟨areaIndex (5,7,8),true,(10921/100000)⟩⟩,
   .regular ⟨.polynomial 0,[314, 6],⟨areaIndex (2,3,4),true,(146161/200000)⟩⟩, .regular ⟨.polynomial 57,[315, 1],⟨areaIndex (2,3,5),true,(35453/50000)⟩⟩,
   .regular ⟨.polynomial 58,[345, 11, 27],⟨areaIndex (0,3,5),true,(96839/200000)⟩⟩, .regular ⟨.polynomial 2,[7, 335, 328],⟨areaIndex (1,2,3),true,(182731/500000)⟩⟩,
   .regular ⟨.polynomial 37,[325, 34, 10],⟨areaIndex (2,4,7),true,(83983/250000)⟩⟩, .regular ⟨.polynomial 38,[326, 13, 28],⟨areaIndex (2,4,9),true,(72883/200000)⟩⟩,
   .regular ⟨.polynomial 39,[37, 14, 313],⟨areaIndex (2,5,9),true,(179577/500000)⟩⟩, .regular ⟨.polynomial 40,[3, 40, 19, 6, 253],⟨areaIndex (1,2,4),true,(68487/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(68487/200000)⟩, ⟨areaIndex (2,5,9),true,(179577/500000)⟩, ⟨areaIndex (2,4,9),true,(72883/200000)⟩,
   ⟨areaIndex (2,4,7),true,(83983/250000)⟩, ⟨areaIndex (1,2,3),true,(182731/500000)⟩, ⟨areaIndex (0,3,5),true,(96839/200000)⟩,
   ⟨areaIndex (2,3,5),true,(35453/50000)⟩, ⟨areaIndex (2,3,4),true,(146161/200000)⟩, ⟨areaIndex (5,7,8),true,(10921/100000)⟩,
   ⟨areaIndex (0,4,7),false,(729543/1000000)⟩, ⟨areaIndex (1,5,8),true,(116263/500000)⟩, ⟨areaIndex (0,1,8),true,(105913/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 59,[4, 3, 0, 333, 293],⟨areaIndex (1,2,7),true,(11283/62500)⟩⟩, .regular ⟨.polynomial 8,[362, 16, 352, 343, 309],⟨areaIndex (1,3,8),true,(33071/250000)⟩⟩,
   .regular ⟨.polynomial 9,[344, 335, 342, 9, 305],⟨areaIndex (3,4,7),true,(24909/125000)⟩⟩, .regular ⟨.polynomial 42,[3, 328, 341, 10, 302],⟨areaIndex (2,4,5),true,(121981/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[363, 10, 9, 24, 302],⟨areaIndex (0,2,5),true,(244697/1000000)⟩⟩, .regular ⟨.polynomial 43,[9, 40, 12, 16, 5, 356, 304],⟨areaIndex (0,2,8),true,(182757/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[2, 4, 325, 10, 335, 347, 305],⟨areaIndex (2,5,8),true,(61083/500000)⟩⟩, .regular ⟨.polynomial 45,[10, 5, 21, 11, 336, 347, 306],⟨areaIndex (2,7,8),true,(112877/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[359, 10, 328, 362, 37, 337, 301],⟨areaIndex (0,8,9),true,(86439/500000)⟩⟩, .regular ⟨.polynomial 47,[7, 10, 329, 29, 36, 2, 263],⟨areaIndex (1,8,9),true,(42157/200000)⟩⟩,
   .regular ⟨.polynomial 61,[365, 329, 15, 339, 5, 25, 264],⟨areaIndex (0,4,8),true,(149403/1000000)⟩⟩, .regular ⟨.polynomial 48,[15, 330, 352, 340, 31, 26, 265],⟨areaIndex (1,4,8),true,(97409/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(97409/500000)⟩, ⟨areaIndex (0,4,8),true,(149403/1000000)⟩, ⟨areaIndex (1,8,9),true,(42157/200000)⟩,
   ⟨areaIndex (0,8,9),true,(86439/500000)⟩, ⟨areaIndex (2,7,8),true,(112877/1000000)⟩, ⟨areaIndex (2,5,8),true,(61083/500000)⟩,
   ⟨areaIndex (0,2,8),true,(182757/1000000)⟩, ⟨areaIndex (0,2,5),true,(244697/1000000)⟩, ⟨areaIndex (2,4,5),true,(121981/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(24909/125000)⟩, ⟨areaIndex (1,3,8),true,(33071/250000)⟩, ⟨areaIndex (1,2,7),true,(11283/62500)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 50,[354, 327, 33, 22, 39, 331, 307],⟨areaIndex (3,5,8),true,(214601/1000000)⟩⟩, .regular ⟨.polynomial 20,[17, 330, 355, 339, 13, 334, 306],⟨areaIndex (1,7,9),true,(19873/125000)⟩⟩,
   .regular ⟨.polynomial 51,[21, 329, 339, 30, 10, 334, 268],⟨areaIndex (4,8,9),true,(127259/1000000)⟩⟩, .regular ⟨.polynomial 52,[366, 32, 2],⟨areaIndex (0,3,5),true,(60603/125000)⟩⟩,
   .regular ⟨.polynomial 62,[5, 7, 1],⟨areaIndex (0,4,9),true,(22477/50000)⟩⟩, .regular ⟨.polynomial 25,[16, 357, 350],⟨areaIndex (1,2,3),true,(5727/15625)⟩⟩,
   .regular ⟨.polynomial 27,[358, 4, 339],⟨areaIndex (1,3,9),true,(43123/125000)⟩⟩, .regular ⟨.polynomial 54,[7, 38, 33],⟨areaIndex (1,4,7),true,(11739/25000)⟩⟩,
   .regular ⟨.polynomial 55,[353, 12, 342],⟨areaIndex (2,3,8),true,(298877/1000000)⟩⟩, .regular ⟨.polynomial 56,[350, 13, 35],⟨areaIndex (2,4,7),true,(5263/15625)⟩⟩,
   .regular ⟨.polynomial 28,[351, 38, 7],⟨areaIndex (2,4,9),true,(36463/100000)⟩⟩, .regular ⟨.polynomial 29,[20, 344, 340],⟨areaIndex (3,4,9),true,(48159/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(48159/125000)⟩, ⟨areaIndex (2,4,9),true,(36463/100000)⟩, ⟨areaIndex (2,4,7),true,(5263/15625)⟩,
   ⟨areaIndex (2,3,8),true,(298877/1000000)⟩, ⟨areaIndex (1,4,7),true,(11739/25000)⟩, ⟨areaIndex (1,3,9),true,(43123/125000)⟩,
   ⟨areaIndex (1,2,3),true,(5727/15625)⟩, ⟨areaIndex (0,4,9),true,(22477/50000)⟩, ⟨areaIndex (0,3,5),true,(60603/125000)⟩,
   ⟨areaIndex (4,8,9),true,(127259/1000000)⟩, ⟨areaIndex (1,7,9),true,(19873/125000)⟩, ⟨areaIndex (3,5,8),true,(214601/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 32,[6],⟨areaIndex (1,2,5),true,(5727/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[333, 40, 14, 376, 38, 365, 5],⟨areaIndex (1,7,8),true,(144127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[329, 359, 366, 25, 37, 20, 377],⟨areaIndex (0,7,8),true,(53379/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[330, 360, 367, 26, 365, 23, 352],⟨areaIndex (4,5,7),true,(12323/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[327, 43, 16, 26, 387, 12, 377],⟨areaIndex (0,5,8),true,(44589/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[277, 43, 3, 17, 372, 6, 355],⟨areaIndex (2,8,9),true,(144607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[324, 345, 20, 40, 372, 355, 6],⟨areaIndex (3,4,8),true,(57463/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[325, 346, 21, 41, 11, 3, 348],⟨areaIndex (4,7,8),true,(13121/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[325, 29, 10, 365, 394, 393, 392],⟨areaIndex (0,1,7),true,(125153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[326, 30, 11, 366, 15, 33],⟨areaIndex (1,2,7),true,(45333/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[327, 3, 363, 13, 9, 375, 372],⟨areaIndex (1,5,8),true,(233257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[324, 352, 356, 32, 22, 354, 350],⟨areaIndex (5,7,8),true,(21859/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(21859/200000)⟩, ⟨areaIndex (1,5,8),true,(233257/1000000)⟩, ⟨areaIndex (1,2,7),true,(45333/250000)⟩,
   ⟨areaIndex (0,1,7),true,(125153/1000000)⟩, ⟨areaIndex (4,7,8),true,(13121/100000)⟩, ⟨areaIndex (3,4,8),true,(57463/250000)⟩,
   ⟨areaIndex (2,8,9),true,(144607/1000000)⟩, ⟨areaIndex (0,5,8),true,(44589/250000)⟩, ⟨areaIndex (4,5,7),true,(12323/125000)⟩,
   ⟨areaIndex (0,7,8),true,(53379/500000)⟩, ⟨areaIndex (1,7,8),true,(144127/1000000)⟩, ⟨areaIndex (1,2,5),true,(5727/15625)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 0,[358, 4],⟨areaIndex (2,3,4),true,(36553/50000)⟩⟩, .regular ⟨.polynomial 57,[359, 1],⟨areaIndex (2,3,5),true,(141829/200000)⟩⟩,
   .regular ⟨.polynomial 58,[389, 9, 25],⟨areaIndex (0,3,5),true,(485957/1000000)⟩⟩, .regular ⟨.polynomial 1,[28, 12, 7],⟨areaIndex (0,4,7),true,(387371/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 380, 373],⟨areaIndex (1,2,3),true,(91833/250000)⟩⟩, .regular ⟨.polynomial 37,[370, 33, 9],⟨areaIndex (2,4,7),true,(337087/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[35, 12, 357],⟨areaIndex (2,5,9),true,(359773/1000000)⟩⟩, .regular ⟨.polynomial 40,[2, 39, 18, 6, 297],⟨areaIndex (1,2,4),true,(34483/100000)⟩⟩,
   .regular ⟨.polynomial 59,[3, 2, 0, 377, 337],⟨areaIndex (1,2,7),true,(182017/1000000)⟩⟩, .regular ⟨.polynomial 8,[406, 14, 396, 387, 353],⟨areaIndex (1,3,8),true,(132359/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[388, 379, 386, 9, 349],⟨areaIndex (3,4,7),true,(99653/500000)⟩⟩, .regular ⟨.polynomial 42,[3, 372, 385, 10, 346],⟨areaIndex (2,4,5),true,(6113/50000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(6113/50000)⟩, ⟨areaIndex (3,4,7),true,(99653/500000)⟩, ⟨areaIndex (1,3,8),true,(132359/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(182017/1000000)⟩, ⟨areaIndex (1,2,4),true,(34483/100000)⟩, ⟨areaIndex (2,5,9),true,(359773/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(337087/1000000)⟩, ⟨areaIndex (1,2,3),true,(91833/250000)⟩, ⟨areaIndex (0,4,7),true,(387371/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(485957/1000000)⟩, ⟨areaIndex (2,3,5),true,(141829/200000)⟩, ⟨areaIndex (2,3,4),true,(36553/50000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 60,[407, 10, 9, 23, 346],⟨areaIndex (0,2,5),true,(24649/100000)⟩⟩, .regular ⟨.polynomial 44,[1, 3, 368, 8, 378, 390, 348],⟨areaIndex (2,5,8),true,(30603/250000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 4, 18, 9, 379, 390, 349],⟨areaIndex (2,7,8),true,(56727/500000)⟩⟩, .regular ⟨.polynomial 46,[11, 382, 368, 406, 34, 384, 344],⟨areaIndex (0,7,9),true,(16369/125000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 9, 372, 27, 33, 2, 306],⟨areaIndex (1,8,9),true,(6619/31250)⟩⟩, .regular ⟨.polynomial 61,[408, 372, 14, 382, 4, 22, 307],⟨areaIndex (0,4,8),true,(18767/125000)⟩⟩,
   .regular ⟨.polynomial 48,[13, 373, 395, 383, 29, 23, 308],⟨areaIndex (1,4,8),true,(195743/1000000)⟩⟩, .regular ⟨.polynomial 50,[397, 370, 31, 20, 36, 374, 350],⟨areaIndex (3,5,8),true,(43001/200000)⟩⟩,
   .regular ⟨.polynomial 20,[15, 373, 398, 382, 12, 377, 349],⟨areaIndex (1,7,9),true,(159447/1000000)⟩⟩, .regular ⟨.polynomial 51,[20, 372, 382, 27, 9, 377, 311],⟨areaIndex (4,8,9),true,(25479/200000)⟩⟩,
   .regular ⟨.polynomial 52,[409, 29, 2],⟨areaIndex (0,3,5),true,(486361/1000000)⟩⟩, .regular ⟨.polynomial 23,[411, 7, 380],⟨areaIndex (0,3,9),true,(39619/125000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(39619/125000)⟩, ⟨areaIndex (0,3,5),true,(486361/1000000)⟩, ⟨areaIndex (4,8,9),true,(25479/200000)⟩,
   ⟨areaIndex (1,7,9),true,(159447/1000000)⟩, ⟨areaIndex (3,5,8),true,(43001/200000)⟩, ⟨areaIndex (1,4,8),true,(195743/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(18767/125000)⟩, ⟨areaIndex (1,8,9),true,(6619/31250)⟩, ⟨areaIndex (0,7,9),true,(16369/125000)⟩,
   ⟨areaIndex (2,7,8),true,(56727/500000)⟩, ⟨areaIndex (2,5,8),true,(30603/250000)⟩, ⟨areaIndex (0,2,5),true,(24649/100000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 25,[15, 400, 393],⟨areaIndex (1,2,3),true,(368017/1000000)⟩⟩, .regular ⟨.polynomial 27,[401, 4, 382],⟨areaIndex (1,3,9),true,(345447/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[7, 36, 30],⟨areaIndex (1,4,7),true,(11777/25000)⟩⟩, .regular ⟨.polynomial 55,[396, 12, 385],⟨areaIndex (2,3,8),true,(149727/500000)⟩⟩,
   .regular ⟨.polynomial 56,[393, 13, 32],⟨areaIndex (2,4,7),true,(5276/15625)⟩⟩, .regular ⟨.polynomial 28,[394, 35, 7],⟨areaIndex (2,4,9),true,(182501/500000)⟩⟩,
   .regular ⟨.polynomial 29,[19, 387, 383],⟨areaIndex (3,4,9),true,(192653/500000)⟩⟩, .regular ⟨.polynomial 32,[6],⟨areaIndex (1,2,5),true,(368017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[376, 37, 14, 419, 35, 408, 5],⟨areaIndex (1,7,8),true,(18043/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[372, 402, 409, 24, 407, 21, 394],⟨areaIndex (4,5,7),true,(49311/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[369, 39, 15, 24, 429, 11, 419],⟨areaIndex (0,5,8),true,(179097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[319, 39, 2, 16, 414, 5, 397],⟨areaIndex (2,8,9),true,(36189/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(36189/250000)⟩, ⟨areaIndex (0,5,8),true,(179097/1000000)⟩, ⟨areaIndex (4,5,7),true,(49311/500000)⟩,
   ⟨areaIndex (1,7,8),true,(18043/125000)⟩, ⟨areaIndex (1,2,5),true,(368017/1000000)⟩, ⟨areaIndex (3,4,9),true,(192653/500000)⟩,
   ⟨areaIndex (2,4,9),true,(182501/500000)⟩, ⟨areaIndex (2,4,7),true,(5276/15625)⟩, ⟨areaIndex (2,3,8),true,(149727/500000)⟩,
   ⟨areaIndex (1,4,7),true,(11777/25000)⟩, ⟨areaIndex (1,3,9),true,(345447/1000000)⟩, ⟨areaIndex (1,2,3),true,(368017/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[366, 387, 19, 37, 414, 397, 5],⟨areaIndex (3,4,8),true,(115043/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[367, 388, 20, 38, 10, 3, 390],⟨areaIndex (4,7,8),true,(65687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[367, 27, 9, 407, 436, 435, 434],⟨areaIndex (0,1,7),true,(125229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[368, 28, 10, 408, 14, 31],⟨areaIndex (1,2,7),true,(36507/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[369, 3, 405, 12, 438, 437, 436],⟨areaIndex (0,1,8),true,(21187/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[370, 4, 406, 13, 9, 418, 415],⟨areaIndex (1,5,8),true,(233729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[367, 395, 399, 31, 22, 397, 393],⟨areaIndex (5,7,8),true,(109349/1000000)⟩⟩, .regular ⟨.polynomial 0,[401, 5],⟨areaIndex (2,3,4),true,(91403/125000)⟩⟩,
   .regular ⟨.polynomial 57,[402, 1],⟨areaIndex (2,3,5),true,(709199/1000000)⟩⟩, .regular ⟨.polynomial 58,[432, 10, 25],⟨areaIndex (0,3,5),true,(243551/500000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 422, 415],⟨areaIndex (1,2,3),true,(73707/200000)⟩⟩, .regular ⟨.polynomial 37,[412, 32, 9],⟨areaIndex (2,4,7),true,(84457/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(84457/250000)⟩, ⟨areaIndex (1,2,3),true,(73707/200000)⟩, ⟨areaIndex (0,3,5),true,(243551/500000)⟩,
   ⟨areaIndex (2,3,5),true,(709199/1000000)⟩, ⟨areaIndex (2,3,4),true,(91403/125000)⟩, ⟨areaIndex (5,7,8),true,(109349/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(233729/1000000)⟩, ⟨areaIndex (0,1,8),true,(21187/200000)⟩, ⟨areaIndex (1,2,7),true,(36507/200000)⟩,
   ⟨areaIndex (0,1,7),true,(125229/1000000)⟩, ⟨areaIndex (4,7,8),true,(65687/500000)⟩, ⟨areaIndex (3,4,8),true,(115043/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 38,[413, 12, 26],⟨areaIndex (2,4,9),true,(365151/1000000)⟩⟩, .regular ⟨.polynomial 39,[35, 13, 400],⟨areaIndex (2,5,9),true,(45021/125000)⟩⟩,
   .regular ⟨.polynomial 40,[3, 38, 18, 6, 340],⟨areaIndex (1,2,4),true,(86593/250000)⟩⟩, .regular ⟨.polynomial 59,[4, 3, 0, 420, 380],⟨areaIndex (1,2,7),true,(182977/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[449, 15, 439, 430, 396],⟨areaIndex (1,3,8),true,(132407/1000000)⟩⟩, .regular ⟨.polynomial 9,[431, 422, 429, 9, 392],⟨areaIndex (3,4,7),true,(6229/31250)⟩⟩,
   .regular ⟨.polynomial 10,[431, 423, 430, 9, 393],⟨areaIndex (3,5,7),true,(90119/500000)⟩⟩, .regular ⟨.polynomial 42,[4, 416, 429, 11, 390],⟨areaIndex (2,4,5),true,(3061/25000)⟩⟩,
   .regular ⟨.polynomial 60,[451, 11, 10, 24, 390],⟨areaIndex (0,2,5),true,(247651/1000000)⟩⟩, .regular ⟨.polynomial 43,[10, 39, 13, 16, 6, 444, 392],⟨areaIndex (0,2,8),true,(92253/500000)⟩⟩,
   .regular ⟨.polynomial 44,[2, 5, 413, 11, 423, 435, 393],⟨areaIndex (2,5,8),true,(12257/100000)⟩⟩, .regular ⟨.polynomial 45,[11, 6, 21, 12, 424, 435, 394],⟨areaIndex (2,7,8),true,(56913/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(56913/500000)⟩, ⟨areaIndex (2,5,8),true,(12257/100000)⟩, ⟨areaIndex (0,2,8),true,(92253/500000)⟩,
   ⟨areaIndex (0,2,5),true,(247651/1000000)⟩, ⟨areaIndex (2,4,5),true,(3061/25000)⟩, ⟨areaIndex (3,5,7),true,(90119/500000)⟩,
   ⟨areaIndex (3,4,7),true,(6229/31250)⟩, ⟨areaIndex (1,3,8),true,(132407/1000000)⟩, ⟨areaIndex (1,2,7),true,(182977/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(86593/250000)⟩, ⟨areaIndex (2,5,9),true,(45021/125000)⟩, ⟨areaIndex (2,4,9),true,(365151/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 13,[447, 11, 416, 450, 36, 425, 389],⟨areaIndex (0,8,9),true,(173049/1000000)⟩⟩, .regular ⟨.polynomial 47,[8, 11, 417, 29, 35, 2, 351],⟨areaIndex (1,8,9),true,(106233/500000)⟩⟩,
   .regular ⟨.polynomial 61,[453, 417, 16, 427, 5, 25, 352],⟨areaIndex (0,4,8),true,(37653/250000)⟩⟩, .regular ⟨.polynomial 48,[16, 418, 440, 428, 31, 26, 353],⟨areaIndex (1,4,8),true,(98169/500000)⟩⟩,
   .regular ⟨.polynomial 50,[442, 415, 33, 22, 38, 419, 395],⟨areaIndex (3,5,8),true,(107633/500000)⟩⟩, .regular ⟨.polynomial 20,[18, 418, 443, 427, 14, 422, 394],⟨areaIndex (1,7,9),true,(31949/200000)⟩⟩,
   .regular ⟨.polynomial 51,[22, 417, 427, 30, 10, 422, 356],⟨areaIndex (4,8,9),true,(63741/500000)⟩⟩, .regular ⟨.polynomial 52,[454, 32, 2],⟨areaIndex (0,3,5),true,(487363/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[5, 7, 1],⟨areaIndex (0,4,9),true,(451143/1000000)⟩⟩, .regular ⟨.polynomial 25,[17, 445, 438],⟨areaIndex (1,2,3),true,(368977/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[446, 4, 427],⟨areaIndex (1,3,9),true,(69149/200000)⟩⟩, .regular ⟨.polynomial 54,[7, 38, 33],⟨areaIndex (1,4,7),true,(59007/125000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(59007/125000)⟩, ⟨areaIndex (1,3,9),true,(69149/200000)⟩, ⟨areaIndex (1,2,3),true,(368977/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(451143/1000000)⟩, ⟨areaIndex (0,3,5),true,(487363/1000000)⟩, ⟨areaIndex (4,8,9),true,(63741/500000)⟩,
   ⟨areaIndex (1,7,9),true,(31949/200000)⟩, ⟨areaIndex (3,5,8),true,(107633/500000)⟩, ⟨areaIndex (1,4,8),true,(98169/500000)⟩,
   ⟨areaIndex (0,4,8),true,(37653/250000)⟩, ⟨areaIndex (1,8,9),true,(106233/500000)⟩, ⟨areaIndex (0,8,9),true,(173049/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 55,[441, 12, 430],⟨areaIndex (2,3,8),true,(149913/500000)⟩⟩, .regular ⟨.polynomial 56,[438, 13, 35],⟨areaIndex (2,4,7),true,(1691/5000)⟩⟩,
   .regular ⟨.polynomial 28,[439, 38, 7],⟨areaIndex (2,4,9),true,(182619/500000)⟩⟩, .regular ⟨.polynomial 63,[16, 15, 32],⟨areaIndex (2,5,7),true,(69149/200000)⟩⟩,
   .regular ⟨.polynomial 29,[22, 433, 429],⟨areaIndex (3,4,9),true,(24083/62500)⟩⟩, .regular ⟨.polynomial 32,[7],⟨areaIndex (1,2,5),true,(368977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[422, 41, 15, 465, 39, 454, 6],⟨areaIndex (1,7,8),true,(36121/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[418, 448, 455, 27, 38, 21, 466],⟨areaIndex (0,7,8),true,(21399/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[419, 449, 456, 28, 454, 24, 441],⟨areaIndex (4,5,7),true,(49323/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[416, 44, 17, 28, 476, 13, 466],⟨areaIndex (0,5,8),true,(179579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[366, 44, 3, 18, 461, 7, 444],⟨areaIndex (2,8,9),true,(144851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[413, 434, 21, 41, 461, 444, 6],⟨areaIndex (3,4,8),true,(230237/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(230237/1000000)⟩, ⟨areaIndex (2,8,9),true,(144851/1000000)⟩, ⟨areaIndex (0,5,8),true,(179579/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(49323/500000)⟩, ⟨areaIndex (0,7,8),true,(21399/200000)⟩, ⟨areaIndex (1,7,8),true,(36121/250000)⟩,
   ⟨areaIndex (1,2,5),true,(368977/1000000)⟩, ⟨areaIndex (3,4,9),true,(24083/62500)⟩, ⟨areaIndex (2,5,7),true,(69149/200000)⟩,
   ⟨areaIndex (2,4,9),true,(182619/500000)⟩, ⟨areaIndex (2,4,7),true,(1691/5000)⟩, ⟨areaIndex (2,3,8),true,(149913/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[414, 435, 22, 42, 12, 3, 437],⟨areaIndex (4,7,8),true,(131479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[414, 31, 11, 454, 483, 482, 481],⟨areaIndex (0,1,7),true,(62639/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[415, 32, 12, 455, 16, 35],⟨areaIndex (1,2,7),true,(11457/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[416, 3, 452, 14, 9, 464, 461],⟨areaIndex (1,5,8),true,(234033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,4, true⟩,[417, 4, 453, 15, 417],⟨areaIndex (3,4,8),false,(11591/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,5, false⟩,[379, 34, 13, 458, 434, 432],⟨areaIndex (0,5,7),false,(38459/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[415, 443, 447, 36, 25, 445, 441],⟨areaIndex (5,7,8),true,(13673/125000)⟩⟩, .regular ⟨.polynomial 0,[449, 6],⟨areaIndex (2,3,4),true,(731329/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[450, 1],⟨areaIndex (2,3,5),true,(354617/500000)⟩⟩, .regular ⟨.polynomial 58,[480, 11, 28],⟨areaIndex (0,3,5),true,(97569/200000)⟩⟩,
   .regular ⟨.polynomial 1,[31, 14, 9],⟨areaIndex (0,4,7),true,(194543/500000)⟩⟩, .regular ⟨.polynomial 2,[8, 471, 464],⟨areaIndex (1,2,3),true,(11541/31250)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(11541/31250)⟩, ⟨areaIndex (0,4,7),true,(194543/500000)⟩, ⟨areaIndex (0,3,5),true,(97569/200000)⟩,
   ⟨areaIndex (2,3,5),true,(354617/500000)⟩, ⟨areaIndex (2,3,4),true,(731329/1000000)⟩, ⟨areaIndex (5,7,8),true,(13673/125000)⟩,
   ⟨areaIndex (0,5,7),false,(38459/50000)⟩, ⟨areaIndex (3,4,8),false,(11591/25000)⟩, ⟨areaIndex (1,5,8),true,(234033/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(11457/62500)⟩, ⟨areaIndex (0,1,7),true,(62639/500000)⟩, ⟨areaIndex (4,7,8),true,(131479/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 37,[461, 36, 11],⟨areaIndex (2,4,7),true,(67661/200000)⟩⟩, .regular ⟨.polynomial 39,[38, 14, 448],⟨areaIndex (2,5,9),true,(360421/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[2, 42, 20, 6, 388],⟨areaIndex (1,2,4),true,(347367/1000000)⟩⟩, .regular ⟨.polynomial 59,[3, 2, 0, 468, 428],⟨areaIndex (1,2,7),true,(183597/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[497, 16, 487, 478, 444],⟨areaIndex (1,3,8),true,(66219/500000)⟩⟩, .regular ⟨.polynomial 9,[479, 470, 477, 9, 440],⟨areaIndex (3,4,7),true,(99671/500000)⟩⟩,
   .regular ⟨.polynomial 42,[3, 463, 476, 10, 437],⟨areaIndex (2,4,5),true,(30639/250000)⟩⟩, .regular ⟨.polynomial 64,[464, 36, 26, 458, 14],⟨areaIndex (4,5,9),true,(51431/500000)⟩⟩,
   .regular ⟨.polynomial 60,[499, 11, 10, 26, 438],⟨areaIndex (0,2,5),true,(62101/250000)⟩⟩, .regular ⟨.polynomial 44,[2, 4, 460, 9, 470, 482, 440],⟨areaIndex (2,5,8),true,(7667/62500)⟩⟩,
   .regular ⟨.polynomial 45,[9, 5, 21, 10, 471, 482, 441],⟨areaIndex (2,7,8),true,(57033/500000)⟩⟩, .regular ⟨.polynomial 46,[12, 474, 460, 498, 38, 476, 436],⟨areaIndex (0,7,9),true,(8207/62500)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(8207/62500)⟩, ⟨areaIndex (2,7,8),true,(57033/500000)⟩, ⟨areaIndex (2,5,8),true,(7667/62500)⟩,
   ⟨areaIndex (0,2,5),true,(62101/250000)⟩, ⟨areaIndex (4,5,9),true,(51431/500000)⟩, ⟨areaIndex (2,4,5),true,(30639/250000)⟩,
   ⟨areaIndex (3,4,7),true,(99671/500000)⟩, ⟨areaIndex (1,3,8),true,(66219/500000)⟩, ⟨areaIndex (1,2,7),true,(183597/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(347367/1000000)⟩, ⟨areaIndex (2,5,9),true,(360421/1000000)⟩, ⟨areaIndex (2,4,7),true,(67661/200000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 47,[7, 10, 464, 30, 37, 2, 398],⟨areaIndex (1,8,9),true,(21289/100000)⟩⟩, .regular ⟨.polynomial 61,[500, 464, 15, 474, 4, 25, 399],⟨areaIndex (0,4,8),true,(3773/25000)⟩⟩,
   .regular ⟨.polynomial 48,[14, 465, 487, 475, 32, 26, 400],⟨areaIndex (1,4,8),true,(196723/1000000)⟩⟩, .regular ⟨.polynomial 50,[489, 462, 34, 23, 40, 466, 442],⟨areaIndex (3,5,8),true,(215433/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[16, 465, 490, 474, 13, 469, 441],⟨areaIndex (1,7,9),true,(159937/1000000)⟩⟩, .regular ⟨.polynomial 51,[21, 464, 474, 30, 10, 469, 403],⟨areaIndex (4,8,9),true,(63769/500000)⟩⟩,
   .regular ⟨.polynomial 65,[501, 4, 30],⟨areaIndex (0,3,4),true,(474157/1000000)⟩⟩, .regular ⟨.polynomial 52,[502, 33, 3],⟨areaIndex (0,3,5),true,(122003/250000)⟩⟩,
   .regular ⟨.polynomial 23,[504, 8, 473],⟨areaIndex (0,3,9),true,(4958/15625)⟩⟩, .regular ⟨.polynomial 25,[17, 493, 486],⟨areaIndex (1,2,3),true,(369597/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[494, 5, 475],⟨areaIndex (1,3,9),true,(345937/1000000)⟩⟩, .regular ⟨.polynomial 54,[8, 40, 34],⟨areaIndex (1,4,7),true,(236343/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(236343/500000)⟩, ⟨areaIndex (1,3,9),true,(345937/1000000)⟩, ⟨areaIndex (1,2,3),true,(369597/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(4958/15625)⟩, ⟨areaIndex (0,3,5),true,(122003/250000)⟩, ⟨areaIndex (0,3,4),true,(474157/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(63769/500000)⟩, ⟨areaIndex (1,7,9),true,(159937/1000000)⟩, ⟨areaIndex (3,5,8),true,(215433/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(196723/1000000)⟩, ⟨areaIndex (0,4,8),true,(3773/25000)⟩, ⟨areaIndex (1,8,9),true,(21289/100000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 66,[9, 11, 6],⟨areaIndex (1,4,9),true,(537151/1000000)⟩⟩, .regular ⟨.polynomial 67,[450, 490, 19],⟨areaIndex (2,4,7),false,(141031/250000)⟩⟩,
   .regular ⟨.polynomial 55,[491, 15, 480],⟨areaIndex (2,3,8),true,(150033/500000)⟩⟩, .regular ⟨.polynomial 56,[488, 16, 38],⟨areaIndex (2,4,7),true,(67709/200000)⟩⟩,
   .regular ⟨.polynomial 28,[489, 41, 10],⟨areaIndex (2,4,9),true,(365389/1000000)⟩⟩, .regular ⟨.polynomial 29,[23, 482, 478],⟨areaIndex (3,4,9),true,(192671/500000)⟩⟩,
   .regular ⟨.polynomial 68,[11],⟨areaIndex (0,1,3),false,(525843/1000000)⟩⟩, .regular ⟨.polynomial 32,[9],⟨areaIndex (1,2,5),true,(369597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[472, 44, 18, 515, 42, 504, 8],⟨areaIndex (1,7,8),true,(72287/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[174, 44, 49, 19, 471, 39],⟨areaIndex (0,5,8),false,(109843/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,1, true⟩,[469, 499, 506, 30, 479, 3],⟨areaIndex (0,1,7),false,(219123/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[470, 500, 507, 31, 505, 28, 492],⟨areaIndex (4,5,7),true,(98661/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(98661/1000000)⟩, ⟨areaIndex (0,1,7),false,(219123/500000)⟩, ⟨areaIndex (0,5,8),false,(109843/200000)⟩,
   ⟨areaIndex (1,7,8),true,(72287/500000)⟩, ⟨areaIndex (1,2,5),true,(369597/1000000)⟩, ⟨areaIndex (0,1,3),false,(525843/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(192671/500000)⟩, ⟨areaIndex (2,4,9),true,(365389/1000000)⟩, ⟨areaIndex (2,4,7),true,(67709/200000)⟩,
   ⟨areaIndex (2,3,8),true,(150033/500000)⟩, ⟨areaIndex (2,4,7),false,(141031/250000)⟩, ⟨areaIndex (1,4,9),true,(537151/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[467, 48, 21, 31, 527, 16, 517],⟨areaIndex (0,5,8),true,(179891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,1, true⟩,[417, 48, 4, 22, 481, 2],⟨areaIndex (0,1,8),false,(13009/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,1,5, false⟩,[418, 49, 5, 23, 466, 417],⟨areaIndex (1,5,8),false,(114727/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[419, 50, 6, 24, 514, 10, 497],⟨areaIndex (2,8,9),true,(9057/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[466, 487, 27, 48, 514, 497, 10],⟨areaIndex (3,4,8),true,(46067/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[467, 488, 28, 49, 17, 5, 490],⟨areaIndex (4,7,8),true,(131547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[467, 36, 14, 507, 20, 39],⟨areaIndex (1,2,7),true,(183813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[468, 37, 15, 508, 468],⟨areaIndex (3,4,7),false,(424921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[469, 38, 16, 509, 430, 501],⟨areaIndex (3,5,7),false,(87979/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[470, 4, 506, 18, 539, 538, 537],⟨areaIndex (0,1,8),true,(13243/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[471, 5, 507, 19, 14, 519, 516],⟨areaIndex (1,5,8),true,(23423/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[472, 6, 508, 20, 472],⟨areaIndex (2,3,8),false,(533131/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(533131/1000000)⟩, ⟨areaIndex (1,5,8),true,(23423/100000)⟩, ⟨areaIndex (0,1,8),true,(13243/125000)⟩,
   ⟨areaIndex (3,5,7),false,(87979/200000)⟩, ⟨areaIndex (3,4,7),false,(424921/1000000)⟩, ⟨areaIndex (1,2,7),true,(183813/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(131547/1000000)⟩, ⟨areaIndex (3,4,8),true,(46067/200000)⟩, ⟨areaIndex (2,8,9),true,(9057/62500)⟩,
   ⟨areaIndex (1,5,8),false,(114727/200000)⟩, ⟨areaIndex (0,1,8),false,(13009/40000)⟩, ⟨areaIndex (0,5,8),true,(179891/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,3,5, true⟩,[473, 7, 509, 21, 434, 505],⟨areaIndex (3,5,8),false,(458159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,5,8, true⟩,[1, 503, 38, 514, 39, 0],⟨areaIndex (5,7,8),false,(276917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,1,3, true⟩,[24, 8, 39, 511, 28, 481, 522],⟨areaIndex (1,3,8),false,(218407/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,1,7, true⟩,[25, 9, 40, 512, 8, 431],⟨areaIndex (1,7,8),false,(413777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,2,7, true⟩,[26, 10, 41, 513, 26],⟨areaIndex (2,7,8),false,(339577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[474, 502, 506, 47, 37, 504, 500],⟨areaIndex (5,7,8),true,(54703/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(54703/500000)⟩, ⟨areaIndex (2,7,8),false,(339577/1000000)⟩, ⟨areaIndex (1,7,8),false,(413777/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(218407/500000)⟩, ⟨areaIndex (5,7,8),false,(276917/1000000)⟩, ⟨areaIndex (3,5,8),false,(458159/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(13243/125000)⟩, ⟨areaIndex (0,1,8),false,(13009/40000)⟩, ⟨areaIndex (0,2,3),true,(23067033529/62500000000)⟩,
   ⟨areaIndex (0,2,3),false,(86033778531/100000000000)⟩, ⟨areaIndex (0,3,4),true,(474157/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩,
   ⟨areaIndex (0,3,5),true,(122003/250000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(4958/15625)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(179891/1000000)⟩, ⟨areaIndex (0,5,8),false,(109843/200000)⟩, ⟨areaIndex (1,2,3),true,(369597/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(347367/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,7),false,(127/250)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(6079423411/15625000000)⟩,
   ⟨areaIndex (1,3,4),true,(189059/250000)⟩, ⟨areaIndex (1,3,5),true,(39737829647/62500000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(66219/500000)⟩, ⟨areaIndex (1,3,8),false,(218407/500000)⟩,
   ⟨areaIndex (1,3,9),true,(345937/1000000)⟩, ⟨areaIndex (1,4,7),true,(236343/500000)⟩, ⟨areaIndex (1,4,9),true,(537151/1000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,5,8),true,(23423/100000)⟩, ⟨areaIndex (1,5,8),false,(114727/200000)⟩,
   ⟨areaIndex (1,7,8),true,(72287/500000)⟩, ⟨areaIndex (1,7,8),false,(413777/1000000)⟩, ⟨areaIndex (1,7,9),true,(159937/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(731329/1000000)⟩, ⟨areaIndex (2,3,5),true,(354617/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(30639/250000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(365389/1000000)⟩, ⟨areaIndex (2,4,9),false,(21608356783/31250000000)⟩, ⟨areaIndex (2,5,8),true,(7667/62500)⟩,
   ⟨areaIndex (2,7,8),true,(57033/500000)⟩, ⟨areaIndex (2,7,8),false,(339577/1000000)⟩, ⟨areaIndex (2,8,9),true,(9057/62500)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(99671/500000)⟩, ⟨areaIndex (3,4,7),false,(424921/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(192671/500000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,5,7),false,(87979/200000)⟩,
   ⟨areaIndex (3,5,8),true,(215433/1000000)⟩, ⟨areaIndex (3,5,8),false,(458159/1000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(51431/500000)⟩, ⟨areaIndex (4,7,8),true,(131547/1000000)⟩, ⟨areaIndex (4,7,8),false,(32077/125000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(63769/500000)⟩, ⟨areaIndex (5,7,8),true,(54703/500000)⟩,
   ⟨areaIndex (5,7,8),false,(276917/1000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmmmpStage2
