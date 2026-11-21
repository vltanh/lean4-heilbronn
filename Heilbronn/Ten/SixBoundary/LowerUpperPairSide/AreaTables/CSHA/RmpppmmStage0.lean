module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmpppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpppmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((121299/1000000),(589097/1000000)), ((52917/500000),(589857/1000000)), ((93/250),(87253/100000)), ((41603/100000),(907/1000)), ((158757/500000),(107767/125000)), ((309849/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((84713/200000),(907/1000)), ((121299/1000000),(380229/500000)), ((52917/500000),(303281/500000)), ((168517/500000),(847387/1000000)), ((12322/15625),(1)), ((177419/1000000),(11651/15625))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (0,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (1,4,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(1768334/1953125)⟩, ⟨areaIndex (2,4,9),false,(5223658193/7812500000)⟩, ⟨areaIndex (2,4,5),false,(216522214747/250000000000)⟩,
   ⟨areaIndex (2,3,9),false,(114544217/250000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(338709401/500000000)⟩,
   ⟨areaIndex (1,8,9),false,(378852322121/500000000000)⟩, ⟨areaIndex (1,5,9),false,(3801103921/3906250000)⟩, ⟨areaIndex (1,4,5),false,(107767/125000)⟩,
   ⟨areaIndex (1,3,5),false,(495078719/500000000)⟩, ⟨areaIndex (1,2,9),false,(1116596887/1953125000)⟩, ⟨areaIndex (1,2,5),false,(95837/125000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(878701/1000000)⟩, ⟨areaIndex (0,4,9),false,(10761026429/12500000000)⟩,
   ⟨areaIndex (0,4,5),false,(94694970667/125000000000)⟩, ⟨areaIndex (0,3,9),false,(729581/1000000)⟩, ⟨areaIndex (0,3,5),false,(878701/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,5),false,(76669298353/100000000000)⟩, ⟨areaIndex (0,2,3),false,(86647690459/100000000000)⟩,
   ⟨areaIndex (0,1,9),false,(681449140919/1000000000000)⟩, ⟨areaIndex (0,1,5),false,(518307935757/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(776614309871/1000000000000)⟩,
   ⟨areaIndex (0,1,2),false,(56457289189/125000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(17103422399/125000000000)⟩, ⟨areaIndex (0,2,9),true,(26341300409/250000000000)⟩,
   ⟨areaIndex (0,2,4),true,(169951230429/500000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (1768334/1953125) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (5223658193/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (216522214747/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (114544217/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (338709401/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (378852322121/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (3801103921/3906250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (107767/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (495078719/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (1116596887/1953125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (95837/125000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5, 12]), ((-1),[0, 12])] (878701/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (10761026429/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (94694970667/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (729581/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (878701/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 5]), ((-1),[0, 2])] (76669298353/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (86647690459/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (681449140919/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (518307935757/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (776614309871/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (56457289189/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (17103422399/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (26341300409/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (169951230429/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (0,5,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,5,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (2,5,9) 8

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,1,2,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,0,3,4,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,0,5,7,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 8 1 2 5 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 8 2 3 4 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 3 0 2 5 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 7 2 3 5 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 2 4 0 7 8 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 5 0 1 3 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 4 8 0 1 3 5

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 5 9 1 2 4 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 8 9 2 3 5 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,1,3,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,2,3,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,5,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,5,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,7,8,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (1,3,4,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (1,4,5,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def terms31 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation35 : Relation := .fan (0,3,5) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,4,5) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,8,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (1,3,5) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,5,7) 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (2,3,5) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,5,7) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (2,8,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 0 3 1 2 5 9

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 2 3 5 7 8 9

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 2 5 1 3 7 9

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 3 7 1 2 5 9

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 4 7 1 2 3 5

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 4 8 0 2 3 5

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (0,5,8,9)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (2,3,4,7)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (2,3,5,7)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (2,3,5,9)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (2,4,5,8)

def clause54 : Clause := [(relation54.index facts true).getD []]

def terms55 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation56 : Relation := .fan (2,3,4) 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (2,3,5) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 2 5 0 3 4 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 7 9 2 3 4 5

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 0 7 1 2 5 9

def clause64 : Clause := [(relation64.index facts true).getD []]

def terms65 : SignedPoly := [((-1),[(0,1,7),(0,7,9)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,1,9)])]

def clause65 : Clause := [(terms65.index facts).getD []]

theorem clause65_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause65).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms65 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms65,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation66 : Relation := .plucker ⟨9,0,1,2,5⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 0 7 2 3 4 5

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 4 8 0 3 5 9

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (0,3,5,8)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (2,3,5,8)

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (2,4,5,9)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (2,5,7,8)

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (2,5,7,9)

def clause73 : Clause := [(relation73.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   clause55_holds S hs,
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   clause65_holds S hs,
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[23, 65, 51],⟨areaIndex (0,1,7),false,(118123/200000)⟩⟩, .regular ⟨.polynomial 1,[14, 59, 28],⟨areaIndex (0,5,7),false,(692701/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[15, 62, 28],⟨areaIndex (0,8,9),false,(692701/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 40, 30],⟨areaIndex (2,5,7),false,(179847/250000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 43, 30],⟨areaIndex (2,8,9),false,(179847/250000)⟩⟩, .regular ⟨.polynomial 5,[78, 64, 76, 73, 26],⟨areaIndex (0,2,5),true,(27273/250000)⟩⟩,
   .regular ⟨.polynomial 6,[79, 44, 0, 59, 24],⟨areaIndex (1,2,5),true,(53809/500000)⟩⟩, .regular ⟨.polynomial 7,[73, 58, 72, 59, 30],⟨areaIndex (3,5,7),true,(116517/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[53, 41, 51, 44, 13],⟨areaIndex (3,5,9),true,(108043/1000000)⟩⟩, .regular ⟨.polynomial 9,[80, 47, 68, 2, 16],⟨areaIndex (0,2,5),true,(3577/25000)⟩⟩,
   .regular ⟨.polynomial 10,[73, 1, 69, 46, 27],⟨areaIndex (4,5,9),true,(26939/250000)⟩⟩, .regular ⟨.polynomial 11,[71, 38, 70, 39, 9],⟨areaIndex (5,8,9),true,(5283/50000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(5283/50000)⟩, ⟨areaIndex (4,5,9),true,(26939/250000)⟩, ⟨areaIndex (0,2,5),true,(3577/25000)⟩,
   ⟨areaIndex (3,5,9),true,(108043/1000000)⟩, ⟨areaIndex (3,5,7),true,(116517/1000000)⟩, ⟨areaIndex (1,2,5),true,(53809/500000)⟩,
   ⟨areaIndex (0,2,5),true,(27273/250000)⟩, ⟨areaIndex (2,8,9),false,(179847/250000)⟩, ⟨areaIndex (2,5,7),false,(179847/250000)⟩,
   ⟨areaIndex (0,8,9),false,(692701/1000000)⟩, ⟨areaIndex (0,5,7),false,(692701/1000000)⟩, ⟨areaIndex (0,1,7),false,(118123/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[57, 40, 51, 4, 8],⟨areaIndex (3,5,8),true,(5239/50000)⟩⟩, .regular ⟨.polynomial 13,[72, 38, 71, 1, 10],⟨areaIndex (5,7,9),true,(671/6250)⟩⟩,
   .regular ⟨.polynomial 14,[57, 3, 52, 47, 15],⟨areaIndex (3,5,9),true,(27879/250000)⟩⟩, .regular ⟨.polynomial 15,[8, 72, 53, 85, 68, 75, 22],⟨areaIndex (0,2,8),true,(106071/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[62, 76, 52, 0, 61, 78, 18],⟨areaIndex (0,3,8),true,(115869/1000000)⟩⟩, .regular ⟨.polynomial 17,[7, 68, 57, 89, 78, 73, 26],⟨areaIndex (0,2,7),true,(59129/500000)⟩⟩,
   .regular ⟨.polynomial 18,[3, 72, 56, 69, 61, 67, 22],⟨areaIndex (1,7,9),true,(52237/500000)⟩⟩, .regular ⟨.polynomial 19,[44, 88, 76, 61, 77, 60, 20],⟨areaIndex (0,7,8),true,(99019/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[92, 60, 71, 10, 85, 13, 24],⟨areaIndex (0,1,7),true,(5239/50000)⟩⟩, .regular ⟨.polynomial 21,[93, 51, 73, 83, 92, 55, 38],⟨areaIndex (1,4,8),true,(112823/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[77, 8, 64, 69, 76, 11, 22],⟨areaIndex (1,4,7),true,(93383/1000000)⟩⟩, .regular ⟨.polynomial 23,[68, 48, 63, 54, 67, 11, 18],⟨areaIndex (3,5,7),true,(27889/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(27889/200000)⟩, ⟨areaIndex (1,4,7),true,(93383/1000000)⟩, ⟨areaIndex (1,4,8),true,(112823/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(5239/50000)⟩, ⟨areaIndex (0,7,8),true,(99019/1000000)⟩, ⟨areaIndex (1,7,9),true,(52237/500000)⟩,
   ⟨areaIndex (0,2,7),true,(59129/500000)⟩, ⟨areaIndex (0,3,8),true,(115869/1000000)⟩, ⟨areaIndex (0,2,8),true,(106071/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(27879/250000)⟩, ⟨areaIndex (5,7,9),true,(671/6250)⟩, ⟨areaIndex (3,5,8),true,(5239/50000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[3, 89, 75],⟨areaIndex (0,1,3),true,(14539/50000)⟩⟩, .regular ⟨.polynomial 25,[7, 90, 69],⟨areaIndex (0,2,3),true,(152129/500000)⟩⟩,
   .regular ⟨.polynomial 26,[86, 6, 54],⟨areaIndex (0,5,7),true,(285019/1000000)⟩⟩, .regular ⟨.polynomial 27,[40, 85, 13],⟨areaIndex (0,5,7),false,(678341/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 86, 53],⟨areaIndex (0,8,9),true,(285019/1000000)⟩⟩, .regular ⟨.polynomial 29,[80, 6, 64],⟨areaIndex (1,3,4),true,(279383/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 78, 60],⟨areaIndex (1,4,5),true,(298823/1000000)⟩⟩, .regular ⟨.polynomial 31,[94],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 32,[68],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[56, 84, 98, 12, 106, 53],⟨areaIndex (0,2,7),false,(323909/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,2, true⟩,[57, 85, 99, 13, 58, 46],⟨areaIndex (1,2,7),false,(581873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[58, 86, 100, 14, 98, 4, 71],⟨areaIndex (4,5,7),true,(139921/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(139921/1000000)⟩, ⟨areaIndex (1,2,7),false,(581873/1000000)⟩, ⟨areaIndex (0,2,7),false,(323909/500000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,4,5),true,(298823/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(279383/1000000)⟩, ⟨areaIndex (0,8,9),true,(285019/1000000)⟩, ⟨areaIndex (0,5,7),false,(678341/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(285019/1000000)⟩, ⟨areaIndex (0,2,3),true,(152129/500000)⟩, ⟨areaIndex (0,1,3),true,(14539/50000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[51, 66, 96, 98, 11, 6, 88],⟨areaIndex (1,3,8),true,(331681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[52, 67, 97, 99, 16, 14, 86],⟨areaIndex (1,7,8),true,(1837/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[53, 68, 98, 100, 12, 84, 83],⟨areaIndex (2,3,8),true,(333047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[54, 69, 99, 101, 21, 81, 79],⟨areaIndex (2,7,8),true,(59467/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[55, 70, 100, 102, 105, 75, 16],⟨areaIndex (3,7,8),true,(98701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,0,1, true⟩,[13, 69, 21, 101, 63, 40],⟨areaIndex (0,1,8),false,(31193/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,0,2, true⟩,[14, 70, 22, 102, 61, 8],⟨areaIndex (0,2,8),false,(645283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[15, 71, 23, 103, 110, 79, 78],⟨areaIndex (3,4,8),true,(1547/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,5,9, true⟩,[16, 72, 24, 104, 103, 30],⟨areaIndex (5,8,9),true,(21973/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[58, 31, 103, 18, 116, 52],⟨areaIndex (1,5,7),false,(2312/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,0,9, true⟩,[59, 1, 17, 106, 59],⟨areaIndex (0,8,9),false,(168959/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[60, 2, 18, 107, 120, 40, 100],⟨areaIndex (1,2,8),true,(97741/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(97741/1000000)⟩, ⟨areaIndex (0,8,9),false,(168959/250000)⟩, ⟨areaIndex (1,5,7),false,(2312/3125)⟩,
   ⟨areaIndex (5,8,9),true,(21973/200000)⟩, ⟨areaIndex (3,4,8),true,(1547/15625)⟩, ⟨areaIndex (0,2,8),false,(645283/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(31193/62500)⟩, ⟨areaIndex (3,7,8),true,(98701/1000000)⟩, ⟨areaIndex (2,7,8),true,(59467/500000)⟩,
   ⟨areaIndex (2,3,8),true,(333047/1000000)⟩, ⟨areaIndex (1,7,8),true,(1837/15625)⟩, ⟨areaIndex (1,3,8),true,(331681/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[1, 73, 106, 28, 6, 69],⟨areaIndex (0,1,7),false,(562583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,2, true⟩,[2, 74, 107, 29, 6, 67],⟨areaIndex (0,2,7),false,(591797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[3, 75, 108, 30, 117, 6, 83],⟨areaIndex (3,4,7),true,(99857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,5,9, true⟩,[4, 76, 109, 31, 110, 6],⟨areaIndex (5,7,9),true,(110617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[61, 28, 101, 103, 105, 95, 90],⟨areaIndex (2,7,9),true,(18681/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[62, 40, 101, 16, 106, 96, 91],⟨areaIndex (2,8,9),true,(294321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,0,2, true⟩,[8, 82, 16, 102, 127, 73, 4],⟨areaIndex (0,2,8),false,(636643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,1,2, true⟩,[9, 83, 17, 103, 66, 20],⟨areaIndex (1,2,8),false,(40443/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[10, 84, 18, 104, 26, 92, 5],⟨areaIndex (3,4,8),true,(11729/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,2, true⟩,[63, 82, 38, 19, 130, 2, 75],⟨areaIndex (0,2,7),false,(73687/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,1,2, true⟩,[64, 83, 39, 20, 2, 68],⟨areaIndex (1,2,7),false,(8687/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[65, 84, 40, 21, 29, 2, 92],⟨areaIndex (3,4,7),true,(4769/40000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(4769/40000)⟩, ⟨areaIndex (1,2,7),false,(8687/15625)⟩, ⟨areaIndex (0,2,7),false,(73687/125000)⟩,
   ⟨areaIndex (3,4,8),true,(11729/100000)⟩, ⟨areaIndex (1,2,8),false,(40443/62500)⟩, ⟨areaIndex (0,2,8),false,(636643/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(294321/1000000)⟩, ⟨areaIndex (2,7,9),true,(18681/125000)⟩, ⟨areaIndex (5,7,9),true,(110617/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(99857/1000000)⟩, ⟨areaIndex (0,2,7),false,(591797/1000000)⟩, ⟨areaIndex (0,1,7),false,(562583/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[66, 85, 41, 22, 112, 47, 45],⟨areaIndex (3,5,7),true,(35629/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[66, 1, 103, 105, 13, 24, 39],⟨areaIndex (1,7,8),true,(16491/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[29, 1, 102, 106, 135, 37, 133],⟨areaIndex (0,1,7),true,(76919/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[30, 2, 103, 107, 30],⟨areaIndex (2,5,7),false,(127171/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[31, 51, 103, 25, 38, 32],⟨areaIndex (0,2,8),true,(26729/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[66, 94, 12, 107, 33, 128, 124],⟨areaIndex (0,5,7),true,(168361/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[67, 95, 13, 108, 1, 128, 37],⟨areaIndex (0,7,8),true,(125361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[3, 95, 27, 106, 86, 9],⟨areaIndex (0,2,8),false,(3929/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[4, 96, 28, 107, 79, 9],⟨areaIndex (1,2,8),false,(623739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[5, 97, 29, 108, 115, 105, 9],⟨areaIndex (3,4,8),true,(124039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[6, 98, 30, 109, 115, 9],⟨areaIndex (3,5,8),true,(127559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[7, 99, 31, 110, 109, 19],⟨areaIndex (5,8,9),true,(117683/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(117683/1000000)⟩, ⟨areaIndex (3,5,8),true,(127559/1000000)⟩, ⟨areaIndex (3,4,8),true,(124039/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(623739/1000000)⟩, ⟨areaIndex (0,2,8),false,(3929/6250)⟩, ⟨areaIndex (0,7,8),true,(125361/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(168361/500000)⟩, ⟨areaIndex (0,2,8),true,(26729/200000)⟩, ⟨areaIndex (2,5,7),false,(127171/200000)⟩,
   ⟨areaIndex (0,1,7),true,(76919/500000)⟩, ⟨areaIndex (1,7,8),true,(16491/125000)⟩, ⟨areaIndex (3,5,7),true,(35629/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[72, 0, 18, 111, 40, 131],⟨areaIndex (0,5,8),true,(107551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[73, 1, 19, 112, 126, 80],⟨areaIndex (1,8,9),false,(734559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[74, 2, 20, 113, 41, 117],⟨areaIndex (2,3,8),false,(686389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[75, 3, 21, 114, 75],⟨areaIndex (2,8,9),false,(138941/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,2, true⟩,[0, 101, 23, 36, 7, 86],⟨areaIndex (1,2,7),false,(53133/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 102, 24, 37, 123, 7, 110],⟨areaIndex (3,4,7),true,(124577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[2, 103, 25, 38, 123, 7, 63],⟨areaIndex (3,5,7),true,(12059/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[3, 104, 26, 39, 117, 7],⟨areaIndex (5,7,9),true,(59111/500000)⟩⟩,
   .regular ⟨.polynomial 33,[39, 108],⟨areaIndex (1,3,5),true,(698551/1000000)⟩⟩, .regular ⟨.polynomial 34,[40, 109],⟨areaIndex (2,3,5),true,(698551/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[19, 147, 133],⟨areaIndex (0,1,3),true,(169919/500000)⟩⟩, .regular ⟨.polynomial 35,[66, 10, 12],⟨areaIndex (0,3,5),true,(350979/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(350979/1000000)⟩, ⟨areaIndex (0,1,3),true,(169919/500000)⟩, ⟨areaIndex (2,3,5),true,(698551/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(698551/1000000)⟩, ⟨areaIndex (5,7,9),true,(59111/500000)⟩, ⟨areaIndex (3,5,7),true,(12059/62500)⟩,
   ⟨areaIndex (3,4,7),true,(124577/1000000)⟩, ⟨areaIndex (1,2,7),false,(53133/100000)⟩, ⟨areaIndex (2,8,9),false,(138941/200000)⟩,
   ⟨areaIndex (2,3,8),false,(686389/1000000)⟩, ⟨areaIndex (1,8,9),false,(734559/1000000)⟩, ⟨areaIndex (0,5,8),true,(107551/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 36,[146, 11, 114],⟨areaIndex (0,4,5),true,(293551/1000000)⟩⟩, .regular ⟨.polynomial 37,[18, 143, 110],⟨areaIndex (0,8,9),true,(311361/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[95, 137, 7],⟨areaIndex (1,5,7),false,(352107/500000)⟩⟩, .regular ⟨.polynomial 39,[135, 25, 115],⟨areaIndex (1,5,7),true,(39741/125000)⟩⟩,
   .regular ⟨.polynomial 40,[55, 132, 9],⟨areaIndex (2,5,7),false,(9704/15625)⟩⟩, .regular ⟨.polynomial 41,[128, 49, 117],⟨areaIndex (2,5,7),true,(152467/500000)⟩⟩,
   .regular ⟨.polynomial 42,[50, 37, 115],⟨areaIndex (2,8,9),true,(180691/500000)⟩⟩, .regular ⟨.polynomial 6,[164, 129, 59, 144, 109],⟨areaIndex (1,2,5),true,(130387/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 77, 151, 128, 109],⟨areaIndex (4,5,9),true,(55353/500000)⟩⟩, .regular ⟨.polynomial 12,[11, 121, 132, 14, 4],⟨areaIndex (3,5,8),true,(16687/125000)⟩⟩,
   .regular ⟨.polynomial 43,[133, 14, 132, 122, 5],⟨areaIndex (5,8,9),true,(60813/500000)⟩⟩, .regular ⟨.polynomial 14,[138, 2, 133, 128, 96],⟨areaIndex (3,5,9),true,(111927/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(111927/1000000)⟩, ⟨areaIndex (5,8,9),true,(60813/500000)⟩, ⟨areaIndex (3,5,8),true,(16687/125000)⟩,
   ⟨areaIndex (4,5,9),true,(55353/500000)⟩, ⟨areaIndex (1,2,5),true,(130387/1000000)⟩, ⟨areaIndex (2,8,9),true,(180691/500000)⟩,
   ⟨areaIndex (2,5,7),true,(152467/500000)⟩, ⟨areaIndex (2,5,7),false,(9704/15625)⟩, ⟨areaIndex (1,5,7),true,(39741/125000)⟩,
   ⟨areaIndex (1,5,7),false,(352107/500000)⟩, ⟨areaIndex (0,8,9),true,(311361/1000000)⟩, ⟨areaIndex (0,4,5),true,(293551/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 44,[4, 160, 134, 13, 149, 12, 103],⟨areaIndex (0,2,3),true,(313299/1000000)⟩⟩, .regular ⟨.polynomial 17,[65, 148, 7, 14, 31, 153, 106],⟨areaIndex (0,2,7),true,(162489/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[126, 141, 123, 16, 3, 142, 23],⟨areaIndex (5,7,9),true,(123727/1000000)⟩⟩, .regular ⟨.polynomial 20,[16, 9, 150, 67, 164, 7, 66],⟨areaIndex (0,1,7),true,(15623/100000)⟩⟩,
   .regular ⟨.polynomial 46,[151, 138, 132, 8, 150, 10, 67],⟨areaIndex (1,7,9),true,(23159/200000)⟩⟩, .regular ⟨.polynomial 47,[9, 133, 139, 152, 154, 22, 108],⟨areaIndex (2,3,7),true,(24307/250000)⟩⟩,
   .regular ⟨.polynomial 48,[158, 66, 21, 144, 10, 24, 69],⟨areaIndex (1,4,7),true,(51941/500000)⟩⟩, .regular ⟨.polynomial 21,[20, 133, 22, 165, 174, 33, 120],⟨areaIndex (1,4,8),true,(123029/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[7, 134, 22, 166, 72, 34, 121],⟨areaIndex (2,4,8),true,(36619/250000)⟩⟩, .regular ⟨.polynomial 24,[5, 170, 156],⟨areaIndex (0,1,3),true,(34223/100000)⟩⟩,
   .regular ⟨.polynomial 25,[8, 171, 4],⟨areaIndex (0,2,3),true,(352717/1000000)⟩⟩, .regular ⟨.polynomial 27,[120, 165, 8],⟨areaIndex (0,5,7),false,(330987/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(330987/500000)⟩, ⟨areaIndex (0,2,3),true,(352717/1000000)⟩, ⟨areaIndex (0,1,3),true,(34223/100000)⟩,
   ⟨areaIndex (2,4,8),true,(36619/250000)⟩, ⟨areaIndex (1,4,8),true,(123029/1000000)⟩, ⟨areaIndex (1,4,7),true,(51941/500000)⟩,
   ⟨areaIndex (2,3,7),true,(24307/250000)⟩, ⟨areaIndex (1,7,9),true,(23159/200000)⟩, ⟨areaIndex (0,1,7),true,(15623/100000)⟩,
   ⟨areaIndex (5,7,9),true,(123727/1000000)⟩, ⟨areaIndex (0,2,7),true,(162489/1000000)⟩, ⟨areaIndex (0,2,3),true,(313299/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 50,[35, 121, 13],⟨areaIndex (0,8,9),false,(162381/250000)⟩⟩, .regular ⟨.polynomial 29,[160, 6, 31],⟨areaIndex (1,3,4),true,(321459/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 158, 140],⟨areaIndex (1,4,5),true,(309029/1000000)⟩⟩, .regular ⟨.polynomial 51,[9, 153, 33],⟨areaIndex (2,3,4),true,(62961/200000)⟩⟩,
   .regular ⟨.polynomial 52,[79, 10, 33],⟨areaIndex (2,5,7),false,(154207/250000)⟩⟩, .regular ⟨.polynomial 53,[80, 116, 151],⟨areaIndex (3,5,9),false,(671177/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[9, 153, 144],⟨areaIndex (2,4,5),true,(83119/250000)⟩⟩, .regular ⟨.polynomial 31,[30],⟨areaIndex (0,2,5),true,(293551/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[4],⟨areaIndex (2,4,5),false,(137039/200000)⟩⟩, .regular ⟨.polynomial 55,[2],⟨areaIndex (2,3,4),false,(166881/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[141, 169, 183, 18, 33, 7, 154],⟨areaIndex (4,5,7),true,(28577/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[134, 149, 46, 181, 13, 9, 38],⟨areaIndex (1,3,8),true,(370301/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(370301/1000000)⟩, ⟨areaIndex (4,5,7),true,(28577/200000)⟩, ⟨areaIndex (2,3,4),false,(166881/250000)⟩,
   ⟨areaIndex (2,4,5),false,(137039/200000)⟩, ⟨areaIndex (0,2,5),true,(293551/1000000)⟩, ⟨areaIndex (2,4,5),true,(83119/250000)⟩,
   ⟨areaIndex (3,5,9),false,(671177/1000000)⟩, ⟨areaIndex (2,5,7),false,(154207/250000)⟩, ⟨areaIndex (2,3,4),true,(62961/200000)⟩,
   ⟨areaIndex (1,4,5),true,(309029/1000000)⟩, ⟨areaIndex (1,3,4),true,(321459/1000000)⟩, ⟨areaIndex (0,8,9),false,(162381/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[135, 150, 47, 182, 20, 17, 32],⟨areaIndex (1,7,8),true,(27317/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[136, 151, 48, 183, 14, 9, 39],⟨areaIndex (2,3,8),true,(45821/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[137, 152, 49, 184, 24, 164, 32],⟨areaIndex (2,7,8),true,(31887/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[138, 153, 50, 185, 188, 45, 44],⟨areaIndex (3,7,8),true,(13719/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,0,1, true⟩,[16, 152, 57, 51, 146, 75],⟨areaIndex (0,1,8),false,(237581/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[138, 26, 183, 59, 198, 33, 178],⟨areaIndex (1,2,7),true,(24239/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[139, 31, 40, 53, 199, 34, 179],⟨areaIndex (1,2,8),true,(106247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[18, 152, 185, 60, 2, 148],⟨areaIndex (0,1,7),false,(277171/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[41, 156, 7, 176, 18, 164, 50],⟨areaIndex (3,4,8),true,(6367/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,2, true⟩,[55, 154, 28, 8, 202, 61, 147],⟨areaIndex (0,2,7),false,(292029/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[56, 155, 29, 9, 20, 1, 163],⟨areaIndex (3,4,7),true,(127337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[13, 0, 173, 29, 4, 11, 27],⟨areaIndex (1,7,8),true,(145479/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(145479/1000000)⟩, ⟨areaIndex (3,4,7),true,(127337/1000000)⟩, ⟨areaIndex (0,2,7),false,(292029/500000)⟩,
   ⟨areaIndex (3,4,8),true,(6367/50000)⟩, ⟨areaIndex (0,1,7),false,(277171/500000)⟩, ⟨areaIndex (1,2,8),true,(106247/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(24239/250000)⟩, ⟨areaIndex (0,1,8),false,(237581/500000)⟩, ⟨areaIndex (3,7,8),true,(13719/125000)⟩,
   ⟨areaIndex (2,7,8),true,(31887/250000)⟩, ⟨areaIndex (2,3,8),true,(45821/125000)⟩, ⟨areaIndex (1,7,8),true,(27317/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[99, 53, 42, 30, 205, 26, 203],⟨areaIndex (0,1,7),true,(176791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[100, 39, 172, 11, 26, 17],⟨areaIndex (0,2,8),true,(77403/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[135, 163, 81, 176, 18, 49, 193],⟨areaIndex (0,5,7),true,(349249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[136, 164, 82, 177, 1, 197, 49],⟨areaIndex (0,7,8),true,(2062/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[23, 164, 13, 175, 155, 6],⟨areaIndex (0,2,8),false,(311781/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[24, 165, 14, 176, 148, 60],⟨areaIndex (1,2,8),false,(307807/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[25, 166, 15, 177, 26, 174, 7],⟨areaIndex (3,4,8),true,(65809/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[26, 167, 16, 178, 57, 60],⟨areaIndex (3,5,8),true,(134411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[27, 168, 17, 179, 178, 41],⟨areaIndex (5,8,9),true,(123289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[141, 0, 50, 180, 25, 200],⟨areaIndex (0,5,8),true,(5563/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[142, 1, 51, 181, 195, 149],⟨areaIndex (1,8,9),false,(363979/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[143, 2, 52, 182, 143],⟨areaIndex (2,8,9),false,(689099/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(689099/1000000)⟩, ⟨areaIndex (1,8,9),false,(363979/500000)⟩, ⟨areaIndex (0,5,8),true,(5563/50000)⟩,
   ⟨areaIndex (5,8,9),true,(123289/1000000)⟩, ⟨areaIndex (3,5,8),true,(134411/1000000)⟩, ⟨areaIndex (3,4,8),true,(65809/500000)⟩,
   ⟨areaIndex (1,2,8),false,(307807/500000)⟩, ⟨areaIndex (0,2,8),false,(311781/500000)⟩, ⟨areaIndex (0,7,8),true,(2062/15625)⟩,
   ⟨areaIndex (0,5,7),true,(349249/1000000)⟩, ⟨areaIndex (0,2,8),true,(77403/500000)⟩, ⟨areaIndex (0,1,7),true,(176791/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,1,2, true⟩,[0, 169, 91, 21, 6, 154],⟨areaIndex (1,2,7),false,(524403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 170, 92, 22, 33, 6, 178],⟨areaIndex (3,4,7),true,(131309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[2, 171, 93, 23, 64, 6, 50],⟨areaIndex (3,5,7),true,(195973/1000000)⟩⟩, .regular ⟨.polynomial 33,[23, 175],⟨areaIndex (1,3,5),true,(354801/500000)⟩⟩,
   .regular ⟨.polynomial 34,[24, 176],⟨areaIndex (2,3,5),true,(354801/500000)⟩⟩, .regular ⟨.polynomial 0,[16, 214, 200],⟨areaIndex (0,1,3),true,(362791/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[212, 8, 180],⟨areaIndex (0,4,5),true,(14863/50000)⟩⟩, .regular ⟨.polynomial 37,[15, 209, 176],⟨areaIndex (0,8,9),true,(19873/62500)⟩⟩,
   .regular ⟨.polynomial 39,[200, 20, 180],⟨areaIndex (1,5,7),true,(331479/1000000)⟩⟩, .regular ⟨.polynomial 56,[51, 195, 7],⟨areaIndex (2,3,4),true,(321537/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[121, 52, 7],⟨areaIndex (2,5,7),false,(613799/1000000)⟩⟩, .regular ⟨.polynomial 57,[122, 194, 15],⟨areaIndex (2,3,8),false,(679589/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(679589/1000000)⟩, ⟨areaIndex (2,5,7),false,(613799/1000000)⟩, ⟨areaIndex (2,3,4),true,(321537/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(331479/1000000)⟩, ⟨areaIndex (0,8,9),true,(19873/62500)⟩, ⟨areaIndex (0,4,5),true,(14863/50000)⟩,
   ⟨areaIndex (0,1,3),true,(362791/1000000)⟩, ⟨areaIndex (2,3,5),true,(354801/500000)⟩, ⟨areaIndex (1,3,5),true,(354801/500000)⟩,
   ⟨areaIndex (3,5,7),true,(195973/1000000)⟩, ⟨areaIndex (3,4,7),true,(131309/1000000)⟩, ⟨areaIndex (1,2,7),false,(524403/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 41,[195, 33, 184],⟨areaIndex (2,5,7),true,(78387/250000)⟩⟩, .regular ⟨.polynomial 42,[34, 104, 182],⟨areaIndex (2,8,9),true,(92499/250000)⟩⟩,
   .regular ⟨.polynomial 6,[231, 196, 42, 211, 176],⟨areaIndex (1,2,5),true,(132337/1000000)⟩⟩, .regular ⟨.polynomial 58,[228, 195, 8, 5, 42],⟨areaIndex (0,3,4),true,(185627/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[45, 64, 198, 196, 127],⟨areaIndex (4,5,9),true,(28047/250000)⟩⟩, .regular ⟨.polynomial 12,[12, 189, 200, 14, 6],⟨areaIndex (3,5,8),true,(17151/125000)⟩⟩,
   .regular ⟨.polynomial 43,[201, 63, 200, 190, 7],⟨areaIndex (5,8,9),true,(61949/500000)⟩⟩, .regular ⟨.polynomial 14,[206, 2, 201, 196, 164],⟨areaIndex (3,5,9),true,(112133/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[48, 215, 7, 14, 29, 220, 173],⟨areaIndex (0,2,7),true,(175257/1000000)⟩⟩, .regular ⟨.polynomial 18,[1, 39, 203, 216, 208, 12, 132],⟨areaIndex (1,7,9),true,(23427/200000)⟩⟩,
   .regular ⟨.polynomial 45,[194, 209, 191, 17, 3, 64, 10],⟨areaIndex (5,7,9),true,(127559/1000000)⟩⟩, .regular ⟨.polynomial 60,[7, 206, 28, 51, 229, 18, 50],⟨areaIndex (0,3,8),true,(35579/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(35579/200000)⟩, ⟨areaIndex (5,7,9),true,(127559/1000000)⟩, ⟨areaIndex (1,7,9),true,(23427/200000)⟩,
   ⟨areaIndex (0,2,7),true,(175257/1000000)⟩, ⟨areaIndex (3,5,9),true,(112133/1000000)⟩, ⟨areaIndex (5,8,9),true,(61949/500000)⟩,
   ⟨areaIndex (3,5,8),true,(17151/125000)⟩, ⟨areaIndex (4,5,9),true,(28047/250000)⟩, ⟨areaIndex (0,3,4),true,(185627/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(132337/1000000)⟩, ⟨areaIndex (2,8,9),true,(92499/250000)⟩, ⟨areaIndex (2,5,7),true,(78387/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 47,[9, 200, 206, 219, 221, 21, 175],⟨areaIndex (2,3,7),true,(12213/125000)⟩⟩, .regular ⟨.polynomial 48,[225, 50, 21, 211, 10, 23, 136],⟨areaIndex (1,4,7),true,(106569/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[20, 200, 22, 232, 241, 31, 187],⟨areaIndex (1,4,8),true,(12743/100000)⟩⟩, .regular ⟨.polynomial 49,[64, 201, 22, 233, 55, 32, 188],⟨areaIndex (2,4,8),true,(156403/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[18, 5, 208, 119, 57, 204, 139],⟨areaIndex (4,7,9),true,(47317/500000)⟩⟩, .regular ⟨.polynomial 25,[8, 238, 4],⟨areaIndex (0,2,3),true,(365961/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[187, 232, 7],⟨areaIndex (0,5,7),false,(329071/500000)⟩⟩, .regular ⟨.polynomial 50,[33, 188, 12],⟨areaIndex (0,8,9),false,(643543/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[227, 6, 30],⟨areaIndex (1,3,4),true,(165439/500000)⟩⟩, .regular ⟨.polynomial 30,[6, 225, 207],⟨areaIndex (1,4,5),true,(31343/100000)⟩⟩,
   .regular ⟨.polynomial 51,[9, 220, 32],⟨areaIndex (2,3,4),true,(322013/1000000)⟩⟩, .regular ⟨.polynomial 52,[146, 10, 32],⟨areaIndex (2,5,7),false,(613323/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(613323/1000000)⟩, ⟨areaIndex (2,3,4),true,(322013/1000000)⟩, ⟨areaIndex (1,4,5),true,(31343/100000)⟩,
   ⟨areaIndex (1,3,4),true,(165439/500000)⟩, ⟨areaIndex (0,8,9),false,(643543/1000000)⟩, ⟨areaIndex (0,5,7),false,(329071/500000)⟩,
   ⟨areaIndex (0,2,3),true,(365961/1000000)⟩, ⟨areaIndex (4,7,9),true,(47317/500000)⟩, ⟨areaIndex (2,4,8),true,(156403/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(12743/100000)⟩, ⟨areaIndex (1,4,7),true,(106569/1000000)⟩, ⟨areaIndex (2,3,7),true,(12213/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 54,[8, 219, 210],⟨areaIndex (2,4,5),true,(342403/1000000)⟩⟩, .regular ⟨.polynomial 31,[30],⟨areaIndex (0,2,5),true,(14863/50000)⟩⟩,
   .regular ⟨.polynomial 55,[3],⟨areaIndex (2,4,5),false,(677987/1000000)⟩⟩, .regular ⟨.polynomial 55,[2],⟨areaIndex (2,3,4),false,(657597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[207, 235, 249, 51, 33, 6, 220],⟨areaIndex (4,5,7),true,(8991/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[200, 215, 43, 247, 35, 8, 37],⟨areaIndex (1,3,8),true,(47661/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[201, 216, 44, 248, 12, 7, 37],⟨areaIndex (2,3,8),true,(374989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[202, 217, 45, 249, 22, 229, 30],⟨areaIndex (2,7,8),true,(130173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[203, 218, 46, 250, 253, 42, 41],⟨areaIndex (3,7,8),true,(111267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,0,1, true⟩,[14, 217, 53, 47, 211, 61],⟨areaIndex (0,1,8),false,(93757/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[203, 23, 248, 55, 263, 31, 243],⟨areaIndex (1,2,7),true,(97163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[204, 28, 39, 49, 264, 32, 244],⟨areaIndex (1,2,8),true,(53617/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(53617/500000)⟩, ⟨areaIndex (1,2,7),true,(97163/1000000)⟩, ⟨areaIndex (0,1,8),false,(93757/200000)⟩,
   ⟨areaIndex (3,7,8),true,(111267/1000000)⟩, ⟨areaIndex (2,7,8),true,(130173/1000000)⟩, ⟨areaIndex (2,3,8),true,(374989/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(47661/125000)⟩, ⟨areaIndex (4,5,7),true,(8991/62500)⟩, ⟨areaIndex (2,3,4),false,(657597/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(677987/1000000)⟩, ⟨areaIndex (0,2,5),true,(14863/50000)⟩, ⟨areaIndex (2,4,5),true,(342403/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[16, 217, 250, 56, 2, 213],⟨areaIndex (0,1,7),false,(552239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,2, true⟩,[50, 218, 27, 61, 266, 56, 211],⟨areaIndex (0,2,7),false,(145531/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[10, 48, 236, 25, 2, 8, 23],⟨areaIndex (1,7,8),true,(2328/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[162, 48, 38, 26, 268, 45, 266],⟨areaIndex (0,1,7),true,(93133/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[163, 34, 235, 9, 22, 14],⟨areaIndex (0,2,8),true,(80211/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[198, 24, 144, 239, 15, 46, 256],⟨areaIndex (0,5,7),true,(176221/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[199, 25, 145, 240, 1, 260, 46],⟨areaIndex (0,7,8),true,(133833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[19, 227, 11, 238, 218, 5],⟨areaIndex (0,2,8),false,(622451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[20, 228, 12, 239, 211, 55],⟨areaIndex (1,2,8),false,(6137/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[21, 229, 13, 240, 22, 237, 55],⟨areaIndex (3,4,8),true,(66767/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[22, 230, 14, 241, 53, 55],⟨areaIndex (3,5,8),true,(27463/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[23, 231, 15, 242, 241, 36],⟨areaIndex (5,8,9),true,(4983/40000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(4983/40000)⟩, ⟨areaIndex (3,5,8),true,(27463/200000)⟩, ⟨areaIndex (3,4,8),true,(66767/500000)⟩,
   ⟨areaIndex (1,2,8),false,(6137/10000)⟩, ⟨areaIndex (0,2,8),false,(622451/1000000)⟩, ⟨areaIndex (0,7,8),true,(133833/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(176221/500000)⟩, ⟨areaIndex (0,2,8),true,(80211/500000)⟩, ⟨areaIndex (0,1,7),true,(93133/500000)⟩,
   ⟨areaIndex (1,7,8),true,(2328/15625)⟩, ⟨areaIndex (0,2,7),false,(145531/250000)⟩, ⟨areaIndex (0,1,7),false,(552239/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[204, 0, 46, 243, 22, 263],⟨areaIndex (0,5,8),true,(112187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[205, 1, 47, 244, 258, 212],⟨areaIndex (1,8,9),false,(181611/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[206, 2, 48, 245, 206],⟨areaIndex (2,8,9),false,(687813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,2, true⟩,[0, 232, 154, 19, 6, 217],⟨areaIndex (1,2,7),false,(130693/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 233, 155, 20, 29, 6, 241],⟨areaIndex (3,4,7),true,(33193/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[2, 234, 156, 21, 60, 6, 45],⟨areaIndex (3,5,7),true,(198389/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[21, 238],⟨areaIndex (1,3,5),true,(711117/1000000)⟩⟩, .regular ⟨.polynomial 34,[22, 239],⟨areaIndex (2,3,5),true,(711117/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[16, 277, 263],⟨areaIndex (0,1,3),true,(186133/500000)⟩⟩, .regular ⟨.polynomial 35,[45, 8, 10],⟨areaIndex (0,3,5),true,(427397/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[276, 9, 244],⟨areaIndex (0,4,5),true,(298187/1000000)⟩⟩, .regular ⟨.polynomial 37,[16, 273, 240],⟨areaIndex (0,8,9),true,(319833/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(319833/1000000)⟩, ⟨areaIndex (0,4,5),true,(298187/1000000)⟩, ⟨areaIndex (0,3,5),true,(427397/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(186133/500000)⟩, ⟨areaIndex (2,3,5),true,(711117/1000000)⟩, ⟨areaIndex (1,3,5),true,(711117/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(198389/1000000)⟩, ⟨areaIndex (3,4,7),true,(33193/250000)⟩, ⟨areaIndex (1,2,7),false,(130693/250000)⟩,
   ⟨areaIndex (2,8,9),false,(687813/1000000)⟩, ⟨areaIndex (1,8,9),false,(181611/250000)⟩, ⟨areaIndex (0,5,8),true,(112187/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 39,[264, 21, 244],⟨areaIndex (1,5,7),true,(20937/62500)⟩⟩, .regular ⟨.polynomial 56,[48, 259, 8],⟨areaIndex (2,3,4),true,(80869/250000)⟩⟩,
   .regular ⟨.polynomial 40,[185, 49, 8],⟨areaIndex (2,5,7),false,(610907/1000000)⟩⟩, .regular ⟨.polynomial 57,[186, 258, 16],⟨areaIndex (2,3,8),false,(135337/200000)⟩⟩,
   .regular ⟨.polynomial 41,[259, 32, 248],⟨areaIndex (2,5,7),true,(316173/1000000)⟩⟩, .regular ⟨.polynomial 42,[33, 168, 246],⟨areaIndex (2,8,9),true,(372621/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[295, 260, 40, 275, 240],⟨areaIndex (1,2,5),true,(66417/500000)⟩⟩, .regular ⟨.polynomial 62,[49, 259, 9, 5, 190],⟨areaIndex (0,3,4),true,(2968/15625)⟩⟩,
   .regular ⟨.polynomial 8,[12, 257, 267, 260, 40],⟨areaIndex (3,5,9),true,(113721/1000000)⟩⟩, .regular ⟨.polynomial 63,[2, 22, 14, 264, 192],⟨areaIndex (1,5,8),true,(3721/40000)⟩⟩,
   .regular ⟨.polynomial 12,[14, 254, 265, 16, 7],⟨areaIndex (3,5,8),true,(17307/125000)⟩⟩, .regular ⟨.polynomial 43,[266, 60, 265, 255, 8],⟨areaIndex (5,8,9),true,(31267/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(31267/250000)⟩, ⟨areaIndex (3,5,8),true,(17307/125000)⟩, ⟨areaIndex (1,5,8),true,(3721/40000)⟩,
   ⟨areaIndex (3,5,9),true,(113721/1000000)⟩, ⟨areaIndex (0,3,4),true,(2968/15625)⟩, ⟨areaIndex (1,2,5),true,(66417/500000)⟩,
   ⟨areaIndex (2,8,9),true,(372621/1000000)⟩, ⟨areaIndex (2,5,7),true,(316173/1000000)⟩, ⟨areaIndex (2,3,8),false,(135337/200000)⟩,
   ⟨areaIndex (2,5,7),false,(610907/1000000)⟩, ⟨areaIndex (2,3,4),true,(80869/250000)⟩, ⟨areaIndex (1,5,7),true,(20937/62500)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 17,[46, 279, 7, 15, 30, 284, 237],⟨areaIndex (0,2,7),true,(179893/1000000)⟩⟩, .regular ⟨.polynomial 18,[4, 38, 267, 280, 272, 12, 196],⟨areaIndex (1,7,9),true,(11769/100000)⟩⟩,
   .regular ⟨.polynomial 45,[258, 273, 255, 18, 2, 61, 10],⟨areaIndex (5,7,9),true,(128571/1000000)⟩⟩, .regular ⟨.polynomial 60,[7, 270, 29, 49, 293, 19, 48],⟨areaIndex (0,3,8),true,(182147/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[9, 264, 270, 283, 285, 22, 239],⟨areaIndex (2,3,7),true,(97983/1000000)⟩⟩, .regular ⟨.polynomial 48,[289, 48, 22, 275, 10, 24, 200],⟨areaIndex (1,4,7),true,(10711/100000)⟩⟩,
   .regular ⟨.polynomial 21,[21, 264, 23, 296, 305, 32, 251],⟨areaIndex (1,4,8),true,(32199/250000)⟩⟩, .regular ⟨.polynomial 49,[61, 265, 23, 297, 53, 33, 252],⟨areaIndex (2,4,8),true,(159169/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[18, 5, 272, 183, 55, 268, 203],⟨areaIndex (4,7,9),true,(48143/500000)⟩⟩, .regular ⟨.polynomial 25,[8, 302, 4],⟨areaIndex (0,2,3),true,(92719/250000)⟩⟩,
   .regular ⟨.polynomial 27,[251, 296, 7],⟨areaIndex (0,5,7),false,(65713/100000)⟩⟩, .regular ⟨.polynomial 50,[34, 252, 11],⟨areaIndex (0,8,9),false,(320723/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(320723/500000)⟩, ⟨areaIndex (0,5,7),false,(65713/100000)⟩, ⟨areaIndex (0,2,3),true,(92719/250000)⟩,
   ⟨areaIndex (4,7,9),true,(48143/500000)⟩, ⟨areaIndex (2,4,8),true,(159169/1000000)⟩, ⟨areaIndex (1,4,8),true,(32199/250000)⟩,
   ⟨areaIndex (1,4,7),true,(10711/100000)⟩, ⟨areaIndex (2,3,7),true,(97983/1000000)⟩, ⟨areaIndex (0,3,8),true,(182147/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(128571/1000000)⟩, ⟨areaIndex (1,7,9),true,(11769/100000)⟩, ⟨areaIndex (0,2,7),true,(179893/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 29,[291, 6, 31],⟨areaIndex (1,3,4),true,(166441/500000)⟩⟩, .regular ⟨.polynomial 30,[6, 15, 271],⟨areaIndex (1,4,5),true,(314821/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[9, 284, 33],⟨areaIndex (2,3,4),true,(64751/200000)⟩⟩, .regular ⟨.polynomial 52,[210, 10, 33],⟨areaIndex (2,5,7),false,(152657/250000)⟩⟩,
   .regular ⟨.polynomial 54,[8, 283, 274],⟨areaIndex (2,4,5),true,(345169/1000000)⟩⟩, .regular ⟨.polynomial 31,[30],⟨areaIndex (0,2,5),true,(298187/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[3],⟨areaIndex (2,4,5),false,(135249/200000)⟩⟩, .regular ⟨.polynomial 55,[2],⟨areaIndex (2,3,4),false,(654831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[271, 299, 313, 52, 33, 6, 284],⟨areaIndex (4,5,7),true,(72067/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[264, 279, 44, 311, 36, 8, 38],⟨areaIndex (1,3,8),true,(384149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[265, 280, 45, 312, 12, 7, 38],⟨areaIndex (2,3,8),true,(377093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[266, 281, 46, 313, 22, 293, 30],⟨areaIndex (2,7,8),true,(16383/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(16383/125000)⟩, ⟨areaIndex (2,3,8),true,(377093/1000000)⟩, ⟨areaIndex (1,3,8),true,(384149/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(72067/500000)⟩, ⟨areaIndex (2,3,4),false,(654831/1000000)⟩, ⟨areaIndex (2,4,5),false,(135249/200000)⟩,
   ⟨areaIndex (0,2,5),true,(298187/1000000)⟩, ⟨areaIndex (2,4,5),true,(345169/1000000)⟩, ⟨areaIndex (2,5,7),false,(152657/250000)⟩,
   ⟨areaIndex (2,3,4),true,(64751/200000)⟩, ⟨areaIndex (1,4,5),true,(314821/1000000)⟩, ⟨areaIndex (1,3,4),true,(166441/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[267, 282, 47, 314, 317, 43, 42],⟨areaIndex (3,7,8),true,(111827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,0,1, true⟩,[14, 281, 54, 48, 275, 60],⟨areaIndex (0,1,8),false,(233587/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[267, 23, 312, 56, 327, 31, 307],⟨areaIndex (1,2,7),true,(19443/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[268, 27, 39, 50, 328, 32, 308],⟨areaIndex (1,2,8),true,(53749/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[16, 281, 314, 57, 2, 277],⟨areaIndex (0,1,7),false,(551583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,2, true⟩,[51, 282, 27, 62, 330, 57, 275],⟨areaIndex (0,2,7),false,(581657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[10, 49, 300, 25, 2, 8, 23],⟨areaIndex (1,7,8),true,(5999/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[226, 49, 38, 26, 332, 46, 330],⟨areaIndex (0,1,7),true,(190349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[227, 33, 299, 9, 22, 14],⟨areaIndex (0,2,8),true,(162001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[228, 34, 300, 10, 38, 50],⟨areaIndex (1,5,8),true,(11649/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[263, 25, 209, 304, 16, 47, 321],⟨areaIndex (0,5,7),true,(8831/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[264, 26, 210, 305, 2, 325, 47],⟨areaIndex (0,7,8),true,(67243/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(67243/500000)⟩, ⟨areaIndex (0,5,7),true,(8831/25000)⟩, ⟨areaIndex (1,5,8),true,(11649/125000)⟩,
   ⟨areaIndex (0,2,8),true,(162001/1000000)⟩, ⟨areaIndex (0,1,7),true,(190349/1000000)⟩, ⟨areaIndex (1,7,8),true,(5999/40000)⟩,
   ⟨areaIndex (0,2,7),false,(581657/1000000)⟩, ⟨areaIndex (0,1,7),false,(551583/1000000)⟩, ⟨areaIndex (1,2,8),true,(53749/500000)⟩,
   ⟨areaIndex (1,2,7),true,(19443/200000)⟩, ⟨areaIndex (0,1,8),false,(233587/500000)⟩, ⟨areaIndex (3,7,8),true,(111827/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[20, 292, 12, 303, 283, 6],⟨areaIndex (0,2,8),false,(621743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[21, 293, 13, 304, 276, 57],⟨areaIndex (1,2,8),false,(612777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[22, 294, 14, 305, 23, 302, 57],⟨areaIndex (3,4,8),true,(134201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[23, 295, 15, 306, 55, 57],⟨areaIndex (3,5,8),true,(138519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[24, 296, 16, 307, 306, 37],⟨areaIndex (5,8,9),true,(125279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[269, 0, 47, 308, 23, 328],⟨areaIndex (0,5,8),true,(56273/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[270, 1, 48, 309, 323, 277],⟨areaIndex (1,8,9),false,(145123/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[271, 2, 49, 310, 271],⟨areaIndex (2,8,9),false,(687109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,2, true⟩,[0, 297, 219, 20, 6, 282],⟨areaIndex (1,2,7),false,(522003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 298, 220, 21, 30, 6, 306],⟨areaIndex (3,4,7),true,(133193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[2, 299, 221, 22, 62, 6, 49],⟨areaIndex (3,5,7),true,(49993/250000)⟩⟩, .regular ⟨.polynomial 33,[22, 303],⟨areaIndex (1,3,5),true,(711677/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(711677/1000000)⟩, ⟨areaIndex (3,5,7),true,(49993/250000)⟩, ⟨areaIndex (3,4,7),true,(133193/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(522003/1000000)⟩, ⟨areaIndex (2,8,9),false,(687109/1000000)⟩, ⟨areaIndex (1,8,9),false,(145123/200000)⟩,
   ⟨areaIndex (0,5,8),true,(56273/500000)⟩, ⟨areaIndex (5,8,9),true,(125279/1000000)⟩, ⟨areaIndex (3,5,8),true,(138519/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(134201/1000000)⟩, ⟨areaIndex (1,2,8),false,(612777/1000000)⟩, ⟨areaIndex (0,2,8),false,(621743/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 34,[23, 304],⟨areaIndex (2,3,5),true,(711677/1000000)⟩⟩, .regular ⟨.polynomial 0,[17, 342, 328],⟨areaIndex (0,1,3),true,(376349/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[46, 8, 10],⟨areaIndex (0,3,5),true,(108303/250000)⟩⟩, .regular ⟨.polynomial 36,[341, 9, 309],⟨areaIndex (0,4,5),true,(149273/500000)⟩⟩,
   .regular ⟨.polynomial 37,[16, 338, 305],⟨areaIndex (0,8,9),true,(160243/500000)⟩⟩, .regular ⟨.polynomial 39,[19, 22, 309],⟨areaIndex (1,5,7),true,(336167/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[49, 324, 8],⟨areaIndex (2,3,4),true,(20261/62500)⟩⟩, .regular ⟨.polynomial 40,[250, 50, 8],⟨areaIndex (2,5,7),false,(121809/200000)⟩⟩,
   .regular ⟨.polynomial 57,[251, 323, 16],⟨areaIndex (2,3,8),false,(675481/1000000)⟩⟩, .regular ⟨.polynomial 41,[324, 33, 313],⟨areaIndex (2,5,7),true,(39633/125000)⟩⟩,
   .regular ⟨.polynomial 42,[34, 233, 311],⟨areaIndex (2,8,9),true,(46689/125000)⟩⟩, .regular ⟨.polynomial 6,[360, 325, 41, 340, 305],⟨areaIndex (1,2,5),true,(66479/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(66479/500000)⟩, ⟨areaIndex (2,8,9),true,(46689/125000)⟩, ⟨areaIndex (2,5,7),true,(39633/125000)⟩,
   ⟨areaIndex (2,3,8),false,(675481/1000000)⟩, ⟨areaIndex (2,5,7),false,(121809/200000)⟩, ⟨areaIndex (2,3,4),true,(20261/62500)⟩,
   ⟨areaIndex (1,5,7),true,(336167/1000000)⟩, ⟨areaIndex (0,8,9),true,(160243/500000)⟩, ⟨areaIndex (0,4,5),true,(149273/500000)⟩,
   ⟨areaIndex (0,3,5),true,(108303/250000)⟩, ⟨areaIndex (0,1,3),true,(376349/1000000)⟩, ⟨areaIndex (2,3,5),true,(711677/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 62,[50, 324, 9, 5, 255],⟨areaIndex (0,3,4),true,(6027/31250)⟩⟩, .regular ⟨.polynomial 8,[12, 322, 332, 325, 41],⟨areaIndex (3,5,9),true,(114281/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[2, 22, 14, 329, 257],⟨areaIndex (1,5,8),true,(46639/500000)⟩⟩, .regular ⟨.polynomial 12,[14, 319, 330, 16, 7],⟨areaIndex (3,5,8),true,(139207/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[331, 61, 330, 320, 8],⟨areaIndex (5,8,9),true,(25121/200000)⟩⟩, .regular ⟨.polynomial 64,[5, 351, 331, 33, 346, 30, 300],⟨areaIndex (0,2,7),true,(182223/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[4, 39, 332, 345, 337, 12, 261],⟨areaIndex (1,7,9),true,(58939/500000)⟩⟩, .regular ⟨.polynomial 45,[323, 338, 320, 18, 2, 62, 10],⟨areaIndex (5,7,9),true,(129007/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[7, 335, 29, 50, 358, 19, 49],⟨areaIndex (0,3,8),true,(183571/1000000)⟩⟩, .regular ⟨.polynomial 47,[9, 329, 335, 348, 350, 22, 304],⟨areaIndex (2,3,7),true,(49073/500000)⟩⟩,
   .regular ⟨.polynomial 48,[354, 49, 22, 340, 10, 24, 265],⟨areaIndex (1,4,7),true,(26819/250000)⟩⟩, .regular ⟨.polynomial 21,[21, 329, 23, 361, 370, 32, 316],⟨areaIndex (1,4,8),true,(64679/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(64679/500000)⟩, ⟨areaIndex (1,4,7),true,(26819/250000)⟩, ⟨areaIndex (2,3,7),true,(49073/500000)⟩,
   ⟨areaIndex (0,3,8),true,(183571/1000000)⟩, ⟨areaIndex (5,7,9),true,(129007/1000000)⟩, ⟨areaIndex (1,7,9),true,(58939/500000)⟩,
   ⟨areaIndex (0,2,7),true,(182223/1000000)⟩, ⟨areaIndex (5,8,9),true,(25121/200000)⟩, ⟨areaIndex (3,5,8),true,(139207/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(46639/500000)⟩, ⟨areaIndex (3,5,9),true,(114281/1000000)⟩, ⟨areaIndex (0,3,4),true,(6027/31250)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 49,[62, 330, 23, 362, 54, 33, 317],⟨areaIndex (2,4,8),true,(40029/250000)⟩⟩, .regular ⟨.polynomial 61,[18, 5, 337, 248, 56, 333, 268],⟨areaIndex (4,7,9),true,(3873/40000)⟩⟩,
   .regular ⟨.polynomial 25,[8, 367, 4],⟨areaIndex (0,2,3),true,(373369/1000000)⟩⟩, .regular ⟨.polynomial 27,[316, 361, 7],⟨areaIndex (0,5,7),false,(328347/500000)⟩⟩,
   .regular ⟨.polynomial 50,[34, 317, 11],⟨areaIndex (0,8,9),false,(12811/20000)⟩⟩, .regular ⟨.polynomial 29,[356, 6, 31],⟨areaIndex (1,3,4),true,(333469/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 15, 336],⟨areaIndex (1,4,5),true,(78909/250000)⟩⟩, .regular ⟨.polynomial 51,[9, 349, 33],⟨areaIndex (2,3,4),true,(324339/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[275, 10, 33],⟨areaIndex (2,5,7),false,(304441/500000)⟩⟩, .regular ⟨.polynomial 54,[8, 348, 339],⟨areaIndex (2,4,5),true,(86529/250000)⟩⟩,
   .regular ⟨.polynomial 31,[30],⟨areaIndex (0,2,5),true,(149273/500000)⟩⟩, .regular ⟨.polynomial 55,[3],⟨areaIndex (2,4,5),false,(675661/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(675661/1000000)⟩, ⟨areaIndex (0,2,5),true,(149273/500000)⟩, ⟨areaIndex (2,4,5),true,(86529/250000)⟩,
   ⟨areaIndex (2,5,7),false,(304441/500000)⟩, ⟨areaIndex (2,3,4),true,(324339/1000000)⟩, ⟨areaIndex (1,4,5),true,(78909/250000)⟩,
   ⟨areaIndex (1,3,4),true,(333469/1000000)⟩, ⟨areaIndex (0,8,9),false,(12811/20000)⟩, ⟨areaIndex (0,5,7),false,(328347/500000)⟩,
   ⟨areaIndex (0,2,3),true,(373369/1000000)⟩, ⟨areaIndex (4,7,9),true,(3873/40000)⟩, ⟨areaIndex (2,4,8),true,(40029/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 55,[2],⟨areaIndex (2,3,4),false,(163471/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[336, 364, 378, 53, 33, 6, 349],⟨areaIndex (4,5,7),true,(5771/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[329, 344, 44, 376, 36, 8, 38],⟨areaIndex (1,3,8),true,(192581/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[330, 345, 45, 377, 12, 7, 38],⟨areaIndex (2,3,8),true,(94477/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[331, 346, 46, 378, 22, 358, 30],⟨areaIndex (2,7,8),true,(131459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[332, 347, 47, 379, 382, 43, 42],⟨areaIndex (3,7,8),true,(112103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,0,1, true⟩,[14, 346, 54, 48, 340, 61],⟨areaIndex (0,1,8),false,(93331/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[332, 23, 377, 56, 392, 31, 372],⟨areaIndex (1,2,7),true,(97229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[333, 27, 39, 50, 393, 32, 373],⟨areaIndex (1,2,8),true,(107573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[16, 346, 379, 57, 2, 342],⟨areaIndex (0,1,7),false,(275663/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,2, true⟩,[51, 347, 27, 63, 395, 57, 340],⟨areaIndex (0,2,7),false,(116279/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[10, 49, 365, 25, 2, 8, 23],⟨areaIndex (1,7,8),true,(150323/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(150323/1000000)⟩, ⟨areaIndex (0,2,7),false,(116279/200000)⟩, ⟨areaIndex (0,1,7),false,(275663/500000)⟩,
   ⟨areaIndex (1,2,8),true,(107573/1000000)⟩, ⟨areaIndex (1,2,7),true,(97229/1000000)⟩, ⟨areaIndex (0,1,8),false,(93331/200000)⟩,
   ⟨areaIndex (3,7,8),true,(112103/1000000)⟩, ⟨areaIndex (2,7,8),true,(131459/1000000)⟩, ⟨areaIndex (2,3,8),true,(94477/250000)⟩,
   ⟨areaIndex (1,3,8),true,(192581/500000)⟩, ⟨areaIndex (4,5,7),true,(5771/40000)⟩, ⟨areaIndex (2,3,4),false,(163471/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[291, 49, 38, 26, 397, 46, 395],⟨areaIndex (0,1,7),true,(192051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[292, 33, 364, 9, 22, 14],⟨areaIndex (0,2,8),true,(6507/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[293, 34, 365, 10, 38, 50],⟨areaIndex (1,5,8),true,(46689/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[328, 25, 274, 369, 16, 47, 386],⟨areaIndex (0,5,7),true,(353549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[329, 26, 275, 370, 2, 390, 47],⟨areaIndex (0,7,8),true,(13473/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[20, 357, 12, 368, 348, 6],⟨areaIndex (0,2,8),false,(621287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[21, 358, 13, 369, 341, 57],⟨areaIndex (1,2,8),false,(306109/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[22, 359, 14, 370, 23, 367, 57],⟨areaIndex (3,4,8),true,(134473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[23, 360, 15, 371, 55, 57],⟨areaIndex (3,5,8),true,(34811/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[24, 361, 16, 372, 371, 37],⟨areaIndex (5,8,9),true,(25141/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[334, 0, 47, 373, 23, 393],⟨areaIndex (0,5,8),true,(112737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[335, 1, 48, 374, 388, 342],⟨areaIndex (1,8,9),false,(725113/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(725113/1000000)⟩, ⟨areaIndex (0,5,8),true,(112737/1000000)⟩, ⟨areaIndex (5,8,9),true,(25141/200000)⟩,
   ⟨areaIndex (3,5,8),true,(34811/250000)⟩, ⟨areaIndex (3,4,8),true,(134473/1000000)⟩, ⟨areaIndex (1,2,8),false,(306109/500000)⟩,
   ⟨areaIndex (0,2,8),false,(621287/1000000)⟩, ⟨areaIndex (0,7,8),true,(13473/100000)⟩, ⟨areaIndex (0,5,7),true,(353549/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(46689/500000)⟩, ⟨areaIndex (0,2,8),true,(6507/40000)⟩, ⟨areaIndex (0,1,7),true,(192051/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[336, 2, 49, 375, 336],⟨areaIndex (2,8,9),false,(686683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,2, true⟩,[0, 362, 284, 20, 6, 347],⟨areaIndex (1,2,7),false,(260773/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 363, 285, 21, 30, 6, 371],⟨areaIndex (3,4,7),true,(133357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[2, 364, 286, 22, 62, 6, 49],⟨areaIndex (3,5,7),true,(200621/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[22, 368],⟨areaIndex (1,3,5),true,(711953/1000000)⟩⟩, .regular ⟨.polynomial 34,[23, 369],⟨areaIndex (2,3,5),true,(711953/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[17, 407, 393],⟨areaIndex (0,1,3),true,(378051/1000000)⟩⟩, .regular ⟨.polynomial 35,[46, 8, 10],⟨areaIndex (0,3,5),true,(13611/31250)⟩⟩,
   .regular ⟨.polynomial 36,[406, 9, 374],⟨areaIndex (0,4,5),true,(298737/1000000)⟩⟩, .regular ⟨.polynomial 37,[16, 403, 370],⟨areaIndex (0,8,9),true,(32073/100000)⟩⟩,
   .regular ⟨.polynomial 39,[19, 22, 374],⟨areaIndex (1,5,7),true,(336701/1000000)⟩⟩, .regular ⟨.polynomial 56,[49, 389, 8],⟨areaIndex (2,3,4),true,(324503/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(324503/1000000)⟩, ⟨areaIndex (1,5,7),true,(336701/1000000)⟩, ⟨areaIndex (0,8,9),true,(32073/100000)⟩,
   ⟨areaIndex (0,4,5),true,(298737/1000000)⟩, ⟨areaIndex (0,3,5),true,(13611/31250)⟩, ⟨areaIndex (0,1,3),true,(378051/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(711953/1000000)⟩, ⟨areaIndex (1,3,5),true,(711953/1000000)⟩, ⟨areaIndex (3,5,7),true,(200621/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(133357/1000000)⟩, ⟨areaIndex (1,2,7),false,(260773/500000)⟩, ⟨areaIndex (2,8,9),false,(686683/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 40,[315, 50, 8],⟨areaIndex (2,5,7),false,(608233/1000000)⟩⟩, .regular ⟨.polynomial 57,[316, 388, 16],⟨areaIndex (2,3,8),false,(168689/250000)⟩⟩,
   .regular ⟨.polynomial 41,[389, 33, 378],⟨areaIndex (2,5,7),true,(317459/1000000)⟩⟩, .regular ⟨.polynomial 42,[34, 298, 376],⟨areaIndex (2,8,9),true,(373907/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[425, 390, 41, 405, 370],⟨areaIndex (1,2,5),true,(66503/500000)⟩⟩, .regular ⟨.polynomial 62,[50, 389, 9, 5, 320],⟨areaIndex (0,3,4),true,(194113/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[12, 387, 397, 390, 41],⟨areaIndex (3,5,9),true,(57243/500000)⟩⟩, .regular ⟨.polynomial 63,[2, 22, 14, 394, 322],⟨areaIndex (1,5,8),true,(93419/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[14, 384, 395, 16, 7],⟨areaIndex (3,5,8),true,(69767/500000)⟩⟩, .regular ⟨.polynomial 43,[396, 61, 395, 385, 8],⟨areaIndex (5,8,9),true,(125839/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[5, 416, 396, 33, 411, 30, 365],⟨areaIndex (0,2,7),true,(183471/1000000)⟩⟩, .regular ⟨.polynomial 18,[4, 39, 397, 410, 402, 12, 326],⟨areaIndex (1,7,9),true,(29489/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(29489/250000)⟩, ⟨areaIndex (0,2,7),true,(183471/1000000)⟩, ⟨areaIndex (5,8,9),true,(125839/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(69767/500000)⟩, ⟨areaIndex (1,5,8),true,(93419/1000000)⟩, ⟨areaIndex (3,5,9),true,(57243/500000)⟩,
   ⟨areaIndex (0,3,4),true,(194113/1000000)⟩, ⟨areaIndex (1,2,5),true,(66503/500000)⟩, ⟨areaIndex (2,8,9),true,(373907/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(317459/1000000)⟩, ⟨areaIndex (2,3,8),false,(168689/250000)⟩, ⟨areaIndex (2,5,7),false,(608233/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 45,[388, 403, 385, 18, 2, 62, 10],⟨areaIndex (5,7,9),true,(4039/31250)⟩⟩, .regular ⟨.polynomial 60,[7, 400, 29, 50, 423, 19, 49],⟨areaIndex (0,3,8),true,(184131/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[9, 394, 400, 413, 415, 22, 369],⟨areaIndex (2,3,7),true,(24553/250000)⟩⟩, .regular ⟨.polynomial 48,[419, 49, 22, 405, 10, 24, 330],⟨areaIndex (1,4,7),true,(2147/20000)⟩⟩,
   .regular ⟨.polynomial 21,[21, 394, 23, 426, 435, 32, 381],⟨areaIndex (1,4,8),true,(32399/250000)⟩⟩, .regular ⟨.polynomial 49,[62, 395, 23, 427, 54, 33, 382],⟨areaIndex (2,4,8),true,(40139/250000)⟩⟩,
   .regular ⟨.polynomial 61,[18, 5, 402, 313, 56, 398, 333],⟨areaIndex (4,7,9),true,(48527/500000)⟩⟩, .regular ⟨.polynomial 25,[8, 432, 4],⟨areaIndex (0,2,3),true,(374683/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[381, 426, 7],⟨areaIndex (0,5,7),false,(656453/1000000)⟩⟩, .regular ⟨.polynomial 50,[34, 382, 11],⟨areaIndex (0,8,9),false,(5121/8000)⟩⟩,
   .regular ⟨.polynomial 29,[421, 6, 31],⟨areaIndex (1,3,4),true,(333707/1000000)⟩⟩, .regular ⟨.polynomial 30,[6, 15, 401],⟨areaIndex (1,4,5),true,(63203/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(63203/200000)⟩, ⟨areaIndex (1,3,4),true,(333707/1000000)⟩, ⟨areaIndex (0,8,9),false,(5121/8000)⟩,
   ⟨areaIndex (0,5,7),false,(656453/1000000)⟩, ⟨areaIndex (0,2,3),true,(374683/1000000)⟩, ⟨areaIndex (4,7,9),true,(48527/500000)⟩,
   ⟨areaIndex (2,4,8),true,(40139/250000)⟩, ⟨areaIndex (1,4,8),true,(32399/250000)⟩, ⟨areaIndex (1,4,7),true,(2147/20000)⟩,
   ⟨areaIndex (2,3,7),true,(24553/250000)⟩, ⟨areaIndex (0,3,8),true,(184131/1000000)⟩, ⟨areaIndex (5,7,9),true,(4039/31250)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 51,[9, 414, 33],⟨areaIndex (2,3,4),true,(324569/1000000)⟩⟩, .regular ⟨.polynomial 52,[340, 10, 33],⟨areaIndex (2,5,7),false,(608167/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[8, 413, 404],⟨areaIndex (2,4,5),true,(86639/250000)⟩⟩, .regular ⟨.polynomial 31,[30],⟨areaIndex (0,2,5),true,(298737/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[3],⟨areaIndex (2,4,5),false,(675431/1000000)⟩⟩, .regular ⟨.polynomial 55,[2],⟨areaIndex (2,3,4),false,(163361/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[401, 429, 443, 53, 33, 6, 414],⟨areaIndex (4,5,7),true,(144343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[394, 409, 44, 441, 36, 8, 38],⟨areaIndex (1,3,8),true,(77117/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[395, 410, 45, 442, 12, 7, 38],⟨areaIndex (2,3,8),true,(378277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[396, 411, 46, 443, 22, 423, 30],⟨areaIndex (2,7,8),true,(131661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[397, 412, 47, 444, 447, 43, 42],⟨areaIndex (3,7,8),true,(112217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,0,1, true⟩,[14, 411, 54, 48, 405, 61],⟨areaIndex (0,1,8),false,(466443/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(466443/1000000)⟩, ⟨areaIndex (3,7,8),true,(112217/1000000)⟩, ⟨areaIndex (2,7,8),true,(131661/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(378277/1000000)⟩, ⟨areaIndex (1,3,8),true,(77117/200000)⟩, ⟨areaIndex (4,5,7),true,(144343/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(163361/250000)⟩, ⟨areaIndex (2,4,5),false,(675431/1000000)⟩, ⟨areaIndex (0,2,5),true,(298737/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(86639/250000)⟩, ⟨areaIndex (2,5,7),false,(608167/1000000)⟩, ⟨areaIndex (2,3,4),true,(324569/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[397, 23, 442, 56, 457, 31, 437],⟨areaIndex (1,2,7),true,(48617/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[398, 27, 39, 50, 458, 32, 438],⟨areaIndex (1,2,8),true,(53801/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[16, 411, 444, 57, 2, 407],⟨areaIndex (0,1,7),false,(551209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,2, true⟩,[51, 412, 27, 63, 460, 57, 405],⟨areaIndex (0,2,7),false,(116247/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[10, 49, 430, 25, 2, 8, 23],⟨areaIndex (1,7,8),true,(150471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[356, 49, 38, 26, 462, 46, 460],⟨areaIndex (0,1,7),true,(19277/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[357, 33, 429, 9, 22, 14],⟨areaIndex (0,2,8),true,(16301/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[358, 34, 430, 10, 38, 50],⟨areaIndex (1,5,8),true,(46731/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[393, 25, 339, 434, 16, 47, 451],⟨areaIndex (0,5,7),true,(176857/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[394, 26, 340, 435, 2, 455, 47],⟨areaIndex (0,7,8),true,(134837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[20, 422, 12, 433, 413, 6],⟨areaIndex (0,2,8),false,(155273/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[21, 423, 13, 434, 406, 57],⟨areaIndex (1,2,8),false,(611967/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(611967/1000000)⟩, ⟨areaIndex (0,2,8),false,(155273/250000)⟩, ⟨areaIndex (0,7,8),true,(134837/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(176857/500000)⟩, ⟨areaIndex (1,5,8),true,(46731/500000)⟩, ⟨areaIndex (0,2,8),true,(16301/100000)⟩,
   ⟨areaIndex (0,1,7),true,(19277/100000)⟩, ⟨areaIndex (1,7,8),true,(150471/1000000)⟩, ⟨areaIndex (0,2,7),false,(116247/200000)⟩,
   ⟨areaIndex (0,1,7),false,(551209/1000000)⟩, ⟨areaIndex (1,2,8),true,(53801/500000)⟩, ⟨areaIndex (1,2,7),true,(48617/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[22, 424, 14, 435, 23, 432, 57],⟨areaIndex (3,4,8),true,(67291/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[23, 425, 15, 436, 55, 57],⟨areaIndex (3,5,8),true,(139549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[24, 426, 16, 437, 436, 37],⟨areaIndex (5,8,9),true,(125889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[399, 0, 47, 438, 23, 458],⟨areaIndex (0,5,8),true,(14103/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[400, 1, 48, 439, 453, 407],⟨areaIndex (1,8,9),false,(724897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[401, 2, 49, 440, 401],⟨areaIndex (2,8,9),false,(686499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,2, true⟩,[0, 427, 349, 20, 6, 412],⟨areaIndex (1,2,7),false,(521341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 428, 350, 21, 30, 6, 436],⟨areaIndex (3,4,7),true,(66711/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[2, 429, 351, 22, 62, 6, 49],⟨areaIndex (3,5,7),true,(2511/12500)⟩⟩, .regular ⟨.polynomial 33,[22, 433],⟨areaIndex (1,3,5),true,(712067/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[23, 434],⟨areaIndex (2,3,5),true,(712067/1000000)⟩⟩, .regular ⟨.polynomial 0,[17, 472, 458],⟨areaIndex (0,1,3),true,(37877/100000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(37877/100000)⟩, ⟨areaIndex (2,3,5),true,(712067/1000000)⟩, ⟨areaIndex (1,3,5),true,(712067/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(2511/12500)⟩, ⟨areaIndex (3,4,7),true,(66711/500000)⟩, ⟨areaIndex (1,2,7),false,(521341/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(686499/1000000)⟩, ⟨areaIndex (1,8,9),false,(724897/1000000)⟩, ⟨areaIndex (0,5,8),true,(14103/125000)⟩,
   ⟨areaIndex (5,8,9),true,(125889/1000000)⟩, ⟨areaIndex (3,5,8),true,(139549/1000000)⟩, ⟨areaIndex (3,4,8),true,(67291/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 35,[46, 8, 10],⟨areaIndex (0,3,5),true,(54563/125000)⟩⟩, .regular ⟨.polynomial 36,[471, 9, 439],⟨areaIndex (0,4,5),true,(37353/125000)⟩⟩,
   .regular ⟨.polynomial 37,[16, 468, 435],⟨areaIndex (0,8,9),true,(320837/1000000)⟩⟩, .regular ⟨.polynomial 39,[19, 22, 439],⟨areaIndex (1,5,7),true,(336933/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[49, 454, 8],⟨areaIndex (2,3,4),true,(162317/500000)⟩⟩, .regular ⟨.polynomial 40,[380, 50, 8],⟨areaIndex (2,5,7),false,(151977/250000)⟩⟩,
   .regular ⟨.polynomial 57,[381, 453, 16],⟨areaIndex (2,3,8),false,(674451/1000000)⟩⟩, .regular ⟨.polynomial 41,[454, 33, 443],⟨areaIndex (2,5,7),true,(317661/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[34, 363, 441],⟨areaIndex (2,8,9),true,(374109/1000000)⟩⟩, .regular ⟨.polynomial 6,[490, 455, 41, 470, 435],⟨areaIndex (1,2,5),true,(16629/125000)⟩⟩,
   .regular ⟨.polynomial 62,[50, 454, 9, 5, 385],⟨areaIndex (0,3,4),true,(48663/250000)⟩⟩, .regular ⟨.polynomial 8,[12, 452, 462, 455, 41],⟨areaIndex (3,5,9),true,(114579/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(114579/1000000)⟩, ⟨areaIndex (0,3,4),true,(48663/250000)⟩, ⟨areaIndex (1,2,5),true,(16629/125000)⟩,
   ⟨areaIndex (2,8,9),true,(374109/1000000)⟩, ⟨areaIndex (2,5,7),true,(317661/1000000)⟩, ⟨areaIndex (2,3,8),false,(674451/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(151977/250000)⟩, ⟨areaIndex (2,3,4),true,(162317/500000)⟩, ⟨areaIndex (1,5,7),true,(336933/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(320837/1000000)⟩, ⟨areaIndex (0,4,5),true,(37353/125000)⟩, ⟨areaIndex (0,3,5),true,(54563/125000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 63,[2, 22, 14, 459, 387],⟨areaIndex (1,5,8),true,(2337/25000)⟩⟩, .regular ⟨.polynomial 12,[14, 449, 460, 16, 7],⟨areaIndex (3,5,8),true,(27933/200000)⟩⟩,
   .regular ⟨.polynomial 43,[461, 61, 460, 450, 8],⟨areaIndex (5,8,9),true,(125943/1000000)⟩⟩, .regular ⟨.polynomial 64,[5, 481, 461, 33, 476, 30, 430],⟨areaIndex (0,2,7),true,(92001/500000)⟩⟩,
   .regular ⟨.polynomial 18,[4, 39, 462, 475, 467, 12, 391],⟨areaIndex (1,7,9),true,(11799/100000)⟩⟩, .regular ⟨.polynomial 45,[453, 468, 450, 18, 2, 62, 10],⟨areaIndex (5,7,9),true,(2587/20000)⟩⟩,
   .regular ⟨.polynomial 60,[7, 465, 29, 50, 488, 19, 49],⟨areaIndex (0,3,8),true,(18437/100000)⟩⟩, .regular ⟨.polynomial 47,[9, 459, 465, 478, 480, 22, 434],⟨areaIndex (2,3,7),true,(307/3125)⟩⟩,
   .regular ⟨.polynomial 48,[484, 49, 22, 470, 10, 24, 395],⟨areaIndex (1,4,7),true,(53691/500000)⟩⟩, .regular ⟨.polynomial 21,[21, 459, 23, 491, 500, 32, 446],⟨areaIndex (1,4,8),true,(25939/200000)⟩⟩,
   .regular ⟨.polynomial 49,[62, 460, 23, 492, 54, 33, 447],⟨areaIndex (2,4,8),true,(80387/500000)⟩⟩, .regular ⟨.polynomial 61,[18, 5, 467, 378, 56, 463, 398],⟨areaIndex (4,7,9),true,(19431/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(19431/200000)⟩, ⟨areaIndex (2,4,8),true,(80387/500000)⟩, ⟨areaIndex (1,4,8),true,(25939/200000)⟩,
   ⟨areaIndex (1,4,7),true,(53691/500000)⟩, ⟨areaIndex (2,3,7),true,(307/3125)⟩, ⟨areaIndex (0,3,8),true,(18437/100000)⟩,
   ⟨areaIndex (5,7,9),true,(2587/20000)⟩, ⟨areaIndex (1,7,9),true,(11799/100000)⟩, ⟨areaIndex (0,2,7),true,(92001/500000)⟩,
   ⟨areaIndex (5,8,9),true,(125943/1000000)⟩, ⟨areaIndex (3,5,8),true,(27933/200000)⟩, ⟨areaIndex (1,5,8),true,(2337/25000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 25,[8, 497, 4],⟨areaIndex (0,2,3),true,(187621/500000)⟩⟩, .regular ⟨.polynomial 27,[446, 491, 7],⟨areaIndex (0,5,7),false,(656351/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[34, 447, 11],⟨areaIndex (0,8,9),false,(319967/500000)⟩⟩, .regular ⟨.polynomial 29,[486, 6, 31],⟨areaIndex (1,3,4),true,(83451/250000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 15, 466],⟨areaIndex (1,4,5),true,(12647/40000)⟩⟩, .regular ⟨.polynomial 51,[9, 479, 33],⟨areaIndex (2,3,4),true,(162331/500000)⟩⟩,
   .regular ⟨.polynomial 52,[405, 10, 33],⟨areaIndex (2,5,7),false,(15197/25000)⟩⟩, .regular ⟨.polynomial 54,[8, 478, 469],⟨areaIndex (2,4,5),true,(173387/500000)⟩⟩,
   .regular ⟨.polynomial 31,[30],⟨areaIndex (0,2,5),true,(37353/125000)⟩⟩, .regular ⟨.polynomial 55,[3],⟨areaIndex (2,4,5),false,(337669/500000)⟩⟩,
   .regular ⟨.polynomial 55,[2],⟨areaIndex (2,3,4),false,(326613/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[466, 494, 508, 53, 33, 6, 479],⟨areaIndex (4,5,7),true,(36093/250000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(36093/250000)⟩, ⟨areaIndex (2,3,4),false,(326613/500000)⟩, ⟨areaIndex (2,4,5),false,(337669/500000)⟩,
   ⟨areaIndex (0,2,5),true,(37353/125000)⟩, ⟨areaIndex (2,4,5),true,(173387/500000)⟩, ⟨areaIndex (2,5,7),false,(15197/25000)⟩,
   ⟨areaIndex (2,3,4),true,(162331/500000)⟩, ⟨areaIndex (1,4,5),true,(12647/40000)⟩, ⟨areaIndex (1,3,4),true,(83451/250000)⟩,
   ⟨areaIndex (0,8,9),false,(319967/500000)⟩, ⟨areaIndex (0,5,7),false,(656351/1000000)⟩, ⟨areaIndex (0,2,3),true,(187621/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[459, 474, 44, 506, 36, 8, 38],⟨areaIndex (1,3,8),true,(2411/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[460, 475, 45, 507, 12, 7, 38],⟨areaIndex (2,3,8),true,(37843/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[461, 476, 46, 508, 22, 488, 30],⟨areaIndex (2,7,8),true,(131751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[462, 477, 47, 509, 512, 43, 42],⟨areaIndex (3,7,8),true,(112263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,0,1, true⟩,[14, 476, 54, 48, 470, 61],⟨areaIndex (0,1,8),false,(116587/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[462, 23, 507, 56, 522, 31, 502],⟨areaIndex (1,2,7),true,(24309/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[463, 27, 39, 50, 523, 32, 503],⟨areaIndex (1,2,8),true,(3363/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[16, 476, 509, 57, 2, 472],⟨areaIndex (0,1,7),false,(137789/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,2, true⟩,[51, 477, 27, 63, 525, 57, 470],⟨areaIndex (0,2,7),false,(290583/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[10, 49, 495, 25, 2, 8, 23],⟨areaIndex (1,7,8),true,(30107/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[421, 49, 38, 26, 527, 46, 525],⟨areaIndex (0,1,7),true,(38617/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[422, 33, 494, 9, 22, 14],⟨areaIndex (0,2,8),true,(81577/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(81577/500000)⟩, ⟨areaIndex (0,1,7),true,(38617/200000)⟩, ⟨areaIndex (1,7,8),true,(30107/200000)⟩,
   ⟨areaIndex (0,2,7),false,(290583/500000)⟩, ⟨areaIndex (0,1,7),false,(137789/250000)⟩, ⟨areaIndex (1,2,8),true,(3363/31250)⟩,
   ⟨areaIndex (1,2,7),true,(24309/250000)⟩, ⟨areaIndex (0,1,8),false,(116587/250000)⟩, ⟨areaIndex (3,7,8),true,(112263/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(131751/1000000)⟩, ⟨areaIndex (2,3,8),true,(37843/100000)⟩, ⟨areaIndex (1,3,8),true,(2411/6250)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[423, 34, 495, 10, 38, 50],⟨areaIndex (1,5,8),true,(93497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[458, 25, 404, 499, 16, 47, 516],⟨areaIndex (0,5,7),true,(353789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[459, 26, 405, 500, 2, 520, 47],⟨areaIndex (0,7,8),true,(134883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[20, 487, 12, 498, 478, 6],⟨areaIndex (0,2,8),false,(621013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[21, 488, 13, 499, 471, 57],⟨areaIndex (1,2,8),false,(305931/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[22, 489, 14, 500, 23, 497, 57],⟨areaIndex (3,4,8),true,(67313/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[23, 490, 15, 501, 55, 57],⟨areaIndex (3,5,8),true,(17459/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[24, 491, 16, 502, 501, 37],⟨areaIndex (5,8,9),true,(31491/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[464, 0, 47, 503, 23, 523],⟨areaIndex (0,5,8),true,(112861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[465, 1, 48, 504, 518, 472],⟨areaIndex (1,8,9),false,(90601/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[466, 2, 49, 505, 466],⟨areaIndex (2,8,9),false,(85803/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,2, true⟩,[0, 492, 414, 20, 6, 477],⟨areaIndex (1,2,7),false,(104251/200000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,2,7),false,(104251/200000)⟩, ⟨areaIndex (2,8,9),false,(85803/125000)⟩, ⟨areaIndex (1,8,9),false,(90601/125000)⟩,
   ⟨areaIndex (0,5,8),true,(112861/1000000)⟩, ⟨areaIndex (5,8,9),true,(31491/250000)⟩, ⟨areaIndex (3,5,8),true,(17459/125000)⟩,
   ⟨areaIndex (3,4,8),true,(67313/500000)⟩, ⟨areaIndex (1,2,8),false,(305931/500000)⟩, ⟨areaIndex (0,2,8),false,(621013/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(134883/1000000)⟩, ⟨areaIndex (0,5,7),true,(353789/1000000)⟩, ⟨areaIndex (1,5,8),true,(93497/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 493, 415, 21, 30, 6, 501],⟨areaIndex (3,4,7),true,(133449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[2, 494, 416, 22, 62, 6, 49],⟨areaIndex (3,5,7),true,(6281/31250)⟩⟩,
   .regular ⟨.polynomial 33,[22, 498],⟨areaIndex (1,3,5),true,(712113/1000000)⟩⟩, .regular ⟨.polynomial 34,[23, 499],⟨areaIndex (2,3,5),true,(712113/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[17, 537, 523],⟨areaIndex (0,1,3),true,(75817/200000)⟩⟩, .regular ⟨.polynomial 35,[46, 8, 10],⟨areaIndex (0,3,5),true,(436903/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[536, 9, 504],⟨areaIndex (0,4,5),true,(298861/1000000)⟩⟩, .regular ⟨.polynomial 37,[16, 533, 500],⟨areaIndex (0,8,9),true,(320883/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[19, 22, 504],⟨areaIndex (1,5,7),true,(42129/125000)⟩⟩, .regular ⟨.polynomial 56,[49, 519, 8],⟨areaIndex (2,3,4),true,(324689/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[445, 50, 8],⟨areaIndex (2,5,7),false,(75971/125000)⟩⟩, .regular ⟨.polynomial 57,[446, 518, 16],⟨areaIndex (2,3,8),false,(84291/125000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(84291/125000)⟩, ⟨areaIndex (2,5,7),false,(75971/125000)⟩, ⟨areaIndex (2,3,4),true,(324689/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(42129/125000)⟩, ⟨areaIndex (0,8,9),true,(320883/1000000)⟩, ⟨areaIndex (0,4,5),true,(298861/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(436903/1000000)⟩, ⟨areaIndex (0,1,3),true,(75817/200000)⟩, ⟨areaIndex (2,3,5),true,(712113/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(712113/1000000)⟩, ⟨areaIndex (3,5,7),true,(6281/31250)⟩, ⟨areaIndex (3,4,7),true,(133449/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 41,[519, 33, 508],⟨areaIndex (2,5,7),true,(317751/1000000)⟩⟩, .regular ⟨.polynomial 42,[34, 428, 506],⟨areaIndex (2,8,9),true,(374199/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[555, 520, 41, 535, 500],⟨areaIndex (1,2,5),true,(33261/250000)⟩⟩, .regular ⟨.polynomial 62,[50, 519, 9, 5, 450],⟨areaIndex (0,3,4),true,(97439/500000)⟩⟩,
   .regular ⟨.polynomial 8,[12, 517, 527, 520, 41],⟨areaIndex (3,5,9),true,(1791/15625)⟩⟩, .regular ⟨.polynomial 63,[2, 22, 14, 524, 452],⟨areaIndex (1,5,8),true,(1461/15625)⟩⟩,
   .regular ⟨.polynomial 12,[14, 514, 525, 16, 7],⟨areaIndex (3,5,8),true,(69861/500000)⟩⟩, .regular ⟨.polynomial 43,[526, 61, 525, 515, 8],⟨areaIndex (5,8,9),true,(31497/250000)⟩⟩,
   .regular ⟨.polynomial 64,[5, 546, 526, 33, 541, 30, 495],⟨areaIndex (0,2,7),true,(36847/200000)⟩⟩, .regular ⟨.polynomial 18,[4, 39, 527, 540, 532, 12, 456],⟨areaIndex (1,7,9),true,(59003/500000)⟩⟩,
   .regular ⟨.polynomial 45,[518, 533, 515, 18, 2, 62, 10],⟨areaIndex (5,7,9),true,(129391/1000000)⟩⟩, .regular ⟨.polynomial 60,[7, 530, 29, 50, 553, 19, 49],⟨areaIndex (0,3,8),true,(18447/100000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(18447/100000)⟩, ⟨areaIndex (5,7,9),true,(129391/1000000)⟩, ⟨areaIndex (1,7,9),true,(59003/500000)⟩,
   ⟨areaIndex (0,2,7),true,(36847/200000)⟩, ⟨areaIndex (5,8,9),true,(31497/250000)⟩, ⟨areaIndex (3,5,8),true,(69861/500000)⟩,
   ⟨areaIndex (1,5,8),true,(1461/15625)⟩, ⟨areaIndex (3,5,9),true,(1791/15625)⟩, ⟨areaIndex (0,3,4),true,(97439/500000)⟩,
   ⟨areaIndex (1,2,5),true,(33261/250000)⟩, ⟨areaIndex (2,8,9),true,(374199/1000000)⟩, ⟨areaIndex (2,5,7),true,(317751/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 47,[9, 524, 530, 543, 545, 22, 499],⟨areaIndex (2,3,7),true,(24563/250000)⟩⟩, .regular ⟨.polynomial 48,[549, 49, 22, 535, 10, 24, 460],⟨areaIndex (1,4,7),true,(21479/200000)⟩⟩,
   .regular ⟨.polynomial 21,[21, 524, 23, 556, 565, 32, 511],⟨areaIndex (1,4,8),true,(64869/500000)⟩⟩, .regular ⟨.polynomial 49,[62, 525, 23, 557, 54, 33, 512],⟨areaIndex (2,4,8),true,(80433/500000)⟩⟩,
   .regular ⟨.polynomial 61,[18, 5, 532, 443, 56, 528, 463],⟨areaIndex (4,7,9),true,(243/2500)⟩⟩, .regular ⟨.polynomial 25,[8, 562, 4],⟨areaIndex (0,2,3),true,(375487/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[511, 556, 7],⟨areaIndex (0,5,7),false,(65631/100000)⟩⟩, .regular ⟨.polynomial 50,[34, 512, 11],⟨areaIndex (0,8,9),false,(159963/250000)⟩⟩,
   .regular ⟨.polynomial 29,[551, 6, 31],⟨areaIndex (1,3,4),true,(83461/250000)⟩⟩, .regular ⟨.polynomial 30,[6, 15, 531],⟨areaIndex (1,4,5),true,(158121/500000)⟩⟩,
   .regular ⟨.polynomial 51,[9, 544, 33],⟨areaIndex (2,3,4),true,(324701/1000000)⟩⟩, .regular ⟨.polynomial 52,[470, 10, 33],⟨areaIndex (2,5,7),false,(151939/250000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(151939/250000)⟩, ⟨areaIndex (2,3,4),true,(324701/1000000)⟩, ⟨areaIndex (1,4,5),true,(158121/500000)⟩,
   ⟨areaIndex (1,3,4),true,(83461/250000)⟩, ⟨areaIndex (0,8,9),false,(159963/250000)⟩, ⟨areaIndex (0,5,7),false,(65631/100000)⟩,
   ⟨areaIndex (0,2,3),true,(375487/1000000)⟩, ⟨areaIndex (4,7,9),true,(243/2500)⟩, ⟨areaIndex (2,4,8),true,(80433/500000)⟩,
   ⟨areaIndex (1,4,8),true,(64869/500000)⟩, ⟨areaIndex (1,4,7),true,(21479/200000)⟩, ⟨areaIndex (2,3,7),true,(24563/250000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 54,[8, 543, 534],⟨areaIndex (2,4,5),true,(173433/500000)⟩⟩, .regular ⟨.polynomial 31,[30],⟨areaIndex (0,2,5),true,(298861/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[3],⟨areaIndex (2,4,5),false,(675299/1000000)⟩⟩, .regular ⟨.polynomial 55,[2],⟨areaIndex (2,3,4),false,(326567/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[531, 559, 573, 53, 33, 6, 544],⟨areaIndex (4,5,7),true,(28877/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[524, 539, 44, 571, 36, 8, 38],⟨areaIndex (1,3,8),true,(77167/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[525, 540, 45, 572, 12, 7, 38],⟨areaIndex (2,3,8),true,(75699/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[526, 541, 46, 573, 22, 553, 30],⟨areaIndex (2,7,8),true,(131791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[527, 542, 47, 574, 577, 43, 42],⟨areaIndex (3,7,8),true,(112283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,0,1, true⟩,[14, 541, 54, 48, 535, 61],⟨areaIndex (0,1,8),false,(233153/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[527, 23, 572, 56, 587, 31, 567],⟨areaIndex (1,2,7),true,(48619/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[528, 27, 39, 50, 588, 32, 568],⟨areaIndex (1,2,8),true,(107623/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(107623/1000000)⟩, ⟨areaIndex (1,2,7),true,(48619/500000)⟩, ⟨areaIndex (0,1,8),false,(233153/500000)⟩,
   ⟨areaIndex (3,7,8),true,(112283/1000000)⟩, ⟨areaIndex (2,7,8),true,(131791/1000000)⟩, ⟨areaIndex (2,3,8),true,(75699/200000)⟩,
   ⟨areaIndex (1,3,8),true,(77167/200000)⟩, ⟨areaIndex (4,5,7),true,(28877/200000)⟩, ⟨areaIndex (2,3,4),false,(326567/500000)⟩,
   ⟨areaIndex (2,4,5),false,(675299/1000000)⟩, ⟨areaIndex (0,2,5),true,(298861/1000000)⟩, ⟨areaIndex (2,4,5),true,(173433/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[16, 541, 574, 57, 2, 537],⟨areaIndex (0,1,7),false,(551133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,2, true⟩,[51, 542, 27, 63, 590, 57, 535],⟨areaIndex (0,2,7),false,(290569/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[10, 49, 560, 25, 2, 8, 23],⟨areaIndex (1,7,8),true,(37641/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[486, 49, 38, 26, 592, 46, 590],⟨areaIndex (0,1,7),true,(24153/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[487, 33, 559, 9, 22, 14],⟨areaIndex (0,2,8),true,(10201/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[488, 34, 560, 10, 38, 50],⟨areaIndex (1,5,8),true,(11689/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[523, 25, 469, 564, 16, 47, 581],⟨areaIndex (0,5,7),true,(353821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[524, 26, 470, 565, 2, 585, 47],⟨areaIndex (0,7,8),true,(134903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[20, 552, 12, 563, 543, 6],⟨areaIndex (0,2,8),false,(620979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[21, 553, 13, 564, 536, 57],⟨areaIndex (1,2,8),false,(611817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[22, 554, 14, 565, 23, 562, 57],⟨areaIndex (3,4,8),true,(33661/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[23, 555, 15, 566, 55, 57],⟨areaIndex (3,5,8),true,(5589/40000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(5589/40000)⟩, ⟨areaIndex (3,4,8),true,(33661/250000)⟩, ⟨areaIndex (1,2,8),false,(611817/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(620979/1000000)⟩, ⟨areaIndex (0,7,8),true,(134903/1000000)⟩, ⟨areaIndex (0,5,7),true,(353821/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(11689/125000)⟩, ⟨areaIndex (0,2,8),true,(10201/62500)⟩, ⟨areaIndex (0,1,7),true,(24153/125000)⟩,
   ⟨areaIndex (1,7,8),true,(37641/250000)⟩, ⟨areaIndex (0,2,7),false,(290569/500000)⟩, ⟨areaIndex (0,1,7),false,(551133/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[24, 556, 16, 567, 566, 37],⟨areaIndex (5,8,9),true,(31499/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[529, 0, 47, 568, 23, 588],⟨areaIndex (0,5,8),true,(28219/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[530, 1, 48, 569, 583, 537],⟨areaIndex (1,8,9),false,(724771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[531, 2, 49, 570, 531],⟨areaIndex (2,8,9),false,(85799/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,2, true⟩,[0, 557, 479, 20, 6, 542],⟨areaIndex (1,2,7),false,(521219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 558, 480, 21, 30, 6, 566],⟨areaIndex (3,4,7),true,(6673/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[2, 559, 481, 22, 62, 6, 49],⟨areaIndex (3,5,7),true,(201043/1000000)⟩⟩, .regular ⟨.polynomial 33,[22, 563],⟨areaIndex (1,3,5),true,(712133/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[23, 564],⟨areaIndex (2,3,5),true,(712133/1000000)⟩⟩, .regular ⟨.polynomial 0,[17, 602, 588],⟨areaIndex (0,1,3),true,(47403/125000)⟩⟩,
   .regular ⟨.polynomial 35,[46, 8, 10],⟨areaIndex (0,3,5),true,(437071/1000000)⟩⟩, .regular ⟨.polynomial 36,[601, 9, 569],⟨areaIndex (0,4,5),true,(74719/250000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(74719/250000)⟩, ⟨areaIndex (0,3,5),true,(437071/1000000)⟩, ⟨areaIndex (0,1,3),true,(47403/125000)⟩,
   ⟨areaIndex (2,3,5),true,(712133/1000000)⟩, ⟨areaIndex (1,3,5),true,(712133/1000000)⟩, ⟨areaIndex (3,5,7),true,(201043/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(6673/50000)⟩, ⟨areaIndex (1,2,7),false,(521219/1000000)⟩, ⟨areaIndex (2,8,9),false,(85799/125000)⟩,
   ⟨areaIndex (1,8,9),false,(724771/1000000)⟩, ⟨areaIndex (0,5,8),true,(28219/250000)⟩, ⟨areaIndex (5,8,9),true,(31499/250000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 37,[16, 598, 565],⟨areaIndex (0,8,9),true,(320903/1000000)⟩⟩, .regular ⟨.polynomial 39,[19, 22, 569],⟨areaIndex (1,5,7),true,(84269/250000)⟩⟩,
   .regular ⟨.polynomial 56,[49, 584, 8],⟨areaIndex (2,3,4),true,(40589/125000)⟩⟩, .regular ⟨.polynomial 40,[510, 50, 8],⟨areaIndex (2,5,7),false,(121541/200000)⟩⟩,
   .regular ⟨.polynomial 57,[511, 583, 16],⟨areaIndex (2,3,8),false,(26971/40000)⟩⟩, .regular ⟨.polynomial 41,[584, 33, 573],⟨areaIndex (2,5,7),true,(317791/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[34, 493, 571],⟨areaIndex (2,8,9),true,(374239/1000000)⟩⟩, .regular ⟨.polynomial 6,[620, 585, 41, 600, 565],⟨areaIndex (1,2,5),true,(133049/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[50, 584, 9, 5, 515],⟨areaIndex (0,3,4),true,(7799/40000)⟩⟩, .regular ⟨.polynomial 8,[12, 582, 592, 585, 41],⟨areaIndex (3,5,9),true,(114643/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[2, 22, 14, 589, 517],⟨areaIndex (1,5,8),true,(18703/200000)⟩⟩, .regular ⟨.polynomial 12,[14, 579, 590, 16, 7],⟨areaIndex (3,5,8),true,(139747/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(139747/1000000)⟩, ⟨areaIndex (1,5,8),true,(18703/200000)⟩, ⟨areaIndex (3,5,9),true,(114643/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(7799/40000)⟩, ⟨areaIndex (1,2,5),true,(133049/1000000)⟩, ⟨areaIndex (2,8,9),true,(374239/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(317791/1000000)⟩, ⟨areaIndex (2,3,8),false,(26971/40000)⟩, ⟨areaIndex (2,5,7),false,(121541/200000)⟩,
   ⟨areaIndex (2,3,4),true,(40589/125000)⟩, ⟨areaIndex (1,5,7),true,(84269/250000)⟩, ⟨areaIndex (0,8,9),true,(320903/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 43,[591, 61, 590, 580, 8],⟨areaIndex (5,8,9),true,(126007/1000000)⟩⟩, .regular ⟨.polynomial 64,[5, 611, 591, 33, 606, 30, 560],⟨areaIndex (0,2,7),true,(92169/500000)⟩⟩,
   .regular ⟨.polynomial 18,[4, 39, 592, 605, 597, 12, 521],⟨areaIndex (1,7,9),true,(29503/250000)⟩⟩, .regular ⟨.polynomial 45,[583, 598, 580, 18, 2, 62, 10],⟨areaIndex (5,7,9),true,(129409/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[7, 595, 29, 50, 618, 19, 49],⟨areaIndex (0,3,8),true,(2883/15625)⟩⟩, .regular ⟨.polynomial 47,[9, 589, 595, 608, 610, 22, 564],⟨areaIndex (2,3,7),true,(98257/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[614, 49, 22, 600, 10, 24, 525],⟨areaIndex (1,4,7),true,(107401/1000000)⟩⟩, .regular ⟨.polynomial 21,[21, 589, 23, 621, 630, 32, 576],⟨areaIndex (1,4,8),true,(129757/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[62, 590, 23, 622, 54, 33, 577],⟨areaIndex (2,4,8),true,(80453/500000)⟩⟩, .regular ⟨.polynomial 61,[18, 5, 597, 508, 56, 593, 528],⟨areaIndex (4,7,9),true,(97219/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[8, 627, 4],⟨areaIndex (0,2,3),true,(75119/200000)⟩⟩, .regular ⟨.polynomial 27,[576, 621, 7],⟨areaIndex (0,5,7),false,(164073/250000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(164073/250000)⟩, ⟨areaIndex (0,2,3),true,(75119/200000)⟩, ⟨areaIndex (4,7,9),true,(97219/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(80453/500000)⟩, ⟨areaIndex (1,4,8),true,(129757/1000000)⟩, ⟨areaIndex (1,4,7),true,(107401/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(98257/1000000)⟩, ⟨areaIndex (0,3,8),true,(2883/15625)⟩, ⟨areaIndex (5,7,9),true,(129409/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(29503/250000)⟩, ⟨areaIndex (0,2,7),true,(92169/500000)⟩, ⟨areaIndex (5,8,9),true,(126007/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 27,[41, 577, 8],⟨areaIndex (0,7,9),false,(395471/1000000)⟩⟩, .regular ⟨.polynomial 50,[35, 578, 12],⟨areaIndex (0,8,9),false,(319909/500000)⟩⟩,
   .regular ⟨.polynomial 29,[617, 7, 32],⟨areaIndex (1,3,4),true,(333861/1000000)⟩⟩, .regular ⟨.polynomial 30,[7, 16, 597],⟨areaIndex (1,4,5),true,(19767/62500)⟩⟩,
   .regular ⟨.polynomial 51,[10, 610, 34],⟨areaIndex (2,3,4),true,(324717/1000000)⟩⟩, .regular ⟨.polynomial 52,[536, 11, 34],⟨areaIndex (2,5,7),false,(6077/10000)⟩⟩,
   .regular ⟨.polynomial 54,[9, 609, 600],⟨areaIndex (2,4,5),true,(173453/500000)⟩⟩, .support 65 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [51, 6] ⟨areaIndex (0,1,9),true,(118527/1000000)⟩,
   .regular ⟨.polynomial 31,[32],⟨areaIndex (0,2,5),true,(74719/250000)⟩⟩, .regular ⟨.polynomial 32,[36],⟨areaIndex (3,4,5),false,(287867/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[5],⟨areaIndex (2,4,5),false,(675283/1000000)⟩⟩, .regular ⟨.polynomial 55,[4],⟨areaIndex (2,3,4),false,(326547/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(326547/500000)⟩, ⟨areaIndex (2,4,5),false,(675283/1000000)⟩, ⟨areaIndex (3,4,5),false,(287867/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(74719/250000)⟩, ⟨areaIndex (0,1,9),true,(118527/1000000)⟩, ⟨areaIndex (2,4,5),true,(173453/500000)⟩,
   ⟨areaIndex (2,5,7),false,(6077/10000)⟩, ⟨areaIndex (2,3,4),true,(324717/1000000)⟩, ⟨areaIndex (1,4,5),true,(19767/62500)⟩,
   ⟨areaIndex (1,3,4),true,(333861/1000000)⟩, ⟨areaIndex (0,8,9),false,(319909/500000)⟩, ⟨areaIndex (0,7,9),false,(395471/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[599, 627, 641, 56, 36, 8, 612],⟨areaIndex (4,5,7),true,(14439/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[592, 607, 47, 639, 39, 10, 41],⟨areaIndex (1,3,8),true,(385867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[593, 608, 48, 640, 15, 9, 41],⟨areaIndex (2,3,8),true,(378523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[594, 609, 49, 641, 25, 621, 33],⟨areaIndex (2,7,8),true,(4119/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[595, 610, 50, 642, 645, 46, 45],⟨areaIndex (3,7,8),true,(28073/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,0,1, true⟩,[17, 609, 57, 51, 603, 64],⟨areaIndex (0,1,8),false,(29143/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[595, 29, 41, 52, 655, 34, 635],⟨areaIndex (1,2,8),true,(861/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[17, 608, 641, 59, 1, 604],⟨areaIndex (0,1,7),false,(137781/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,2, true⟩,[53, 609, 29, 65, 657, 59, 602],⟨areaIndex (0,2,7),false,(290563/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 51, 627, 27, 2, 7, 25],⟨areaIndex (1,7,8),true,(9411/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[553, 51, 40, 28, 659, 48, 657],⟨areaIndex (0,1,7),true,(96643/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[554, 35, 626, 8, 24, 14],⟨areaIndex (0,2,8),true,(163243/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(163243/1000000)⟩, ⟨areaIndex (0,1,7),true,(96643/500000)⟩, ⟨areaIndex (1,7,8),true,(9411/62500)⟩,
   ⟨areaIndex (0,2,7),false,(290563/500000)⟩, ⟨areaIndex (0,1,7),false,(137781/250000)⟩, ⟨areaIndex (1,2,8),true,(861/8000)⟩,
   ⟨areaIndex (0,1,8),false,(29143/62500)⟩, ⟨areaIndex (3,7,8),true,(28073/250000)⟩, ⟨areaIndex (2,7,8),true,(4119/31250)⟩,
   ⟨areaIndex (2,3,8),true,(378523/1000000)⟩, ⟨areaIndex (1,3,8),true,(385867/1000000)⟩, ⟨areaIndex (4,5,7),true,(14439/100000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[555, 36, 627, 9, 40, 52],⟨areaIndex (1,5,8),true,(46759/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[556, 37, 628, 10, 13, 15],⟨areaIndex (3,4,8),false,(433707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[591, 28, 537, 632, 17, 50, 649],⟨areaIndex (0,5,7),true,(176917/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[592, 29, 538, 633, 3, 653, 50],⟨areaIndex (0,7,8),true,(2108/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[22, 620, 12, 631, 611, 7],⟨areaIndex (0,2,8),false,(620963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[23, 621, 13, 632, 604, 60],⟨areaIndex (1,2,8),false,(305899/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[24, 622, 14, 633, 19, 636],⟨areaIndex (2,4,8),false,(227183/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[25, 623, 15, 634, 26, 631, 61],⟨areaIndex (3,4,8),true,(33663/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[26, 624, 16, 635, 59, 61],⟨areaIndex (3,5,8),true,(34937/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[27, 625, 17, 636, 635, 41],⟨areaIndex (5,8,9),true,(126011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[598, 0, 51, 637, 25, 657],⟨areaIndex (0,5,8),true,(112883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[599, 1, 52, 638, 652, 606],⟨areaIndex (1,8,9),false,(724753/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(724753/1000000)⟩, ⟨areaIndex (0,5,8),true,(112883/1000000)⟩, ⟨areaIndex (5,8,9),true,(126011/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(34937/250000)⟩, ⟨areaIndex (3,4,8),true,(33663/250000)⟩, ⟨areaIndex (2,4,8),false,(227183/500000)⟩,
   ⟨areaIndex (1,2,8),false,(305899/500000)⟩, ⟨areaIndex (0,2,8),false,(620963/1000000)⟩, ⟨areaIndex (0,7,8),true,(2108/15625)⟩,
   ⟨areaIndex (0,5,7),true,(176917/500000)⟩, ⟨areaIndex (3,4,8),false,(433707/1000000)⟩, ⟨areaIndex (1,5,8),true,(46759/500000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[600, 2, 53, 639, 600],⟨areaIndex (2,8,9),false,(686377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,2, true⟩,[0, 626, 548, 21, 7, 611],⟨areaIndex (1,2,7),false,(521203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 627, 549, 22, 33, 6, 635],⟨areaIndex (3,4,7),true,(26693/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[2, 628, 550, 23, 66, 6, 53],⟨areaIndex (3,5,7),true,(40213/200000)⟩⟩,
   .regular ⟨.polynomial 33,[23, 632],⟨areaIndex (1,3,5),true,(356071/500000)⟩⟩, .regular ⟨.polynomial 34,[24, 633],⟨areaIndex (2,3,5),true,(356071/500000)⟩⟩,
   .regular ⟨.polynomial 0,[19, 671, 657],⟨areaIndex (0,1,3),true,(189643/500000)⟩⟩, .regular ⟨.polynomial 35,[50, 8, 10],⟨areaIndex (0,3,5),true,(437143/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[670, 9, 638],⟨areaIndex (0,4,5),true,(298883/1000000)⟩⟩, .regular ⟨.polynomial 37,[17, 667, 634],⟨areaIndex (0,8,9),true,(20057/62500)⟩⟩,
   .regular ⟨.polynomial 38,[619, 661, 6],⟨areaIndex (1,5,7),false,(696093/1000000)⟩⟩, .regular ⟨.polynomial 39,[22, 25, 639],⟨areaIndex (1,5,7),true,(168547/500000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(168547/500000)⟩, ⟨areaIndex (1,5,7),false,(696093/1000000)⟩, ⟨areaIndex (0,8,9),true,(20057/62500)⟩,
   ⟨areaIndex (0,4,5),true,(298883/1000000)⟩, ⟨areaIndex (0,3,5),true,(437143/1000000)⟩, ⟨areaIndex (0,1,3),true,(189643/500000)⟩,
   ⟨areaIndex (2,3,5),true,(356071/500000)⟩, ⟨areaIndex (1,3,5),true,(356071/500000)⟩, ⟨areaIndex (3,5,7),true,(40213/200000)⟩,
   ⟨areaIndex (3,4,7),true,(26693/200000)⟩, ⟨areaIndex (1,2,7),false,(521203/1000000)⟩, ⟨areaIndex (2,8,9),false,(686377/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 56,[54, 654, 9],⟨areaIndex (2,3,4),true,(162361/500000)⟩⟩, .regular ⟨.polynomial 40,[580, 55, 9],⟨areaIndex (2,5,7),false,(303839/500000)⟩⟩,
   .regular ⟨.polynomial 57,[581, 653, 17],⟨areaIndex (2,3,8),false,(168563/250000)⟩⟩, .regular ⟨.polynomial 41,[654, 35, 643],⟨areaIndex (2,5,7),true,(19863/62500)⟩⟩,
   .regular ⟨.polynomial 42,[36, 563, 641],⟨areaIndex (2,8,9),true,(23391/62500)⟩⟩, .regular ⟨.polynomial 6,[690, 655, 44, 670, 635],⟨areaIndex (1,2,5),true,(133051/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[55, 654, 10, 5, 585],⟨areaIndex (0,3,4),true,(24377/125000)⟩⟩, .regular ⟨.polynomial 8,[13, 652, 662, 655, 43],⟨areaIndex (3,5,9),true,(114651/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[2, 23, 15, 659, 587],⟨areaIndex (1,5,8),true,(1169/12500)⟩⟩, .regular ⟨.polynomial 12,[15, 649, 660, 17, 7],⟨areaIndex (3,5,8),true,(69879/500000)⟩⟩,
   .regular ⟨.polynomial 43,[661, 66, 660, 650, 8],⟨areaIndex (5,8,9),true,(25203/200000)⟩⟩, .regular ⟨.polynomial 66,[51, 661, 682, 676, 630],⟨areaIndex (0,2,9),true,(7543/50000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(7543/50000)⟩, ⟨areaIndex (5,8,9),true,(25203/200000)⟩, ⟨areaIndex (3,5,8),true,(69879/500000)⟩,
   ⟨areaIndex (1,5,8),true,(1169/12500)⟩, ⟨areaIndex (3,5,9),true,(114651/1000000)⟩, ⟨areaIndex (0,3,4),true,(24377/125000)⟩,
   ⟨areaIndex (1,2,5),true,(133051/1000000)⟩, ⟨areaIndex (2,8,9),true,(23391/62500)⟩, ⟨areaIndex (2,5,7),true,(19863/62500)⟩,
   ⟨areaIndex (2,3,8),false,(168563/250000)⟩, ⟨areaIndex (2,5,7),false,(303839/500000)⟩, ⟨areaIndex (2,3,4),true,(162361/500000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 64,[6, 682, 662, 37, 677, 33, 631],⟨areaIndex (0,2,7),true,(184383/1000000)⟩⟩, .regular ⟨.polynomial 67,[12, 34, 661, 0, 54, 690, 592],⟨areaIndex (0,4,7),true,(90577/500000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 111, 664, 677, 669, 14, 593],⟨areaIndex (1,7,9),true,(23603/200000)⟩⟩, .regular ⟨.polynomial 45,[655, 670, 652, 21, 4, 69, 12],⟨areaIndex (5,7,9),true,(129417/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[9, 667, 32, 55, 690, 22, 53],⟨areaIndex (0,3,8),true,(184529/1000000)⟩⟩, .regular ⟨.polynomial 47,[11, 661, 667, 680, 682, 25, 636],⟨areaIndex (2,3,7),true,(98259/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[686, 53, 25, 672, 12, 27, 597],⟨areaIndex (1,4,7),true,(107403/1000000)⟩⟩, .regular ⟨.polynomial 21,[24, 661, 26, 693, 702, 35, 648],⟨areaIndex (1,4,8),true,(25953/200000)⟩⟩,
   .regular ⟨.polynomial 49,[69, 662, 26, 694, 59, 36, 649],⟨areaIndex (2,4,8),true,(160923/1000000)⟩⟩, .regular ⟨.polynomial 68,[13, 695, 692, 37, 697, 663, 650],⟨areaIndex (4,8,9),true,(148011/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[21, 6, 670, 581, 63, 666, 601],⟨areaIndex (4,7,9),true,(97227/1000000)⟩⟩, .regular ⟨.polynomial 25,[10, 700, 5],⟨areaIndex (0,2,3),true,(187821/500000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(187821/500000)⟩, ⟨areaIndex (4,7,9),true,(97227/1000000)⟩, ⟨areaIndex (4,8,9),true,(148011/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(160923/1000000)⟩, ⟨areaIndex (1,4,8),true,(25953/200000)⟩, ⟨areaIndex (1,4,7),true,(107403/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(98259/1000000)⟩, ⟨areaIndex (0,3,8),true,(184529/1000000)⟩, ⟨areaIndex (5,7,9),true,(129417/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(23603/200000)⟩, ⟨areaIndex (0,4,7),true,(90577/500000)⟩, ⟨areaIndex (0,2,7),true,(184383/1000000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 69,[7, 37, 14],⟨areaIndex (0,3,5),true,(43717/100000)⟩⟩, .regular ⟨.polynomial 27,[650, 695, 9],⟨areaIndex (0,5,7),false,(164071/250000)⟩⟩,
   .regular ⟨.polynomial 27,[47, 651, 10],⟨areaIndex (0,7,9),false,(7909/20000)⟩⟩, .regular ⟨.polynomial 50,[40, 652, 16],⟨areaIndex (0,8,9),false,(639803/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[691, 9, 37],⟨areaIndex (1,3,4),true,(83467/250000)⟩⟩, .regular ⟨.polynomial 30,[9, 20, 671],⟨areaIndex (1,4,5),true,(63257/200000)⟩⟩,
   .regular ⟨.polynomial 51,[12, 684, 39],⟨areaIndex (2,3,4),true,(81181/250000)⟩⟩, .regular ⟨.polynomial 52,[610, 13, 39],⟨areaIndex (2,5,7),false,(151919/250000)⟩⟩,
   .regular ⟨.polynomial 52,[611, 28, 40],⟨areaIndex (2,3,7),false,(388127/1000000)⟩⟩, .regular ⟨.polynomial 52,[612, 15, 29],⟨areaIndex (3,5,7),false,(490933/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[613, 685, 24],⟨areaIndex (2,3,8),false,(337121/500000)⟩⟩, .regular ⟨.polynomial 54,[14, 686, 677],⟨areaIndex (2,4,5),true,(346923/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(346923/1000000)⟩, ⟨areaIndex (2,3,8),false,(337121/500000)⟩, ⟨areaIndex (3,5,7),false,(490933/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(388127/1000000)⟩, ⟨areaIndex (2,5,7),false,(151919/250000)⟩, ⟨areaIndex (2,3,4),true,(81181/250000)⟩,
   ⟨areaIndex (1,4,5),true,(63257/200000)⟩, ⟨areaIndex (1,3,4),true,(83467/250000)⟩, ⟨areaIndex (0,8,9),false,(639803/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(7909/20000)⟩, ⟨areaIndex (0,5,7),false,(164071/250000)⟩, ⟨areaIndex (0,3,5),true,(43717/100000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 71,[73, 649, 686],⟨areaIndex (4,5,9),false,(81239/125000)⟩⟩, .regular ⟨.polynomial 72,[5, 688, 677],⟨areaIndex (2,7,8),false,(105419/250000)⟩⟩,
   .regular ⟨.polynomial 73,[34, 650, 22],⟨areaIndex (2,7,9),false,(458163/1000000)⟩⟩, .support 65 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [64, 12] ⟨areaIndex (0,1,9),true,(118569/1000000)⟩,
   .regular ⟨.polynomial 31,[43],⟨areaIndex (0,2,5),true,(298883/1000000)⟩⟩, .regular ⟨.polynomial 32,[47],⟨areaIndex (3,4,5),false,(143929/500000)⟩⟩,
   .regular ⟨.polynomial 55,[11],⟨areaIndex (2,4,5),false,(168819/250000)⟩⟩, .regular ⟨.polynomial 55,[7],⟨areaIndex (2,3,4),false,(653077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[679, 707, 721, 69, 47, 14, 692],⟨areaIndex (4,5,7),true,(144393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[677, 27, 722, 32, 719, 24, 61],⟨areaIndex (4,7,8),true,(109153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[673, 688, 59, 720, 51, 17, 53],⟨areaIndex (1,3,8),true,(385881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[674, 689, 60, 721, 23, 16, 53],⟨areaIndex (2,3,8),true,(75707/200000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(75707/200000)⟩, ⟨areaIndex (1,3,8),true,(385881/1000000)⟩, ⟨areaIndex (4,7,8),true,(109153/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(144393/1000000)⟩, ⟨areaIndex (2,3,4),false,(653077/1000000)⟩, ⟨areaIndex (2,4,5),false,(168819/250000)⟩,
   ⟨areaIndex (3,4,5),false,(143929/500000)⟩, ⟨areaIndex (0,2,5),true,(298883/1000000)⟩, ⟨areaIndex (0,1,9),true,(118569/1000000)⟩,
   ⟨areaIndex (2,7,9),false,(458163/1000000)⟩, ⟨areaIndex (2,7,8),false,(105419/250000)⟩, ⟨areaIndex (4,5,9),false,(81239/125000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[675, 690, 61, 722, 35, 702, 44],⟨areaIndex (2,7,8),true,(16477/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[676, 691, 62, 723, 726, 58, 57],⟨areaIndex (3,7,8),true,(22459/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,0,1, true⟩,[24, 690, 70, 63, 684, 78],⟨areaIndex (0,1,8),false,(11657/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,5, false⟩,[25, 691, 71, 64, 734, 52],⟨areaIndex (1,5,8),false,(220589/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[26, 692, 72, 65, 11, 20],⟨areaIndex (2,5,8),false,(354291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[27, 693, 73, 66, 729, 45, 697],⟨areaIndex (3,8,9),true,(3869/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[679, 43, 56, 67, 739, 48, 719],⟨areaIndex (1,2,8),true,(107627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[27, 692, 725, 75, 4, 688],⟨areaIndex (0,1,7),false,(6889/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,4, false⟩,[28, 693, 726, 76, 730, 682],⟨areaIndex (0,4,7),false,(597093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,2, true⟩,[69, 694, 42, 83, 742, 76, 687],⟨areaIndex (0,2,7),false,(1816/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,8, true⟩,[14, 67, 712, 40, 75, 80],⟨areaIndex (4,7,8),false,(383063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[638, 67, 55, 41, 744, 64, 742],⟨areaIndex (0,1,7),true,(193313/1000000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(193313/1000000)⟩, ⟨areaIndex (4,7,8),false,(383063/1000000)⟩, ⟨areaIndex (0,2,7),false,(1816/3125)⟩,
   ⟨areaIndex (0,4,7),false,(597093/1000000)⟩, ⟨areaIndex (0,1,7),false,(6889/12500)⟩, ⟨areaIndex (1,2,8),true,(107627/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(3869/31250)⟩, ⟨areaIndex (2,5,8),false,(354291/1000000)⟩, ⟨areaIndex (1,5,8),false,(220589/500000)⟩,
   ⟨areaIndex (0,1,8),false,(11657/25000)⟩, ⟨areaIndex (3,7,8),true,(22459/200000)⟩, ⟨areaIndex (2,7,8),true,(16477/125000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,3, true⟩,[639, 68, 56, 42, 728, 681],⟨areaIndex (1,3,7),false,(50387/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[640, 69, 57, 43, 17, 19],⟨areaIndex (3,4,7),false,(384677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,9, false⟩,[641, 70, 58, 44, 675, 707, 25],⟨areaIndex (4,7,9),false,(399731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[642, 53, 714, 15, 39, 22],⟨areaIndex (0,2,8),true,(32651/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[643, 54, 715, 16, 732, 685],⟨areaIndex (1,3,8),false,(72173/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[644, 55, 716, 17, 59, 72],⟨areaIndex (1,5,8),true,(93521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[645, 56, 717, 18, 645],⟨areaIndex (3,5,8),false,(87093/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[646, 57, 718, 19, 682, 565],⟨areaIndex (3,8,9),false,(569537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, false⟩,[25, 710, 719, 47, 681, 31],⟨areaIndex (4,8,9),false,(143021/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[682, 46, 628, 723, 5, 743, 71],⟨areaIndex (0,7,8),true,(33729/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[38, 710, 21, 721, 701, 12],⟨areaIndex (0,2,8),false,(620957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,3, true⟩,[39, 711, 22, 722, 47, 700, 748],⟨areaIndex (0,3,8),false,(538023/1000000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(538023/1000000)⟩, ⟨areaIndex (0,2,8),false,(620957/1000000)⟩, ⟨areaIndex (0,7,8),true,(33729/250000)⟩,
   ⟨areaIndex (4,8,9),false,(143021/250000)⟩, ⟨areaIndex (3,8,9),false,(569537/1000000)⟩, ⟨areaIndex (3,5,8),false,(87093/200000)⟩,
   ⟨areaIndex (1,5,8),true,(93521/1000000)⟩, ⟨areaIndex (1,3,8),false,(72173/100000)⟩, ⟨areaIndex (0,2,8),true,(32651/200000)⟩,
   ⟨areaIndex (4,7,9),false,(399731/1000000)⟩, ⟨areaIndex (3,4,7),false,(384677/1000000)⟩, ⟨areaIndex (1,3,7),false,(50387/125000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,0,7, true⟩,[40, 712, 23, 723, 59, 46],⟨areaIndex (0,7,8),false,(106797/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[41, 713, 24, 724, 696, 83],⟨areaIndex (1,2,8),false,(611789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[42, 714, 25, 725, 43, 722, 83],⟨areaIndex (3,4,8),true,(2104/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[43, 715, 26, 726, 81, 83],⟨areaIndex (3,5,8),true,(139759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[44, 716, 27, 727, 726, 60],⟨areaIndex (5,8,9),true,(126017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[689, 0, 72, 728, 36, 748],⟨areaIndex (0,5,8),true,(56443/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[690, 1, 73, 729, 743, 697],⟨areaIndex (1,8,9),false,(362373/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[691, 2, 74, 730, 691],⟨areaIndex (2,8,9),false,(686371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 717, 639, 31, 49, 5, 725],⟨areaIndex (3,4,7),true,(133467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 718, 640, 32, 87, 5, 73],⟨areaIndex (3,5,7),true,(8043/40000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(8043/40000)⟩, ⟨areaIndex (3,4,7),true,(133467/1000000)⟩, ⟨areaIndex (2,8,9),false,(686371/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(362373/500000)⟩, ⟨areaIndex (0,5,8),true,(56443/500000)⟩, ⟨areaIndex (5,8,9),true,(126017/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(139759/1000000)⟩, ⟨areaIndex (3,4,8),true,(2104/15625)⟩, ⟨areaIndex (1,2,8),false,(611789/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(106797/250000)⟩] ++ state56

theorem steps57_checked : replay facts clauses state56 steps57 = some state57 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(189643/500000)⟩, ⟨areaIndex (0,1,7),true,(193313/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(6889/12500)⟩, ⟨areaIndex (0,1,9),true,(118569/1000000)⟩, ⟨areaIndex (0,1,9),false,(681449140919/1000000000000)⟩,
   ⟨areaIndex (0,2,3),true,(187821/500000)⟩, ⟨areaIndex (0,2,4),true,(169951230429/500000000000)⟩, ⟨areaIndex (0,2,5),true,(298883/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(184383/1000000)⟩, ⟨areaIndex (0,2,8),false,(620957/1000000)⟩, ⟨areaIndex (0,2,9),true,(7543/50000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,3,4),true,(24377/125000)⟩, ⟨areaIndex (0,3,5),true,(43717/100000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(184529/1000000)⟩, ⟨areaIndex (0,3,8),false,(538023/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,9),false,(729581/1000000)⟩, ⟨areaIndex (0,4,5),true,(298883/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(94694970667/125000000000)⟩, ⟨areaIndex (0,4,7),true,(90577/500000)⟩, ⟨areaIndex (0,4,7),false,(597093/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(56443/500000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(878701/1000000)⟩, ⟨areaIndex (0,7,8),true,(33729/250000)⟩, ⟨areaIndex (0,7,8),false,(106797/250000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(20057/62500)⟩, ⟨areaIndex (0,8,9),false,(639803/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,5),true,(133051/1000000)⟩,
   ⟨areaIndex (1,2,5),false,(95837/125000)⟩, ⟨areaIndex (1,2,8),true,(107627/1000000)⟩, ⟨areaIndex (1,2,8),false,(611789/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(356071/500000)⟩, ⟨areaIndex (1,3,5),false,(495078719/500000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),false,(50387/125000)⟩, ⟨areaIndex (1,3,8),true,(385881/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(72173/100000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(63257/200000)⟩,
   ⟨areaIndex (1,4,5),false,(107767/125000)⟩, ⟨areaIndex (1,5,8),true,(93521/1000000)⟩, ⟨areaIndex (1,5,8),false,(220589/500000)⟩,
   ⟨areaIndex (1,5,9),false,(3801103921/3906250000)⟩, ⟨areaIndex (1,8,9),false,(362373/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,7),true,(98259/1000000)⟩, ⟨areaIndex (2,3,7),false,(388127/1000000)⟩, ⟨areaIndex (2,3,8),false,(337121/500000)⟩,
   ⟨areaIndex (2,4,5),true,(346923/1000000)⟩, ⟨areaIndex (2,4,5),false,(168819/250000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(19863/62500)⟩, ⟨areaIndex (2,5,7),false,(151919/250000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),false,(354291/1000000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,7,8),true,(16477/125000)⟩,
   ⟨areaIndex (2,7,8),false,(105419/250000)⟩, ⟨areaIndex (2,7,9),true,(18681/125000)⟩, ⟨areaIndex (2,7,9),false,(458163/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,5),false,(143929/500000)⟩, ⟨areaIndex (3,4,7),true,(133467/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(384677/1000000)⟩, ⟨areaIndex (3,5,7),true,(8043/40000)⟩, ⟨areaIndex (3,5,7),false,(490933/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(139759/1000000)⟩, ⟨areaIndex (3,5,8),false,(87093/200000)⟩, ⟨areaIndex (3,7,8),true,(22459/200000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(3869/31250)⟩, ⟨areaIndex (3,8,9),false,(569537/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(144393/1000000)⟩, ⟨areaIndex (4,7,8),true,(109153/1000000)⟩, ⟨areaIndex (4,7,8),false,(383063/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(97227/1000000)⟩, ⟨areaIndex (4,7,9),false,(399731/1000000)⟩, ⟨areaIndex (4,8,9),true,(148011/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(143021/250000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(129417/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(126017/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  have hb54 := replay_sound hs hx hr hb53 steps53_checked
  have hb55 := replay_sound hs hx hr hb54 steps54_checked
  have hb56 := replay_sound hs hx hr hb55 steps55_checked
  have hb57 := replay_sound hs hx hr hb56 steps56_checked
  have hb58 := replay_sound hs hx hr hb57 steps57_checked
  have hsub : exported.all (state57.contains) = true := by decide +kernel
  intro e he
  exact hb58 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpppmmStage0
