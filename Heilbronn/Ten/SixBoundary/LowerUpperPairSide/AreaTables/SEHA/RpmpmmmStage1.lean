module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rpmpmmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmpmmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(153/500)), ((21139/200000),(494029/1000000)), ((493243/1000000),(881577/1000000)), ((147567/200000),(907/1000)), ((386619/1000000),(647549/1000000)), ((813863/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((22933/40000),(849573/1000000)), ((567161/1000000),(779433/1000000)), ((43823/250000),(413763/1000000)), ((289559/500000),(41293/50000)), ((71/100),(1)), ((119863/1000000),(23997/100000))]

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
   Bracket.fact (0,4,8) true, Bracket.fact (2,4,7) false, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (1,3,7) true, Bracket.fact (0,3,8) true,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(591138061501/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(509784880197/1000000000000)⟩,
   ⟨areaIndex (2,5,8),false,(173661337869/500000000000)⟩, ⟨areaIndex (2,3,5),false,(954128401/1000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,5),false,(569931834213/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(37354465761/62500000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(27343116471/100000000000)⟩,
   ⟨areaIndex (0,2,8),false,(335992795869/500000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(835827777/1000000000)⟩,
   ⟨areaIndex (0,1,4),false,(13525153/25000000)⟩, ⟨areaIndex (0,1,3),false,(602911429/1000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(186709615961/250000000000)⟩, ⟨areaIndex (1,5,9),true,(58746651/250000000)⟩,
   ⟨areaIndex (1,5,7),true,(344730062117/1000000000000)⟩, ⟨areaIndex (1,3,5),true,(194075740797/250000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(5137207769/25000000000)⟩, ⟨areaIndex (0,5,9),true,(36058273/100000000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(51826845257/100000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),true,(304823051/1000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(289347061889/1000000000000)⟩,
   ⟨areaIndex (0,2,4),true,(57577007/125000000)⟩, ⟨areaIndex (0,2,3),true,(106168340799/250000000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(34841848353/250000000000)⟩,
   ⟨areaIndex (0,1,3),true,(9258977527/50000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (591138061501/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (509784880197/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (173661337869/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (954128401/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (569931834213/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,8) true false
      [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10])] (37354465761/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (27343116471/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (335992795869/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (835827777/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (13525153/25000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (602911429/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (186709615961/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (58746651/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (344730062117/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (194075740797/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,8,9) false true
      [((1),[10, 13]), ((-1),[0, 10]), ((-1),[11, 12]), ((1),[0, 12])] (5137207769/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false true
      [((-1),[5, 12]), ((1),[0, 12])] (36058273/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (51826845257/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (304823051/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (289347061889/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (57577007/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (106168340799/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (34841848353/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (9258977527/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,5,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,5,7,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,3,7,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,0,3,7,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨9,0,2,3,5⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 4 2 5 7 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 4 5 7 8 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 7 2 3 5 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 3 5 0 1 4 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 3 5 0 4 7 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 3 5 0 4 8 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 4 7 2 3 5 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 4 9 0 3 7 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,3,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,4,5,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,5,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (2,3,4,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,5,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (3,4,7,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (4,5,8,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (5,7,8,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def terms32 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-1),[(0,4,9),(0,1,4)]), ((1023/1000),[(0,4,9)]), ((-1023/1000),[(1,4,9)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms34 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .fan (0,5,7) 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (1,5,7) 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (3,5,9) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (3,5,9) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (5,7,9) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨3,5,7,8,9⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 0 2 1 3 5 9

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 0 8 2 3 5 9

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 1 7 2 3 5 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 3 5 1 4 7 9

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 7 9 0 2 3 5

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 7 9 1 2 3 5

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,3,4,7)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (0,3,5,7)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (1,5,7,8)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (3,5,8,9)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (3,7,8,9)

def clause56 : Clause := [(relation56.index facts true).getD []]

def terms57 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation58 : Relation := .fan (0,3,5) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (2,3,8) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (3,4,9) 7

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (3,8,9) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (4,5,9) 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨3,0,7,8,9⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 0 4 3 5 8 9

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 3 5 0 2 4 8

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 3 5 2 4 7 9

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 3 8 0 4 7 9

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .affine (0,4,8,9)

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (3,5,7,9)

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .fan (0,3,4) 7

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .plucker ⟨9,2,4,5,7⟩

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 3 8 2 4 7 9

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .affine (0,2,3,8)

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .affine (1,3,7,8)

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .affine (2,3,7,8)

def clause80 : Clause := [(relation80.index facts false).getD []]

def terms81 : SignedPoly := [((1),[(1,3,8),(3,8,9)]), ((-1023/1000),[(1,3,8)]), ((-1023/1000),[(1,8,9)])]

def clause81 : Clause := [(terms81.index facts).getD []]

theorem clause81_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause81).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms81 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms81,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms82 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause82 : Clause := [(terms82.index facts).getD []]

theorem clause82_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause82).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms82 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms82,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation83 : Relation := .fan (0,3,8) 7

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .fan (2,3,5) 8

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .fan (2,5,7) 8

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .plucker ⟨2,0,3,5,9⟩

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .plucker ⟨7,0,3,8,9⟩

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .plucker ⟨7,1,3,5,8⟩

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .plucker ⟨7,3,5,8,9⟩

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .plucker ⟨8,0,3,5,9⟩

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .plucker ⟨9,0,2,5,7⟩

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .six 3 8 0 2 5 9

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .six 5 7 0 2 3 9

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .affine (0,3,5,8)

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .affine (2,3,5,7)

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause101 : Clause := [(relation101.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   clause32_holds S hbox hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   clause57_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   clause81_holds S hs,
   clause82_holds S hs,
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 43, 26],⟨areaIndex (0,5,7),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 1,[56, 35, 53, 37, 17],⟨areaIndex (1,2,5),true,(134091/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[57, 32, 51, 37, 13],⟨areaIndex (1,2,3),true,(22009/125000)⟩⟩, .regular ⟨.polynomial 3,[1, 33, 38, 34, 9],⟨areaIndex (2,5,9),true,(118049/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[53, 30, 47, 35, 14],⟨areaIndex (2,3,7),true,(30947/250000)⟩⟩, .regular ⟨.polynomial 5,[54, 29, 49, 35, 9],⟨areaIndex (0,3,9),true,(376537/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[50, 29, 49, 31, 15],⟨areaIndex (3,5,7),true,(6123/50000)⟩⟩, .regular ⟨.polynomial 7,[50, 31, 1, 0, 17],⟨areaIndex (3,7,9),true,(62861/500000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 32, 42, 38, 12],⟨areaIndex (1,3,9),true,(40747/200000)⟩⟩, .regular ⟨.polynomial 9,[54, 29, 49, 36, 11],⟨areaIndex (0,4,7),true,(37539/250000)⟩⟩,
   .regular ⟨.polynomial 10,[54, 29, 49, 3, 9],⟨areaIndex (3,5,8),true,(27347/250000)⟩⟩, .regular ⟨.polynomial 11,[55, 29, 49, 4, 12],⟨areaIndex (0,5,7),true,(146039/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(146039/500000)⟩, ⟨areaIndex (3,5,8),true,(27347/250000)⟩, ⟨areaIndex (0,4,7),true,(37539/250000)⟩,
   ⟨areaIndex (1,3,9),true,(40747/200000)⟩, ⟨areaIndex (3,7,9),true,(62861/500000)⟩, ⟨areaIndex (3,5,7),true,(6123/50000)⟩,
   ⟨areaIndex (0,3,9),true,(376537/1000000)⟩, ⟨areaIndex (2,3,7),true,(30947/250000)⟩, ⟨areaIndex (2,5,9),true,(118049/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(22009/125000)⟩, ⟨areaIndex (1,2,5),true,(134091/1000000)⟩, ⟨areaIndex (0,5,7),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[56, 29, 50, 1, 13],⟨areaIndex (0,5,8),true,(127729/1000000)⟩⟩, .regular ⟨.polynomial 13,[44, 30, 9, 2, 14],⟨areaIndex (2,5,8),true,(101177/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[7, 31, 38, 33, 14],⟨areaIndex (3,5,8),true,(2007/15625)⟩⟩, .regular ⟨.polynomial 15,[61, 39, 53, 45, 23],⟨areaIndex (2,5,9),true,(62299/500000)⟩⟩,
   .regular ⟨.polynomial 16,[45, 57, 35, 64, 2, 6, 23],⟨areaIndex (2,7,8),true,(29469/200000)⟩⟩, .regular ⟨.polynomial 17,[36, 57, 34, 7, 35, 58, 24],⟨areaIndex (7,8,9),true,(77299/500000)⟩⟩,
   .regular ⟨.polynomial 18,[42, 65, 2, 61, 48, 6, 22],⟨areaIndex (0,7,9),true,(125537/500000)⟩⟩, .regular ⟨.polynomial 19,[72, 4, 60, 53, 70, 47, 29],⟨areaIndex (1,4,8),true,(56097/500000)⟩⟩,
   .regular ⟨.polynomial 20,[40, 64, 1, 48, 60, 13, 21],⟨areaIndex (0,4,7),true,(581/3125)⟩⟩, .regular ⟨.polynomial 21,[62, 45, 58, 49, 61, 6, 31],⟨areaIndex (4,8,9),true,(170681/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[53, 42, 6, 49, 52, 44, 23],⟨areaIndex (2,4,7),true,(27543/250000)⟩⟩, .regular ⟨.polynomial 23,[66, 1, 46, 63, 65, 43, 25],⟨areaIndex (0,7,8),true,(88291/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(88291/500000)⟩, ⟨areaIndex (2,4,7),true,(27543/250000)⟩, ⟨areaIndex (4,8,9),true,(170681/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(581/3125)⟩, ⟨areaIndex (1,4,8),true,(56097/500000)⟩, ⟨areaIndex (0,7,9),true,(125537/500000)⟩,
   ⟨areaIndex (7,8,9),true,(77299/500000)⟩, ⟨areaIndex (2,7,8),true,(29469/200000)⟩, ⟨areaIndex (2,5,9),true,(62299/500000)⟩,
   ⟨areaIndex (3,5,8),true,(2007/15625)⟩, ⟨areaIndex (2,5,8),true,(101177/1000000)⟩, ⟨areaIndex (0,5,8),true,(127729/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[67, 0, 47],⟨areaIndex (0,3,8),true,(181291/500000)⟩⟩, .regular ⟨.polynomial 25,[66, 12, 46],⟨areaIndex (0,4,5),true,(313729/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[13, 2, 45],⟨areaIndex (0,5,7),true,(397311/1000000)⟩⟩, .regular ⟨.polynomial 27,[22, 4, 54],⟨areaIndex (2,3,4),true,(4087/12500)⟩⟩,
   .regular ⟨.polynomial 28,[14, 11, 47],⟨areaIndex (2,5,7),true,(170761/500000)⟩⟩, .regular ⟨.polynomial 29,[56, 21, 49],⟨areaIndex (3,4,9),true,(155861/500000)⟩⟩,
   .regular ⟨.polynomial 30,[51, 8, 47],⟨areaIndex (4,5,9),true,(356681/1000000)⟩⟩, .regular ⟨.polynomial 31,[50, 48, 13],⟨areaIndex (5,7,9),true,(170299/500000)⟩⟩,
   .regular ⟨.polynomial 32,[60],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .support 33 ⟨areaIndex (0,4,9), areaIndex (0,1,4), areaIndex (1,4,9), (1023/1000)⟩ [73, 48] ⟨areaIndex (1,4,9),true,(48837/200000)⟩,
   .regular ⟨.polynomial 34,[31],⟨areaIndex (1,2,5),true,(22009/125000)⟩⟩, .regular ⟨.polynomial 35,[9],⟨areaIndex (0,2,5),true,(313729/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(313729/1000000)⟩, ⟨areaIndex (1,2,5),true,(22009/125000)⟩, ⟨areaIndex (1,4,9),true,(48837/200000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (5,7,9),true,(170299/500000)⟩, ⟨areaIndex (4,5,9),true,(356681/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(155861/500000)⟩, ⟨areaIndex (2,5,7),true,(170761/500000)⟩, ⟨areaIndex (2,3,4),true,(4087/12500)⟩,
   ⟨areaIndex (0,5,7),true,(397311/1000000)⟩, ⟨areaIndex (0,4,5),true,(313729/1000000)⟩, ⟨areaIndex (0,3,8),true,(181291/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[64],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[47, 30, 10, 80, 91, 71],⟨areaIndex (1,3,7),true,(107793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[48, 31, 11, 81, 87, 69],⟨areaIndex (2,3,7),true,(69001/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[49, 24, 26, 14, 93, 73],⟨areaIndex (1,3,8),true,(346831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[50, 25, 27, 15, 90, 31, 72],⟨areaIndex (1,8,9),true,(167563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,5,9, true⟩,[51, 26, 28, 16, 79, 8],⟨areaIndex (5,8,9),false,(295369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,2, true⟩,[51, 65, 18, 85, 56, 54],⟨areaIndex (0,2,7),false,(170069/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,5, false⟩,[52, 66, 19, 86, 7, 6, 46],⟨areaIndex (2,5,7),false,(314981/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[53, 67, 20, 87, 88, 29],⟨areaIndex (3,5,7),true,(15997/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,5,9, true⟩,[54, 68, 21, 88, 83, 12, 3],⟨areaIndex (5,7,9),false,(532027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[53, 67, 33, 87, 95, 18, 77],⟨areaIndex (2,3,8),true,(411419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[54, 68, 34, 88, 94, 24, 18],⟨areaIndex (2,7,8),true,(4429/25000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(4429/25000)⟩, ⟨areaIndex (2,3,8),true,(411419/1000000)⟩, ⟨areaIndex (5,7,9),false,(532027/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(15997/125000)⟩, ⟨areaIndex (2,5,7),false,(314981/500000)⟩, ⟨areaIndex (0,2,7),false,(170069/250000)⟩,
   ⟨areaIndex (5,8,9),false,(295369/1000000)⟩, ⟨areaIndex (1,8,9),true,(167563/1000000)⟩, ⟨areaIndex (1,3,8),true,(346831/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(69001/500000)⟩, ⟨areaIndex (1,3,7),true,(107793/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[55, 69, 35, 89, 42, 18, 72],⟨areaIndex (3,8,9),true,(384677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[56, 70, 36, 90, 30, 69, 17],⟨areaIndex (7,8,9),true,(39799/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[55, 5, 83, 12, 85, 80, 34],⟨areaIndex (2,7,9),true,(96439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[14, 36, 37, 4, 14],⟨areaIndex (2,3,8),false,(5419/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,5, false⟩,[0, 75, 4, 13, 83, 37],⟨areaIndex (3,5,7),true,(25741/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[9, 72, 5, 39, 66, 10],⟨areaIndex (0,2,8),false,(161501/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[10, 73, 6, 40, 85, 1],⟨areaIndex (3,5,8),true,(5237/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[57, 75, 47, 82, 15, 35, 14],⟨areaIndex (1,7,8),true,(165099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[23, 24, 48, 3, 110, 108, 106],⟨areaIndex (0,1,7),true,(66443/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[24, 25, 49, 4, 54, 22, 92],⟨areaIndex (1,2,7),true,(142213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[25, 75, 9, 3, 107, 22, 104],⟨areaIndex (0,2,8),true,(120029/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,3, true⟩,[26, 76, 10, 4, 69, 53],⟨areaIndex (0,3,8),false,(283563/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(283563/500000)⟩, ⟨areaIndex (0,2,8),true,(120029/500000)⟩, ⟨areaIndex (1,2,7),true,(142213/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(66443/500000)⟩, ⟨areaIndex (1,7,8),true,(165099/1000000)⟩, ⟨areaIndex (3,5,8),true,(5237/40000)⟩,
   ⟨areaIndex (0,2,8),false,(161501/250000)⟩, ⟨areaIndex (3,5,7),true,(25741/200000)⟩, ⟨areaIndex (2,3,8),false,(5419/8000)⟩,
   ⟨areaIndex (2,7,9),true,(96439/1000000)⟩, ⟨areaIndex (7,8,9),true,(39799/250000)⟩, ⟨areaIndex (3,8,9),true,(384677/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,5, true⟩,[27, 77, 11, 5, 104, 98],⟨areaIndex (0,5,8),true,(141971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,5, true⟩,[28, 78, 12, 6, 95, 93],⟨areaIndex (1,5,8),true,(26161/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[29, 79, 13, 7, 29],⟨areaIndex (3,8,9),false,(140803/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,3, true⟩,[0, 13, 55, 86, 3, 57],⟨areaIndex (0,3,7),false,(125501/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[1, 14, 56, 87, 9, 88],⟨areaIndex (3,5,7),true,(143821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[2, 15, 57, 88, 93, 86, 34],⟨areaIndex (4,5,7),true,(6827/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,0,3, true⟩,[20, 16, 83, 85, 76, 2, 60],⟨areaIndex (0,3,8),false,(137623/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[21, 17, 84, 86, 2, 91],⟨areaIndex (3,5,8),true,(146453/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 44, 87],⟨areaIndex (0,5,7),true,(411553/1000000)⟩⟩, .regular ⟨.polynomial 38,[7, 13, 88],⟨areaIndex (1,5,7),true,(48613/125000)⟩⟩,
   .regular ⟨.polynomial 39,[37, 5, 62],⟨areaIndex (5,7,9),false,(258797/500000)⟩⟩, .regular ⟨.polynomial 40,[38, 3, 88],⟨areaIndex (3,8,9),false,(136921/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(136921/250000)⟩, ⟨areaIndex (5,7,9),false,(258797/500000)⟩, ⟨areaIndex (1,5,7),true,(48613/125000)⟩,
   ⟨areaIndex (0,5,7),true,(411553/1000000)⟩, ⟨areaIndex (3,5,8),true,(146453/1000000)⟩, ⟨areaIndex (0,3,8),false,(137623/250000)⟩,
   ⟨areaIndex (4,5,7),true,(6827/50000)⟩, ⟨areaIndex (3,5,7),true,(143821/1000000)⟩, ⟨areaIndex (0,3,7),false,(125501/500000)⟩,
   ⟨areaIndex (3,8,9),false,(140803/250000)⟩, ⟨areaIndex (1,5,8),true,(26161/200000)⟩, ⟨areaIndex (0,5,8),true,(141971/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 41,[91, 89, 22],⟨areaIndex (5,7,9),true,(86299/250000)⟩⟩, .regular ⟨.polynomial 42,[127, 8, 116, 107, 83],⟨areaIndex (1,3,7),true,(3509/31250)⟩⟩,
   .regular ⟨.polynomial 5,[123, 98, 118, 104, 37],⟨areaIndex (0,3,9),true,(198051/500000)⟩⟩, .regular ⟨.polynomial 7,[118, 99, 0, 10, 85],⟨areaIndex (3,7,9),true,(138057/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[73, 100, 110, 106, 39],⟨areaIndex (1,3,9),true,(107161/500000)⟩⟩, .regular ⟨.polynomial 43,[9, 1, 101, 100, 5],⟨areaIndex (3,5,7),true,(77381/500000)⟩⟩,
   .regular ⟨.polynomial 12,[122, 95, 116, 10, 45],⟨areaIndex (0,5,8),true,(29817/200000)⟩⟩, .regular ⟨.polynomial 44,[44, 103, 113, 63, 42],⟨areaIndex (1,5,9),true,(120683/500000)⟩⟩,
   .regular ⟨.polynomial 45,[114, 97, 0, 12, 47],⟨areaIndex (1,5,8),true,(136627/1000000)⟩⟩, .regular ⟨.polynomial 13,[112, 98, 65, 13, 48],⟨areaIndex (2,5,8),true,(111421/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 99, 106, 101, 11],⟨areaIndex (3,5,8),true,(152503/1000000)⟩⟩, .regular ⟨.polynomial 46,[117, 129, 107, 138, 6, 47, 97],⟨areaIndex (1,5,9),true,(122021/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(122021/500000)⟩, ⟨areaIndex (3,5,8),true,(152503/1000000)⟩, ⟨areaIndex (2,5,8),true,(111421/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(136627/1000000)⟩, ⟨areaIndex (1,5,9),true,(120683/500000)⟩, ⟨areaIndex (0,5,8),true,(29817/200000)⟩,
   ⟨areaIndex (3,5,7),true,(77381/500000)⟩, ⟨areaIndex (1,3,9),true,(107161/500000)⟩, ⟨areaIndex (3,7,9),true,(138057/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(198051/500000)⟩, ⟨areaIndex (1,3,7),true,(3509/31250)⟩, ⟨areaIndex (5,7,9),true,(86299/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 17,[103, 124, 101, 63, 11, 125, 91],⟨areaIndex (7,8,9),true,(34247/200000)⟩⟩, .regular ⟨.polynomial 18,[109, 132, 69, 128, 115, 16, 48],⟨areaIndex (0,7,9),true,(276371/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[110, 27, 70, 61, 116, 7, 49],⟨areaIndex (0,8,9),true,(124389/500000)⟩⟩, .regular ⟨.polynomial 48,[111, 29, 71, 13, 117, 17, 50],⟨areaIndex (1,7,9),true,(164117/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[108, 132, 2, 116, 128, 10, 55],⟨areaIndex (0,4,7),true,(216547/1000000)⟩⟩, .regular ⟨.polynomial 21,[130, 113, 2, 117, 129, 6, 99],⟨areaIndex (4,8,9),true,(9471/50000)⟩⟩,
   .regular ⟨.polynomial 49,[110, 124, 2, 118, 56, 12, 57],⟨areaIndex (1,4,7),true,(1989/12500)⟩⟩, .regular ⟨.polynomial 22,[122, 111, 75, 118, 121, 25, 58],⟨areaIndex (2,4,7),true,(29773/250000)⟩⟩,
   .regular ⟨.polynomial 23,[135, 2, 115, 132, 67, 112, 94],⟨areaIndex (0,7,8),true,(195249/1000000)⟩⟩, .regular ⟨.polynomial 50,[142, 20, 137, 42, 57, 17, 56],⟨areaIndex (0,7,9),true,(283171/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[91, 21, 128, 43, 59, 18, 57],⟨areaIndex (1,7,9),true,(88177/500000)⟩⟩, .regular ⟨.polynomial 52,[138, 6, 122],⟨areaIndex (0,3,4),true,(402547/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(402547/1000000)⟩, ⟨areaIndex (1,7,9),true,(88177/500000)⟩, ⟨areaIndex (0,7,9),true,(283171/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(195249/1000000)⟩, ⟨areaIndex (2,4,7),true,(29773/250000)⟩, ⟨areaIndex (1,4,7),true,(1989/12500)⟩,
   ⟨areaIndex (4,8,9),true,(9471/50000)⟩, ⟨areaIndex (0,4,7),true,(216547/1000000)⟩, ⟨areaIndex (1,7,9),true,(164117/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(124389/500000)⟩, ⟨areaIndex (0,7,9),true,(276371/1000000)⟩, ⟨areaIndex (7,8,9),true,(34247/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 53,[106, 139, 18],⟨areaIndex (0,5,7),false,(5059/8000)⟩⟩, .regular ⟨.polynomial 24,[140, 4, 120],⟨areaIndex (0,3,8),true,(381249/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[139, 19, 119],⟨areaIndex (0,4,5),true,(67017/200000)⟩⟩, .regular ⟨.polynomial 26,[20, 6, 118],⟨areaIndex (0,5,7),true,(218667/500000)⟩⟩,
   .regular ⟨.polynomial 54,[19, 44, 119],⟨areaIndex (1,5,7),true,(197363/500000)⟩⟩, .regular ⟨.polynomial 28,[19, 53, 120],⟨areaIndex (2,5,7),true,(381581/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[129, 26, 122],⟨areaIndex (3,4,9),true,(324057/1000000)⟩⟩, .regular ⟨.polynomial 55,[20, 70, 120],⟨areaIndex (3,8,9),false,(270817/500000)⟩⟩,
   .regular ⟨.polynomial 56,[127, 28, 19],⟨areaIndex (3,8,9),true,(100573/250000)⟩⟩, .regular ⟨.polynomial 30,[126, 15, 122],⟨areaIndex (4,5,9),true,(18771/50000)⟩⟩,
   .regular ⟨.polynomial 31,[125, 123, 21],⟨areaIndex (5,7,9),true,(71447/200000)⟩⟩, .regular ⟨.polynomial 57,[1],⟨areaIndex (3,4,9),false,(504717/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(504717/1000000)⟩, ⟨areaIndex (5,7,9),true,(71447/200000)⟩, ⟨areaIndex (4,5,9),true,(18771/50000)⟩,
   ⟨areaIndex (3,8,9),true,(100573/250000)⟩, ⟨areaIndex (3,8,9),false,(270817/500000)⟩, ⟨areaIndex (3,4,9),true,(324057/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(381581/1000000)⟩, ⟨areaIndex (1,5,7),true,(197363/500000)⟩, ⟨areaIndex (0,5,7),true,(218667/500000)⟩,
   ⟨areaIndex (0,4,5),true,(67017/200000)⟩, ⟨areaIndex (0,3,8),true,(381249/1000000)⟩, ⟨areaIndex (0,5,7),false,(5059/8000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 57,[5],⟨areaIndex (4,5,9),false,(6951/12500)⟩⟩, .regular ⟨.polynomial 35,[10],⟨areaIndex (0,2,5),true,(67017/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[120, 32, 10, 153, 164, 144],⟨areaIndex (1,3,7),true,(11459/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[121, 33, 11, 154, 160, 142],⟨areaIndex (2,3,7),true,(38397/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[122, 34, 12, 155, 2, 75],⟨areaIndex (2,5,7),false,(148189/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,3,9, true⟩,[123, 35, 13, 156, 38, 137],⟨areaIndex (3,7,9),true,(142981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,2, true⟩,[47, 137, 21, 157, 128, 60],⟨areaIndex (0,2,7),false,(132511/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[122, 136, 36, 156, 58, 24, 14],⟨areaIndex (1,7,8),true,(91237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[123, 137, 37, 157, 163, 24, 14],⟨areaIndex (2,7,8),true,(94853/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[20, 136, 24, 38, 21, 145, 144],⟨areaIndex (3,4,8),true,(138523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[123, 40, 17, 7, 153, 148, 102],⟨areaIndex (2,7,9),true,(6041/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[6, 138, 2, 37, 132, 4],⟨areaIndex (0,2,8),false,(316433/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(316433/500000)⟩, ⟨areaIndex (2,7,9),true,(6041/62500)⟩, ⟨areaIndex (3,4,8),true,(138523/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(94853/500000)⟩, ⟨areaIndex (1,7,8),true,(91237/500000)⟩, ⟨areaIndex (0,2,7),false,(132511/200000)⟩,
   ⟨areaIndex (3,7,9),true,(142981/1000000)⟩, ⟨areaIndex (2,5,7),false,(148189/250000)⟩, ⟨areaIndex (2,3,7),true,(38397/250000)⟩,
   ⟨areaIndex (1,3,7),true,(11459/100000)⟩, ⟨areaIndex (0,2,5),true,(67017/200000)⟩, ⟨areaIndex (4,5,9),false,(6951/12500)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[87, 13, 6, 42, 174, 172, 170],⟨areaIndex (0,1,7),true,(67417/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,5,9, true⟩,[88, 14, 7, 43, 88],⟨areaIndex (5,7,9),false,(244697/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[89, 139, 17, 39, 171, 12, 168],⟨areaIndex (0,2,8),true,(31989/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,3, true⟩,[90, 140, 18, 40, 133, 48],⟨areaIndex (0,3,8),false,(264443/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,5, true⟩,[91, 141, 19, 41, 168, 162],⟨areaIndex (0,5,8),true,(9491/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,3, true⟩,[21, 40, 11, 148, 1, 50],⟨areaIndex (0,3,7),false,(202859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[22, 41, 12, 149, 43, 150],⟨areaIndex (3,5,7),true,(159419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[23, 42, 13, 150, 155, 148, 21],⟨areaIndex (4,5,7),true,(35373/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,0,3, true⟩,[6, 43, 145, 147, 138, 2, 53],⟨areaIndex (0,3,8),false,(508909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[7, 44, 146, 148, 2, 153],⟨areaIndex (3,5,8),true,(2534/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[8, 45, 147, 149, 2, 24],⟨areaIndex (4,5,8),true,(98229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,9, false⟩,[9, 46, 148, 150, 22, 151],⟨areaIndex (4,8,9),false,(327063/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(327063/1000000)⟩, ⟨areaIndex (4,5,8),true,(98229/1000000)⟩, ⟨areaIndex (3,5,8),true,(2534/15625)⟩,
   ⟨areaIndex (0,3,8),false,(508909/1000000)⟩, ⟨areaIndex (4,5,7),true,(35373/250000)⟩, ⟨areaIndex (3,5,7),true,(159419/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(202859/1000000)⟩, ⟨areaIndex (0,5,8),true,(9491/62500)⟩, ⟨areaIndex (0,3,8),false,(264443/500000)⟩,
   ⟨areaIndex (0,2,8),true,(31989/125000)⟩, ⟨areaIndex (5,7,9),false,(244697/500000)⟩, ⟨areaIndex (0,1,7),true,(67417/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 58,[34, 7, 2],⟨areaIndex (0,3,5),true,(695281/1000000)⟩⟩, .regular ⟨.polynomial 59,[21, 16, 156],⟨areaIndex (2,3,8),true,(218147/500000)⟩⟩,
   .regular ⟨.polynomial 60,[161, 20, 154],⟨areaIndex (3,4,9),true,(328981/1000000)⟩⟩, .regular ⟨.polynomial 39,[102, 8, 21],⟨areaIndex (5,7,9),false,(484737/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[103, 6, 153],⟨areaIndex (3,8,9),false,(531961/1000000)⟩⟩, .regular ⟨.polynomial 61,[160, 23, 52],⟨areaIndex (3,8,9),true,(25451/62500)⟩⟩,
   .regular ⟨.polynomial 62,[7, 48, 155],⟨areaIndex (4,5,9),true,(380649/1000000)⟩⟩, .regular ⟨.polynomial 5,[188, 163, 6, 169, 102],⟨areaIndex (0,3,9),true,(198117/500000)⟩⟩,
   .regular ⟨.polynomial 63,[189, 163, 183, 6, 11],⟨areaIndex (2,3,7),true,(19667/125000)⟩⟩, .regular ⟨.polynomial 64,[45, 164, 184, 23, 12],⟨areaIndex (3,4,7),true,(98877/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[185, 4, 2, 165, 13],⟨areaIndex (3,7,9),true,(5873/40000)⟩⟩, .regular ⟨.polynomial 43,[13, 0, 167, 166, 6],⟨areaIndex (3,5,7),true,(16609/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(16609/100000)⟩, ⟨areaIndex (3,7,9),true,(5873/40000)⟩, ⟨areaIndex (3,4,7),true,(98877/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(19667/125000)⟩, ⟨areaIndex (0,3,9),true,(198117/500000)⟩, ⟨areaIndex (4,5,9),true,(380649/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(25451/62500)⟩, ⟨areaIndex (3,8,9),false,(531961/1000000)⟩, ⟨areaIndex (5,7,9),false,(484737/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(328981/1000000)⟩, ⟨areaIndex (2,3,8),true,(218147/500000)⟩, ⟨areaIndex (0,3,5),true,(695281/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 12,[11, 161, 182, 14, 111],⟨areaIndex (0,5,8),true,(156439/1000000)⟩⟩, .regular ⟨.polynomial 45,[179, 162, 61, 15, 112],⟨areaIndex (1,5,8),true,(71/500)⟩⟩,
   .regular ⟨.polynomial 13,[177, 163, 130, 16, 113],⟨areaIndex (2,5,8),true,(11391/100000)⟩⟩, .regular ⟨.polynomial 14,[3, 164, 171, 166, 11],⟨areaIndex (3,5,8),true,(165013/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[20, 165, 9, 167, 12],⟨areaIndex (4,5,8),true,(6261/62500)⟩⟩, .regular ⟨.polynomial 67,[195, 14, 189, 179, 157],⟨areaIndex (2,4,9),true,(50051/500000)⟩⟩,
   .regular ⟨.polynomial 46,[184, 196, 174, 205, 73, 40, 164],⟨areaIndex (1,5,9),true,(124759/500000)⟩⟩, .regular ⟨.polynomial 68,[3, 191, 168, 55, 175, 192, 14],⟨areaIndex (0,4,5),true,(352469/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[171, 192, 169, 63, 45, 193, 159],⟨areaIndex (7,8,9),true,(178197/1000000)⟩⟩, .regular ⟨.polynomial 47,[177, 30, 137, 55, 183, 8, 116],⟨areaIndex (0,8,9),true,(264227/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[202, 6, 195, 185, 31, 182, 164],⟨areaIndex (2,4,8),true,(96157/500000)⟩⟩, .regular ⟨.polynomial 21,[196, 179, 1, 183, 195, 7, 165],⟨areaIndex (4,8,9),true,(198419/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(198419/1000000)⟩, ⟨areaIndex (2,4,8),true,(96157/500000)⟩, ⟨areaIndex (0,8,9),true,(264227/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(178197/1000000)⟩, ⟨areaIndex (0,4,5),true,(352469/1000000)⟩, ⟨areaIndex (1,5,9),true,(124759/500000)⟩,
   ⟨areaIndex (2,4,9),true,(50051/500000)⟩, ⟨areaIndex (4,5,8),true,(6261/62500)⟩, ⟨areaIndex (3,5,8),true,(165013/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(11391/100000)⟩, ⟨areaIndex (1,5,8),true,(71/500)⟩, ⟨areaIndex (0,5,8),true,(156439/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 49,[176, 190, 61, 184, 122, 12, 123],⟨areaIndex (1,4,7),true,(2051/12500)⟩⟩, .regular ⟨.polynomial 70,[177, 188, 38, 185, 7, 13, 124],⟨areaIndex (2,4,7),true,(6039/50000)⟩⟩,
   .regular ⟨.polynomial 71,[178, 60, 64, 40, 198, 181, 21],⟨areaIndex (0,4,7),true,(46199/200000)⟩⟩, .regular ⟨.polynomial 23,[202, 3, 182, 199, 61, 179, 51],⟨areaIndex (0,7,8),true,(202307/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[209, 53, 27, 41, 50, 17, 123],⟨areaIndex (0,7,9),true,(295601/1000000)⟩⟩, .regular ⟨.polynomial 52,[204, 2, 19],⟨areaIndex (0,3,4),true,(52859/125000)⟩⟩,
   .regular ⟨.polynomial 53,[172, 205, 18],⟨areaIndex (0,5,7),false,(621047/1000000)⟩⟩, .regular ⟨.polynomial 24,[206, 3, 186],⟨areaIndex (0,3,8),true,(388307/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[205, 204, 32],⟨areaIndex (0,8,9),true,(56841/200000)⟩⟩, .regular ⟨.polynomial 26,[20, 5, 184],⟨areaIndex (0,5,7),true,(225873/500000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 6, 185],⟨areaIndex (0,5,8),false,(16287/50000)⟩⟩, .regular ⟨.polynomial 54,[21, 51, 186],⟨areaIndex (1,5,7),true,(208737/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(208737/500000)⟩, ⟨areaIndex (0,5,8),false,(16287/50000)⟩, ⟨areaIndex (0,5,7),true,(225873/500000)⟩,
   ⟨areaIndex (0,8,9),true,(56841/200000)⟩, ⟨areaIndex (0,3,8),true,(388307/1000000)⟩, ⟨areaIndex (0,5,7),false,(621047/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(52859/125000)⟩, ⟨areaIndex (0,7,9),true,(295601/1000000)⟩, ⟨areaIndex (0,7,8),true,(202307/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(46199/200000)⟩, ⟨areaIndex (2,4,7),true,(6039/50000)⟩, ⟨areaIndex (1,4,7),true,(2051/12500)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 27,[27, 10, 26],⟨areaIndex (2,3,4),true,(376993/1000000)⟩⟩, .regular ⟨.polynomial 28,[22, 52, 188],⟨areaIndex (2,5,7),true,(49577/125000)⟩⟩,
   .regular ⟨.polynomial 29,[28, 27, 190],⟨areaIndex (3,4,9),true,(169351/500000)⟩⟩, .regular ⟨.polynomial 73,[27, 138, 28],⟨areaIndex (5,7,9),false,(237111/500000)⟩⟩,
   .regular ⟨.polynomial 55,[24, 139, 189],⟨areaIndex (3,8,9),false,(132281/250000)⟩⟩, .regular ⟨.polynomial 56,[196, 30, 20],⟨areaIndex (3,8,9),true,(209011/500000)⟩⟩,
   .regular ⟨.polynomial 30,[25, 18, 191],⟨areaIndex (4,5,9),true,(78319/200000)⟩⟩, .regular ⟨.polynomial 31,[194, 3, 22],⟨areaIndex (5,8,9),false,(8121/40000)⟩⟩,
   .regular ⟨.polynomial 31,[195, 193, 23],⟨areaIndex (5,7,9),true,(364197/1000000)⟩⟩, .regular ⟨.polynomial 57,[2],⟨areaIndex (3,4,9),false,(244271/500000)⟩⟩,
   .regular ⟨.polynomial 57,[7],⟨areaIndex (4,5,9),false,(108287/200000)⟩⟩, .regular ⟨.polynomial 35,[27],⟨areaIndex (0,2,5),true,(352469/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(352469/1000000)⟩, ⟨areaIndex (4,5,9),false,(108287/200000)⟩, ⟨areaIndex (3,4,9),false,(244271/500000)⟩,
   ⟨areaIndex (5,7,9),true,(364197/1000000)⟩, ⟨areaIndex (5,8,9),false,(8121/40000)⟩, ⟨areaIndex (4,5,9),true,(78319/200000)⟩,
   ⟨areaIndex (3,8,9),true,(209011/500000)⟩, ⟨areaIndex (3,8,9),false,(132281/250000)⟩, ⟨areaIndex (5,7,9),false,(237111/500000)⟩,
   ⟨areaIndex (3,4,9),true,(169351/500000)⟩, ⟨areaIndex (2,5,7),true,(49577/125000)⟩, ⟨areaIndex (2,3,4),true,(376993/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[190, 36, 14, 223, 234, 214],⟨areaIndex (1,3,7),true,(116973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[191, 37, 15, 224, 230, 212],⟨areaIndex (2,3,7),true,(79527/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[192, 34, 37, 18, 2, 145],⟨areaIndex (2,5,8),false,(27071/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[193, 35, 38, 19, 229, 213, 167],⟨areaIndex (2,8,9),true,(5347/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,2, true⟩,[55, 207, 24, 227, 198, 64],⟨areaIndex (0,2,7),false,(161499/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[56, 208, 25, 228, 195, 18],⟨areaIndex (0,5,7),false,(123597/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,5, false⟩,[57, 209, 26, 229, 6, 149, 3],⟨areaIndex (2,5,7),false,(280281/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[58, 210, 27, 230, 25, 69],⟨areaIndex (3,4,7),true,(102591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,9, true⟩,[59, 211, 28, 231, 48, 14],⟨areaIndex (3,7,9),true,(93/625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,5,9, true⟩,[60, 212, 29, 232, 227, 156, 13],⟨areaIndex (5,7,9),false,(7354/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[197, 41, 45, 231, 69, 33, 22],⟨areaIndex (1,7,8),true,(94491/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[198, 42, 46, 232, 240, 22, 222],⟨areaIndex (2,3,8),true,(111431/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(111431/250000)⟩, ⟨areaIndex (1,7,8),true,(94491/500000)⟩, ⟨areaIndex (5,7,9),false,(7354/15625)⟩,
   ⟨areaIndex (3,7,9),true,(93/625)⟩, ⟨areaIndex (3,4,7),true,(102591/1000000)⟩, ⟨areaIndex (2,5,7),false,(280281/500000)⟩,
   ⟨areaIndex (0,5,7),false,(123597/200000)⟩, ⟨areaIndex (0,2,7),false,(161499/250000)⟩, ⟨areaIndex (2,8,9),true,(5347/50000)⟩,
   ⟨areaIndex (2,5,8),false,(27071/100000)⟩, ⟨areaIndex (2,3,7),true,(79527/500000)⟩, ⟨areaIndex (1,3,7),true,(116973/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[199, 43, 47, 233, 239, 34, 22],⟨areaIndex (2,7,8),true,(97709/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[7, 212, 33, 48, 13, 6],⟨areaIndex (2,5,8),false,(239653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[8, 213, 34, 49, 32, 222, 6],⟨areaIndex (3,4,8),true,(14507/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[200, 51, 27, 14, 230, 225, 179],⟨areaIndex (2,7,9),true,(24183/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[159, 48, 49, 4, 251, 250, 248],⟨areaIndex (0,1,8),true,(1634/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[10, 216, 4, 50, 210, 12],⟨areaIndex (0,2,8),false,(620783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[20, 218, 9, 10, 6, 43, 14],⟨areaIndex (2,7,8),true,(98717/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[166, 216, 25, 51, 248, 19, 245],⟨areaIndex (0,2,8),true,(134991/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,3, true⟩,[167, 217, 26, 52, 210, 60],⟨areaIndex (0,3,8),false,(20343/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[168, 218, 27, 53, 164, 231],⟨areaIndex (2,3,8),false,(295101/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,3, true⟩,[29, 49, 13, 225, 1, 62],⟨areaIndex (0,3,7),false,(44567/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,3, true⟩,[30, 50, 14, 226, 1, 233],⟨areaIndex (2,3,7),false,(54271/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(54271/200000)⟩, ⟨areaIndex (0,3,7),false,(44567/250000)⟩, ⟨areaIndex (2,3,8),false,(295101/500000)⟩,
   ⟨areaIndex (0,3,8),false,(20343/40000)⟩, ⟨areaIndex (0,2,8),true,(134991/500000)⟩, ⟨areaIndex (2,7,8),true,(98717/500000)⟩,
   ⟨areaIndex (0,2,8),false,(620783/1000000)⟩, ⟨areaIndex (0,1,8),true,(1634/15625)⟩, ⟨areaIndex (2,7,9),true,(24183/250000)⟩,
   ⟨areaIndex (3,4,8),true,(14507/100000)⟩, ⟨areaIndex (2,5,8),false,(239653/1000000)⟩, ⟨areaIndex (2,7,8),true,(97709/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[31, 51, 15, 227, 56, 228],⟨areaIndex (3,5,7),true,(168383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[32, 52, 16, 228, 233, 56, 30],⟨areaIndex (4,5,7),true,(147499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,0,3, true⟩,[16, 53, 223, 225, 216, 3, 66],⟨areaIndex (0,3,8),false,(122311/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[17, 54, 224, 226, 41, 245],⟨areaIndex (0,5,8),true,(160513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,2,3, true⟩,[18, 55, 225, 227, 171, 4, 238],⟨areaIndex (2,3,8),false,(583803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[19, 56, 226, 228, 4, 233],⟨areaIndex (3,5,8),true,(170403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[20, 57, 227, 229, 4, 35],⟨areaIndex (4,5,8),true,(106523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,9, false⟩,[21, 58, 228, 230, 32, 231],⟨areaIndex (4,8,9),false,(9659/31250)⟩⟩,
   .regular ⟨.polynomial 74,[255, 53, 24],⟨areaIndex (0,3,4),true,(213293/500000)⟩⟩, .regular ⟨.polynomial 58,[49, 5, 3],⟨areaIndex (0,3,5),true,(719223/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[32, 15, 237],⟨areaIndex (2,3,8),true,(28093/62500)⟩⟩, .regular ⟨.polynomial 39,[182, 10, 26],⟨areaIndex (5,7,9),false,(234977/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(234977/500000)⟩, ⟨areaIndex (2,3,8),true,(28093/62500)⟩, ⟨areaIndex (0,3,5),true,(719223/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(213293/500000)⟩, ⟨areaIndex (4,8,9),false,(9659/31250)⟩, ⟨areaIndex (4,5,8),true,(106523/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(170403/1000000)⟩, ⟨areaIndex (2,3,8),false,(583803/1000000)⟩, ⟨areaIndex (0,5,8),true,(160513/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(122311/250000)⟩, ⟨areaIndex (4,5,7),true,(147499/1000000)⟩, ⟨areaIndex (3,5,7),true,(168383/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 40,[183, 6, 233],⟨areaIndex (3,8,9),false,(261867/500000)⟩⟩, .regular ⟨.polynomial 61,[240, 28, 64],⟨areaIndex (3,8,9),true,(419997/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[7, 62, 235],⟨areaIndex (4,5,9),true,(198971/500000)⟩⟩, .regular ⟨.polynomial 42,[273, 14, 262, 253, 229],⟨areaIndex (1,3,7),true,(23491/200000)⟩⟩,
   .regular ⟨.polynomial 5,[269, 244, 6, 250, 183],⟨areaIndex (0,3,9),true,(398689/1000000)⟩⟩, .regular ⟨.polynomial 63,[270, 244, 264, 6, 14],⟨areaIndex (2,3,7),true,(20771/125000)⟩⟩,
   .regular ⟨.polynomial 64,[9, 245, 265, 27, 15],⟨areaIndex (3,4,7),true,(21733/200000)⟩⟩, .regular ⟨.polynomial 65,[266, 5, 2, 246, 16],⟨areaIndex (3,7,9),true,(155623/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 0, 248, 247, 7],⟨areaIndex (3,5,7),true,(43467/250000)⟩⟩, .regular ⟨.polynomial 75,[45, 249, 11, 209, 188],⟨areaIndex (0,5,9),true,(368497/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[12, 243, 0, 16, 193],⟨areaIndex (0,5,8),true,(164749/1000000)⟩⟩, .regular ⟨.polynomial 45,[261, 244, 76, 17, 194],⟨areaIndex (1,5,8),true,(18217/125000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(18217/125000)⟩, ⟨areaIndex (0,5,8),true,(164749/1000000)⟩, ⟨areaIndex (0,5,9),true,(368497/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(43467/250000)⟩, ⟨areaIndex (3,7,9),true,(155623/1000000)⟩, ⟨areaIndex (3,4,7),true,(21733/200000)⟩,
   ⟨areaIndex (2,3,7),true,(20771/125000)⟩, ⟨areaIndex (0,3,9),true,(398689/1000000)⟩, ⟨areaIndex (1,3,7),true,(23491/200000)⟩,
   ⟨areaIndex (4,5,9),true,(198971/500000)⟩, ⟨areaIndex (3,8,9),true,(419997/1000000)⟩, ⟨areaIndex (3,8,9),false,(261867/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 13,[259, 245, 212, 18, 195],⟨areaIndex (2,5,8),true,(28803/250000)⟩⟩, .regular ⟨.polynomial 14,[4, 246, 253, 248, 13],⟨areaIndex (3,5,8),true,(171743/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[24, 247, 11, 249, 14],⟨areaIndex (4,5,8),true,(53969/500000)⟩⟩, .regular ⟨.polynomial 15,[277, 255, 5, 261, 239],⟨areaIndex (2,5,9),true,(125533/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[0, 252, 36, 13, 16],⟨areaIndex (2,4,9),true,(106751/1000000)⟩⟩, .regular ⟨.polynomial 46,[267, 279, 257, 288, 156, 53, 247],⟨areaIndex (1,5,9),true,(10159/40000)⟩⟩,
   .regular ⟨.polynomial 68,[4, 274, 251, 21, 258, 275, 17],⟨areaIndex (0,4,5),true,(184467/500000)⟩⟩, .regular ⟨.polynomial 17,[254, 275, 252, 76, 58, 276, 242],⟨areaIndex (7,8,9),true,(181691/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[289, 6, 277, 270, 39, 264, 246],⟨areaIndex (1,4,8),true,(120273/1000000)⟩⟩, .regular ⟨.polynomial 69,[285, 7, 278, 268, 37, 265, 247],⟨areaIndex (2,4,8),true,(197323/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[279, 262, 73, 266, 278, 8, 248],⟨areaIndex (4,8,9),true,(204493/1000000)⟩⟩, .regular ⟨.polynomial 71,[259, 75, 78, 44, 279, 262, 22],⟨areaIndex (0,4,7),true,(12143/50000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(12143/50000)⟩, ⟨areaIndex (4,8,9),true,(204493/1000000)⟩, ⟨areaIndex (2,4,8),true,(197323/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(120273/1000000)⟩, ⟨areaIndex (7,8,9),true,(181691/1000000)⟩, ⟨areaIndex (0,4,5),true,(184467/500000)⟩,
   ⟨areaIndex (1,5,9),true,(10159/40000)⟩, ⟨areaIndex (2,4,9),true,(106751/1000000)⟩, ⟨areaIndex (2,5,9),true,(125533/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(53969/500000)⟩, ⟨areaIndex (3,5,8),true,(171743/1000000)⟩, ⟨areaIndex (2,5,8),true,(28803/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 77,[260, 25, 44, 45, 7, 263, 23],⟨areaIndex (2,4,7),true,(25113/200000)⟩⟩, .regular ⟨.polynomial 23,[284, 2, 264, 281, 77, 261, 63],⟨areaIndex (0,7,8),true,(42301/200000)⟩⟩,
   .regular ⟨.polynomial 78,[44, 78, 33],⟨areaIndex (0,2,3),false,(816279/1000000)⟩⟩, .regular ⟨.polynomial 52,[286, 3, 20],⟨areaIndex (0,3,4),true,(17781/40000)⟩⟩,
   .regular ⟨.polynomial 53,[254, 287, 19],⟨areaIndex (0,5,7),false,(613269/1000000)⟩⟩, .regular ⟨.polynomial 24,[288, 3, 268],⟨areaIndex (0,3,8),true,(79501/200000)⟩⟩,
   .regular ⟨.polynomial 72,[287, 286, 34],⟨areaIndex (0,8,9),true,(15109/50000)⟩⟩, .regular ⟨.polynomial 26,[20, 5, 266],⟨areaIndex (0,5,7),true,(234627/500000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 6, 267],⟨areaIndex (0,5,8),false,(77191/250000)⟩⟩, .regular ⟨.polynomial 79,[29, 58, 272],⟨areaIndex (1,3,8),true,(399437/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[22, 59, 269],⟨areaIndex (1,5,7),true,(213859/500000)⟩⟩, .regular ⟨.polynomial 27,[29, 10, 28],⟨areaIndex (2,3,4),true,(200199/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(200199/500000)⟩, ⟨areaIndex (1,5,7),true,(213859/500000)⟩, ⟨areaIndex (1,3,8),true,(399437/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(77191/250000)⟩, ⟨areaIndex (0,5,7),true,(234627/500000)⟩, ⟨areaIndex (0,8,9),true,(15109/50000)⟩,
   ⟨areaIndex (0,3,8),true,(79501/200000)⟩, ⟨areaIndex (0,5,7),false,(613269/1000000)⟩, ⟨areaIndex (0,3,4),true,(17781/40000)⟩,
   ⟨areaIndex (0,2,3),false,(816279/1000000)⟩, ⟨areaIndex (0,7,8),true,(42301/200000)⟩, ⟨areaIndex (2,4,7),true,(25113/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 80,[30, 53, 275],⟨areaIndex (2,3,8),true,(228301/500000)⟩⟩, .regular ⟨.polynomial 73,[28, 220, 29],⟨areaIndex (5,7,9),false,(228823/500000)⟩⟩,
   .regular ⟨.polynomial 55,[24, 221, 271],⟨areaIndex (3,8,9),false,(261197/500000)⟩⟩, .regular ⟨.polynomial 56,[278, 31, 19],⟨areaIndex (3,8,9),true,(215157/500000)⟩⟩,
   .regular ⟨.polynomial 30,[25, 17, 273],⟨areaIndex (4,5,9),true,(405431/1000000)⟩⟩, .regular ⟨.polynomial 31,[276, 3, 21],⟨areaIndex (5,8,9),false,(36591/200000)⟩⟩,
   .regular ⟨.polynomial 31,[277, 275, 22],⟨areaIndex (5,7,9),true,(367691/1000000)⟩⟩, .regular ⟨.polynomial 57,[2],⟨areaIndex (3,4,9),false,(237353/500000)⟩⟩,
   .support 81 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [10, 5] ⟨areaIndex (1,8,9),true,(24433/125000)⟩, .regular ⟨.polynomial 35,[26],⟨areaIndex (0,2,5),true,(184467/500000)⟩⟩,
   .regular ⟨.polynomial 82,[10],⟨areaIndex (2,4,5),false,(299801/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[273, 38, 15, 306, 317, 297],⟨areaIndex (1,3,7),true,(118609/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(118609/1000000)⟩, ⟨areaIndex (2,4,5),false,(299801/500000)⟩, ⟨areaIndex (0,2,5),true,(184467/500000)⟩,
   ⟨areaIndex (1,8,9),true,(24433/125000)⟩, ⟨areaIndex (3,4,9),false,(237353/500000)⟩, ⟨areaIndex (5,7,9),true,(367691/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(36591/200000)⟩, ⟨areaIndex (4,5,9),true,(405431/1000000)⟩, ⟨areaIndex (3,8,9),true,(215157/500000)⟩,
   ⟨areaIndex (3,8,9),false,(261197/500000)⟩, ⟨areaIndex (5,7,9),false,(228823/500000)⟩, ⟨areaIndex (2,3,8),true,(228301/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[274, 34, 37, 18, 310, 294, 32],⟨areaIndex (2,8,9),true,(107693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[58, 288, 23, 308, 275, 16],⟨areaIndex (0,5,7),false,(604221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,3, false⟩,[59, 289, 24, 309, 315, 13],⟨areaIndex (2,3,7),true,(1047/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,5, false⟩,[60, 290, 25, 310, 5, 230, 73],⟨areaIndex (2,5,7),false,(134401/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[61, 291, 26, 311, 24, 73],⟨areaIndex (3,4,7),true,(4483/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,9, true⟩,[62, 292, 27, 312, 48, 13],⟨areaIndex (3,7,9),true,(9849/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,5,9, true⟩,[63, 293, 28, 313, 44, 237, 12],⟨areaIndex (5,7,9),false,(90523/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[278, 40, 44, 312, 320, 19, 302],⟨areaIndex (2,3,8),true,(230763/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[6, 291, 30, 45, 28, 300, 3],⟨areaIndex (3,4,8),true,(76153/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[278, 48, 22, 9, 308, 303, 41],⟨areaIndex (2,7,9),true,(96897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[11, 43, 45, 36, 0, 294, 15],⟨areaIndex (7,8,9),true,(184099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[15, 295, 5, 6, 25, 38, 14],⟨areaIndex (1,7,8),true,(48179/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(48179/250000)⟩, ⟨areaIndex (7,8,9),true,(184099/1000000)⟩, ⟨areaIndex (2,7,9),true,(96897/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(76153/500000)⟩, ⟨areaIndex (2,3,8),true,(230763/500000)⟩, ⟨areaIndex (5,7,9),false,(90523/200000)⟩,
   ⟨areaIndex (3,7,9),true,(9849/62500)⟩, ⟨areaIndex (3,4,7),true,(4483/40000)⟩, ⟨areaIndex (2,5,7),false,(134401/250000)⟩,
   ⟨areaIndex (2,3,7),true,(1047/6250)⟩, ⟨areaIndex (0,5,7),false,(604221/1000000)⟩, ⟨areaIndex (2,8,9),true,(107693/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[16, 296, 6, 7, 4, 38, 11],⟨areaIndex (2,7,8),true,(103383/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[244, 18, 7, 52, 326, 15, 323],⟨areaIndex (0,2,7),true,(151587/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[245, 19, 8, 53, 245],⟨areaIndex (3,5,7),false,(130931/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[246, 296, 23, 49, 328, 17, 325],⟨areaIndex (0,2,8),true,(56607/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,5, true⟩,[247, 297, 24, 50, 314, 46],⟨areaIndex (1,5,8),true,(147133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[248, 298, 25, 51, 244, 311],⟨areaIndex (2,3,8),false,(145413/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[249, 299, 26, 52, 313, 50],⟨areaIndex (2,5,8),true,(28907/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,3, true⟩,[28, 8, 13, 306, 76, 62],⟨areaIndex (0,3,7),false,(4961/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,3, true⟩,[29, 9, 14, 307, 2, 314],⟨areaIndex (2,3,7),false,(64141/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[30, 10, 15, 308, 55, 309],⟨areaIndex (3,5,7),true,(175357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,3,9, false⟩,[31, 11, 16, 309, 31],⟨areaIndex (3,7,9),false,(49059/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[32, 12, 17, 310, 315, 56, 30],⟨areaIndex (4,5,7),true,(153127/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(153127/1000000)⟩, ⟨areaIndex (3,7,9),false,(49059/200000)⟩, ⟨areaIndex (3,5,7),true,(175357/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(64141/250000)⟩, ⟨areaIndex (0,3,7),false,(4961/31250)⟩, ⟨areaIndex (2,5,8),true,(28907/250000)⟩,
   ⟨areaIndex (2,3,8),false,(145413/250000)⟩, ⟨areaIndex (1,5,8),true,(147133/1000000)⟩, ⟨areaIndex (0,2,8),true,(56607/200000)⟩,
   ⟨areaIndex (3,5,7),false,(130931/500000)⟩, ⟨areaIndex (0,2,7),true,(151587/500000)⟩, ⟨areaIndex (2,7,8),true,(103383/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,7), 8,0,3, true⟩,[17, 13, 305, 307, 298, 4, 67],⟨areaIndex (0,3,8),false,(469149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[18, 14, 306, 308, 41, 63],⟨areaIndex (0,5,8),true,(86067/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,2,3, true⟩,[19, 15, 307, 309, 253, 5, 320],⟨areaIndex (2,3,8),false,(567881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[20, 16, 308, 310, 5, 315],⟨areaIndex (3,5,8),true,(178629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,9, false⟩,[21, 17, 309, 311, 259, 5],⟨areaIndex (3,8,9),false,(514069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[22, 18, 310, 312, 5, 36],⟨areaIndex (4,5,8),true,(7173/62500)⟩⟩,
   .regular ⟨.polynomial 74,[337, 54, 25],⟨areaIndex (0,3,4),true,(89587/200000)⟩⟩, .regular ⟨.polynomial 58,[49, 5, 3],⟨areaIndex (0,3,5),true,(187067/250000)⟩⟩,
   .regular ⟨.polynomial 83,[7, 339, 319],⟨areaIndex (0,7,8),false,(283149/1000000)⟩⟩, .regular ⟨.polynomial 37,[7, 55, 316],⟨areaIndex (0,5,7),true,(476639/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[17, 22, 317],⟨areaIndex (1,5,7),true,(432849/1000000)⟩⟩, .regular ⟨.polynomial 84,[27, 16, 7],⟨areaIndex (2,3,5),true,(755783/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(755783/1000000)⟩, ⟨areaIndex (1,5,7),true,(432849/1000000)⟩, ⟨areaIndex (0,5,7),true,(476639/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(283149/1000000)⟩, ⟨areaIndex (0,3,5),true,(187067/250000)⟩, ⟨areaIndex (0,3,4),true,(89587/200000)⟩,
   ⟨areaIndex (4,5,8),true,(7173/62500)⟩, ⟨areaIndex (3,8,9),false,(514069/1000000)⟩, ⟨areaIndex (3,5,8),true,(178629/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(567881/1000000)⟩, ⟨areaIndex (0,5,8),true,(86067/500000)⟩, ⟨areaIndex (0,3,8),false,(469149/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 59,[33, 23, 323],⟨areaIndex (2,3,8),true,(233643/500000)⟩⟩, .regular ⟨.polynomial 85,[18, 24, 320],⟨areaIndex (2,5,7),true,(207697/500000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 46, 319],⟨areaIndex (3,5,9),true,(701943/1000000)⟩⟩, .regular ⟨.polynomial 61,[326, 33, 28],⟨areaIndex (3,8,9),true,(434683/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[11, 327, 29],⟨areaIndex (3,7,9),false,(23697/100000)⟩⟩, .regular ⟨.polynomial 61,[12, 328, 35],⟨areaIndex (7,8,9),false,(52697/200000)⟩⟩,
   .regular ⟨.polynomial 62,[12, 67, 323],⟨areaIndex (4,5,9),true,(412261/1000000)⟩⟩, .regular ⟨.polynomial 41,[326, 324, 32],⟨areaIndex (5,7,9),true,(370099/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[46, 338, 354, 8, 65],⟨areaIndex (2,5,9),true,(6407/50000)⟩⟩, .regular ⟨.polynomial 42,[363, 23, 352, 343, 319],⟨areaIndex (1,3,7),true,(118923/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[359, 7, 14, 340, 273],⟨areaIndex (0,3,9),true,(202693/500000)⟩⟩, .regular ⟨.polynomial 63,[360, 334, 354, 10, 22],⟨areaIndex (2,3,7),true,(88407/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(88407/500000)⟩, ⟨areaIndex (0,3,9),true,(202693/500000)⟩, ⟨areaIndex (1,3,7),true,(118923/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(6407/50000)⟩, ⟨areaIndex (5,7,9),true,(370099/1000000)⟩, ⟨areaIndex (4,5,9),true,(412261/1000000)⟩,
   ⟨areaIndex (7,8,9),false,(52697/200000)⟩, ⟨areaIndex (3,7,9),false,(23697/100000)⟩, ⟨areaIndex (3,8,9),true,(434683/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(701943/1000000)⟩, ⟨areaIndex (2,5,7),true,(207697/500000)⟩, ⟨areaIndex (2,3,8),true,(233643/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 64,[17, 335, 355, 39, 23],⟨areaIndex (3,4,7),true,(59493/500000)⟩⟩, .regular ⟨.polynomial 65,[356, 9, 2, 336, 24],⟨areaIndex (3,7,9),true,(166527/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[52, 11, 18, 5, 277],⟨areaIndex (0,5,9),true,(195619/500000)⟩⟩, .regular ⟨.polynomial 87,[17, 332, 0, 334, 44],⟨areaIndex (0,5,8),true,(44581/250000)⟩⟩,
   .regular ⟨.polynomial 45,[350, 333, 82, 24, 283],⟨areaIndex (1,5,8),true,(29871/200000)⟩⟩, .regular ⟨.polynomial 66,[29, 334, 10, 336, 46],⟨areaIndex (4,5,8),true,(116171/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[21, 13, 361, 43, 341],⟨areaIndex (0,7,9),false,(537383/1000000)⟩⟩, .regular ⟨.polynomial 89,[9, 338, 20, 342, 40],⟨areaIndex (1,7,8),true,(195961/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[8, 339, 18, 343, 41],⟨areaIndex (2,7,8),true,(105161/500000)⟩⟩, .regular ⟨.polynomial 91,[344, 13, 7, 340, 15],⟨areaIndex (3,5,7),true,(5919/31250)⟩⟩,
   .regular ⟨.polynomial 91,[345, 14, 8, 341, 43],⟨areaIndex (7,8,9),true,(95291/500000)⟩⟩, .regular ⟨.polynomial 92,[77, 342, 7, 346, 26],⟨areaIndex (3,5,8),true,(18913/100000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(18913/100000)⟩, ⟨areaIndex (7,8,9),true,(95291/500000)⟩, ⟨areaIndex (3,5,7),true,(5919/31250)⟩,
   ⟨areaIndex (2,7,8),true,(105161/500000)⟩, ⟨areaIndex (1,7,8),true,(195961/1000000)⟩, ⟨areaIndex (0,7,9),false,(537383/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(116171/1000000)⟩, ⟨areaIndex (1,5,8),true,(29871/200000)⟩, ⟨areaIndex (0,5,8),true,(44581/250000)⟩,
   ⟨areaIndex (0,5,9),true,(195619/500000)⟩, ⟨areaIndex (3,7,9),true,(166527/1000000)⟩, ⟨areaIndex (3,4,7),true,(59493/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 93,[78, 341, 77, 0, 31],⟨areaIndex (0,5,8),true,(91543/500000)⟩⟩, .regular ⟨.polynomial 94,[24, 342, 60, 1, 32],⟨areaIndex (2,5,8),true,(124157/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[372, 18, 11, 52, 7],⟨areaIndex (2,5,9),true,(67297/500000)⟩⟩, .regular ⟨.polynomial 76,[0, 347, 53, 20, 56],⟨areaIndex (2,4,9),true,(115913/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[347, 368, 345, 88, 20, 369, 22],⟨areaIndex (0,4,5),true,(399279/1000000)⟩⟩, .regular ⟨.polynomial 69,[377, 5, 370, 29, 49, 357, 339],⟨areaIndex (2,4,8),true,(208747/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[371, 27, 83, 358, 370, 6, 340],⟨areaIndex (4,8,9),true,(21747/100000)⟩⟩, .regular ⟨.polynomial 96,[69, 27, 4, 85, 377, 7, 40],⟨areaIndex (0,5,9),true,(81517/200000)⟩⟩,
   .regular ⟨.polynomial 77,[352, 31, 58, 59, 4, 355, 39],⟨areaIndex (2,4,7),true,(67107/500000)⟩⟩, .regular ⟨.polynomial 23,[376, 2, 356, 373, 87, 353, 73],⟨areaIndex (0,7,8),true,(111007/500000)⟩⟩,
   .regular ⟨.polynomial 97,[383, 26, 364, 36, 380, 12, 66],⟨areaIndex (0,3,9),true,(203787/500000)⟩⟩, .regular ⟨.polynomial 53,[345, 378, 13],⟨areaIndex (0,5,7),false,(597729/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(597729/1000000)⟩, ⟨areaIndex (0,3,9),true,(203787/500000)⟩, ⟨areaIndex (0,7,8),true,(111007/500000)⟩,
   ⟨areaIndex (2,4,7),true,(67107/500000)⟩, ⟨areaIndex (0,5,9),true,(81517/200000)⟩, ⟨areaIndex (4,8,9),true,(21747/100000)⟩,
   ⟨areaIndex (2,4,8),true,(208747/1000000)⟩, ⟨areaIndex (0,4,5),true,(399279/1000000)⟩, ⟨areaIndex (2,4,9),true,(115913/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(67297/500000)⟩, ⟨areaIndex (2,5,8),true,(124157/1000000)⟩, ⟨areaIndex (0,5,8),true,(91543/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 98,[90, 11, 12],⟨areaIndex (0,3,5),true,(769721/1000000)⟩⟩, .regular ⟨.polynomial 24,[380, 3, 360],⟨areaIndex (0,3,8),true,(204007/500000)⟩⟩,
   .regular ⟨.polynomial 26,[13, 4, 357],⟨areaIndex (0,5,7),true,(4981/10000)⟩⟩, .regular ⟨.polynomial 26,[3, 5, 358],⟨areaIndex (0,5,8),false,(56543/200000)⟩⟩,
   .regular ⟨.polynomial 54,[23, 20, 359],⟨areaIndex (1,5,7),true,(109579/250000)⟩⟩, .regular ⟨.polynomial 27,[29, 8, 28],⟨areaIndex (2,3,4),true,(215007/500000)⟩⟩,
   .regular ⟨.polynomial 99,[30, 40, 20],⟨areaIndex (2,3,5),true,(48851/62500)⟩⟩, .regular ⟨.polynomial 80,[31, 22, 366],⟨areaIndex (2,3,8),true,(60017/125000)⟩⟩,
   .regular ⟨.polynomial 28,[18, 23, 363],⟨areaIndex (2,5,7),true,(427479/1000000)⟩⟩, .regular ⟨.polynomial 73,[23, 31, 37],⟨areaIndex (3,5,9),true,(363017/500000)⟩⟩,
   .regular ⟨.polynomial 73,[24, 313, 32],⟨areaIndex (5,7,9),false,(215601/500000)⟩⟩, .regular ⟨.polynomial 56,[370, 33, 24],⟨areaIndex (3,8,9),true,(450109/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(450109/1000000)⟩, ⟨areaIndex (5,7,9),false,(215601/500000)⟩, ⟨areaIndex (3,5,9),true,(363017/500000)⟩,
   ⟨areaIndex (2,5,7),true,(427479/1000000)⟩, ⟨areaIndex (2,3,8),true,(60017/125000)⟩, ⟨areaIndex (2,3,5),true,(48851/62500)⟩,
   ⟨areaIndex (2,3,4),true,(215007/500000)⟩, ⟨areaIndex (1,5,7),true,(109579/250000)⟩, ⟨areaIndex (0,5,8),false,(56543/200000)⟩,
   ⟨areaIndex (0,5,7),true,(4981/10000)⟩, ⟨areaIndex (0,3,8),true,(204007/500000)⟩, ⟨areaIndex (0,3,5),true,(769721/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 31,[367, 1, 25],⟨areaIndex (5,8,9),false,(7381/50000)⟩⟩, .regular ⟨.polynomial 31,[368, 366, 26],⟨areaIndex (5,7,9),true,(188291/500000)⟩⟩,
   .regular ⟨.polynomial 35,[21],⟨areaIndex (0,2,5),true,(399279/1000000)⟩⟩, .regular ⟨.polynomial 82,[9],⟨areaIndex (2,4,5),false,(284993/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[362, 30, 13, 395, 406, 386],⟨areaIndex (1,3,7),true,(121879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[363, 29, 28, 15, 2, 316],⟨areaIndex (2,5,8),false,(205831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[65, 377, 20, 397, 364, 14],⟨areaIndex (0,5,7),false,(587239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,3, false⟩,[66, 378, 21, 398, 404, 11],⟨areaIndex (2,3,7),true,(179361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,5, false⟩,[67, 379, 22, 399, 5, 319, 2],⟨areaIndex (2,5,7),false,(254531/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[68, 380, 23, 400, 20, 33],⟨areaIndex (3,5,7),true,(95037/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,9, true⟩,[69, 381, 24, 401, 23, 10],⟨areaIndex (3,7,9),true,(170019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,5,9, true⟩,[70, 382, 25, 402, 27, 326, 10],⟨areaIndex (5,7,9),false,(211767/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(211767/500000)⟩, ⟨areaIndex (3,7,9),true,(170019/1000000)⟩, ⟨areaIndex (3,5,7),true,(95037/500000)⟩,
   ⟨areaIndex (2,5,7),false,(254531/500000)⟩, ⟨areaIndex (2,3,7),true,(179361/1000000)⟩, ⟨areaIndex (0,5,7),false,(587239/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(205831/1000000)⟩, ⟨areaIndex (1,3,7),true,(121879/1000000)⟩, ⟨areaIndex (2,4,5),false,(284993/500000)⟩,
   ⟨areaIndex (0,2,5),true,(399279/1000000)⟩, ⟨areaIndex (5,7,9),true,(188291/500000)⟩, ⟨areaIndex (5,8,9),false,(7381/50000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[367, 42, 35, 401, 82, 27, 15],⟨areaIndex (2,7,8),true,(216507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,5,9, true⟩,[6, 380, 27, 36, 29, 1],⟨areaIndex (5,8,9),false,(131789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[367, 4, 21, 9, 397, 392, 35],⟨areaIndex (2,7,9),true,(98119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,3, true⟩,[72, 386, 2, 7, 412, 74],⟨areaIndex (0,3,7),false,(71953/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[12, 46, 38, 34, 1, 384, 14],⟨areaIndex (7,8,9),true,(1979/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,3, true⟩,[8, 384, 4, 39, 414, 375, 1],⟨areaIndex (0,3,8),false,(462201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[9, 385, 5, 40, 23, 8],⟨areaIndex (3,5,8),true,(3783/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[334, 384, 19, 0, 330, 397],⟨areaIndex (2,3,8),false,(559537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[335, 385, 20, 1, 25, 41],⟨areaIndex (2,5,8),true,(12469/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[336, 386, 21, 2, 336],⟨areaIndex (3,8,9),false,(504987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,3, true⟩,[0, 5, 11, 393, 4, 35],⟨areaIndex (0,3,7),false,(15111/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,3, true⟩,[1, 6, 12, 394, 3, 401],⟨areaIndex (2,3,7),false,(220087/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(220087/1000000)⟩, ⟨areaIndex (0,3,7),false,(15111/125000)⟩, ⟨areaIndex (3,8,9),false,(504987/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(12469/100000)⟩, ⟨areaIndex (2,3,8),false,(559537/1000000)⟩, ⟨areaIndex (3,5,8),true,(3783/20000)⟩,
   ⟨areaIndex (0,3,8),false,(462201/1000000)⟩, ⟨areaIndex (7,8,9),true,(1979/10000)⟩, ⟨areaIndex (0,3,7),false,(71953/500000)⟩,
   ⟨areaIndex (2,7,9),true,(98119/1000000)⟩, ⟨areaIndex (5,8,9),false,(131789/1000000)⟩, ⟨areaIndex (2,7,8),true,(216507/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[2, 7, 13, 395, 5, 26],⟨areaIndex (3,5,7),true,(197391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,3,9, false⟩,[3, 8, 14, 396, 3],⟨areaIndex (3,7,9),false,(214087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, true⟩,[4, 9, 15, 397, 341, 12],⟨areaIndex (5,7,9),false,(421533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,0,3, true⟩,[0, 10, 392, 394, 385, 4, 40],⟨areaIndex (0,3,8),false,(42853/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[1, 11, 393, 395, 37, 44],⟨areaIndex (0,5,8),true,(39963/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,2,3, true⟩,[2, 12, 394, 396, 340, 5, 407],⟨areaIndex (2,3,8),false,(133707/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[3, 13, 395, 397, 5, 32],⟨areaIndex (3,5,8),true,(203729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,9, false⟩,[4, 14, 396, 398, 346, 5],⟨areaIndex (3,8,9),false,(487049/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[42, 3, 1],⟨areaIndex (0,3,5),true,(405779/500000)⟩⟩, .regular ⟨.polynomial 40,[2, 33, 398],⟨areaIndex (3,5,9),true,(373419/500000)⟩⟩,
   .regular ⟨.polynomial 61,[405, 23, 17],⟨areaIndex (3,8,9),true,(460919/1000000)⟩⟩, .regular ⟨.polynomial 61,[3, 406, 18],⟨areaIndex (3,7,9),false,(196149/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(196149/1000000)⟩, ⟨areaIndex (3,8,9),true,(460919/1000000)⟩, ⟨areaIndex (3,5,9),true,(373419/500000)⟩,
   ⟨areaIndex (0,3,5),true,(405779/500000)⟩, ⟨areaIndex (3,8,9),false,(487049/1000000)⟩, ⟨areaIndex (3,5,8),true,(203729/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(133707/250000)⟩, ⟨areaIndex (0,5,8),true,(39963/200000)⟩, ⟨areaIndex (0,3,8),false,(42853/100000)⟩,
   ⟨areaIndex (5,7,9),false,(421533/1000000)⟩, ⟨areaIndex (3,7,9),false,(214087/1000000)⟩, ⟨areaIndex (3,5,7),true,(197391/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 100,[433, 1, 46, 414, 6],⟨areaIndex (0,3,9),true,(87387/200000)⟩⟩, .regular ⟨.polynomial 6,[4, 408, 428, 6, 9],⟨areaIndex (3,5,7),true,(110169/500000)⟩⟩,
   .regular ⟨.polynomial 7,[429, 4, 1, 0, 2],⟨areaIndex (0,3,5),true,(168983/200000)⟩⟩, .regular ⟨.polynomial 7,[397, 3, 430, 5, 2],⟨areaIndex (3,5,7),false,(4723/20000)⟩⟩,
   .regular ⟨.polynomial 65,[431, 5, 3, 411, 12],⟨areaIndex (3,7,9),true,(194853/1000000)⟩⟩, .regular ⟨.polynomial 65,[13, 5, 4, 412, 432],⟨areaIndex (3,8,9),false,(466891/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[11, 1, 8, 413, 0],⟨areaIndex (3,5,7),true,(233787/1000000)⟩⟩, .regular ⟨.polynomial 43,[3, 1, 9, 414, 2],⟨areaIndex (3,5,8),false,(209391/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[41, 13, 5, 23, 355],⟨areaIndex (0,5,8),true,(2573/12500)⟩⟩, .regular ⟨.polynomial 10,[6, 412, 0, 2, 1],⟨areaIndex (0,5,7),true,(605087/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(605087/1000000)⟩, ⟨areaIndex (0,5,8),true,(2573/12500)⟩, ⟨areaIndex (3,5,8),false,(209391/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(233787/1000000)⟩, ⟨areaIndex (3,8,9),false,(466891/1000000)⟩, ⟨areaIndex (3,7,9),true,(194853/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(4723/20000)⟩, ⟨areaIndex (0,3,5),true,(168983/200000)⟩, ⟨areaIndex (3,5,7),true,(110169/500000)⟩,
   ⟨areaIndex (0,3,9),true,(87387/200000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 0) (u := 39)
    (index := areaIndex (0,5,7)) (low := (605087/1000000))
    (high := (587239/1000000)) hb33
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmpmmmStage1
