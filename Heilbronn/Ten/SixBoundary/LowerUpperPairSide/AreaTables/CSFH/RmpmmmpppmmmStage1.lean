module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmpppmmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpppmmmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((160797/1000000),(699353/1000000)), ((3463/31250),(201211/500000)), ((7447/15625),(881577/1000000)), ((38097/62500),(907/1000)), ((3463/31250),(387847/500000)), ((38097/62500),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((215789/500000),(106529/125000)), ((37029/250000),(280281/500000)), ((25477/125000),(143001/200000)), ((367183/1000000),(444027/500000)), ((162003/200000),(1)), ((120659/1000000),(59323/100000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) false,
   Bracket.fact (1,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(384839683371/500000000000)⟩, ⟨areaIndex (3,5,9),false,(160801921/200000000)⟩, ⟨areaIndex (2,8,9),false,(39164297333/62500000000)⟩,
   ⟨areaIndex (2,4,9),false,(2313721213/3125000000)⟩, ⟨areaIndex (2,4,5),false,(51064737849/62500000000)⟩, ⟨areaIndex (2,3,5),false,(14932429/15625000)⟩,
   ⟨areaIndex (2,3,4),false,(26723917/31250000)⟩, ⟨areaIndex (1,5,9),false,(2984135549/3125000000)⟩, ⟨areaIndex (1,4,9),false,(27787/31250)⟩,
   ⟨areaIndex (1,3,5),false,(30927941/31250000)⟩, ⟨areaIndex (1,3,4),false,(27787/31250)⟩, ⟨areaIndex (1,2,4),false,(770761/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(217584451443/250000000000)⟩, ⟨areaIndex (0,3,4),false,(4934211037/6250000000)⟩,
   ⟨areaIndex (0,2,9),false,(2534273161/3906250000)⟩, ⟨areaIndex (0,2,4),false,(864551331249/1000000000000)⟩, ⟨areaIndex (0,1,9),false,(21487277301/31250000000)⟩,
   ⟨areaIndex (0,1,3),false,(391457360517/500000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(148502482217/500000000000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(38097/62500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,3),true,(585433161/1562500000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(3463/31250)⟩, ⟨areaIndex (0,1,3),true,(1315788963/6250000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (384839683371/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (160801921/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (39164297333/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (2313721213/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (51064737849/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (14932429/15625000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (26723917/31250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (2984135549/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (27787/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (30927941/31250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (27787/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (770761/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (217584451443/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (4934211037/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (2534273161/3906250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (864551331249/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (21487277301/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (391457360517/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (148502482217/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (38097/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (585433161/1562500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (3463/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (1315788963/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,0,1,5,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 9 2 3 4 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 4 0 1 7 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 4 3 5 8 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 3 8 0 1 4 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 5 8 0 1 4 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 5 9 1 2 4 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 7 8 1 2 3 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 7 9 0 1 3 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 8 9 0 2 3 5

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,1,7,9)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,4,8,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,2,4,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,4,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (2,3,4,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,4,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,5,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (3,5,8,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (4,5,8,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def terms26 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((879341/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-1),[(0,2,9),(2,8,9)]), ((-1023/1000),[(0,2,9)]), ((1023/1000),[(0,2,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 0) (c := 5) (d := 8) (e := 9) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms31 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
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

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .fan (0,1,9) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,2,4) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,3,5) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,4,7) 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (1,2,4) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,3,4) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,3,8) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (2,4,5) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,4,9) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (2,5,9) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (2,8,9) 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (3,5,9) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 1 9 0 2 4 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (0,2,7,9)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (0,4,9) 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   clause26_holds S hbox hs,
   clause27_holds S hbox hs,
   clause28_holds S hbox hs,
   clause29_holds S hbox hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[71, 49, 68, 53, 18],⟨areaIndex (1,2,5),true,(26387/250000)⟩⟩, .regular ⟨.polynomial 1,[42, 37, 41, 38, 7],⟨areaIndex (2,5,7),true,(52907/500000)⟩⟩,
   .regular ⟨.polynomial 2,[72, 27, 63, 49, 11],⟨areaIndex (0,3,9),true,(69/500)⟩⟩, .regular ⟨.polynomial 3,[49, 37, 48, 38, 14],⟨areaIndex (4,8,9),true,(58701/500000)⟩⟩,
   .regular ⟨.polynomial 4,[72, 45, 65, 3, 13],⟨areaIndex (0,2,5),true,(11871/125000)⟩⟩, .regular ⟨.polynomial 5,[46, 24, 38, 31, 6],⟨areaIndex (2,5,8),true,(112547/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[62, 49, 60, 51, 23],⟨areaIndex (4,7,9),true,(65801/500000)⟩⟩, .regular ⟨.polynomial 7,[49, 61, 43, 4, 47, 63, 22],⟨areaIndex (3,4,7),true,(99769/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[51, 73, 62, 60, 75, 44, 11],⟨areaIndex (0,1,7),true,(21027/200000)⟩⟩, .regular ⟨.polynomial 9,[35, 43, 28, 51, 34, 44, 13],⟨areaIndex (3,8,9),true,(11909/125000)⟩⟩,
   .regular ⟨.polynomial 10,[79, 0, 55, 70, 77, 38, 23],⟨areaIndex (1,3,8),true,(1161/10000)⟩⟩, .regular ⟨.polynomial 11,[80, 30, 56, 66, 78, 33, 24],⟨areaIndex (1,5,8),true,(115811/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(115811/1000000)⟩, ⟨areaIndex (1,3,8),true,(1161/10000)⟩, ⟨areaIndex (3,8,9),true,(11909/125000)⟩,
   ⟨areaIndex (0,1,7),true,(21027/200000)⟩, ⟨areaIndex (3,4,7),true,(99769/1000000)⟩, ⟨areaIndex (4,7,9),true,(65801/500000)⟩,
   ⟨areaIndex (2,5,8),true,(112547/1000000)⟩, ⟨areaIndex (0,2,5),true,(11871/125000)⟩, ⟨areaIndex (4,8,9),true,(58701/500000)⟩,
   ⟨areaIndex (0,3,9),true,(69/500)⟩, ⟨areaIndex (2,5,7),true,(52907/500000)⟩, ⟨areaIndex (1,2,5),true,(26387/250000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[64, 31, 47, 56, 58, 45, 12],⟨areaIndex (1,2,8),true,(103309/1000000)⟩⟩, .regular ⟨.polynomial 13,[66, 33, 62, 45, 12, 37, 18],⟨areaIndex (1,7,8),true,(96739/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[63, 68, 75, 57, 82, 37, 32],⟨areaIndex (5,7,9),true,(23319/200000)⟩⟩, .regular ⟨.polynomial 15,[81, 34, 76, 45, 10, 5, 20],⟨areaIndex (0,8,9),true,(127379/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 70, 59],⟨areaIndex (0,1,9),true,(58227/200000)⟩⟩, .regular ⟨.polynomial 17,[74, 1, 13],⟨areaIndex (0,4,9),true,(337781/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 64, 53],⟨areaIndex (1,2,4),true,(289309/1000000)⟩⟩, .regular ⟨.polynomial 19,[65, 5, 40],⟨areaIndex (1,4,7),true,(282739/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[60, 56, 12],⟨areaIndex (2,3,4),true,(285769/1000000)⟩⟩, .regular ⟨.polynomial 21,[56, 15, 43],⟨areaIndex (2,4,5),true,(298547/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[58, 53, 15],⟨areaIndex (2,4,9),true,(158801/500000)⟩⟩, .regular ⟨.polynomial 23,[21, 54, 8],⟨areaIndex (2,5,9),true,(315409/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(315409/1000000)⟩, ⟨areaIndex (2,4,9),true,(158801/500000)⟩, ⟨areaIndex (2,4,5),true,(298547/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(285769/1000000)⟩, ⟨areaIndex (1,4,7),true,(282739/1000000)⟩, ⟨areaIndex (1,2,4),true,(289309/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(337781/1000000)⟩, ⟨areaIndex (0,1,9),true,(58227/200000)⟩, ⟨areaIndex (0,8,9),true,(127379/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(23319/200000)⟩, ⟨areaIndex (1,7,8),true,(96739/1000000)⟩, ⟨areaIndex (1,2,8),true,(103309/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[50, 14, 43],⟨areaIndex (3,5,9),true,(35159/125000)⟩⟩, .regular ⟨.polynomial 25,[47, 21, 44],⟨areaIndex (4,5,9),true,(151701/500000)⟩⟩,
   .regular ⟨.polynomial 26,[88],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩, .regular ⟨.polynomial 27,[5],⟨areaIndex (2,4,9),false,(701453/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[5],⟨areaIndex (2,4,5),false,(341199/500000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (2,5,9),false,(348299/500000)⟩⟩,
   .regular ⟨.polynomial 28,[6],⟨areaIndex (4,5,9),false,(684591/1000000)⟩⟩, .regular ⟨.polynomial 29,[60],⟨areaIndex (3,5,9),false,(786341/1000000)⟩⟩,
   .support 30 ⟨areaIndex (0,2,9), areaIndex (2,8,9), areaIndex (0,2,8), (1023/1000)⟩ [95, 34] ⟨areaIndex (0,2,8),true,(108101/1000000)⟩, .regular ⟨.polynomial 31,[86],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 32,[63],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 32,[76],⟨areaIndex (3,4,5),false,(153/500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(108101/1000000)⟩, ⟨areaIndex (3,5,9),false,(786341/1000000)⟩, ⟨areaIndex (4,5,9),false,(684591/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(348299/500000)⟩, ⟨areaIndex (2,4,5),false,(341199/500000)⟩, ⟨areaIndex (2,4,9),false,(701453/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (4,5,9),true,(151701/500000)⟩, ⟨areaIndex (3,5,9),true,(35159/125000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 33,[14],⟨areaIndex (2,3,4),false,(701453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,1,4, false⟩,[54, 80, 91, 28, 106, 45],⟨areaIndex (1,4,7),false,(9901/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[55, 81, 92, 29, 20, 83],⟨areaIndex (4,7,9),true,(4361/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[56, 82, 93, 30, 94, 27, 58],⟨areaIndex (5,7,8),true,(19217/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[56, 75, 97, 7, 37, 78, 67],⟨areaIndex (3,8,9),true,(1223/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[56, 72, 95, 105, 103, 20, 68],⟨areaIndex (3,4,7),true,(29459/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[57, 73, 96, 106, 102, 81, 1],⟨areaIndex (3,7,8),true,(30089/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[57, 71, 100, 103, 114, 96, 24],⟨areaIndex (1,2,8),true,(27607/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[58, 72, 101, 104, 35, 92, 24],⟨areaIndex (1,7,8),true,(5839/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[59, 73, 102, 105, 99, 68, 6],⟨areaIndex (7,8,9),true,(98483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[57, 81, 92, 2, 58, 9],⟨areaIndex (2,3,8),false,(615917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[57, 75, 93, 36, 115, 108, 106],⟨areaIndex (0,5,8),true,(112453/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(112453/1000000)⟩, ⟨areaIndex (2,3,8),false,(615917/1000000)⟩, ⟨areaIndex (7,8,9),true,(98483/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(5839/50000)⟩, ⟨areaIndex (1,2,8),true,(27607/200000)⟩, ⟨areaIndex (3,7,8),true,(30089/250000)⟩,
   ⟨areaIndex (3,4,7),true,(29459/200000)⟩, ⟨areaIndex (3,8,9),true,(1223/12500)⟩, ⟨areaIndex (5,7,8),true,(19217/200000)⟩,
   ⟨areaIndex (4,7,9),true,(4361/31250)⟩, ⟨areaIndex (1,4,7),false,(9901/15625)⟩, ⟨areaIndex (2,3,4),false,(701453/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,3,9, true⟩,[10, 69, 3, 94, 95, 75, 71],⟨areaIndex (3,8,9),true,(60149/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[11, 70, 4, 95, 94, 10],⟨areaIndex (4,8,9),true,(3823/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[13, 8, 86, 90, 91, 28],⟨areaIndex (2,5,7),true,(131593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[14, 9, 87, 91, 16, 80],⟨areaIndex (3,5,7),false,(654167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[15, 10, 88, 92, 23, 16],⟨areaIndex (4,5,7),false,(542021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[6, 10, 85, 93, 48, 114, 5],⟨areaIndex (0,5,7),true,(25079/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[24, 39, 85, 3, 125, 122, 37],⟨areaIndex (0,1,7),true,(130429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 15, 12, 81, 96, 4],⟨areaIndex (2,5,8),true,(120643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[24, 75, 7, 82, 122, 51, 119],⟨areaIndex (0,2,8),true,(74907/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 17, 78, 79, 38, 23, 108],⟨areaIndex (1,2,8),true,(159713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[5, 18, 79, 80, 85, 33, 81],⟨areaIndex (3,8,9),true,(125303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[28, 78, 9, 81, 117, 5, 113],⟨areaIndex (0,7,8),true,(15507/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(15507/125000)⟩, ⟨areaIndex (3,8,9),true,(125303/1000000)⟩, ⟨areaIndex (1,2,8),true,(159713/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(74907/500000)⟩, ⟨areaIndex (2,5,8),true,(120643/1000000)⟩, ⟨areaIndex (0,1,7),true,(130429/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(25079/200000)⟩, ⟨areaIndex (4,5,7),false,(542021/1000000)⟩, ⟨areaIndex (3,5,7),false,(654167/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(131593/1000000)⟩, ⟨areaIndex (4,8,9),true,(3823/31250)⟩, ⟨areaIndex (3,8,9),true,(60149/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 34,[81, 14],⟨areaIndex (1,4,9),true,(698333/1000000)⟩⟩, .regular ⟨.polynomial 35,[93, 21],⟨areaIndex (2,3,5),true,(139187/200000)⟩⟩,
   .regular ⟨.polynomial 36,[7, 116, 105],⟨areaIndex (0,1,9),true,(316429/1000000)⟩⟩, .regular ⟨.polynomial 37,[6, 120, 98],⟨areaIndex (0,2,4),true,(167907/500000)⟩⟩,
   .regular ⟨.polynomial 38,[124, 16, 90],⟨areaIndex (0,3,5),true,(298453/1000000)⟩⟩, .regular ⟨.polynomial 39,[122, 5, 86],⟨areaIndex (0,4,7),true,(38757/125000)⟩⟩,
   .regular ⟨.polynomial 40,[8, 112, 101],⟨areaIndex (1,2,4),true,(345713/1000000)⟩⟩, .regular ⟨.polynomial 41,[107, 103, 25],⟨areaIndex (2,3,4),true,(66659/200000)⟩⟩,
   .regular ⟨.polynomial 42,[108, 100, 25],⟨areaIndex (2,3,8),true,(76589/250000)⟩⟩, .regular ⟨.polynomial 43,[104, 13, 91],⟨areaIndex (2,4,5),true,(306643/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[106, 101, 31],⟨areaIndex (2,4,9),true,(20347/62500)⟩⟩, .regular ⟨.polynomial 45,[20, 102, 56],⟨areaIndex (2,5,9),true,(85297/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(85297/250000)⟩, ⟨areaIndex (2,4,9),true,(20347/62500)⟩, ⟨areaIndex (2,4,5),true,(306643/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(76589/250000)⟩, ⟨areaIndex (2,3,4),true,(66659/200000)⟩, ⟨areaIndex (1,2,4),true,(345713/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(38757/125000)⟩, ⟨areaIndex (0,3,5),true,(298453/1000000)⟩, ⟨areaIndex (0,2,4),true,(167907/500000)⟩,
   ⟨areaIndex (0,1,9),true,(316429/1000000)⟩, ⟨areaIndex (2,3,5),true,(139187/200000)⟩, ⟨areaIndex (1,4,9),true,(698333/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[104, 103, 26],⟨areaIndex (2,8,9),true,(284483/1000000)⟩⟩, .regular ⟨.polynomial 47,[99, 14, 92],⟨areaIndex (3,5,9),true,(311303/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[142, 121, 11, 123, 81],⟨areaIndex (0,1,3),true,(57289/250000)⟩⟩, .regular ⟨.polynomial 1,[13, 111, 115, 5, 38],⟨areaIndex (2,5,7),true,(132923/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[122, 5, 15, 111, 87],⟨areaIndex (4,8,9),true,(123541/1000000)⟩⟩, .regular ⟨.polynomial 4,[145, 15, 12, 43, 86],⟨areaIndex (0,2,5),true,(149531/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[16, 97, 6, 104, 46],⟨areaIndex (2,5,8),true,(122659/1000000)⟩⟩, .regular ⟨.polynomial 49,[15, 122, 115, 16, 13, 129, 87],⟨areaIndex (0,2,7),true,(100647/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[123, 16, 134, 13, 17, 116, 52],⟨areaIndex (0,1,7),true,(13231/100000)⟩⟩, .regular ⟨.polynomial 9,[107, 10, 100, 13, 7, 116, 52],⟨areaIndex (3,8,9),true,(16527/125000)⟩⟩,
   .regular ⟨.polynomial 10,[151, 0, 21, 142, 19, 110, 95],⟨areaIndex (1,3,8),true,(62633/500000)⟩⟩, .regular ⟨.polynomial 11,[152, 102, 22, 35, 20, 105, 96],⟨areaIndex (1,5,8),true,(67941/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(67941/500000)⟩, ⟨areaIndex (1,3,8),true,(62633/500000)⟩, ⟨areaIndex (3,8,9),true,(16527/125000)⟩,
   ⟨areaIndex (0,1,7),true,(13231/100000)⟩, ⟨areaIndex (0,2,7),true,(100647/1000000)⟩, ⟨areaIndex (2,5,8),true,(122659/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(149531/1000000)⟩, ⟨areaIndex (4,8,9),true,(123541/1000000)⟩, ⟨areaIndex (2,5,7),true,(132923/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(57289/250000)⟩, ⟨areaIndex (3,5,9),true,(311303/1000000)⟩, ⟨areaIndex (2,8,9),true,(284483/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 13,[137, 44, 133, 116, 50, 41, 49],⟨areaIndex (1,7,8),true,(129079/1000000)⟩⟩, .regular ⟨.polynomial 14,[134, 139, 20, 128, 153, 108, 58],⟨areaIndex (5,7,9),true,(129117/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[152, 105, 21, 13, 8, 4, 51],⟨areaIndex (0,8,9),true,(6153/40000)⟩⟩, .regular ⟨.polynomial 16,[6, 141, 130],⟨areaIndex (0,1,9),true,(31831/100000)⟩⟩,
   .regular ⟨.polynomial 50,[8, 142, 119],⟨areaIndex (0,2,9),true,(286647/1000000)⟩⟩, .regular ⟨.polynomial 17,[146, 2, 12],⟨areaIndex (0,4,9),true,(185183/500000)⟩⟩,
   .regular ⟨.polynomial 21,[125, 11, 112],⟨areaIndex (2,4,5),true,(308659/1000000)⟩⟩, .regular ⟨.polynomial 23,[15, 122, 5],⟨areaIndex (2,5,9),true,(2219/6250)⟩⟩,
   .regular ⟨.polynomial 24,[118, 10, 111],⟨areaIndex (3,5,9),true,(39777/125000)⟩⟩, .regular ⟨.polynomial 25,[115, 16, 112],⟨areaIndex (4,5,9),true,(309541/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[19],⟨areaIndex (0,3,4),false,(192711/250000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,9),false,(691341/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(691341/1000000)⟩, ⟨areaIndex (0,3,4),false,(192711/250000)⟩, ⟨areaIndex (4,5,9),true,(309541/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(39777/125000)⟩, ⟨areaIndex (2,5,9),true,(2219/6250)⟩, ⟨areaIndex (2,4,5),true,(308659/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(185183/500000)⟩, ⟨areaIndex (0,2,9),true,(286647/1000000)⟩, ⟨areaIndex (0,1,9),true,(31831/100000)⟩,
   ⟨areaIndex (0,8,9),true,(6153/40000)⟩, ⟨areaIndex (5,7,9),true,(129117/1000000)⟩, ⟨areaIndex (1,7,8),true,(129079/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 28,[2],⟨areaIndex (2,5,9),false,(690459/1000000)⟩⟩, .regular ⟨.polynomial 28,[5],⟨areaIndex (4,5,9),false,(4031/6250)⟩⟩,
   .regular ⟨.polynomial 32,[36],⟨areaIndex (3,4,5),false,(60813/200000)⟩⟩, .regular ⟨.polynomial 33,[31],⟨areaIndex (2,4,5),false,(133341/200000)⟩⟩,
   .regular ⟨.polynomial 33,[9],⟨areaIndex (2,3,4),false,(691341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[118, 144, 155, 20, 11, 40],⟨areaIndex (4,7,9),true,(72273/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[119, 145, 156, 21, 54, 18, 121],⟨areaIndex (5,7,8),true,(101431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[118, 134, 157, 23, 165, 35, 130],⟨areaIndex (3,4,7),true,(38527/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[119, 135, 158, 24, 164, 35, 22],⟨areaIndex (3,7,8),true,(129667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[10, 133, 162, 165, 159, 128, 3],⟨areaIndex (7,8,9),true,(49609/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[117, 141, 152, 48, 118, 5],⟨areaIndex (2,3,8),false,(609711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[117, 135, 153, 24, 175, 42, 166],⟨areaIndex (0,5,8),true,(14311/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(14311/125000)⟩, ⟨areaIndex (2,3,8),false,(609711/1000000)⟩, ⟨areaIndex (7,8,9),true,(49609/500000)⟩,
   ⟨areaIndex (3,7,8),true,(129667/1000000)⟩, ⟨areaIndex (3,4,7),true,(38527/250000)⟩, ⟨areaIndex (5,7,8),true,(101431/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(72273/500000)⟩, ⟨areaIndex (2,3,4),false,(691341/1000000)⟩, ⟨areaIndex (2,4,5),false,(133341/200000)⟩,
   ⟨areaIndex (3,4,5),false,(60813/200000)⟩, ⟨areaIndex (4,5,9),false,(4031/6250)⟩, ⟨areaIndex (2,5,9),false,(690459/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[70, 129, 23, 154, 47, 6],⟨areaIndex (4,8,9),true,(24741/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 5, 145, 149, 47, 18],⟨areaIndex (2,5,7),true,(135139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 6, 146, 150, 75, 139],⟨areaIndex (3,5,7),false,(650469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 7, 147, 151, 11, 12],⟨areaIndex (4,5,7),false,(528237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[5, 7, 144, 152, 34, 47, 4],⟨areaIndex (0,5,7),true,(3/20)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[16, 27, 144, 3, 184, 181, 25],⟨areaIndex (0,1,7),true,(68549/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 11, 9, 140, 52, 4],⟨areaIndex (2,5,8),true,(63921/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 12, 136, 137, 48, 81, 166],⟨areaIndex (1,2,8),true,(2723/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 13, 137, 138, 143, 23, 139],⟨areaIndex (3,8,9),true,(2653/20000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[19, 136, 8, 139, 53, 39, 28],⟨areaIndex (0,2,8),true,(196163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[20, 137, 9, 140, 52, 5, 172],⟨areaIndex (0,7,8),true,(135231/1000000)⟩⟩, .regular ⟨.polynomial 34,[140, 13],⟨areaIndex (1,4,9),true,(174767/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(174767/250000)⟩, ⟨areaIndex (0,7,8),true,(135231/1000000)⟩, ⟨areaIndex (0,2,8),true,(196163/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(2653/20000)⟩, ⟨areaIndex (1,2,8),true,(2723/15625)⟩, ⟨areaIndex (2,5,8),true,(63921/500000)⟩,
   ⟨areaIndex (0,1,7),true,(68549/500000)⟩, ⟨areaIndex (0,5,7),true,(3/20)⟩, ⟨areaIndex (4,5,7),false,(528237/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(650469/1000000)⟩, ⟨areaIndex (2,5,7),true,(135139/1000000)⟩, ⟨areaIndex (4,8,9),true,(24741/200000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 35,[152, 17],⟨areaIndex (2,3,5),true,(701281/1000000)⟩⟩, .regular ⟨.polynomial 36,[7, 175, 164],⟨areaIndex (0,1,9),true,(161549/500000)⟩⟩,
   .regular ⟨.polynomial 37,[4, 179, 157],⟨areaIndex (0,2,4),true,(382163/1000000)⟩⟩, .regular ⟨.polynomial 38,[183, 15, 149],⟨areaIndex (0,3,5),true,(37561/125000)⟩⟩,
   .regular ⟨.polynomial 39,[181, 5, 145],⟨areaIndex (0,4,7),true,(321231/1000000)⟩⟩, .regular ⟨.polynomial 51,[182, 38, 16],⟨areaIndex (0,4,9),true,(37053/100000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 172, 161],⟨areaIndex (1,2,4),true,(22517/62500)⟩⟩, .regular ⟨.polynomial 41,[167, 163, 23],⟨areaIndex (2,3,4),true,(85027/250000)⟩⟩,
   .regular ⟨.polynomial 42,[168, 160, 23],⟨areaIndex (2,3,8),true,(315667/1000000)⟩⟩, .regular ⟨.polynomial 43,[164, 14, 151],⟨areaIndex (2,4,5),true,(156921/500000)⟩⟩,
   .regular ⟨.polynomial 44,[166, 161, 28],⟨areaIndex (2,4,9),true,(165273/500000)⟩⟩, .regular ⟨.polynomial 46,[163, 162, 25],⟨areaIndex (2,8,9),true,(142609/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(142609/500000)⟩, ⟨areaIndex (2,4,9),true,(165273/500000)⟩, ⟨areaIndex (2,4,5),true,(156921/500000)⟩,
   ⟨areaIndex (2,3,8),true,(315667/1000000)⟩, ⟨areaIndex (2,3,4),true,(85027/250000)⟩, ⟨areaIndex (1,2,4),true,(22517/62500)⟩,
   ⟨areaIndex (0,4,9),true,(37053/100000)⟩, ⟨areaIndex (0,4,7),true,(321231/1000000)⟩, ⟨areaIndex (0,3,5),true,(37561/125000)⟩,
   ⟨areaIndex (0,2,4),true,(382163/1000000)⟩, ⟨areaIndex (0,1,9),true,(161549/500000)⟩, ⟨areaIndex (2,3,5),true,(701281/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 47,[158, 15, 151],⟨areaIndex (3,5,9),true,(6373/20000)⟩⟩, .regular ⟨.polynomial 48,[201, 180, 11, 182, 140],⟨areaIndex (0,1,3),true,(233413/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[13, 170, 174, 4, 33],⟨areaIndex (2,5,7),true,(27311/200000)⟩⟩, .regular ⟨.polynomial 3,[181, 4, 15, 170, 146],⟨areaIndex (4,8,9),true,(124233/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[204, 15, 12, 102, 145],⟨areaIndex (0,2,5),true,(150607/1000000)⟩⟩, .regular ⟨.polynomial 52,[16, 34, 2, 163, 26],⟨areaIndex (2,5,8),true,(64439/500000)⟩⟩,
   .regular ⟨.polynomial 6,[12, 181, 192, 18, 155],⟨areaIndex (4,7,9),true,(144667/1000000)⟩⟩, .regular ⟨.polynomial 49,[16, 182, 175, 17, 14, 189, 147],⟨areaIndex (0,2,7),true,(107361/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[183, 17, 194, 13, 18, 176, 44],⟨areaIndex (0,1,7),true,(17917/125000)⟩⟩, .regular ⟨.polynomial 9,[167, 10, 160, 13, 8, 176, 41],⟨areaIndex (3,8,9),true,(137999/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[211, 0, 22, 202, 20, 170, 155],⟨areaIndex (1,3,8),true,(63397/500000)⟩⟩, .regular ⟨.polynomial 11,[212, 162, 23, 35, 21, 165, 156],⟨areaIndex (1,5,8),true,(34581/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(34581/250000)⟩, ⟨areaIndex (1,3,8),true,(63397/500000)⟩, ⟨areaIndex (3,8,9),true,(137999/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(17917/125000)⟩, ⟨areaIndex (0,2,7),true,(107361/1000000)⟩, ⟨areaIndex (4,7,9),true,(144667/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(64439/500000)⟩, ⟨areaIndex (0,2,5),true,(150607/1000000)⟩, ⟨areaIndex (4,8,9),true,(124233/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(27311/200000)⟩, ⟨areaIndex (0,1,3),true,(233413/1000000)⟩, ⟨areaIndex (3,5,9),true,(6373/20000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 14,[193, 198, 20, 187, 212, 167, 117],⟨areaIndex (5,7,9),true,(129379/1000000)⟩⟩, .regular ⟨.polynomial 15,[211, 164, 21, 13, 8, 3, 110],⟨areaIndex (0,8,9),true,(9739/62500)⟩⟩,
   .regular ⟨.polynomial 16,[5, 200, 189],⟨areaIndex (0,1,9),true,(41167/125000)⟩⟩, .regular ⟨.polynomial 50,[7, 201, 178],⟨areaIndex (0,2,9),true,(293361/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[205, 2, 12],⟨areaIndex (0,4,9),true,(373057/1000000)⟩⟩, .regular ⟨.polynomial 21,[184, 11, 171],⟨areaIndex (2,4,5),true,(157439/500000)⟩⟩,
   .regular ⟨.polynomial 22,[186, 181, 11],⟨areaIndex (2,4,9),true,(330667/1000000)⟩⟩, .regular ⟨.polynomial 23,[16, 182, 6],⟨areaIndex (2,5,9),true,(179467/500000)⟩⟩,
   .regular ⟨.polynomial 24,[178, 10, 171],⟨areaIndex (3,5,9),true,(323999/1000000)⟩⟩, .regular ⟨.polynomial 26,[19],⟨areaIndex (0,3,4),false,(766587/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,9),false,(342561/500000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (4,5,9),false,(320533/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(320533/500000)⟩, ⟨areaIndex (2,4,9),false,(342561/500000)⟩, ⟨areaIndex (0,3,4),false,(766587/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(323999/1000000)⟩, ⟨areaIndex (2,5,9),true,(179467/500000)⟩, ⟨areaIndex (2,4,9),true,(330667/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(157439/500000)⟩, ⟨areaIndex (0,4,9),true,(373057/1000000)⟩, ⟨areaIndex (0,2,9),true,(293361/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(41167/125000)⟩, ⟨areaIndex (0,8,9),true,(9739/62500)⟩, ⟨areaIndex (5,7,9),true,(129379/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 32,[35],⟨areaIndex (3,4,5),false,(298719/1000000)⟩⟩, .regular ⟨.polynomial 33,[29],⟨areaIndex (2,4,5),false,(164973/250000)⟩⟩,
   .regular ⟨.polynomial 33,[8],⟨areaIndex (2,3,4),false,(342561/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[176, 202, 213, 18, 10, 39],⟨areaIndex (4,7,9),true,(145009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[177, 203, 214, 19, 52, 16, 179],⟨areaIndex (5,7,8),true,(25509/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[176, 192, 215, 21, 223, 33, 188],⟨areaIndex (3,4,7),true,(38771/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[177, 193, 216, 22, 222, 33, 20],⟨areaIndex (3,7,8),true,(26473/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[9, 191, 220, 223, 217, 186, 3],⟨areaIndex (7,8,9),true,(99309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[175, 199, 210, 48, 176, 5],⟨areaIndex (2,3,8),false,(121651/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[176, 200, 211, 49, 45, 14],⟨areaIndex (4,8,9),true,(124247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[176, 194, 212, 23, 234, 42, 225],⟨areaIndex (0,5,8),true,(114701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 5, 203, 207, 46, 17],⟨areaIndex (2,5,7),true,(27587/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(27587/200000)⟩, ⟨areaIndex (0,5,8),true,(114701/1000000)⟩, ⟨areaIndex (4,8,9),true,(124247/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(121651/200000)⟩, ⟨areaIndex (7,8,9),true,(99309/1000000)⟩, ⟨areaIndex (3,7,8),true,(26473/200000)⟩,
   ⟨areaIndex (3,4,7),true,(38771/250000)⟩, ⟨areaIndex (5,7,8),true,(25509/250000)⟩, ⟨areaIndex (4,7,9),true,(145009/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(342561/500000)⟩, ⟨areaIndex (2,4,5),false,(164973/250000)⟩, ⟨areaIndex (3,4,5),false,(298719/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 6, 204, 208, 133, 197],⟨areaIndex (3,5,7),false,(32407/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 7, 205, 209, 11, 12],⟨areaIndex (4,5,7),false,(521291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[5, 7, 202, 210, 33, 46, 3],⟨areaIndex (0,5,7),true,(3773/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 10, 8, 197, 50, 3],⟨areaIndex (2,5,8),true,(130193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 11, 193, 194, 45, 138, 223],⟨areaIndex (1,2,8),true,(89249/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[17, 192, 7, 195, 50, 36, 25],⟨areaIndex (0,2,8),true,(51227/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[18, 193, 8, 196, 49, 3, 228],⟨areaIndex (0,7,8),true,(27467/200000)⟩⟩, .regular ⟨.polynomial 34,[196, 11],⟨areaIndex (1,4,9),true,(699159/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[208, 15],⟨areaIndex (2,3,5),true,(350943/500000)⟩⟩, .regular ⟨.polynomial 37,[3, 234, 212],⟨areaIndex (0,2,4),true,(97727/250000)⟩⟩,
   .regular ⟨.polynomial 38,[238, 11, 204],⟨areaIndex (0,3,5),true,(300701/1000000)⟩⟩, .regular ⟨.polynomial 39,[236, 4, 200],⟨areaIndex (0,4,7),true,(64667/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(64667/200000)⟩, ⟨areaIndex (0,3,5),true,(300701/1000000)⟩, ⟨areaIndex (0,2,4),true,(97727/250000)⟩,
   ⟨areaIndex (2,3,5),true,(350943/500000)⟩, ⟨areaIndex (1,4,9),true,(699159/1000000)⟩, ⟨areaIndex (0,7,8),true,(27467/200000)⟩,
   ⟨areaIndex (0,2,8),true,(51227/250000)⟩, ⟨areaIndex (1,2,8),true,(89249/500000)⟩, ⟨areaIndex (2,5,8),true,(130193/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(3773/25000)⟩, ⟨areaIndex (4,5,7),false,(521291/1000000)⟩, ⟨areaIndex (3,5,7),false,(32407/50000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 51,[237, 34, 14],⟨areaIndex (0,4,9),true,(373071/1000000)⟩⟩, .regular ⟨.polynomial 40,[8, 227, 216],⟨areaIndex (1,2,4),true,(182249/500000)⟩⟩,
   .regular ⟨.polynomial 41,[222, 218, 20],⟨areaIndex (2,3,4),true,(85271/250000)⟩⟩, .regular ⟨.polynomial 42,[223, 215, 20],⟨areaIndex (2,3,8),true,(63673/200000)⟩⟩,
   .regular ⟨.polynomial 43,[219, 12, 206],⟨areaIndex (2,4,5),true,(316193/1000000)⟩⟩, .regular ⟨.polynomial 44,[221, 216, 25],⟨areaIndex (2,4,9),true,(331009/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[218, 217, 22],⟨areaIndex (2,8,9),true,(285309/1000000)⟩⟩, .regular ⟨.polynomial 48,[255, 234, 40, 236, 194],⟨areaIndex (0,1,3),true,(47479/200000)⟩⟩,
   .regular ⟨.polynomial 1,[11, 224, 228, 3, 29],⟨areaIndex (2,5,7),true,(34549/250000)⟩⟩, .regular ⟨.polynomial 3,[235, 3, 13, 224, 200],⟨areaIndex (4,8,9),true,(1243/10000)⟩⟩,
   .regular ⟨.polynomial 4,[258, 13, 11, 156, 199],⟨areaIndex (0,2,5),true,(37681/250000)⟩⟩, .regular ⟨.polynomial 52,[14, 30, 2, 217, 22],⟨areaIndex (2,5,8),true,(65163/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(65163/500000)⟩, ⟨areaIndex (0,2,5),true,(37681/250000)⟩, ⟨areaIndex (4,8,9),true,(1243/10000)⟩,
   ⟨areaIndex (2,5,7),true,(34549/250000)⟩, ⟨areaIndex (0,1,3),true,(47479/200000)⟩, ⟨areaIndex (2,8,9),true,(285309/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(331009/1000000)⟩, ⟨areaIndex (2,4,5),true,(316193/1000000)⟩, ⟨areaIndex (2,3,8),true,(63673/200000)⟩,
   ⟨areaIndex (2,3,4),true,(85271/250000)⟩, ⟨areaIndex (1,2,4),true,(182249/500000)⟩, ⟨areaIndex (0,4,9),true,(373071/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 6,[11, 235, 246, 16, 209],⟨areaIndex (4,7,9),true,(145023/1000000)⟩⟩, .regular ⟨.polynomial 49,[15, 236, 229, 46, 13, 243, 201],⟨areaIndex (0,2,7),true,(27287/250000)⟩⟩,
   .regular ⟨.polynomial 8,[237, 16, 248, 12, 47, 230, 39],⟨areaIndex (0,1,7),true,(29449/200000)⟩⟩, .regular ⟨.polynomial 9,[221, 9, 214, 12, 42, 230, 37],⟨areaIndex (3,8,9),true,(140381/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[265, 0, 20, 256, 49, 224, 209],⟨areaIndex (1,3,8),true,(127773/1000000)⟩⟩, .regular ⟨.polynomial 11,[266, 216, 21, 30, 50, 219, 210],⟨areaIndex (1,5,8),true,(139173/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[247, 252, 19, 241, 266, 221, 171],⟨areaIndex (5,7,9),true,(129407/1000000)⟩⟩, .regular ⟨.polynomial 15,[265, 218, 20, 12, 8, 3, 164],⟨areaIndex (0,8,9),true,(31267/200000)⟩⟩,
   .regular ⟨.polynomial 16,[5, 254, 243],⟨areaIndex (0,1,9),true,(66649/200000)⟩⟩, .regular ⟨.polynomial 50,[7, 255, 232],⟨areaIndex (0,2,9),true,(73787/250000)⟩⟩,
   .regular ⟨.polynomial 17,[259, 2, 12],⟨areaIndex (0,4,9),true,(74727/200000)⟩⟩, .regular ⟨.polynomial 21,[238, 11, 225],⟨areaIndex (2,4,5),true,(158163/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(158163/500000)⟩, ⟨areaIndex (0,4,9),true,(74727/200000)⟩, ⟨areaIndex (0,2,9),true,(73787/250000)⟩,
   ⟨areaIndex (0,1,9),true,(66649/200000)⟩, ⟨areaIndex (0,8,9),true,(31267/200000)⟩, ⟨areaIndex (5,7,9),true,(129407/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(139173/1000000)⟩, ⟨areaIndex (1,3,8),true,(127773/1000000)⟩, ⟨areaIndex (3,8,9),true,(140381/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(29449/200000)⟩, ⟨areaIndex (0,2,7),true,(27287/250000)⟩, ⟨areaIndex (4,7,9),true,(145023/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 22,[240, 235, 11],⟨areaIndex (2,4,9),true,(331023/1000000)⟩⟩, .regular ⟨.polynomial 23,[16, 236, 6],⟨areaIndex (2,5,9),true,(360603/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[232, 10, 225],⟨areaIndex (3,5,9),true,(326381/1000000)⟩⟩, .regular ⟨.polynomial 26,[19],⟨areaIndex (0,3,4),false,(152521/200000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,9),false,(341837/500000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (4,5,9),false,(639397/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[33],⟨areaIndex (3,4,5),false,(149057/500000)⟩⟩, .regular ⟨.polynomial 33,[28],⟨areaIndex (2,4,5),false,(164729/250000)⟩⟩,
   .regular ⟨.polynomial 33,[8],⟨areaIndex (2,3,4),false,(341837/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[230, 256, 267, 18, 10, 37],⟨areaIndex (4,7,9),true,(1451/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[231, 257, 268, 19, 47, 16, 233],⟨areaIndex (5,7,8),true,(5109/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[230, 246, 269, 21, 277, 32, 242],⟨areaIndex (3,4,7),true,(19403/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(19403/125000)⟩, ⟨areaIndex (5,7,8),true,(5109/50000)⟩, ⟨areaIndex (4,7,9),true,(1451/10000)⟩,
   ⟨areaIndex (2,3,4),false,(341837/500000)⟩, ⟨areaIndex (2,4,5),false,(164729/250000)⟩, ⟨areaIndex (3,4,5),false,(149057/500000)⟩,
   ⟨areaIndex (4,5,9),false,(639397/1000000)⟩, ⟨areaIndex (2,4,9),false,(341837/500000)⟩, ⟨areaIndex (0,3,4),false,(152521/200000)⟩,
   ⟨areaIndex (3,5,9),true,(326381/1000000)⟩, ⟨areaIndex (2,5,9),true,(360603/1000000)⟩, ⟨areaIndex (2,4,9),true,(331023/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[231, 247, 270, 22, 276, 32, 20],⟨areaIndex (3,7,8),true,(33319/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[9, 245, 274, 277, 16, 264, 41],⟨areaIndex (1,8,9),true,(336853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[10, 246, 275, 278, 272, 241, 4],⟨areaIndex (7,8,9),true,(99353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[230, 254, 265, 46, 43, 14],⟨areaIndex (4,8,9),true,(124301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[230, 248, 266, 23, 288, 41, 279],⟨areaIndex (0,5,8),true,(114723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[229, 1, 3, 267, 233, 8, 259],⟨areaIndex (2,3,8),false,(18993/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[9, 6, 258, 262, 45, 18],⟨areaIndex (2,5,7),true,(138507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 7, 259, 263, 188, 252],⟨areaIndex (3,5,7),false,(80949/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 8, 260, 264, 12, 13],⟨areaIndex (4,5,7),false,(104041/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[3, 8, 257, 265, 34, 46, 4],⟨areaIndex (0,5,7),true,(6043/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 11, 9, 252, 49, 3],⟨areaIndex (2,5,8),true,(130637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 12, 248, 249, 45, 193, 278],⟨areaIndex (1,2,8),true,(8979/50000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(8979/50000)⟩, ⟨areaIndex (2,5,8),true,(130637/1000000)⟩, ⟨areaIndex (0,5,7),true,(6043/40000)⟩,
   ⟨areaIndex (4,5,7),false,(104041/200000)⟩, ⟨areaIndex (3,5,7),false,(80949/125000)⟩, ⟨areaIndex (2,5,7),true,(138507/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(18993/31250)⟩, ⟨areaIndex (0,5,8),true,(114723/1000000)⟩, ⟨areaIndex (4,8,9),true,(124301/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(99353/1000000)⟩, ⟨areaIndex (1,8,9),true,(336853/1000000)⟩, ⟨areaIndex (3,7,8),true,(33319/250000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[18, 247, 8, 250, 50, 37, 26],⟨areaIndex (0,2,8),true,(41333/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[19, 248, 9, 251, 49, 3, 283],⟨areaIndex (0,7,8),true,(2153/15625)⟩⟩,
   .regular ⟨.polynomial 34,[251, 11],⟨areaIndex (1,4,9),true,(699203/1000000)⟩⟩, .regular ⟨.polynomial 35,[263, 16],⟨areaIndex (2,3,5),true,(70203/100000)⟩⟩,
   .regular ⟨.polynomial 37,[3, 289, 267],⟨areaIndex (0,2,4),true,(78533/200000)⟩⟩, .regular ⟨.polynomial 38,[293, 12, 259],⟨areaIndex (0,3,5),true,(300723/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[291, 4, 255],⟨areaIndex (0,4,7),true,(20237/62500)⟩⟩, .regular ⟨.polynomial 51,[292, 35, 15],⟨areaIndex (0,4,9),true,(93409/250000)⟩⟩,
   .regular ⟨.polynomial 40,[8, 282, 271],⟨areaIndex (1,2,4),true,(18279/50000)⟩⟩, .regular ⟨.polynomial 41,[277, 273, 21],⟨areaIndex (2,3,4),true,(42653/125000)⟩⟩,
   .regular ⟨.polynomial 42,[278, 270, 21],⟨areaIndex (2,3,8),true,(79819/250000)⟩⟩, .regular ⟨.polynomial 43,[274, 12, 261],⟨areaIndex (2,4,5),true,(316637/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(316637/1000000)⟩, ⟨areaIndex (2,3,8),true,(79819/250000)⟩, ⟨areaIndex (2,3,4),true,(42653/125000)⟩,
   ⟨areaIndex (1,2,4),true,(18279/50000)⟩, ⟨areaIndex (0,4,9),true,(93409/250000)⟩, ⟨areaIndex (0,4,7),true,(20237/62500)⟩,
   ⟨areaIndex (0,3,5),true,(300723/1000000)⟩, ⟨areaIndex (0,2,4),true,(78533/200000)⟩, ⟨areaIndex (2,3,5),true,(70203/100000)⟩,
   ⟨areaIndex (1,4,9),true,(699203/1000000)⟩, ⟨areaIndex (0,7,8),true,(2153/15625)⟩, ⟨areaIndex (0,2,8),true,(41333/200000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 44,[276, 271, 26],⟨areaIndex (2,4,9),true,(3311/10000)⟩⟩, .regular ⟨.polynomial 46,[273, 272, 22],⟨areaIndex (2,8,9),true,(285353/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[310, 289, 41, 291, 249],⟨areaIndex (0,1,3),true,(23989/100000)⟩⟩, .regular ⟨.polynomial 1,[11, 279, 283, 3, 30],⟨areaIndex (2,5,7),true,(138569/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[290, 3, 13, 279, 255],⟨areaIndex (4,8,9),true,(31079/250000)⟩⟩, .regular ⟨.polynomial 4,[313, 13, 11, 211, 254],⟨areaIndex (0,2,5),true,(18843/125000)⟩⟩,
   .regular ⟨.polynomial 52,[14, 31, 2, 272, 22],⟨areaIndex (2,5,8),true,(130669/1000000)⟩⟩, .regular ⟨.polynomial 6,[11, 290, 301, 16, 264],⟨areaIndex (4,7,9),true,(72553/500000)⟩⟩,
   .regular ⟨.polynomial 49,[15, 291, 284, 47, 13, 298, 256],⟨areaIndex (0,2,7),true,(27447/250000)⟩⟩, .regular ⟨.polynomial 8,[292, 16, 303, 12, 48, 285, 40],⟨areaIndex (0,1,7),true,(5939/40000)⟩⟩,
   .regular ⟨.polynomial 9,[276, 9, 269, 12, 43, 285, 38],⟨areaIndex (3,8,9),true,(70479/500000)⟩⟩, .regular ⟨.polynomial 10,[320, 0, 20, 311, 50, 279, 264],⟨areaIndex (1,3,8),true,(128269/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(128269/1000000)⟩, ⟨areaIndex (3,8,9),true,(70479/500000)⟩, ⟨areaIndex (0,1,7),true,(5939/40000)⟩,
   ⟨areaIndex (0,2,7),true,(27447/250000)⟩, ⟨areaIndex (4,7,9),true,(72553/500000)⟩, ⟨areaIndex (2,5,8),true,(130669/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(18843/125000)⟩, ⟨areaIndex (4,8,9),true,(31079/250000)⟩, ⟨areaIndex (2,5,7),true,(138569/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(23989/100000)⟩, ⟨areaIndex (2,8,9),true,(285353/1000000)⟩, ⟨areaIndex (2,4,9),true,(3311/10000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 11,[321, 271, 21, 31, 51, 274, 265],⟨areaIndex (1,5,8),true,(27923/200000)⟩⟩, .regular ⟨.polynomial 14,[302, 307, 19, 296, 321, 276, 226],⟨areaIndex (5,7,9),true,(129409/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[320, 273, 20, 12, 8, 3, 219],⟨areaIndex (0,8,9),true,(19557/125000)⟩⟩, .regular ⟨.polynomial 16,[5, 309, 298],⟨areaIndex (0,1,9),true,(13379/40000)⟩⟩,
   .regular ⟨.polynomial 50,[7, 310, 287],⟨areaIndex (0,2,9),true,(73947/250000)⟩⟩, .regular ⟨.polynomial 17,[314, 2, 12],⟨areaIndex (0,4,9),true,(93443/250000)⟩⟩,
   .regular ⟨.polynomial 21,[293, 11, 280],⟨areaIndex (2,4,5),true,(316669/1000000)⟩⟩, .regular ⟨.polynomial 22,[295, 290, 11],⟨areaIndex (2,4,9),true,(165553/500000)⟩⟩,
   .regular ⟨.polynomial 23,[16, 291, 6],⟨areaIndex (2,5,9),true,(180489/500000)⟩⟩, .regular ⟨.polynomial 24,[287, 10, 280],⟨areaIndex (3,5,9),true,(163479/500000)⟩⟩,
   .regular ⟨.polynomial 26,[19],⟨areaIndex (0,3,4),false,(76011/100000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,9),false,(683331/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(683331/1000000)⟩, ⟨areaIndex (0,3,4),false,(76011/100000)⟩, ⟨areaIndex (3,5,9),true,(163479/500000)⟩,
   ⟨areaIndex (2,5,9),true,(180489/500000)⟩, ⟨areaIndex (2,4,9),true,(165553/500000)⟩, ⟨areaIndex (2,4,5),true,(316669/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(93443/250000)⟩, ⟨areaIndex (0,2,9),true,(73947/250000)⟩, ⟨areaIndex (0,1,9),true,(13379/40000)⟩,
   ⟨areaIndex (0,8,9),true,(19557/125000)⟩, ⟨areaIndex (5,7,9),true,(129409/1000000)⟩, ⟨areaIndex (1,5,8),true,(27923/200000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 28,[3],⟨areaIndex (4,5,9),false,(319511/500000)⟩⟩, .regular ⟨.polynomial 32,[33],⟨areaIndex (3,4,5),false,(29797/100000)⟩⟩,
   .regular ⟨.polynomial 33,[28],⟨areaIndex (2,4,5),false,(82347/125000)⟩⟩, .regular ⟨.polynomial 33,[8],⟨areaIndex (2,3,4),false,(683331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[285, 311, 322, 18, 10, 37],⟨areaIndex (4,7,9),true,(36281/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[286, 312, 323, 19, 48, 16, 288],⟨areaIndex (5,7,8),true,(102243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[285, 301, 324, 21, 332, 32, 297],⟨areaIndex (3,4,7),true,(38811/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[286, 302, 325, 22, 331, 32, 20],⟨areaIndex (3,7,8),true,(133551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[9, 300, 329, 332, 16, 319, 41],⟨areaIndex (1,8,9),true,(337199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[10, 301, 330, 333, 327, 296, 4],⟨areaIndex (7,8,9),true,(99377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[285, 309, 320, 46, 43, 14],⟨areaIndex (4,8,9),true,(124317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[285, 303, 321, 23, 343, 41, 334],⟨areaIndex (0,5,8),true,(4589/40000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(4589/40000)⟩, ⟨areaIndex (4,8,9),true,(124317/1000000)⟩, ⟨areaIndex (7,8,9),true,(99377/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(337199/1000000)⟩, ⟨areaIndex (3,7,8),true,(133551/1000000)⟩, ⟨areaIndex (3,4,7),true,(38811/250000)⟩,
   ⟨areaIndex (5,7,8),true,(102243/1000000)⟩, ⟨areaIndex (4,7,9),true,(36281/250000)⟩, ⟨areaIndex (2,3,4),false,(683331/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(82347/125000)⟩, ⟨areaIndex (3,4,5),false,(29797/100000)⟩, ⟨areaIndex (4,5,9),false,(319511/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[284, 1, 3, 322, 288, 8, 314],⟨areaIndex (2,3,8),false,(303821/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[9, 6, 313, 317, 45, 18],⟨areaIndex (2,5,7),true,(69321/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 7, 314, 318, 243, 307],⟨areaIndex (3,5,7),false,(323731/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 8, 315, 319, 12, 13],⟨areaIndex (4,5,7),false,(520013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[3, 8, 312, 320, 34, 46, 4],⟨areaIndex (0,5,7),true,(37777/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 11, 9, 307, 49, 3],⟨areaIndex (2,5,8),true,(65387/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 12, 303, 304, 45, 248, 333],⟨areaIndex (1,2,8),true,(89929/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[18, 302, 8, 305, 50, 37, 26],⟨areaIndex (0,2,8),true,(10353/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[19, 303, 9, 306, 49, 3, 338],⟨areaIndex (0,7,8),true,(34473/250000)⟩⟩, .regular ⟨.polynomial 34,[306, 11],⟨areaIndex (1,4,9),true,(699227/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[318, 16],⟨areaIndex (2,3,5),true,(702093/1000000)⟩⟩, .regular ⟨.polynomial 37,[3, 344, 322],⟨areaIndex (0,2,4),true,(19653/50000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(19653/50000)⟩, ⟨areaIndex (2,3,5),true,(702093/1000000)⟩, ⟨areaIndex (1,4,9),true,(699227/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(34473/250000)⟩, ⟨areaIndex (0,2,8),true,(10353/50000)⟩, ⟨areaIndex (1,2,8),true,(89929/500000)⟩,
   ⟨areaIndex (2,5,8),true,(65387/500000)⟩, ⟨areaIndex (0,5,7),true,(37777/250000)⟩, ⟨areaIndex (4,5,7),false,(520013/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(323731/500000)⟩, ⟨areaIndex (2,5,7),true,(69321/500000)⟩, ⟨areaIndex (2,3,8),false,(303821/500000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 38,[348, 12, 314],⟨areaIndex (0,3,5),true,(12029/40000)⟩⟩, .regular ⟨.polynomial 39,[346, 4, 310],⟨areaIndex (0,4,7),true,(80973/250000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 336, 325],⟨areaIndex (1,2,4),true,(182929/500000)⟩⟩, .regular ⟨.polynomial 41,[331, 327, 20],⟨areaIndex (2,3,4),true,(85311/250000)⟩⟩,
   .regular ⟨.polynomial 42,[332, 324, 20],⟨areaIndex (2,3,8),true,(319551/1000000)⟩⟩, .regular ⟨.polynomial 43,[328, 11, 315],⟨areaIndex (2,4,5),true,(158387/500000)⟩⟩,
   .regular ⟨.polynomial 44,[330, 325, 25],⟨areaIndex (2,4,9),true,(82781/250000)⟩⟩, .regular ⟨.polynomial 46,[327, 326, 21],⟨areaIndex (2,8,9),true,(285377/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[364, 343, 40, 345, 303],⟨areaIndex (0,1,3),true,(9627/40000)⟩⟩, .regular ⟨.polynomial 1,[10, 333, 337, 3, 29],⟨areaIndex (2,5,7),true,(27733/200000)⟩⟩,
   .regular ⟨.polynomial 3,[344, 3, 12, 333, 309],⟨areaIndex (4,8,9),true,(62161/500000)⟩⟩, .regular ⟨.polynomial 4,[367, 12, 10, 265, 308],⟨areaIndex (0,2,5),true,(603/4000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(603/4000)⟩, ⟨areaIndex (4,8,9),true,(62161/500000)⟩, ⟨areaIndex (2,5,7),true,(27733/200000)⟩,
   ⟨areaIndex (0,1,3),true,(9627/40000)⟩, ⟨areaIndex (2,8,9),true,(285377/1000000)⟩, ⟨areaIndex (2,4,9),true,(82781/250000)⟩,
   ⟨areaIndex (2,4,5),true,(158387/500000)⟩, ⟨areaIndex (2,3,8),true,(319551/1000000)⟩, ⟨areaIndex (2,3,4),true,(85311/250000)⟩,
   ⟨areaIndex (1,2,4),true,(182929/500000)⟩, ⟨areaIndex (0,4,7),true,(80973/250000)⟩, ⟨areaIndex (0,3,5),true,(12029/40000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 52,[13, 30, 2, 326, 21],⟨areaIndex (2,5,8),true,(130787/1000000)⟩⟩, .regular ⟨.polynomial 49,[13, 344, 337, 45, 11, 351, 309],⟨areaIndex (0,2,7),true,(109969/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[345, 14, 356, 11, 46, 338, 38],⟨areaIndex (0,1,7),true,(18601/125000)⟩⟩, .regular ⟨.polynomial 9,[329, 8, 322, 11, 41, 338, 36],⟨areaIndex (3,8,9),true,(5643/40000)⟩⟩,
   .regular ⟨.polynomial 10,[373, 0, 18, 364, 48, 332, 317],⟨areaIndex (1,3,8),true,(64209/500000)⟩⟩, .regular ⟨.polynomial 11,[374, 324, 19, 29, 49, 327, 318],⟨areaIndex (1,5,8),true,(139751/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[355, 360, 17, 349, 374, 329, 279],⟨areaIndex (5,7,9),true,(12941/100000)⟩⟩, .regular ⟨.polynomial 15,[373, 326, 18, 11, 7, 3, 272],⟨areaIndex (0,8,9),true,(31297/200000)⟩⟩,
   .regular ⟨.polynomial 16,[5, 362, 351],⟨areaIndex (0,1,9),true,(41851/125000)⟩⟩, .regular ⟨.polynomial 50,[7, 363, 340],⟨areaIndex (0,2,9),true,(295969/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[367, 2, 11],⟨areaIndex (0,4,9),true,(373807/1000000)⟩⟩, .regular ⟨.polynomial 21,[346, 10, 333],⟨areaIndex (2,4,5),true,(316787/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(316787/1000000)⟩, ⟨areaIndex (0,4,9),true,(373807/1000000)⟩, ⟨areaIndex (0,2,9),true,(295969/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(41851/125000)⟩, ⟨areaIndex (0,8,9),true,(31297/200000)⟩, ⟨areaIndex (5,7,9),true,(12941/100000)⟩,
   ⟨areaIndex (1,5,8),true,(139751/1000000)⟩, ⟨areaIndex (1,3,8),true,(64209/500000)⟩, ⟨areaIndex (3,8,9),true,(5643/40000)⟩,
   ⟨areaIndex (0,1,7),true,(18601/125000)⟩, ⟨areaIndex (0,2,7),true,(109969/1000000)⟩, ⟨areaIndex (2,5,8),true,(130787/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 23,[14, 343, 5],⟨areaIndex (2,5,9),true,(14443/40000)⟩⟩, .regular ⟨.polynomial 24,[339, 9, 332],⟨areaIndex (3,5,9),true,(13083/40000)⟩⟩,
   .regular ⟨.polynomial 26,[17],⟨areaIndex (0,3,4),false,(30373/40000)⟩⟩, .regular ⟨.polynomial 27,[3],⟨areaIndex (2,4,9),false,(683213/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[3],⟨areaIndex (4,5,9),false,(25557/40000)⟩⟩, .regular ⟨.polynomial 32,[30],⟨areaIndex (3,4,5),false,(297907/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[26],⟨areaIndex (2,4,5),false,(164689/250000)⟩⟩, .regular ⟨.polynomial 33,[7],⟨areaIndex (2,3,4),false,(683213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[337, 363, 374, 17, 9, 34],⟨areaIndex (4,7,9),true,(36283/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[338, 364, 375, 18, 45, 15, 340],⟨areaIndex (5,7,8),true,(102261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[337, 353, 376, 20, 384, 30, 349],⟨areaIndex (3,4,7),true,(155247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[338, 354, 377, 21, 383, 30, 19],⟨areaIndex (3,7,8),true,(16703/125000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(16703/125000)⟩, ⟨areaIndex (3,4,7),true,(155247/1000000)⟩, ⟨areaIndex (5,7,8),true,(102261/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(36283/250000)⟩, ⟨areaIndex (2,3,4),false,(683213/1000000)⟩, ⟨areaIndex (2,4,5),false,(164689/250000)⟩,
   ⟨areaIndex (3,4,5),false,(297907/1000000)⟩, ⟨areaIndex (4,5,9),false,(25557/40000)⟩, ⟨areaIndex (2,4,9),false,(683213/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(30373/40000)⟩, ⟨areaIndex (3,5,9),true,(13083/40000)⟩, ⟨areaIndex (2,5,9),true,(14443/40000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[9, 352, 381, 384, 15, 371, 38],⟨areaIndex (1,8,9),true,(337303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[10, 353, 382, 385, 379, 348, 4],⟨areaIndex (7,8,9),true,(12423/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[336, 354, 372, 21, 394, 37, 385],⟨areaIndex (0,5,8),true,(57363/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[335, 28, 2, 373, 339, 7, 365],⟨areaIndex (2,3,8),false,(151899/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 5, 364, 368, 41, 16],⟨areaIndex (2,5,7),true,(138691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 6, 365, 369, 294, 358],⟨areaIndex (3,5,7),false,(647417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 7, 366, 370, 11, 12],⟨areaIndex (4,5,7),false,(259983/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[3, 7, 363, 371, 31, 42, 4],⟨areaIndex (0,5,7),true,(151117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 10, 8, 358, 45, 3],⟨areaIndex (2,5,8),true,(130819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 11, 354, 355, 42, 299, 384],⟨areaIndex (1,2,8),true,(17993/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[17, 353, 35, 356, 46, 34, 24],⟨areaIndex (0,2,8),true,(207157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[18, 354, 36, 357, 45, 3, 389],⟨areaIndex (0,7,8),true,(34479/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(34479/250000)⟩, ⟨areaIndex (0,2,8),true,(207157/1000000)⟩, ⟨areaIndex (1,2,8),true,(17993/100000)⟩,
   ⟨areaIndex (2,5,8),true,(130819/1000000)⟩, ⟨areaIndex (0,5,7),true,(151117/1000000)⟩, ⟨areaIndex (4,5,7),false,(259983/500000)⟩,
   ⟨areaIndex (3,5,7),false,(647417/1000000)⟩, ⟨areaIndex (2,5,7),true,(138691/1000000)⟩, ⟨areaIndex (2,3,8),false,(151899/250000)⟩,
   ⟨areaIndex (0,5,8),true,(57363/500000)⟩, ⟨areaIndex (7,8,9),true,(12423/125000)⟩, ⟨areaIndex (1,8,9),true,(337303/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 34,[357, 10],⟨areaIndex (1,4,9),true,(349617/500000)⟩⟩, .regular ⟨.polynomial 35,[369, 15],⟨areaIndex (2,3,5),true,(702111/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[3, 395, 373],⟨areaIndex (0,2,4),true,(393157/1000000)⟩⟩, .regular ⟨.polynomial 38,[399, 12, 365],⟨areaIndex (0,3,5),true,(150363/500000)⟩⟩,
   .regular ⟨.polynomial 39,[397, 4, 361],⟨areaIndex (0,4,7),true,(80979/250000)⟩⟩, .regular ⟨.polynomial 40,[7, 387, 376],⟨areaIndex (1,2,4),true,(36593/100000)⟩⟩,
   .regular ⟨.polynomial 41,[382, 378, 19],⟨areaIndex (2,3,4),true,(341247/1000000)⟩⟩, .regular ⟨.polynomial 42,[383, 375, 19],⟨areaIndex (2,3,8),true,(39953/125000)⟩⟩,
   .regular ⟨.polynomial 43,[379, 11, 366],⟨areaIndex (2,4,5),true,(316819/1000000)⟩⟩, .regular ⟨.polynomial 44,[381, 376, 24],⟨areaIndex (2,4,9),true,(82783/250000)⟩⟩,
   .regular ⟨.polynomial 46,[378, 377, 20],⟨areaIndex (2,8,9),true,(35673/125000)⟩⟩, .regular ⟨.polynomial 48,[415, 394, 38, 396, 354],⟨areaIndex (0,1,3),true,(30111/125000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(30111/125000)⟩, ⟨areaIndex (2,8,9),true,(35673/125000)⟩, ⟨areaIndex (2,4,9),true,(82783/250000)⟩,
   ⟨areaIndex (2,4,5),true,(316819/1000000)⟩, ⟨areaIndex (2,3,8),true,(39953/125000)⟩, ⟨areaIndex (2,3,4),true,(341247/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(36593/100000)⟩, ⟨areaIndex (0,4,7),true,(80979/250000)⟩, ⟨areaIndex (0,3,5),true,(150363/500000)⟩,
   ⟨areaIndex (0,2,4),true,(393157/1000000)⟩, ⟨areaIndex (2,3,5),true,(702111/1000000)⟩, ⟨areaIndex (1,4,9),true,(349617/500000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 1,[10, 384, 388, 3, 28],⟨areaIndex (2,5,7),true,(69349/500000)⟩⟩, .regular ⟨.polynomial 3,[395, 3, 12, 384, 360],⟨areaIndex (4,8,9),true,(124323/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[418, 12, 10, 316, 359],⟨areaIndex (0,2,5),true,(4711/31250)⟩⟩, .regular ⟨.polynomial 52,[13, 29, 2, 377, 21],⟨areaIndex (2,5,8),true,(130823/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[41, 395, 406, 15, 369],⟨areaIndex (4,7,9),true,(145133/1000000)⟩⟩, .regular ⟨.polynomial 49,[14, 396, 389, 44, 12, 403, 361],⟨areaIndex (0,2,7),true,(1719/15625)⟩⟩,
   .regular ⟨.polynomial 8,[397, 15, 408, 12, 45, 390, 38],⟨areaIndex (0,1,7),true,(74451/500000)⟩⟩, .regular ⟨.polynomial 9,[381, 9, 374, 12, 41, 390, 36],⟨areaIndex (3,8,9),true,(70549/500000)⟩⟩,
   .regular ⟨.polynomial 11,[425, 375, 19, 29, 47, 378, 369],⟨areaIndex (1,5,8),true,(34947/250000)⟩⟩, .regular ⟨.polynomial 15,[423, 376, 17, 10, 6, 1, 322],⟨areaIndex (0,8,9),true,(156491/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 412, 401],⟨areaIndex (0,1,9),true,(167451/500000)⟩⟩, .regular ⟨.polynomial 50,[5, 413, 390],⟨areaIndex (0,2,9),true,(18501/62500)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(18501/62500)⟩, ⟨areaIndex (0,1,9),true,(167451/500000)⟩, ⟨areaIndex (0,8,9),true,(156491/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(34947/250000)⟩, ⟨areaIndex (3,8,9),true,(70549/500000)⟩, ⟨areaIndex (0,1,7),true,(74451/500000)⟩,
   ⟨areaIndex (0,2,7),true,(1719/15625)⟩, ⟨areaIndex (4,7,9),true,(145133/1000000)⟩, ⟨areaIndex (2,5,8),true,(130823/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(4711/31250)⟩, ⟨areaIndex (4,8,9),true,(124323/1000000)⟩, ⟨areaIndex (2,5,7),true,(69349/500000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 17,[417, 2, 10],⟨areaIndex (0,4,9),true,(186907/500000)⟩⟩, .regular ⟨.polynomial 21,[396, 9, 383],⟨areaIndex (2,4,5),true,(316823/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[398, 393, 9],⟨areaIndex (2,4,9),true,(331133/1000000)⟩⟩, .regular ⟨.polynomial 23,[14, 394, 56],⟨areaIndex (2,5,9),true,(90277/250000)⟩⟩,
   .regular ⟨.polynomial 24,[390, 8, 383],⟨areaIndex (3,5,9),true,(163549/500000)⟩⟩, .regular ⟨.polynomial 26,[17],⟨areaIndex (0,3,4),false,(94889/125000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,9),false,(683177/1000000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (4,5,9),false,(159723/250000)⟩⟩,
   .regular ⟨.polynomial 32,[30],⟨areaIndex (3,4,5),false,(297889/1000000)⟩⟩, .regular ⟨.polynomial 33,[26],⟨areaIndex (2,4,5),false,(658753/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[8],⟨areaIndex (2,3,4),false,(683177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[388, 414, 425, 16, 10, 34],⟨areaIndex (4,7,9),true,(72567/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(72567/500000)⟩, ⟨areaIndex (2,3,4),false,(683177/1000000)⟩, ⟨areaIndex (2,4,5),false,(658753/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(297889/1000000)⟩, ⟨areaIndex (4,5,9),false,(159723/250000)⟩, ⟨areaIndex (2,4,9),false,(683177/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(94889/125000)⟩, ⟨areaIndex (3,5,9),true,(163549/500000)⟩, ⟨areaIndex (2,5,9),true,(90277/250000)⟩,
   ⟨areaIndex (2,4,9),true,(331133/1000000)⟩, ⟨areaIndex (2,4,5),true,(316823/1000000)⟩, ⟨areaIndex (0,4,9),true,(186907/500000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[389, 415, 426, 17, 45, 15, 391],⟨areaIndex (5,7,8),true,(51133/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[388, 404, 427, 19, 435, 30, 400],⟨areaIndex (3,4,7),true,(9703/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[389, 405, 428, 20, 434, 30, 18],⟨areaIndex (3,7,8),true,(66821/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[9, 403, 432, 435, 16, 422, 38],⟨areaIndex (1,8,9),true,(84333/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[10, 404, 433, 436, 430, 399, 4],⟨areaIndex (7,8,9),true,(99387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[388, 412, 423, 43, 40, 14],⟨areaIndex (4,8,9),true,(31081/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[386, 0, 2, 424, 390, 7, 416],⟨areaIndex (2,3,8),false,(303791/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 5, 415, 419, 41, 17],⟨areaIndex (2,5,7),true,(69353/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 6, 416, 420, 345, 409],⟨areaIndex (3,5,7),false,(647403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 7, 417, 421, 11, 12],⟨areaIndex (4,5,7),false,(259977/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[3, 7, 414, 422, 31, 42, 55],⟨areaIndex (0,5,7),true,(1889/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 10, 8, 409, 45, 3],⟨areaIndex (2,5,8),true,(130833/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(130833/1000000)⟩, ⟨areaIndex (0,5,7),true,(1889/12500)⟩, ⟨areaIndex (4,5,7),false,(259977/500000)⟩,
   ⟨areaIndex (3,5,7),false,(647403/1000000)⟩, ⟨areaIndex (2,5,7),true,(69353/500000)⟩, ⟨areaIndex (2,3,8),false,(303791/500000)⟩,
   ⟨areaIndex (4,8,9),true,(31081/250000)⟩, ⟨areaIndex (7,8,9),true,(99387/1000000)⟩, ⟨areaIndex (1,8,9),true,(84333/250000)⟩,
   ⟨areaIndex (3,7,8),true,(66821/500000)⟩, ⟨areaIndex (3,4,7),true,(9703/62500)⟩, ⟨areaIndex (5,7,8),true,(51133/500000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 11, 405, 406, 42, 350, 435],⟨areaIndex (1,2,8),true,(44987/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[17, 404, 7, 407, 46, 34, 25],⟨areaIndex (0,2,8),true,(103591/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[18, 405, 8, 408, 45, 3, 440],⟨areaIndex (0,7,8),true,(68961/500000)⟩⟩, .regular ⟨.polynomial 34,[408, 10],⟨areaIndex (1,4,9),true,(699237/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[420, 15],⟨areaIndex (2,3,5),true,(175529/250000)⟩⟩, .regular ⟨.polynomial 37,[3, 446, 424],⟨areaIndex (0,2,4),true,(196591/500000)⟩⟩,
   .regular ⟨.polynomial 39,[447, 3, 411],⟨areaIndex (0,4,7),true,(161961/500000)⟩⟩, .regular ⟨.polynomial 51,[448, 33, 13],⟨areaIndex (0,4,9),true,(74763/200000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 438, 427],⟨areaIndex (1,2,4),true,(91487/250000)⟩⟩, .regular ⟨.polynomial 41,[433, 429, 19],⟨areaIndex (2,3,4),true,(5332/15625)⟩⟩,
   .regular ⟨.polynomial 42,[434, 426, 19],⟨areaIndex (2,3,8),true,(159821/500000)⟩⟩, .regular ⟨.polynomial 43,[430, 11, 417],⟨areaIndex (2,4,5),true,(316833/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(316833/1000000)⟩, ⟨areaIndex (2,3,8),true,(159821/500000)⟩, ⟨areaIndex (2,3,4),true,(5332/15625)⟩,
   ⟨areaIndex (1,2,4),true,(91487/250000)⟩, ⟨areaIndex (0,4,9),true,(74763/200000)⟩, ⟨areaIndex (0,4,7),true,(161961/500000)⟩,
   ⟨areaIndex (0,2,4),true,(196591/500000)⟩, ⟨areaIndex (2,3,5),true,(175529/250000)⟩, ⟨areaIndex (1,4,9),true,(699237/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(68961/500000)⟩, ⟨areaIndex (0,2,8),true,(103591/500000)⟩, ⟨areaIndex (1,2,8),true,(44987/250000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 44,[432, 427, 24],⟨areaIndex (2,4,9),true,(165567/500000)⟩⟩, .regular ⟨.polynomial 1,[8, 433, 437, 1, 26],⟨areaIndex (2,5,7),true,(34677/250000)⟩⟩,
   .regular ⟨.polynomial 52,[9, 25, 0, 424, 17],⟨areaIndex (2,5,8),true,(65417/500000)⟩⟩, .regular ⟨.polynomial 6,[7, 442, 453, 11, 416],⟨areaIndex (4,7,9),true,(29027/200000)⟩⟩,
   .regular ⟨.polynomial 49,[10, 443, 436, 41, 9, 450, 408],⟨areaIndex (0,2,7),true,(110029/1000000)⟩⟩, .regular ⟨.polynomial 8,[444, 11, 455, 8, 42, 437, 34],⟨areaIndex (0,1,7),true,(148929/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[428, 5, 421, 8, 37, 437, 32],⟨areaIndex (3,8,9),true,(70551/500000)⟩⟩, .regular ⟨.polynomial 11,[472, 422, 15, 76, 44, 425, 416],⟨areaIndex (1,5,8),true,(139799/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 458, 447],⟨areaIndex (0,1,9),true,(334929/1000000)⟩⟩, .regular ⟨.polynomial 50,[4, 459, 436],⟨areaIndex (0,2,9),true,(296029/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[441, 7, 428],⟨areaIndex (2,4,5),true,(158417/500000)⟩⟩, .regular ⟨.polynomial 22,[443, 438, 7],⟨areaIndex (2,4,9),true,(66227/200000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(66227/200000)⟩, ⟨areaIndex (2,4,5),true,(158417/500000)⟩, ⟨areaIndex (0,2,9),true,(296029/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(334929/1000000)⟩, ⟨areaIndex (1,5,8),true,(139799/1000000)⟩, ⟨areaIndex (3,8,9),true,(70551/500000)⟩,
   ⟨areaIndex (0,1,7),true,(148929/1000000)⟩, ⟨areaIndex (0,2,7),true,(110029/1000000)⟩, ⟨areaIndex (4,7,9),true,(29027/200000)⟩,
   ⟨areaIndex (2,5,8),true,(65417/500000)⟩, ⟨areaIndex (2,5,7),true,(34677/250000)⟩, ⟨areaIndex (2,4,9),true,(165567/500000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 23,[10, 439, 101],⟨areaIndex (2,5,9),true,(180559/500000)⟩⟩, .regular ⟨.polynomial 24,[435, 6, 428],⟨areaIndex (3,5,9),true,(163551/500000)⟩⟩,
   .regular ⟨.polynomial 27,[3],⟨areaIndex (2,4,9),false,(341583/500000)⟩⟩, .regular ⟨.polynomial 28,[2],⟨areaIndex (4,5,9),false,(319441/500000)⟩⟩,
   .regular ⟨.polynomial 32,[23],⟨areaIndex (3,4,5),false,(74471/250000)⟩⟩, .regular ⟨.polynomial 33,[19],⟨areaIndex (2,4,5),false,(10293/15625)⟩⟩,
   .regular ⟨.polynomial 33,[7],⟨areaIndex (2,3,4),false,(341583/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[432, 458, 469, 13, 88, 11, 434],⟨areaIndex (5,7,8),true,(25567/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[431, 447, 470, 15, 476, 21, 13],⟨areaIndex (3,7,8),true,(66823/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[2, 43, 453, 457, 28, 10],⟨areaIndex (2,5,7),true,(13871/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[3, 44, 454, 458, 383, 447],⟨areaIndex (3,5,7),false,(647399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[4, 45, 455, 459, 5, 6],⟨areaIndex (4,5,7),false,(519951/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(519951/1000000)⟩, ⟨areaIndex (3,5,7),false,(647399/1000000)⟩, ⟨areaIndex (2,5,7),true,(13871/100000)⟩,
   ⟨areaIndex (3,7,8),true,(66823/500000)⟩, ⟨areaIndex (5,7,8),true,(25567/250000)⟩, ⟨areaIndex (2,3,4),false,(341583/500000)⟩,
   ⟨areaIndex (2,4,5),false,(10293/15625)⟩, ⟨areaIndex (3,4,5),false,(74471/250000)⟩, ⟨areaIndex (4,5,9),false,(319441/500000)⟩,
   ⟨areaIndex (2,4,9),false,(341583/500000)⟩, ⟨areaIndex (3,5,9),true,(163551/500000)⟩, ⟨areaIndex (2,5,9),true,(180559/500000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 4, 3, 446, 31, 2],⟨areaIndex (2,5,8),true,(130837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 5, 442, 443, 28, 387, 472],⟨areaIndex (1,2,8),true,(89977/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[10, 441, 44, 444, 32, 71, 16],⟨areaIndex (0,2,8),true,(207189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[11, 442, 45, 445, 32, 40, 477],⟨areaIndex (0,7,8),true,(34481/250000)⟩⟩,
   .regular ⟨.polynomial 35,[456, 8],⟨areaIndex (2,3,5),true,(351059/500000)⟩⟩, .regular ⟨.polynomial 37,[2, 482, 460],⟨areaIndex (0,2,4),true,(393189/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[483, 2, 447],⟨areaIndex (0,4,7),true,(80981/250000)⟩⟩, .regular ⟨.polynomial 40,[5, 473, 462],⟨areaIndex (1,2,4),true,(182977/500000)⟩⟩,
   .regular ⟨.polynomial 42,[468, 460, 11],⟨areaIndex (2,3,8),true,(159823/500000)⟩⟩, .regular ⟨.polynomial 43,[464, 8, 451],⟨areaIndex (2,4,5),true,(316837/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 466, 470, 0, 15],⟨areaIndex (2,5,7),true,(138711/1000000)⟩⟩, .regular ⟨.polynomial 4,[499, 6, 91, 397, 440],⟨areaIndex (0,2,5),true,(150753/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(150753/1000000)⟩, ⟨areaIndex (2,5,7),true,(138711/1000000)⟩, ⟨areaIndex (2,4,5),true,(316837/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(159823/500000)⟩, ⟨areaIndex (1,2,4),true,(182977/500000)⟩, ⟨areaIndex (0,4,7),true,(80981/250000)⟩,
   ⟨areaIndex (0,2,4),true,(393189/1000000)⟩, ⟨areaIndex (2,3,5),true,(351059/500000)⟩, ⟨areaIndex (0,7,8),true,(34481/250000)⟩,
   ⟨areaIndex (0,2,8),true,(207189/1000000)⟩, ⟨areaIndex (1,2,8),true,(89977/500000)⟩, ⟨areaIndex (2,5,8),true,(130837/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 49,[6, 475, 468, 27, 5, 482, 440],⟨areaIndex (0,2,7),true,(110033/1000000)⟩⟩, .regular ⟨.polynomial 8,[476, 7, 487, 5, 28, 469, 22],⟨areaIndex (0,1,7),true,(148937/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[460, 26, 453, 40, 24, 469, 20],⟨areaIndex (3,8,9),true,(141103/1000000)⟩⟩, .regular ⟨.polynomial 16,[1, 489, 478],⟨areaIndex (0,1,9),true,(334937/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[3, 490, 467],⟨areaIndex (0,2,9),true,(296033/1000000)⟩⟩, .regular ⟨.polynomial 23,[6, 468, 130],⟨areaIndex (2,5,9),true,(361121/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[8],⟨areaIndex (2,4,9),false,(683163/1000000)⟩⟩, .regular ⟨.polynomial 28,[1],⟨areaIndex (4,5,9),false,(638879/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[15],⟨areaIndex (3,4,5),false,(148941/500000)⟩⟩, .regular ⟨.polynomial 33,[11],⟨areaIndex (2,3,4),false,(683163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[457, 473, 496, 9, 502, 13, 7],⟨areaIndex (3,7,8),true,(133647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[1, 69, 479, 483, 29, 2],⟨areaIndex (4,5,7),false,(10399/20000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(10399/20000)⟩, ⟨areaIndex (3,7,8),true,(133647/1000000)⟩, ⟨areaIndex (2,3,4),false,(683163/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(148941/500000)⟩, ⟨areaIndex (4,5,9),false,(638879/1000000)⟩, ⟨areaIndex (2,4,9),false,(683163/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(361121/1000000)⟩, ⟨areaIndex (0,2,9),true,(296033/1000000)⟩, ⟨areaIndex (0,1,9),true,(334937/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(141103/1000000)⟩, ⟨areaIndex (0,1,7),true,(148937/1000000)⟩, ⟨areaIndex (0,2,7),true,(110033/1000000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[0, 28, 465, 466, 16, 410, 495],⟨areaIndex (1,2,8),true,(35991/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[5, 464, 67, 467, 19, 13, 8],⟨areaIndex (0,2,8),true,(207191/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[0, 503, 481],⟨areaIndex (0,2,4),true,(393191/1000000)⟩⟩, .regular ⟨.polynomial 40,[2, 493, 482],⟨areaIndex (1,2,4),true,(73191/200000)⟩⟩,
   .regular ⟨.polynomial 42,[488, 480, 5],⟨areaIndex (2,3,8),true,(319647/1000000)⟩⟩, .regular ⟨.polynomial 48,[517, 496, 13, 498, 456],⟨areaIndex (0,1,3),true,(24097/100000)⟩⟩,
   .regular ⟨.polynomial 8,[493, 3, 504, 2, 14, 486, 11],⟨areaIndex (0,1,7),true,(148939/1000000)⟩⟩, .regular ⟨.polynomial 13,[504, 35, 500, 483, 417, 8, 416],⟨areaIndex (1,7,8),true,(13507/100000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 506, 495],⟨areaIndex (0,1,9),true,(334939/1000000)⟩⟩, .regular ⟨.polynomial 19,[499, 1, 474],⟨areaIndex (1,4,7),true,(32107/100000)⟩⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (0,3,4),false,(75903/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[0, 483, 512, 515, 2, 502, 67],⟨areaIndex (1,8,9),true,(337343/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(337343/1000000)⟩, ⟨areaIndex (0,3,4),false,(75903/100000)⟩, ⟨areaIndex (1,4,7),true,(32107/100000)⟩,
   ⟨areaIndex (0,1,9),true,(334939/1000000)⟩, ⟨areaIndex (1,7,8),true,(13507/100000)⟩, ⟨areaIndex (0,1,7),true,(148939/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(24097/100000)⟩, ⟨areaIndex (2,3,8),true,(319647/1000000)⟩, ⟨areaIndex (1,2,4),true,(73191/200000)⟩,
   ⟨areaIndex (0,2,4),true,(393191/1000000)⟩, ⟨areaIndex (0,2,8),true,(207191/1000000)⟩, ⟨areaIndex (1,2,8),true,(35991/200000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(334939/1000000)⟩, ⟨areaIndex (0,3,5),true,(150363/500000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(73191/200000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(32107/100000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(699237/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,8,9),true,(337343/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(5332/15625)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(319647/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  have hb6 := replayFast_sound hs hx hr hb5 steps5_checked
  have hb7 := replayFast_sound hs hx hr hb6 steps6_checked
  have hb8 := replayFast_sound hs hx hr hb7 steps7_checked
  have hb9 := replayFast_sound hs hx hr hb8 steps8_checked
  have hb10 := replayFast_sound hs hx hr hb9 steps9_checked
  have hb11 := replayFast_sound hs hx hr hb10 steps10_checked
  have hb12 := replayFast_sound hs hx hr hb11 steps11_checked
  have hb13 := replayFast_sound hs hx hr hb12 steps12_checked
  have hb14 := replayFast_sound hs hx hr hb13 steps13_checked
  have hb15 := replayFast_sound hs hx hr hb14 steps14_checked
  have hb16 := replayFast_sound hs hx hr hb15 steps15_checked
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hb18 := replayFast_sound hs hx hr hb17 steps17_checked
  have hb19 := replayFast_sound hs hx hr hb18 steps18_checked
  have hb20 := replayFast_sound hs hx hr hb19 steps19_checked
  have hb21 := replayFast_sound hs hx hr hb20 steps20_checked
  have hb22 := replayFast_sound hs hx hr hb21 steps21_checked
  have hb23 := replayFast_sound hs hx hr hb22 steps22_checked
  have hb24 := replayFast_sound hs hx hr hb23 steps23_checked
  have hb25 := replayFast_sound hs hx hr hb24 steps24_checked
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  have hb27 := replayFast_sound hs hx hr hb26 steps26_checked
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  have hb29 := replayFast_sound hs hx hr hb28 steps28_checked
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hb37 := replayFast_sound hs hx hr hb36 steps36_checked
  have hb38 := replayFast_sound hs hx hr hb37 steps37_checked
  have hsub : exported.all (state37.contains) = true := by decide +kernel
  intro e he
  exact hb38 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpppmmmStage1
