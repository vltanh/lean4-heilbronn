module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rpmpmmpLHLHH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmplhlhhStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((126191/1000000),(140267/400000)), ((568129/2000000),(461699/1000000)), ((650769/1000000),(841041/1000000)), ((416307/1000000),(711211/1000000)), ((650769/1000000),(841041/1000000)), ((1545591/2000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((377899/1000000),(167599/250000)), ((65573/200000),(315427/500000)), ((845329/2000000),(19687/31250)), ((168681/250000),(44483/50000)), ((843071/1000000),(1)), ((126287/1000000),(840139/2000000))]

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
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) true, Bracket.fact (3,5,8) false,
   Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (0,8,9) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(113058618507/200000000000)⟩, ⟨areaIndex (3,4,5),false,(1054051889057/2000000000000)⟩, ⟨areaIndex (2,5,8),false,(1170273272433/2000000000000)⟩,
   ⟨areaIndex (2,4,9),false,(349231/1000000)⟩, ⟨areaIndex (2,4,5),false,(841041/1000000)⟩, ⟨areaIndex (2,3,5),false,(812065071259/1000000000000)⟩,
   ⟨areaIndex (2,3,4),false,(349231/1000000)⟩, ⟨areaIndex (1,8,9),false,(61943579873/100000000000)⟩, ⟨areaIndex (1,4,5),false,(841041/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(1126547699437/2000000000000)⟩, ⟨areaIndex (1,2,8),false,(49551971299/100000000000)⟩, ⟨areaIndex (1,2,5),false,(1113953/2000000)⟩,
   ⟨areaIndex (1,2,4),false,(1113953/2000000)⟩, ⟨areaIndex (0,5,9),false,(873809/1000000)⟩, ⟨areaIndex (0,4,9),false,(27304578943/31250000000)⟩,
   ⟨areaIndex (0,4,5),false,(734909195169/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(873809/1000000)⟩, ⟨areaIndex (0,3,4),false,(171252625199/250000000000)⟩,
   ⟨areaIndex (0,2,8),false,(721607042173/1000000000000)⟩, ⟨areaIndex (0,2,5),false,(734909195169/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(841041/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(754801583109/2000000000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(107959477919/1000000000000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(39023591763/200000000000)⟩, ⟨areaIndex (2,3,5),true,(945948110943/2000000000000)⟩,
   ⟨areaIndex (2,3,4),true,(158959/1000000)⟩, ⟨areaIndex (1,5,9),true,(353029147039/1000000000000)⟩, ⟨areaIndex (1,5,8),true,(68121224019/250000000000)⟩,
   ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(2269808349719/4000000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(1216410232077/2000000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(22302315007/125000000000)⟩, ⟨areaIndex (0,4,9),true,(978126945251/2000000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(26383/62500)⟩,
   ⟨areaIndex (0,3,4),true,(692201268433/2000000000000)⟩, ⟨areaIndex (0,2,8),true,(1436402512009/4000000000000)⟩, ⟨areaIndex (0,2,4),true,(650769/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(78747374801/250000000000)⟩, ⟨areaIndex (0,1,9),true,(106415242753/1000000000000)⟩, ⟨areaIndex (0,1,8),true,(104577604149/500000000000)⟩,
   ⟨areaIndex (0,1,7),true,(52487938341/500000000000)⟩, ⟨areaIndex (0,1,5),true,(14988947407/125000000000)⟩, ⟨areaIndex (0,1,4),true,(660678615119/2000000000000)⟩,
   ⟨areaIndex (0,1,3),true,(104301328241/500000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (113058618507/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (1054051889057/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (1170273272433/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (349231/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (841041/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (812065071259/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (349231/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (61943579873/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (841041/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (1126547699437/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (49551971299/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (1113953/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (1113953/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (873809/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (27304578943/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (734909195169/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (873809/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (171252625199/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (721607042173/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (734909195169/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (841041/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (754801583109/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (107959477919/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (39023591763/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (945948110943/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (158959/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (353029147039/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (68121224019/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (2269808349719/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (1216410232077/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (22302315007/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (978126945251/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (26383/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (692201268433/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (1436402512009/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (650769/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (78747374801/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (106415242753/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (104577604149/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (52487938341/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true true
      [((-1),[1, 5]), ((1),[0, 1])] (14988947407/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (660678615119/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (104301328241/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,1,2,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨4,0,1,5,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 3 1 2 4 7

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 3 1 4 5 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 3 1 5 7 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 4 3 5 7 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 4 0 2 3 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 4 0 2 7 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 4 0 3 5 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 1 4 0 3 7 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 1 4 2 5 7 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 8 1 3 4 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 7 8 2 3 4 5

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,2,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,3,4,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,3,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (1,2,4,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,5,7,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,4,5,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,5,7,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (4,5,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def terms33 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((1),[(1,2,4),(1,3,4)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,3)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms35 : SignedPoly := [((1),[(4,5,7),(3,4,5)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(3,5,7)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms36 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation39 : Relation := .fan (0,3,4) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,3,5) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,3,8) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (1,2,4) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (1,2,8) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,4,9) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (2,5,9) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 0 3 4 5 7 9

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 2 8 0 1 3 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 3 7 0 2 4 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 5 7 2 3 4 9

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 5 8 2 3 4 9

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 7 9 0 1 2 4

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 7 9 2 3 4 5

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (0,3,5,7)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (0,4,5,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (0,4,7,9)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (1,3,4,7)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (1,4,7,9)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (4,5,8,9)

def clause60 : Clause := [(relation60.index facts false).getD []]

def terms61 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms62 : SignedPoly := [((1),[(1,3,4),(1,2,4)]), ((-1023/1000),[(1,3,4)]), ((1023/1000),[(2,3,4)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 3) (c := 9) (d := 2) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation63 : Relation := .fan (0,4,9) 7

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .fan (4,5,9) 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 1 4 2 7 8 9

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 3 7 0 1 4 9

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .fan (0,2,8) 7

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .fan (1,3,8) 7

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨4,0,3,5,8⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 2 7 1 3 8 9

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 2 8 0 1 4 7

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (3,4,5,8)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .fan (3,4,5) 8

def clause74 : Clause := [(relation74.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   clause33_holds S hbox hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   clause61_holds S hbox hs,
   clause62_holds S hs,
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[54, 52, 24],⟨areaIndex (0,4,5),true,(182209/500000)⟩⟩, .regular ⟨.polynomial 1,[49, 47, 31],⟨areaIndex (1,3,4),true,(293959/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[69, 38, 61, 52, 14],⟨areaIndex (0,2,9),true,(124189/1000000)⟩⟩, .regular ⟨.polynomial 3,[54, 42, 53, 45, 6],⟨areaIndex (1,2,3),true,(29157/250000)⟩⟩,
   .regular ⟨.polynomial 4,[46, 37, 43, 42, 9],⟨areaIndex (2,4,9),true,(33523/250000)⟩⟩, .regular ⟨.polynomial 5,[46, 37, 45, 40, 7],⟨areaIndex (2,3,7),true,(13273/125000)⟩⟩,
   .regular ⟨.polynomial 6,[44, 38, 43, 41, 8],⟨areaIndex (2,4,7),true,(125083/1000000)⟩⟩, .regular ⟨.polynomial 7,[67, 35, 64, 46, 13],⟨areaIndex (0,3,9),true,(176047/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 36, 6, 47, 14],⟨areaIndex (1,3,9),true,(109339/1000000)⟩⟩, .regular ⟨.polynomial 9,[50, 37, 48, 40, 15],⟨areaIndex (3,5,9),true,(801/4000)⟩⟩,
   .regular ⟨.polynomial 10,[75, 3, 69, 56, 22],⟨areaIndex (0,4,7),true,(91423/500000)⟩⟩, .regular ⟨.polynomial 11,[76, 35, 65, 58, 26],⟨areaIndex (1,4,8),true,(28403/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(28403/250000)⟩, ⟨areaIndex (0,4,7),true,(91423/500000)⟩, ⟨areaIndex (3,5,9),true,(801/4000)⟩,
   ⟨areaIndex (1,3,9),true,(109339/1000000)⟩, ⟨areaIndex (0,3,9),true,(176047/1000000)⟩, ⟨areaIndex (2,4,7),true,(125083/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(13273/125000)⟩, ⟨areaIndex (2,4,9),true,(33523/250000)⟩, ⟨areaIndex (1,2,3),true,(29157/250000)⟩,
   ⟨areaIndex (0,2,9),true,(124189/1000000)⟩, ⟨areaIndex (1,3,4),true,(293959/1000000)⟩, ⟨areaIndex (0,4,5),true,(182209/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[71, 36, 66, 50, 27],⟨areaIndex (2,4,8),true,(6807/40000)⟩⟩, .regular ⟨.polynomial 13,[67, 36, 66, 37, 28],⟨areaIndex (4,8,9),true,(109647/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[65, 69, 7, 80, 60, 74, 31],⟨areaIndex (1,2,7),true,(118733/1000000)⟩⟩, .regular ⟨.polynomial 15,[62, 70, 40, 81, 61, 71, 32],⟨areaIndex (1,5,7),true,(13707/62500)⟩⟩,
   .regular ⟨.polynomial 16,[0, 8, 37, 82, 59, 71, 32],⟨areaIndex (1,7,9),true,(103959/1000000)⟩⟩, .regular ⟨.polynomial 17,[38, 74, 43, 16, 7, 6, 31],⟨areaIndex (3,5,7),true,(117531/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[78, 64, 12, 83, 73, 69, 27],⟨areaIndex (0,2,7),true,(20043/125000)⟩⟩, .regular ⟨.polynomial 19,[0, 7, 51, 84, 77, 65, 31],⟨areaIndex (0,7,8),true,(9239/62500)⟩⟩,
   .regular ⟨.polynomial 20,[76, 66, 2, 85, 75, 67, 29],⟨areaIndex (0,5,7),true,(232313/1000000)⟩⟩, .regular ⟨.polynomial 21,[76, 66, 47, 86, 13, 67, 30],⟨areaIndex (0,7,9),true,(16209/125000)⟩⟩,
   .regular ⟨.polynomial 22,[57, 10, 54, 69, 56, 68, 34],⟨areaIndex (5,7,8),true,(10019/62500)⟩⟩, .regular ⟨.polynomial 23,[21, 55, 69, 63, 71, 10, 33],⟨areaIndex (3,4,7),true,(123729/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(123729/1000000)⟩, ⟨areaIndex (5,7,8),true,(10019/62500)⟩, ⟨areaIndex (0,7,9),true,(16209/125000)⟩,
   ⟨areaIndex (0,5,7),true,(232313/1000000)⟩, ⟨areaIndex (0,7,8),true,(9239/62500)⟩, ⟨areaIndex (0,2,7),true,(20043/125000)⟩,
   ⟨areaIndex (3,5,7),true,(117531/1000000)⟩, ⟨areaIndex (1,7,9),true,(103959/1000000)⟩, ⟨areaIndex (1,5,7),true,(13707/62500)⟩,
   ⟨areaIndex (1,2,7),true,(118733/1000000)⟩, ⟨areaIndex (4,8,9),true,(109647/1000000)⟩, ⟨areaIndex (2,4,8),true,(6807/40000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[66, 1, 55, 56, 65, 46, 28],⟨areaIndex (3,7,8),true,(113449/1000000)⟩⟩, .regular ⟨.polynomial 25,[6, 5, 57],⟨areaIndex (0,2,8),true,(25073/62500)⟩⟩,
   .regular ⟨.polynomial 26,[81, 15, 2],⟨areaIndex (0,3,4),true,(15983/40000)⟩⟩, .regular ⟨.polynomial 27,[82, 7, 2],⟨areaIndex (0,3,8),true,(354273/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[13, 74, 21],⟨areaIndex (1,2,4),true,(21051/62500)⟩⟩, .regular ⟨.polynomial 29,[13, 12, 50],⟨areaIndex (1,5,9),true,(416271/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[34, 17, 54],⟨areaIndex (2,5,8),false,(288933/500000)⟩⟩, .regular ⟨.polynomial 31,[66, 63, 8],⟨areaIndex (2,5,8),true,(5411/15625)⟩⟩,
   .regular ⟨.polynomial 32,[56, 54, 9],⟨areaIndex (4,5,7),true,(5411/15625)⟩⟩, .regular ⟨.polynomial 33,[71],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .support 34 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [5, 43] ⟨areaIndex (1,2,3),true,(151361/1000000)⟩, .support 35 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [2, 36] ⟨areaIndex (3,5,7),true,(20987/125000)⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(20987/125000)⟩, ⟨areaIndex (1,2,3),true,(151361/1000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩,
   ⟨areaIndex (4,5,7),true,(5411/15625)⟩, ⟨areaIndex (2,5,8),true,(5411/15625)⟩, ⟨areaIndex (2,5,8),false,(288933/500000)⟩,
   ⟨areaIndex (1,5,9),true,(416271/1000000)⟩, ⟨areaIndex (1,2,4),true,(21051/62500)⟩, ⟨areaIndex (0,3,8),true,(354273/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(15983/40000)⟩, ⟨areaIndex (0,2,8),true,(25073/62500)⟩, ⟨areaIndex (3,7,8),true,(113449/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[35],⟨areaIndex (0,2,5),true,(182209/500000)⟩⟩, .regular ⟨.polynomial 37,[68],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 38,[76],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[57, 71, 19, 20, 12, 81, 68],⟨areaIndex (3,4,7),true,(146023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[58, 72, 20, 21, 93, 35, 26],⟨areaIndex (4,7,9),true,(163553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[58, 1, 30, 96, 108, 6, 12],⟨areaIndex (1,2,7),true,(141679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[58, 6, 21, 97, 108, 91],⟨areaIndex (1,3,7),true,(104813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[59, 7, 22, 98, 104, 34, 13],⟨areaIndex (1,7,9),true,(14017/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[60, 8, 23, 99, 41, 83, 77],⟨areaIndex (2,7,9),true,(29697/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[60, 69, 97, 99, 65, 64],⟨areaIndex (0,2,8),false,(36059/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[61, 70, 98, 100, 109, 92, 30],⟨areaIndex (1,7,8),true,(110499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[62, 71, 99, 101, 107, 89, 88],⟨areaIndex (2,3,8),true,(218441/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(218441/1000000)⟩, ⟨areaIndex (1,7,8),true,(110499/1000000)⟩, ⟨areaIndex (0,2,8),false,(36059/50000)⟩,
   ⟨areaIndex (2,7,9),true,(29697/250000)⟩, ⟨areaIndex (1,7,9),true,(14017/100000)⟩, ⟨areaIndex (1,3,7),true,(104813/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(141679/1000000)⟩, ⟨areaIndex (4,7,9),true,(163553/1000000)⟩, ⟨areaIndex (3,4,7),true,(146023/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(182209/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[63, 72, 100, 102, 40, 76, 38],⟨areaIndex (3,8,9),true,(117081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[62, 70, 27, 28, 22, 80, 77],⟨areaIndex (3,4,7),true,(153231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[63, 71, 28, 29, 22, 77, 1],⟨areaIndex (3,7,8),true,(127209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[63, 44, 97, 9, 113, 25, 105],⟨areaIndex (0,7,8),true,(170541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,1,2, true⟩,[60, 76, 96, 40, 64, 63],⟨areaIndex (1,2,8),false,(123847/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[57, 20, 88, 46, 120, 118, 117],⟨areaIndex (0,1,7),true,(61623/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[58, 78, 22, 41, 17, 53],⟨areaIndex (0,5,8),true,(190347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[24, 32, 87, 90, 96, 7],⟨areaIndex (2,3,7),true,(55637/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[25, 33, 88, 91, 94, 43],⟨areaIndex (2,4,7),true,(139077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[26, 34, 89, 92, 96, 47, 8],⟨areaIndex (3,7,9),true,(14267/125000)⟩⟩,
   .regular ⟨.polynomial 39,[113, 47, 8],⟨areaIndex (0,3,4),true,(429077/1000000)⟩⟩, .regular ⟨.polynomial 40,[114, 38, 23],⟨areaIndex (0,3,5),true,(493209/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(493209/1000000)⟩, ⟨areaIndex (0,3,4),true,(429077/1000000)⟩, ⟨areaIndex (3,7,9),true,(14267/125000)⟩,
   ⟨areaIndex (2,4,7),true,(139077/1000000)⟩, ⟨areaIndex (2,3,7),true,(55637/500000)⟩, ⟨areaIndex (0,5,8),true,(190347/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(61623/500000)⟩, ⟨areaIndex (1,2,8),false,(123847/250000)⟩, ⟨areaIndex (0,7,8),true,(170541/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(127209/1000000)⟩, ⟨areaIndex (3,4,7),true,(153231/1000000)⟩, ⟨areaIndex (3,8,9),true,(117081/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 41,[115, 8, 9],⟨areaIndex (0,3,8),true,(1563/4000)⟩⟩, .regular ⟨.polynomial 0,[115, 6, 85],⟨areaIndex (0,4,5),true,(376347/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[20, 108, 5],⟨areaIndex (1,2,4),true,(93439/250000)⟩⟩, .regular ⟨.polynomial 43,[21, 16, 95],⟨areaIndex (1,2,8),true,(172589/500000)⟩⟩,
   .regular ⟨.polynomial 1,[21, 110, 14],⟨areaIndex (1,3,4),true,(87761/250000)⟩⟩, .regular ⟨.polynomial 44,[111, 21, 24],⟨areaIndex (1,4,9),true,(396723/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[101, 21, 87],⟨areaIndex (2,5,9),true,(76197/250000)⟩⟩, .regular ⟨.polynomial 46,[134, 1, 132, 117, 79],⟨areaIndex (0,1,9),true,(121399/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[135, 63, 127, 118, 80],⟨areaIndex (0,2,9),true,(2621/20000)⟩⟩, .regular ⟨.polynomial 3,[6, 108, 119, 111, 35],⟨areaIndex (1,2,3),true,(161903/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[112, 3, 109, 108, 32],⟨areaIndex (2,4,9),true,(78357/500000)⟩⟩, .regular ⟨.polynomial 7,[131, 99, 12, 110, 32],⟨areaIndex (0,3,9),true,(226137/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(226137/1000000)⟩, ⟨areaIndex (2,4,9),true,(78357/500000)⟩, ⟨areaIndex (1,2,3),true,(161903/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(2621/20000)⟩, ⟨areaIndex (0,1,9),true,(121399/1000000)⟩, ⟨areaIndex (2,5,9),true,(76197/250000)⟩,
   ⟨areaIndex (1,4,9),true,(396723/1000000)⟩, ⟨areaIndex (1,3,4),true,(87761/250000)⟩, ⟨areaIndex (1,2,8),true,(172589/500000)⟩,
   ⟨areaIndex (1,2,4),true,(93439/250000)⟩, ⟨areaIndex (0,4,5),true,(376347/1000000)⟩, ⟨areaIndex (0,3,8),true,(1563/4000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 8,[2, 100, 7, 111, 33],⟨areaIndex (1,3,9),true,(31179/200000)⟩⟩, .regular ⟨.polynomial 9,[114, 101, 112, 104, 34],⟨areaIndex (3,5,9),true,(228541/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[139, 17, 133, 120, 86],⟨areaIndex (0,4,7),true,(95573/500000)⟩⟩, .regular ⟨.polynomial 47,[38, 99, 13, 43, 79],⟨areaIndex (0,5,8),true,(195259/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[123, 131, 43, 142, 122, 16, 93],⟨areaIndex (1,5,7),true,(124729/500000)⟩⟩, .regular ⟨.polynomial 48,[44, 5, 98, 18, 100, 132, 93],⟨areaIndex (4,7,9),true,(35091/200000)⟩⟩,
   .regular ⟨.polynomial 18,[138, 124, 22, 143, 133, 15, 87],⟨areaIndex (0,2,7),true,(89487/500000)⟩⟩, .regular ⟨.polynomial 20,[19, 125, 43, 144, 134, 126, 88],⟨areaIndex (0,5,7),true,(136793/500000)⟩⟩,
   .regular ⟨.polynomial 21,[135, 14, 22, 145, 8, 126, 89],⟨areaIndex (0,7,9),true,(84887/500000)⟩⟩, .regular ⟨.polynomial 22,[116, 69, 113, 128, 49, 127, 93],⟨areaIndex (5,7,8),true,(85771/500000)⟩⟩,
   .regular ⟨.polynomial 49,[148, 114, 137, 18, 28, 34, 36],⟨areaIndex (1,3,7),true,(108743/1000000)⟩⟩, .regular ⟨.polynomial 50,[142, 25, 12, 138, 14, 33, 97],⟨areaIndex (2,3,7),true,(124671/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(124671/1000000)⟩, ⟨areaIndex (1,3,7),true,(108743/1000000)⟩, ⟨areaIndex (5,7,8),true,(85771/500000)⟩,
   ⟨areaIndex (0,7,9),true,(84887/500000)⟩, ⟨areaIndex (0,5,7),true,(136793/500000)⟩, ⟨areaIndex (0,2,7),true,(89487/500000)⟩,
   ⟨areaIndex (4,7,9),true,(35091/200000)⟩, ⟨areaIndex (1,5,7),true,(124729/500000)⟩, ⟨areaIndex (0,5,8),true,(195259/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(95573/500000)⟩, ⟨areaIndex (3,5,9),true,(228541/1000000)⟩, ⟨areaIndex (1,3,9),true,(31179/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 51,[126, 105, 112, 119, 123, 51, 50],⟨areaIndex (3,5,7),true,(7273/40000)⟩⟩, .regular ⟨.polynomial 52,[113, 53, 14, 112, 124, 109, 46],⟨areaIndex (5,8,9),true,(90571/500000)⟩⟩,
   .regular ⟨.polynomial 53,[153, 8, 23, 5, 151, 41, 106],⟨areaIndex (1,7,9),true,(28301/200000)⟩⟩, .regular ⟨.polynomial 54,[129, 108, 118, 42, 125, 29, 49],⟨areaIndex (4,7,9),true,(44083/250000)⟩⟩,
   .regular ⟨.polynomial 25,[9, 36, 120],⟨areaIndex (0,2,8),true,(88503/200000)⟩⟩, .regular ⟨.polynomial 26,[144, 14, 39],⟨areaIndex (0,3,4),true,(437377/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[145, 10, 5],⟨areaIndex (0,3,5),true,(548411/1000000)⟩⟩, .regular ⟨.polynomial 56,[145, 15, 115],⟨areaIndex (0,4,5),true,(381259/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[17, 11, 4],⟨areaIndex (0,4,9),true,(134313/250000)⟩⟩, .regular ⟨.polynomial 58,[10, 139, 43],⟨areaIndex (1,3,4),true,(177487/500000)⟩⟩,
   .regular ⟨.polynomial 59,[140, 7, 6],⟨areaIndex (1,4,9),true,(410837/1000000)⟩⟩, .regular ⟨.polynomial 29,[18, 8, 116],⟨areaIndex (1,5,9),true,(483963/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(483963/1000000)⟩, ⟨areaIndex (1,4,9),true,(410837/1000000)⟩, ⟨areaIndex (1,3,4),true,(177487/500000)⟩,
   ⟨areaIndex (0,4,9),true,(134313/250000)⟩, ⟨areaIndex (0,4,5),true,(381259/1000000)⟩, ⟨areaIndex (0,3,5),true,(548411/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(437377/1000000)⟩, ⟨areaIndex (0,2,8),true,(88503/200000)⟩, ⟨areaIndex (4,7,9),true,(44083/250000)⟩,
   ⟨areaIndex (1,7,9),true,(28301/200000)⟩, ⟨areaIndex (5,8,9),true,(90571/500000)⟩, ⟨areaIndex (3,5,7),true,(7273/40000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 31,[131, 128, 14],⟨areaIndex (2,5,8),true,(178771/500000)⟩⟩, .regular ⟨.polynomial 32,[121, 119, 15],⟨areaIndex (4,5,7),true,(178771/500000)⟩⟩,
   .regular ⟨.polynomial 60,[122, 84, 12],⟨areaIndex (4,5,9),true,(383789/1000000)⟩⟩, .regular ⟨.polynomial 61,[32],⟨areaIndex (4,5,9),false,(173803/250000)⟩⟩,
   .support 34 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [37, 109] ⟨areaIndex (1,2,3),true,(83981/500000)⟩, .support 62 ⟨areaIndex (1,3,4), areaIndex (1,2,4), areaIndex (2,3,4), (1023/1000)⟩ [7, 113] ⟨areaIndex (2,3,4),true,(80853/500000)⟩,
   .regular ⟨.polynomial 36,[10],⟨areaIndex (0,2,5),true,(381259/1000000)⟩⟩, .regular ⟨.polynomial 38,[1],⟨areaIndex (2,4,5),false,(419147/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[58, 136, 52, 25, 14, 2, 133],⟨areaIndex (3,4,7),true,(19207/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[122, 0, 30, 160, 172, 4, 42],⟨areaIndex (1,2,7),true,(76017/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[122, 21, 26, 161, 38, 33, 10],⟨areaIndex (1,7,9),true,(170787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[123, 22, 27, 162, 38, 146, 40],⟨areaIndex (2,7,9),true,(61729/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(61729/500000)⟩, ⟨areaIndex (1,7,9),true,(170787/1000000)⟩, ⟨areaIndex (1,2,7),true,(76017/500000)⟩,
   ⟨areaIndex (3,4,7),true,(19207/125000)⟩, ⟨areaIndex (2,4,5),false,(419147/500000)⟩, ⟨areaIndex (0,2,5),true,(381259/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(80853/500000)⟩, ⟨areaIndex (1,2,3),true,(83981/500000)⟩, ⟨areaIndex (4,5,9),false,(173803/250000)⟩,
   ⟨areaIndex (4,5,9),true,(383789/1000000)⟩, ⟨areaIndex (4,5,7),true,(178771/500000)⟩, ⟨areaIndex (2,5,8),true,(178771/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[123, 132, 32, 162, 54, 154, 31],⟨areaIndex (1,7,8),true,(58313/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[124, 133, 33, 163, 37, 137, 35],⟨areaIndex (3,8,9),true,(127/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[125, 134, 34, 164, 17, 11],⟨areaIndex (4,8,9),true,(58277/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[124, 132, 30, 31, 21, 142, 139],⟨areaIndex (3,4,7),true,(16579/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[125, 133, 31, 32, 51, 139, 2],⟨areaIndex (3,7,8),true,(67667/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[125, 56, 159, 7, 175, 24, 167],⟨areaIndex (0,7,8),true,(180363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,9, true⟩,[61, 146, 5, 8, 19, 43, 3],⟨areaIndex (4,7,9),true,(90627/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[11, 17, 150, 58, 182, 180, 179],⟨areaIndex (0,1,7),true,(24759/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[12, 140, 19, 103, 13, 24],⟨areaIndex (0,5,8),true,(51227/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, true⟩,[13, 141, 20, 104, 129, 128],⟨areaIndex (1,2,8),false,(247593/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[14, 142, 21, 105, 14],⟨areaIndex (2,5,8),false,(575119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[0, 37, 151, 154, 157, 106],⟨areaIndex (2,4,7),true,(139741/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(139741/1000000)⟩, ⟨areaIndex (2,5,8),false,(575119/1000000)⟩, ⟨areaIndex (1,2,8),false,(247593/500000)⟩,
   ⟨areaIndex (0,5,8),true,(51227/250000)⟩, ⟨areaIndex (0,1,7),true,(24759/200000)⟩, ⟨areaIndex (4,7,9),true,(90627/500000)⟩,
   ⟨areaIndex (0,7,8),true,(180363/1000000)⟩, ⟨areaIndex (3,7,8),true,(67667/500000)⟩, ⟨areaIndex (3,4,7),true,(16579/100000)⟩,
   ⟨areaIndex (4,8,9),true,(58277/500000)⟩, ⟨areaIndex (3,8,9),true,(127/1000)⟩, ⟨areaIndex (1,7,8),true,(58313/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[1, 38, 152, 155, 159, 46, 10],⟨areaIndex (3,7,9),true,(24083/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[121, 39, 143, 145, 50, 54, 13],⟨areaIndex (2,8,9),true,(163381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[22, 36, 11, 146, 136, 135],⟨areaIndex (0,8,9),false,(378451/500000)⟩⟩, .regular ⟨.polynomial 39,[178, 48, 11],⟨areaIndex (0,3,4),true,(28121/62500)⟩⟩,
   .regular ⟨.polynomial 41,[179, 10, 11],⟨areaIndex (0,3,8),true,(408697/1000000)⟩⟩, .regular ⟨.polynomial 0,[179, 8, 149],⟨areaIndex (0,4,5),true,(97727/250000)⟩⟩,
   .regular ⟨.polynomial 63,[51, 45, 11],⟨areaIndex (0,4,9),true,(271087/500000)⟩⟩, .regular ⟨.polynomial 42,[21, 173, 7],⟨areaIndex (1,2,4),true,(15391/40000)⟩⟩,
   .regular ⟨.polynomial 43,[22, 19, 160],⟨areaIndex (1,2,8),true,(18083/50000)⟩⟩, .regular ⟨.polynomial 44,[175, 22, 14],⟨areaIndex (1,4,9),true,(445041/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[165, 22, 151],⟨areaIndex (2,5,9),true,(154729/500000)⟩⟩, .regular ⟨.polynomial 64,[155, 20, 45],⟨areaIndex (4,5,9),true,(48837/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(48837/125000)⟩, ⟨areaIndex (2,5,9),true,(154729/500000)⟩, ⟨areaIndex (1,4,9),true,(445041/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(18083/50000)⟩, ⟨areaIndex (1,2,4),true,(15391/40000)⟩, ⟨areaIndex (0,4,9),true,(271087/500000)⟩,
   ⟨areaIndex (0,4,5),true,(97727/250000)⟩, ⟨areaIndex (0,3,8),true,(408697/1000000)⟩, ⟨areaIndex (0,3,4),true,(28121/62500)⟩,
   ⟨areaIndex (0,8,9),false,(378451/500000)⟩, ⟨areaIndex (2,8,9),true,(163381/1000000)⟩, ⟨areaIndex (3,7,9),true,(24083/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 46,[199, 2, 197, 182, 144],⟨areaIndex (0,1,9),true,(129467/1000000)⟩⟩, .regular ⟨.polynomial 2,[200, 62, 192, 183, 145],⟨areaIndex (0,2,9),true,(134827/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[32, 3, 173, 172, 96],⟨areaIndex (2,4,9),true,(79461/500000)⟩⟩, .regular ⟨.polynomial 7,[195, 163, 11, 174, 96],⟨areaIndex (0,3,9),true,(232477/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[201, 16, 195, 182, 148],⟨areaIndex (0,4,7),true,(9577/50000)⟩⟩, .regular ⟨.polynomial 13,[191, 5, 10, 161, 152],⟨areaIndex (4,8,9),true,(118051/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[35, 162, 12, 41, 34],⟨areaIndex (0,5,8),true,(209023/1000000)⟩⟩, .regular ⟨.polynomial 65,[189, 167, 9, 178, 105],⟨areaIndex (1,3,9),true,(81761/500000)⟩⟩,
   .regular ⟨.polynomial 15,[187, 195, 42, 206, 186, 49, 157],⟨areaIndex (1,5,7),true,(130187/500000)⟩⟩, .regular ⟨.polynomial 48,[43, 5, 162, 17, 9, 196, 157],⟨areaIndex (4,7,9),true,(184593/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[202, 188, 58, 207, 197, 14, 151],⟨areaIndex (0,2,7),true,(3773/20000)⟩⟩, .regular ⟨.polynomial 20,[52, 189, 58, 208, 198, 190, 152],⟨areaIndex (0,5,7),true,(290869/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(290869/1000000)⟩, ⟨areaIndex (0,2,7),true,(3773/20000)⟩, ⟨areaIndex (4,7,9),true,(184593/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(130187/500000)⟩, ⟨areaIndex (1,3,9),true,(81761/500000)⟩, ⟨areaIndex (0,5,8),true,(209023/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(118051/1000000)⟩, ⟨areaIndex (0,4,7),true,(9577/50000)⟩, ⟨areaIndex (0,3,9),true,(232477/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(79461/500000)⟩, ⟨areaIndex (0,2,9),true,(134827/1000000)⟩, ⟨areaIndex (0,1,9),true,(129467/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 21,[199, 14, 23, 209, 8, 190, 153],⟨areaIndex (0,7,9),true,(182481/1000000)⟩⟩, .regular ⟨.polynomial 22,[180, 133, 177, 192, 48, 191, 157],⟨areaIndex (5,7,8),true,(173419/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[178, 16, 24, 192, 38, 134, 158],⟨areaIndex (7,8,9),true,(31693/250000)⟩⟩, .regular ⟨.polynomial 67,[212, 26, 17, 202, 14, 35, 161],⟨areaIndex (1,3,7),true,(5873/50000)⟩⟩,
   .regular ⟨.polynomial 50,[207, 27, 13, 203, 14, 36, 162],⟨areaIndex (2,3,7),true,(132183/1000000)⟩⟩, .regular ⟨.polynomial 51,[47, 170, 177, 184, 188, 51, 115],⟨areaIndex (3,5,7),true,(7443/40000)⟩⟩,
   .regular ⟨.polynomial 52,[178, 53, 15, 177, 189, 174, 111],⟨areaIndex (5,8,9),true,(185229/1000000)⟩⟩, .regular ⟨.polynomial 25,[8, 37, 183],⟨areaIndex (0,2,8),true,(462013/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[207, 15, 40],⟨areaIndex (0,3,4),true,(45033/100000)⟩⟩, .regular ⟨.polynomial 55,[208, 9, 3],⟨areaIndex (0,3,5),true,(71243/125000)⟩⟩,
   .regular ⟨.polynomial 56,[208, 15, 178],⟨areaIndex (0,4,5),true,(395023/1000000)⟩⟩, .regular ⟨.polynomial 57,[18, 10, 13],⟨areaIndex (0,4,9),true,(279307/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(279307/500000)⟩, ⟨areaIndex (0,4,5),true,(395023/1000000)⟩, ⟨areaIndex (0,3,5),true,(71243/125000)⟩,
   ⟨areaIndex (0,3,4),true,(45033/100000)⟩, ⟨areaIndex (0,2,8),true,(462013/1000000)⟩, ⟨areaIndex (5,8,9),true,(185229/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(7443/40000)⟩, ⟨areaIndex (2,3,7),true,(132183/1000000)⟩, ⟨areaIndex (1,3,7),true,(5873/50000)⟩,
   ⟨areaIndex (7,8,9),true,(31693/250000)⟩, ⟨areaIndex (5,7,8),true,(173419/1000000)⟩, ⟨areaIndex (0,7,9),true,(182481/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 58,[8, 202, 44],⟨areaIndex (1,3,4),true,(301/800)⟩⟩, .regular ⟨.polynomial 59,[203, 50, 15],⟨areaIndex (1,4,9),true,(22419/50000)⟩⟩,
   .regular ⟨.polynomial 29,[17, 51, 179],⟨areaIndex (1,5,9),true,(524161/1000000)⟩⟩, .regular ⟨.polynomial 31,[194, 191, 13],⟨areaIndex (2,5,8),true,(359419/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[184, 182, 14],⟨areaIndex (4,5,7),true,(359419/1000000)⟩⟩, .regular ⟨.polynomial 60,[185, 23, 10],⟨areaIndex (4,5,9),true,(9907/25000)⟩⟩,
   .regular ⟨.polynomial 61,[31],⟨areaIndex (4,5,9),false,(345271/500000)⟩⟩, .support 62 ⟨areaIndex (1,3,4), areaIndex (1,2,4), areaIndex (2,3,4), (1023/1000)⟩ [6, 175] ⟨areaIndex (2,3,4),true,(171399/1000000)⟩,
   .regular ⟨.polynomial 36,[9],⟨areaIndex (0,2,5),true,(395023/1000000)⟩⟩, .regular ⟨.polynomial 38,[1],⟨areaIndex (2,4,5),false,(828601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[182, 16, 22, 221, 33, 26, 7],⟨areaIndex (1,7,9),true,(18281/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[183, 17, 23, 222, 33, 206, 36],⟨areaIndex (2,7,9),true,(7809/62500)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(7809/62500)⟩, ⟨areaIndex (1,7,9),true,(18281/100000)⟩, ⟨areaIndex (2,4,5),false,(828601/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(395023/1000000)⟩, ⟨areaIndex (2,3,4),true,(171399/1000000)⟩, ⟨areaIndex (4,5,9),false,(345271/500000)⟩,
   ⟨areaIndex (4,5,9),true,(9907/25000)⟩, ⟨areaIndex (4,5,7),true,(359419/1000000)⟩, ⟨areaIndex (2,5,8),true,(359419/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(524161/1000000)⟩, ⟨areaIndex (1,4,9),true,(22419/50000)⟩, ⟨areaIndex (1,3,4),true,(301/800)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[183, 192, 29, 222, 52, 214, 27],⟨areaIndex (1,7,8),true,(118077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[184, 193, 30, 223, 33, 197, 95],⟨areaIndex (3,8,9),true,(63901/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[185, 194, 31, 224, 14, 8],⟨areaIndex (4,8,9),true,(60419/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[184, 192, 26, 27, 18, 202, 199],⟨areaIndex (3,4,7),true,(169873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[185, 193, 27, 28, 47, 199, 2],⟨areaIndex (3,7,8),true,(17273/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[50, 26, 28, 59, 240, 44, 223],⟨areaIndex (1,2,7),true,(157771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[186, 54, 220, 0, 236, 22, 228],⟨areaIndex (0,7,8),true,(183757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,9, true⟩,[57, 207, 6, 1, 17, 40, 4],⟨areaIndex (4,7,9),true,(95717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[10, 15, 211, 56, 243, 241, 240],⟨areaIndex (0,1,7),true,(7761/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[11, 201, 17, 164, 12, 22],⟨areaIndex (0,5,8),true,(215683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, true⟩,[12, 202, 18, 165, 190, 189],⟨areaIndex (1,2,8),false,(494463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[13, 203, 19, 166, 13],⟨areaIndex (2,5,8),false,(282713/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(282713/500000)⟩, ⟨areaIndex (1,2,8),false,(494463/1000000)⟩, ⟨areaIndex (0,5,8),true,(215683/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(7761/62500)⟩, ⟨areaIndex (4,7,9),true,(95717/500000)⟩, ⟨areaIndex (0,7,8),true,(183757/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(157771/1000000)⟩, ⟨areaIndex (3,7,8),true,(17273/125000)⟩, ⟨areaIndex (3,4,7),true,(169873/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(60419/500000)⟩, ⟨areaIndex (3,8,9),true,(63901/500000)⟩, ⟨areaIndex (1,7,8),true,(118077/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[0, 34, 212, 215, 218, 167],⟨areaIndex (2,4,7),true,(142137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[1, 35, 213, 216, 220, 107, 11],⟨areaIndex (3,7,9),true,(121017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[182, 36, 204, 206, 47, 51, 14],⟨areaIndex (2,8,9),true,(165723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[20, 32, 12, 207, 197, 196],⟨areaIndex (0,8,9),false,(756111/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[239, 47, 12],⟨areaIndex (0,3,4),true,(454413/1000000)⟩⟩, .regular ⟨.polynomial 41,[240, 10, 12],⟨areaIndex (0,3,8),true,(414941/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[240, 8, 210],⟨areaIndex (0,4,5),true,(401683/1000000)⟩⟩, .regular ⟨.polynomial 63,[50, 42, 11],⟨areaIndex (0,4,9),true,(113091/200000)⟩⟩,
   .regular ⟨.polynomial 42,[14, 234, 7],⟨areaIndex (1,2,4),true,(98227/250000)⟩⟩, .regular ⟨.polynomial 43,[15, 20, 221],⟨areaIndex (1,2,8),true,(23053/62500)⟩⟩,
   .regular ⟨.polynomial 44,[236, 23, 14],⟨areaIndex (1,4,9),true,(116811/250000)⟩⟩, .regular ⟨.polynomial 45,[226, 23, 212],⟨areaIndex (2,5,9),true,(9717/31250)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(9717/31250)⟩, ⟨areaIndex (1,4,9),true,(116811/250000)⟩, ⟨areaIndex (1,2,8),true,(23053/62500)⟩,
   ⟨areaIndex (1,2,4),true,(98227/250000)⟩, ⟨areaIndex (0,4,9),true,(113091/200000)⟩, ⟨areaIndex (0,4,5),true,(401683/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(414941/1000000)⟩, ⟨areaIndex (0,3,4),true,(454413/1000000)⟩, ⟨areaIndex (0,8,9),false,(756111/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(165723/1000000)⟩, ⟨areaIndex (3,7,9),true,(121017/1000000)⟩, ⟨areaIndex (2,4,7),true,(142137/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 64,[216, 21, 41],⟨areaIndex (4,5,9),true,(399067/1000000)⟩⟩, .regular ⟨.polynomial 46,[260, 2, 258, 243, 205],⟨areaIndex (0,1,9),true,(66587/500000)⟩⟩,
   .regular ⟨.polynomial 2,[261, 59, 253, 244, 206],⟨areaIndex (0,2,9),true,(33799/250000)⟩⟩, .regular ⟨.polynomial 4,[31, 3, 234, 233, 157],⟨areaIndex (2,4,9),true,(40859/250000)⟩⟩,
   .regular ⟨.polynomial 7,[256, 224, 11, 235, 157],⟨areaIndex (0,3,9),true,(116919/500000)⟩⟩, .regular ⟨.polynomial 10,[262, 16, 256, 243, 209],⟨areaIndex (0,4,7),true,(192961/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[252, 5, 10, 222, 213],⟨areaIndex (4,8,9),true,(15257/125000)⟩⟩, .regular ⟨.polynomial 47,[34, 223, 12, 39, 33],⟨areaIndex (0,5,8),true,(54643/250000)⟩⟩,
   .regular ⟨.polynomial 65,[250, 228, 9, 239, 166],⟨areaIndex (1,3,9),true,(17027/100000)⟩⟩, .regular ⟨.polynomial 15,[248, 256, 40, 267, 247, 47, 218],⟨areaIndex (1,5,7),true,(263869/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[262, 248, 53, 267, 257, 13, 211],⟨areaIndex (0,2,7),true,(97199/500000)⟩⟩, .regular ⟨.polynomial 20,[49, 249, 53, 268, 258, 250, 212],⟨areaIndex (0,5,7),true,(296917/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(296917/1000000)⟩, ⟨areaIndex (0,2,7),true,(97199/500000)⟩, ⟨areaIndex (1,5,7),true,(263869/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(17027/100000)⟩, ⟨areaIndex (0,5,8),true,(54643/250000)⟩, ⟨areaIndex (4,8,9),true,(15257/125000)⟩,
   ⟨areaIndex (0,4,7),true,(192961/1000000)⟩, ⟨areaIndex (0,3,9),true,(116919/500000)⟩, ⟨areaIndex (2,4,9),true,(40859/250000)⟩,
   ⟨areaIndex (0,2,9),true,(33799/250000)⟩, ⟨areaIndex (0,1,9),true,(66587/500000)⟩, ⟨areaIndex (4,5,9),true,(399067/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 21,[259, 13, 22, 269, 7, 250, 213],⟨areaIndex (0,7,9),true,(46681/250000)⟩⟩, .regular ⟨.polynomial 22,[240, 193, 237, 252, 45, 251, 217],⟨areaIndex (5,7,8),true,(43433/250000)⟩⟩,
   .regular ⟨.polynomial 66,[238, 15, 23, 252, 38, 194, 218],⟨areaIndex (7,8,9),true,(65587/500000)⟩⟩, .regular ⟨.polynomial 67,[272, 25, 16, 262, 13, 35, 221],⟨areaIndex (1,3,7),true,(121377/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[267, 26, 12, 263, 13, 36, 222],⟨areaIndex (2,3,7),true,(66907/500000)⟩⟩, .regular ⟨.polynomial 51,[45, 230, 237, 244, 248, 48, 175],⟨areaIndex (3,5,7),true,(189591/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[238, 50, 14, 237, 249, 234, 171],⟨areaIndex (5,8,9),true,(187171/1000000)⟩⟩, .regular ⟨.polynomial 25,[8, 36, 243],⟨areaIndex (0,2,8),true,(94231/200000)⟩⟩,
   .regular ⟨.polynomial 26,[267, 14, 40],⟨areaIndex (0,3,4),true,(227917/500000)⟩⟩, .regular ⟨.polynomial 55,[268, 9, 3],⟨areaIndex (0,3,5),true,(144877/250000)⟩⟩,
   .regular ⟨.polynomial 56,[268, 14, 238],⟨areaIndex (0,4,5),true,(101143/250000)⟩⟩, .regular ⟨.polynomial 57,[17, 10, 39],⟨areaIndex (0,4,9),true,(571119/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(571119/1000000)⟩, ⟨areaIndex (0,4,5),true,(101143/250000)⟩, ⟨areaIndex (0,3,5),true,(144877/250000)⟩,
   ⟨areaIndex (0,3,4),true,(227917/500000)⟩, ⟨areaIndex (0,2,8),true,(94231/200000)⟩, ⟨areaIndex (5,8,9),true,(187171/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(189591/1000000)⟩, ⟨areaIndex (2,3,7),true,(66907/500000)⟩, ⟨areaIndex (1,3,7),true,(121377/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(65587/500000)⟩, ⟨areaIndex (5,7,8),true,(43433/250000)⟩, ⟨areaIndex (0,7,9),true,(46681/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 58,[8, 262, 44],⟨areaIndex (1,3,4),true,(1537/4000)⟩⟩, .regular ⟨.polynomial 29,[15, 50, 238],⟨areaIndex (1,5,9),true,(539679/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[253, 250, 12],⟨areaIndex (2,5,8),true,(89933/250000)⟩⟩, .regular ⟨.polynomial 32,[243, 241, 13],⟨areaIndex (4,5,7),true,(89933/250000)⟩⟩,
   .regular ⟨.polynomial 60,[244, 21, 9],⟨areaIndex (4,5,9),true,(402227/1000000)⟩⟩, .regular ⟨.polynomial 61,[29],⟨areaIndex (4,5,9),false,(21533/31250)⟩⟩,
   .support 62 ⟨areaIndex (1,3,4), areaIndex (1,2,4), areaIndex (2,3,4), (1023/1000)⟩ [5, 234] ⟨areaIndex (2,3,4),true,(175043/1000000)⟩, .regular ⟨.polynomial 36,[8],⟨areaIndex (0,2,5),true,(101143/250000)⟩⟩,
   .regular ⟨.polynomial 38,[1],⟨areaIndex (2,4,5),false,(824957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[241, 15, 21, 280, 31, 24, 7],⟨areaIndex (1,7,9),true,(189043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[242, 16, 22, 281, 31, 265, 34],⟨areaIndex (2,7,9),true,(125351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[242, 251, 27, 281, 50, 273, 25],⟨areaIndex (1,7,8),true,(14821/125000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(14821/125000)⟩, ⟨areaIndex (2,7,9),true,(125351/1000000)⟩, ⟨areaIndex (1,7,9),true,(189043/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(824957/1000000)⟩, ⟨areaIndex (0,2,5),true,(101143/250000)⟩, ⟨areaIndex (2,3,4),true,(175043/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(21533/31250)⟩, ⟨areaIndex (4,5,9),true,(402227/1000000)⟩, ⟨areaIndex (4,5,7),true,(89933/250000)⟩,
   ⟨areaIndex (2,5,8),true,(89933/250000)⟩, ⟨areaIndex (1,5,9),true,(539679/1000000)⟩, ⟨areaIndex (1,3,4),true,(1537/4000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[243, 252, 28, 282, 31, 256, 154],⟨areaIndex (3,8,9),true,(63987/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[244, 253, 29, 283, 13, 8],⟨areaIndex (4,8,9),true,(123173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[243, 251, 25, 26, 17, 261, 258],⟨areaIndex (3,4,7),true,(85681/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[244, 252, 26, 27, 45, 258, 2],⟨areaIndex (3,7,8),true,(34787/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,5, true⟩,[245, 253, 27, 28, 247, 10],⟨areaIndex (4,5,7),false,(281143/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[49, 26, 28, 58, 300, 43, 283],⟨areaIndex (1,2,7),true,(161121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[246, 53, 280, 0, 296, 22, 288],⟨areaIndex (0,7,8),true,(185783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,9, true⟩,[56, 267, 7, 1, 44, 39, 5],⟨areaIndex (4,7,9),true,(197541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[11, 16, 271, 55, 303, 301, 300],⟨areaIndex (0,1,7),true,(15549/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[12, 261, 18, 224, 13, 22],⟨areaIndex (0,5,8),true,(111013/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, true⟩,[13, 262, 19, 225, 250, 249],⟨areaIndex (1,2,8),false,(494187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[14, 263, 20, 226, 14],⟨areaIndex (2,5,8),false,(280891/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(280891/500000)⟩, ⟨areaIndex (1,2,8),false,(494187/1000000)⟩, ⟨areaIndex (0,5,8),true,(111013/500000)⟩,
   ⟨areaIndex (0,1,7),true,(15549/125000)⟩, ⟨areaIndex (4,7,9),true,(197541/1000000)⟩, ⟨areaIndex (0,7,8),true,(185783/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(161121/1000000)⟩, ⟨areaIndex (4,5,7),false,(281143/500000)⟩, ⟨areaIndex (3,7,8),true,(34787/250000)⟩,
   ⟨areaIndex (3,4,7),true,(85681/500000)⟩, ⟨areaIndex (4,8,9),true,(123173/1000000)⟩, ⟨areaIndex (3,8,9),true,(63987/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[0, 34, 272, 275, 278, 227],⟨areaIndex (2,4,7),true,(143059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[1, 35, 273, 276, 280, 167, 12],⟨areaIndex (3,7,9),true,(121227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[9, 36, 264, 266, 46, 50, 15],⟨areaIndex (2,8,9),true,(83907/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[21, 32, 13, 267, 257, 256],⟨areaIndex (0,8,9),false,(755857/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[41, 9, 276],⟨areaIndex (0,2,8),true,(473181/1000000)⟩⟩, .regular ⟨.polynomial 39,[300, 47, 14],⟨areaIndex (0,3,4),true,(457323/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[301, 11, 14],⟨areaIndex (0,3,8),true,(417931/1000000)⟩⟩, .regular ⟨.polynomial 0,[301, 9, 271],⟨areaIndex (0,4,5),true,(204013/500000)⟩⟩,
   .regular ⟨.polynomial 63,[50, 43, 12],⟨areaIndex (0,4,9),true,(288613/500000)⟩⟩, .regular ⟨.polynomial 42,[15, 295, 8],⟨areaIndex (1,2,4),true,(19859/50000)⟩⟩,
   .regular ⟨.polynomial 43,[16, 22, 282],⟨areaIndex (1,2,8),true,(372689/1000000)⟩⟩, .regular ⟨.polynomial 69,[43, 23, 19],⟨areaIndex (1,3,8),true,(379093/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(379093/1000000)⟩, ⟨areaIndex (1,2,8),true,(372689/1000000)⟩, ⟨areaIndex (1,2,4),true,(19859/50000)⟩,
   ⟨areaIndex (0,4,9),true,(288613/500000)⟩, ⟨areaIndex (0,4,5),true,(204013/500000)⟩, ⟨areaIndex (0,3,8),true,(417931/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(457323/1000000)⟩, ⟨areaIndex (0,2,8),true,(473181/1000000)⟩, ⟨areaIndex (0,8,9),false,(755857/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(83907/500000)⟩, ⟨areaIndex (3,7,9),true,(121227/1000000)⟩, ⟨areaIndex (2,4,7),true,(143059/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 44,[298, 26, 16],⟨areaIndex (1,4,9),true,(14987/31250)⟩⟩, .regular ⟨.polynomial 45,[288, 26, 274],⟨areaIndex (2,5,9),true,(311351/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[278, 24, 43],⟨areaIndex (4,5,9),true,(25209/62500)⟩⟩, .regular ⟨.polynomial 46,[322, 2, 320, 305, 267],⟨areaIndex (0,1,9),true,(27047/200000)⟩⟩,
   .regular ⟨.polynomial 2,[323, 60, 315, 306, 268],⟨areaIndex (0,2,9),true,(2719/20000)⟩⟩, .regular ⟨.polynomial 4,[34, 3, 296, 295, 219],⟨areaIndex (2,4,9),true,(82553/500000)⟩⟩,
   .regular ⟨.polynomial 7,[318, 286, 12, 297, 219],⟨areaIndex (0,3,9),true,(117361/500000)⟩⟩, .regular ⟨.polynomial 70,[13, 283, 313, 290, 274],⟨areaIndex (3,4,8),true,(46589/500000)⟩⟩,
   .regular ⟨.polynomial 13,[314, 5, 11, 284, 275],⟨areaIndex (4,8,9),true,(124087/1000000)⟩⟩, .regular ⟨.polynomial 47,[37, 285, 13, 42, 36],⟨areaIndex (0,5,8),true,(223533/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[312, 290, 9, 301, 228],⟨areaIndex (1,3,9),true,(8701/50000)⟩⟩, .regular ⟨.polynomial 15,[310, 318, 43, 329, 309, 49, 280],⟨areaIndex (1,5,7),true,(265263/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(265263/1000000)⟩, ⟨areaIndex (1,3,9),true,(8701/50000)⟩, ⟨areaIndex (0,5,8),true,(223533/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(124087/1000000)⟩, ⟨areaIndex (3,4,8),true,(46589/500000)⟩, ⟨areaIndex (0,3,9),true,(117361/500000)⟩,
   ⟨areaIndex (2,4,9),true,(82553/500000)⟩, ⟨areaIndex (0,2,9),true,(2719/20000)⟩, ⟨areaIndex (0,1,9),true,(27047/200000)⟩,
   ⟨areaIndex (4,5,9),true,(25209/62500)⟩, ⟨areaIndex (2,5,9),true,(311351/1000000)⟩, ⟨areaIndex (1,4,9),true,(14987/31250)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 18,[324, 310, 55, 329, 319, 14, 273],⟨areaIndex (0,2,7),true,(9803/50000)⟩⟩, .regular ⟨.polynomial 20,[51, 311, 55, 330, 320, 312, 274],⟨areaIndex (0,5,7),true,(150279/500000)⟩⟩,
   .regular ⟨.polynomial 21,[321, 13, 24, 331, 7, 312, 275],⟨areaIndex (0,7,9),true,(189031/1000000)⟩⟩, .regular ⟨.polynomial 22,[302, 255, 299, 314, 48, 313, 279],⟨areaIndex (5,7,8),true,(21723/125000)⟩⟩,
   .regular ⟨.polynomial 66,[300, 15, 25, 314, 41, 256, 280],⟨areaIndex (7,8,9),true,(133667/1000000)⟩⟩, .regular ⟨.polynomial 71,[17, 42, 40, 35, 6, 301, 276],⟨areaIndex (2,3,7),true,(2127/15625)⟩⟩,
   .regular ⟨.polynomial 72,[335, 302, 316, 25, 33, 257, 31],⟨areaIndex (0,4,7),true,(194047/1000000)⟩⟩, .regular ⟨.polynomial 67,[336, 29, 18, 326, 15, 40, 285],⟨areaIndex (1,3,7),true,(123401/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[49, 293, 300, 307, 311, 52, 238],⟨areaIndex (3,5,7),true,(95397/500000)⟩⟩, .regular ⟨.polynomial 52,[301, 54, 15, 300, 312, 297, 234],⟨areaIndex (5,8,9),true,(93887/500000)⟩⟩,
   .regular ⟨.polynomial 25,[9, 39, 306],⟨areaIndex (0,2,8),true,(474843/1000000)⟩⟩, .regular ⟨.polynomial 26,[330, 4, 44],⟨areaIndex (0,3,4),true,(458409/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(458409/1000000)⟩, ⟨areaIndex (0,2,8),true,(474843/1000000)⟩, ⟨areaIndex (5,8,9),true,(93887/500000)⟩,
   ⟨areaIndex (3,5,7),true,(95397/500000)⟩, ⟨areaIndex (1,3,7),true,(123401/1000000)⟩, ⟨areaIndex (0,4,7),true,(194047/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(2127/15625)⟩, ⟨areaIndex (7,8,9),true,(133667/1000000)⟩, ⟨areaIndex (5,7,8),true,(21723/125000)⟩,
   ⟨areaIndex (0,7,9),true,(189031/1000000)⟩, ⟨areaIndex (0,5,7),true,(150279/500000)⟩, ⟨areaIndex (0,2,7),true,(9803/50000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 55,[331, 10, 3],⟨areaIndex (0,3,5),true,(18261/31250)⟩⟩, .regular ⟨.polynomial 56,[331, 15, 301],⟨areaIndex (0,4,5),true,(409533/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[7, 11, 42],⟨areaIndex (0,4,9),true,(580619/1000000)⟩⟩, .regular ⟨.polynomial 58,[7, 325, 48],⟨areaIndex (1,3,4),true,(387763/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[315, 312, 12],⟨areaIndex (2,5,8),true,(44973/125000)⟩⟩, .regular ⟨.polynomial 73,[21, 308, 305],⟨areaIndex (3,4,5),true,(139589/500000)⟩⟩,
   .regular ⟨.polynomial 32,[306, 304, 14],⟨areaIndex (4,5,7),true,(44973/125000)⟩⟩, .regular ⟨.polynomial 60,[307, 22, 9],⟨areaIndex (4,5,9),true,(404861/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[30],⟨areaIndex (4,5,9),false,(688649/1000000)⟩⟩, .support 62 ⟨areaIndex (1,3,4), areaIndex (1,2,4), areaIndex (2,3,4), (1023/1000)⟩ [5, 297] ⟨areaIndex (2,3,4),true,(176643/1000000)⟩,
   .regular ⟨.polynomial 36,[8],⟨areaIndex (0,2,5),true,(409533/1000000)⟩⟩, .regular ⟨.polynomial 37,[5],⟨areaIndex (2,3,5),false,(360411/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(360411/500000)⟩, ⟨areaIndex (0,2,5),true,(409533/1000000)⟩, ⟨areaIndex (2,3,4),true,(176643/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(688649/1000000)⟩, ⟨areaIndex (4,5,9),true,(404861/1000000)⟩, ⟨areaIndex (4,5,7),true,(44973/125000)⟩,
   ⟨areaIndex (3,4,5),true,(139589/500000)⟩, ⟨areaIndex (2,5,8),true,(44973/125000)⟩, ⟨areaIndex (1,3,4),true,(387763/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(580619/1000000)⟩, ⟨areaIndex (0,4,5),true,(409533/1000000)⟩, ⟨areaIndex (0,3,5),true,(18261/31250)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 38,[2],⟨areaIndex (2,4,5),false,(823357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[306, 58, 18, 344, 33, 26, 36],⟨areaIndex (1,7,9),true,(48243/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[306, 17, 24, 345, 33, 329, 36],⟨areaIndex (2,7,9),true,(125617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[306, 315, 29, 345, 54, 337, 27],⟨areaIndex (1,7,8),true,(118771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[307, 316, 30, 346, 16, 10],⟨areaIndex (3,4,8),true,(46669/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[308, 317, 31, 347, 34, 321, 219],⟨areaIndex (3,8,9),true,(64043/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[309, 318, 32, 348, 15, 10],⟨areaIndex (4,8,9),true,(31177/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[308, 316, 28, 29, 19, 13, 323],⟨areaIndex (3,4,7),true,(86083/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[309, 317, 29, 30, 49, 323, 2],⟨areaIndex (3,7,8),true,(2793/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,5, true⟩,[310, 318, 30, 31, 312, 12],⟨areaIndex (4,5,7),false,(112003/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[54, 29, 31, 63, 365, 47, 348],⟨areaIndex (1,2,7),true,(81473/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[311, 58, 345, 0, 361, 24, 353],⟨areaIndex (0,7,8),true,(186591/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(186591/1000000)⟩, ⟨areaIndex (1,2,7),true,(81473/500000)⟩, ⟨areaIndex (4,5,7),false,(112003/200000)⟩,
   ⟨areaIndex (3,7,8),true,(2793/20000)⟩, ⟨areaIndex (3,4,7),true,(86083/500000)⟩, ⟨areaIndex (4,8,9),true,(31177/250000)⟩,
   ⟨areaIndex (3,8,9),true,(64043/500000)⟩, ⟨areaIndex (3,4,8),true,(46669/500000)⟩, ⟨areaIndex (1,7,8),true,(118771/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(125617/1000000)⟩, ⟨areaIndex (1,7,9),true,(48243/250000)⟩, ⟨areaIndex (2,4,5),false,(823357/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,4,9, true⟩,[61, 332, 8, 1, 47, 42, 5],⟨areaIndex (4,7,9),true,(503/2500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[12, 18, 336, 60, 368, 366, 365],⟨areaIndex (0,1,7),true,(124483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[13, 326, 21, 289, 15, 24],⟨areaIndex (0,5,8),true,(56303/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, true⟩,[14, 327, 22, 290, 315, 314],⟨areaIndex (1,2,8),false,(98813/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[15, 328, 23, 291, 15],⟨areaIndex (2,5,8),false,(280091/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[0, 37, 337, 340, 343, 292],⟨areaIndex (2,4,7),true,(35867/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[1, 38, 338, 341, 345, 232, 12],⟨areaIndex (3,7,9),true,(121327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[9, 39, 329, 331, 49, 53, 16],⟨areaIndex (2,8,9),true,(33743/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[23, 34, 13, 332, 322, 321],⟨areaIndex (0,8,9),false,(755787/1000000)⟩⟩, .regular ⟨.polynomial 68,[44, 9, 341],⟨areaIndex (0,2,8),true,(475651/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[365, 39, 14],⟨areaIndex (0,3,4),true,(459213/1000000)⟩⟩, .regular ⟨.polynomial 41,[366, 11, 14],⟨areaIndex (0,3,8),true,(419241/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(419241/1000000)⟩, ⟨areaIndex (0,3,4),true,(459213/1000000)⟩, ⟨areaIndex (0,2,8),true,(475651/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(755787/1000000)⟩, ⟨areaIndex (2,8,9),true,(33743/200000)⟩, ⟨areaIndex (3,7,9),true,(121327/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(35867/250000)⟩, ⟨areaIndex (2,5,8),false,(280091/500000)⟩, ⟨areaIndex (1,2,8),false,(98813/200000)⟩,
   ⟨areaIndex (0,5,8),true,(56303/250000)⟩, ⟨areaIndex (0,1,7),true,(124483/1000000)⟩, ⟨areaIndex (4,7,9),true,(503/2500)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 0,[366, 9, 336],⟨areaIndex (0,4,5),true,(102803/250000)⟩⟩, .regular ⟨.polynomial 63,[42, 46, 12],⟨areaIndex (0,4,9),true,(292139/500000)⟩⟩,
   .regular ⟨.polynomial 42,[15, 360, 8],⟨areaIndex (1,2,4),true,(199707/500000)⟩⟩, .regular ⟨.polynomial 43,[16, 23, 347],⟨areaIndex (1,2,8),true,(374717/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[44, 24, 19],⟨areaIndex (1,3,8),true,(190911/500000)⟩⟩, .regular ⟨.polynomial 44,[363, 27, 16],⟨areaIndex (1,4,9),true,(121793/250000)⟩⟩,
   .regular ⟨.polynomial 45,[353, 27, 339],⟨areaIndex (2,5,9),true,(311617/1000000)⟩⟩, .regular ⟨.polynomial 74,[26, 346, 343],⟨areaIndex (3,4,5),true,(139669/500000)⟩⟩,
   .regular ⟨.polynomial 64,[344, 25, 46],⟨areaIndex (4,5,9),true,(202741/500000)⟩⟩, .regular ⟨.polynomial 46,[388, 3, 386, 371, 333],⟨areaIndex (0,1,9),true,(68251/500000)⟩⟩,
   .regular ⟨.polynomial 2,[389, 64, 381, 372, 334],⟨areaIndex (0,2,9),true,(136229/1000000)⟩⟩, .regular ⟨.polynomial 4,[37, 4, 362, 361, 35],⟨areaIndex (2,4,9),true,(165903/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(165903/1000000)⟩, ⟨areaIndex (0,2,9),true,(136229/1000000)⟩, ⟨areaIndex (0,1,9),true,(68251/500000)⟩,
   ⟨areaIndex (4,5,9),true,(202741/500000)⟩, ⟨areaIndex (3,4,5),true,(139669/500000)⟩, ⟨areaIndex (2,5,9),true,(311617/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(121793/250000)⟩, ⟨areaIndex (1,3,8),true,(190911/500000)⟩, ⟨areaIndex (1,2,8),true,(374717/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(199707/500000)⟩, ⟨areaIndex (0,4,9),true,(292139/500000)⟩, ⟨areaIndex (0,4,5),true,(102803/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 7,[384, 352, 13, 363, 285],⟨areaIndex (0,3,9),true,(7353/31250)⟩⟩, .regular ⟨.polynomial 9,[366, 353, 364, 5, 286],⟨areaIndex (3,5,9),true,(228643/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[15, 350, 380, 6, 341],⟨areaIndex (3,4,8),true,(4673/50000)⟩⟩, .regular ⟨.polynomial 13,[381, 6, 13, 351, 342],⟨areaIndex (4,8,9),true,(501/4000)⟩⟩,
   .regular ⟨.polynomial 47,[41, 352, 15, 47, 39],⟨areaIndex (0,5,8),true,(45189/200000)⟩⟩, .regular ⟨.polynomial 65,[379, 357, 11, 368, 295],⟨areaIndex (1,3,9),true,(88163/500000)⟩⟩,
   .regular ⟨.polynomial 15,[377, 385, 47, 396, 376, 53, 347],⟨areaIndex (1,5,7),true,(265937/1000000)⟩⟩, .regular ⟨.polynomial 18,[391, 377, 61, 396, 386, 16, 340],⟨areaIndex (0,2,7),true,(98893/500000)⟩⟩,
   .regular ⟨.polynomial 20,[55, 378, 59, 397, 387, 379, 341],⟨areaIndex (0,5,7),true,(302063/1000000)⟩⟩, .regular ⟨.polynomial 21,[388, 15, 26, 398, 8, 379, 342],⟨areaIndex (0,7,9),true,(190437/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[369, 322, 366, 381, 53, 380, 346],⟨areaIndex (5,7,8),true,(173793/1000000)⟩⟩, .regular ⟨.polynomial 66,[367, 17, 27, 381, 44, 323, 347],⟨areaIndex (7,8,9),true,(67569/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(67569/500000)⟩, ⟨areaIndex (5,7,8),true,(173793/1000000)⟩, ⟨areaIndex (0,7,9),true,(190437/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(302063/1000000)⟩, ⟨areaIndex (0,2,7),true,(98893/500000)⟩, ⟨areaIndex (1,5,7),true,(265937/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(88163/500000)⟩, ⟨areaIndex (0,5,8),true,(45189/200000)⟩, ⟨areaIndex (4,8,9),true,(501/4000)⟩,
   ⟨areaIndex (3,4,8),true,(4673/50000)⟩, ⟨areaIndex (3,5,9),true,(228643/1000000)⟩, ⟨areaIndex (0,3,9),true,(7353/31250)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 71,[19, 45, 42, 37, 6, 368, 343],⟨areaIndex (2,3,7),true,(137597/1000000)⟩⟩, .regular ⟨.polynomial 72,[402, 369, 383, 27, 35, 324, 33],⟨areaIndex (0,4,7),true,(194591/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[403, 31, 20, 393, 16, 42, 352],⟨areaIndex (1,3,7),true,(6231/50000)⟩⟩, .regular ⟨.polynomial 51,[53, 360, 367, 374, 378, 56, 305],⟨areaIndex (3,5,7),true,(2989/15625)⟩⟩,
   .regular ⟨.polynomial 52,[368, 59, 16, 367, 379, 364, 301],⟨areaIndex (5,8,9),true,(2938/15625)⟩⟩, .regular ⟨.polynomial 25,[9, 41, 373],⟨areaIndex (0,2,8),true,(477377/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[397, 4, 46],⟨areaIndex (0,3,4),true,(459757/1000000)⟩⟩, .regular ⟨.polynomial 55,[398, 10, 3],⟨areaIndex (0,3,5),true,(586359/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[398, 15, 368],⟨areaIndex (0,4,5),true,(82389/200000)⟩⟩, .regular ⟨.polynomial 57,[7, 11, 44],⟨areaIndex (0,4,9),true,(146557/250000)⟩⟩,
   .regular ⟨.polynomial 58,[7, 392, 50],⟨areaIndex (1,3,4),true,(194893/500000)⟩⟩, .regular ⟨.polynomial 31,[382, 379, 12],⟨areaIndex (2,5,8),true,(359793/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(359793/1000000)⟩, ⟨areaIndex (1,3,4),true,(194893/500000)⟩, ⟨areaIndex (0,4,9),true,(146557/250000)⟩,
   ⟨areaIndex (0,4,5),true,(82389/200000)⟩, ⟨areaIndex (0,3,5),true,(586359/1000000)⟩, ⟨areaIndex (0,3,4),true,(459757/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(477377/1000000)⟩, ⟨areaIndex (5,8,9),true,(2938/15625)⟩, ⟨areaIndex (3,5,7),true,(2989/15625)⟩,
   ⟨areaIndex (1,3,7),true,(6231/50000)⟩, ⟨areaIndex (0,4,7),true,(194591/1000000)⟩, ⟨areaIndex (2,3,7),true,(137597/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 73,[21, 375, 372],⟨areaIndex (3,4,5),true,(13973/50000)⟩⟩, .regular ⟨.polynomial 32,[373, 371, 14],⟨areaIndex (4,5,7),true,(359793/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[374, 22, 9],⟨areaIndex (4,5,9),true,(203141/500000)⟩⟩, .regular ⟨.polynomial 61,[32],⟨areaIndex (4,5,9),false,(688383/1000000)⟩⟩,
   .support 62 ⟨areaIndex (1,3,4), areaIndex (1,2,4), areaIndex (2,3,4), (1023/1000)⟩ [5, 364] ⟨areaIndex (2,3,4),true,(35513/200000)⟩, .regular ⟨.polynomial 36,[8],⟨areaIndex (0,2,5),true,(82389/200000)⟩⟩,
   .regular ⟨.polynomial 37,[5],⟨areaIndex (2,3,5),false,(36027/50000)⟩⟩, .regular ⟨.polynomial 38,[2],⟨areaIndex (2,4,5),false,(164487/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[373, 60, 18, 411, 34, 26, 38],⟨areaIndex (1,7,9),true,(195423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[373, 17, 24, 412, 34, 396, 38],⟨areaIndex (2,7,9),true,(125731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[373, 382, 29, 412, 56, 404, 27],⟨areaIndex (1,7,8),true,(29717/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[374, 383, 30, 413, 16, 10],⟨areaIndex (3,4,8),true,(18709/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(18709/200000)⟩, ⟨areaIndex (1,7,8),true,(29717/250000)⟩, ⟨areaIndex (2,7,9),true,(125731/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(195423/1000000)⟩, ⟨areaIndex (2,4,5),false,(164487/200000)⟩, ⟨areaIndex (2,3,5),false,(36027/50000)⟩,
   ⟨areaIndex (0,2,5),true,(82389/200000)⟩, ⟨areaIndex (2,3,4),true,(35513/200000)⟩, ⟨areaIndex (4,5,9),false,(688383/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(203141/500000)⟩, ⟨areaIndex (4,5,7),true,(359793/1000000)⟩, ⟨areaIndex (3,4,5),true,(13973/50000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[375, 384, 31, 414, 35, 388, 34],⟨areaIndex (3,8,9),true,(32043/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[376, 385, 32, 415, 15, 10],⟨areaIndex (4,8,9),true,(62799/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[375, 383, 28, 29, 19, 13, 390],⟨areaIndex (3,4,7),true,(172671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[376, 384, 29, 30, 51, 390, 2],⟨areaIndex (3,7,8),true,(3497/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,5, true⟩,[377, 385, 30, 31, 379, 12],⟨areaIndex (4,5,7),false,(558661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[56, 29, 31, 65, 432, 49, 415],⟨areaIndex (1,2,7),true,(10249/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[378, 60, 412, 0, 428, 24, 420],⟨areaIndex (0,7,8),true,(1871/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,9, true⟩,[63, 399, 8, 1, 49, 43, 5],⟨areaIndex (4,7,9),true,(40671/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[12, 18, 403, 62, 435, 433, 432],⟨areaIndex (0,1,7),true,(31133/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[13, 393, 21, 356, 15, 24],⟨areaIndex (0,5,8),true,(226797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, true⟩,[14, 394, 22, 357, 382, 381],⟨areaIndex (1,2,8),false,(98799/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[15, 395, 23, 358, 15],⟨areaIndex (2,5,8),false,(27963/50000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(27963/50000)⟩, ⟨areaIndex (1,2,8),false,(98799/200000)⟩, ⟨areaIndex (0,5,8),true,(226797/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(31133/250000)⟩, ⟨areaIndex (4,7,9),true,(40671/200000)⟩, ⟨areaIndex (0,7,8),true,(1871/10000)⟩,
   ⟨areaIndex (1,2,7),true,(10249/62500)⟩, ⟨areaIndex (4,5,7),false,(558661/1000000)⟩, ⟨areaIndex (3,7,8),true,(3497/25000)⟩,
   ⟨areaIndex (3,4,7),true,(172671/1000000)⟩, ⟨areaIndex (4,8,9),true,(62799/500000)⟩, ⟨areaIndex (3,8,9),true,(32043/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[0, 37, 404, 407, 410, 359],⟨areaIndex (2,4,7),true,(17963/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[1, 38, 405, 408, 412, 47, 12],⟨areaIndex (3,7,9),true,(24281/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[9, 39, 396, 398, 50, 55, 16],⟨areaIndex (2,8,9),true,(42293/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[23, 34, 13, 399, 389, 388],⟨areaIndex (0,8,9),false,(377871/500000)⟩⟩,
   .regular ⟨.polynomial 68,[44, 9, 408],⟨areaIndex (0,2,8),true,(238943/500000)⟩⟩, .regular ⟨.polynomial 39,[432, 39, 14],⟨areaIndex (0,3,4),true,(230131/500000)⟩⟩,
   .regular ⟨.polynomial 41,[433, 11, 14],⟨areaIndex (0,3,8),true,(20999/50000)⟩⟩, .regular ⟨.polynomial 0,[433, 9, 403],⟨areaIndex (0,4,5),true,(412797/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[42, 46, 12],⟨areaIndex (0,4,9),true,(588383/1000000)⟩⟩, .regular ⟨.polynomial 42,[15, 427, 8],⟨areaIndex (1,2,4),true,(25043/62500)⟩⟩,
   .regular ⟨.polynomial 43,[16, 23, 414],⟨areaIndex (1,2,8),true,(93963/250000)⟩⟩, .regular ⟨.polynomial 69,[44, 24, 19],⟨areaIndex (1,3,8),true,(47921/125000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(47921/125000)⟩, ⟨areaIndex (1,2,8),true,(93963/250000)⟩, ⟨areaIndex (1,2,4),true,(25043/62500)⟩,
   ⟨areaIndex (0,4,9),true,(588383/1000000)⟩, ⟨areaIndex (0,4,5),true,(412797/1000000)⟩, ⟨areaIndex (0,3,8),true,(20999/50000)⟩,
   ⟨areaIndex (0,3,4),true,(230131/500000)⟩, ⟨areaIndex (0,2,8),true,(238943/500000)⟩, ⟨areaIndex (0,8,9),false,(377871/500000)⟩,
   ⟨areaIndex (2,8,9),true,(42293/250000)⟩, ⟨areaIndex (3,7,9),true,(24281/200000)⟩, ⟨areaIndex (2,4,7),true,(17963/125000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 44,[430, 27, 16],⟨areaIndex (1,4,9),true,(245889/500000)⟩⟩, .regular ⟨.polynomial 45,[420, 27, 406],⟨areaIndex (2,5,9),true,(311731/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[26, 413, 410],⟨areaIndex (3,4,5),true,(55909/200000)⟩⟩, .regular ⟨.polynomial 64,[411, 25, 46],⟨areaIndex (4,5,9),true,(40663/100000)⟩⟩,
   .regular ⟨.polynomial 46,[455, 3, 453, 438, 400],⟨areaIndex (0,1,9),true,(137271/1000000)⟩⟩, .regular ⟨.polynomial 2,[456, 65, 448, 439, 401],⟨areaIndex (0,2,9),true,(68181/500000)⟩⟩,
   .regular ⟨.polynomial 4,[37, 4, 429, 428, 35],⟨areaIndex (2,4,9),true,(33279/200000)⟩⟩, .regular ⟨.polynomial 7,[451, 419, 13, 430, 352],⟨areaIndex (0,3,9),true,(47123/200000)⟩⟩,
   .regular ⟨.polynomial 9,[433, 420, 431, 5, 353],⟨areaIndex (3,5,9),true,(114353/500000)⟩⟩, .regular ⟨.polynomial 70,[15, 417, 447, 6, 408],⟨areaIndex (3,4,8),true,(93619/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[448, 6, 13, 418, 409],⟨areaIndex (4,8,9),true,(25183/200000)⟩⟩, .regular ⟨.polynomial 47,[41, 419, 15, 47, 39],⟨areaIndex (0,5,8),true,(227169/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(227169/1000000)⟩, ⟨areaIndex (4,8,9),true,(25183/200000)⟩, ⟨areaIndex (3,4,8),true,(93619/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(114353/500000)⟩, ⟨areaIndex (0,3,9),true,(47123/200000)⟩, ⟨areaIndex (2,4,9),true,(33279/200000)⟩,
   ⟨areaIndex (0,2,9),true,(68181/500000)⟩, ⟨areaIndex (0,1,9),true,(137271/1000000)⟩, ⟨areaIndex (4,5,9),true,(40663/100000)⟩,
   ⟨areaIndex (3,4,5),true,(55909/200000)⟩, ⟨areaIndex (2,5,9),true,(311731/1000000)⟩, ⟨areaIndex (1,4,9),true,(245889/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 65,[446, 424, 11, 435, 362],⟨areaIndex (1,3,9),true,(88863/500000)⟩⟩, .regular ⟨.polynomial 15,[444, 452, 47, 463, 443, 53, 414],⟨areaIndex (1,5,7),true,(66553/250000)⟩⟩,
   .regular ⟨.polynomial 18,[458, 444, 61, 463, 453, 16, 407],⟨areaIndex (0,2,7),true,(99429/500000)⟩⟩, .regular ⟨.polynomial 20,[55, 445, 59, 464, 454, 446, 408],⟨areaIndex (0,5,7),true,(302689/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[455, 15, 26, 465, 8, 446, 409],⟨areaIndex (0,7,9),true,(2989/15625)⟩⟩, .regular ⟨.polynomial 22,[436, 389, 433, 448, 53, 447, 413],⟨areaIndex (5,7,8),true,(86897/500000)⟩⟩,
   .regular ⟨.polynomial 66,[434, 17, 27, 448, 44, 390, 414],⟨areaIndex (7,8,9),true,(136007/1000000)⟩⟩, .regular ⟨.polynomial 71,[19, 45, 42, 37, 6, 435, 410],⟨areaIndex (2,3,7),true,(138429/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[469, 436, 450, 27, 35, 391, 33],⟨areaIndex (0,4,7),true,(195057/1000000)⟩⟩, .regular ⟨.polynomial 67,[470, 31, 20, 460, 16, 42, 419],⟨areaIndex (1,3,7),true,(125371/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[53, 427, 434, 441, 445, 56, 372],⟨areaIndex (3,5,7),true,(191579/1000000)⟩⟩, .regular ⟨.polynomial 52,[435, 59, 16, 434, 446, 431, 368],⟨areaIndex (5,8,9),true,(23523/125000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(23523/125000)⟩, ⟨areaIndex (3,5,7),true,(191579/1000000)⟩, ⟨areaIndex (1,3,7),true,(125371/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(195057/1000000)⟩, ⟨areaIndex (2,3,7),true,(138429/1000000)⟩, ⟨areaIndex (7,8,9),true,(136007/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(86897/500000)⟩, ⟨areaIndex (0,7,9),true,(2989/15625)⟩, ⟨areaIndex (0,5,7),true,(302689/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(99429/500000)⟩, ⟨areaIndex (1,5,7),true,(66553/250000)⟩, ⟨areaIndex (1,3,9),true,(88863/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 25,[9, 41, 440],⟨areaIndex (0,2,8),true,(239479/500000)⟩⟩, .regular ⟨.polynomial 26,[464, 4, 46],⟨areaIndex (0,3,4),true,(57591/125000)⟩⟩,
   .regular ⟨.polynomial 55,[465, 10, 3],⟨areaIndex (0,3,5),true,(146817/250000)⟩⟩, .regular ⟨.polynomial 56,[465, 15, 435],⟨areaIndex (0,4,5),true,(413169/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[7, 11, 44],⟨areaIndex (0,4,9),true,(147427/250000)⟩⟩, .regular ⟨.polynomial 58,[7, 459, 50],⟨areaIndex (1,3,4),true,(195521/500000)⟩⟩,
   .regular ⟨.polynomial 31,[449, 446, 12],⟨areaIndex (2,5,8),true,(179897/500000)⟩⟩, .regular ⟨.polynomial 73,[21, 442, 439],⟨areaIndex (3,4,5),true,(279619/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[440, 438, 14],⟨areaIndex (4,5,7),true,(179897/500000)⟩⟩, .regular ⟨.polynomial 60,[441, 22, 9],⟨areaIndex (4,5,9),true,(407099/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[32],⟨areaIndex (4,5,9),false,(688269/1000000)⟩⟩, .support 62 ⟨areaIndex (1,3,4), areaIndex (1,2,4), areaIndex (2,3,4), (1023/1000)⟩ [5, 431] ⟨areaIndex (2,3,4),true,(178137/1000000)⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(178137/1000000)⟩, ⟨areaIndex (4,5,9),false,(688269/1000000)⟩, ⟨areaIndex (4,5,9),true,(407099/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(179897/500000)⟩, ⟨areaIndex (3,4,5),true,(279619/1000000)⟩, ⟨areaIndex (2,5,8),true,(179897/500000)⟩,
   ⟨areaIndex (1,3,4),true,(195521/500000)⟩, ⟨areaIndex (0,4,9),true,(147427/250000)⟩, ⟨areaIndex (0,4,5),true,(413169/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(146817/250000)⟩, ⟨areaIndex (0,3,4),true,(57591/125000)⟩, ⟨areaIndex (0,2,8),true,(239479/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 36,[8],⟨areaIndex (0,2,5),true,(413169/1000000)⟩⟩, .regular ⟨.polynomial 37,[5],⟨areaIndex (2,3,5),false,(720381/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[2],⟨areaIndex (2,4,5),false,(821863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[440, 60, 18, 478, 34, 26, 38],⟨areaIndex (1,7,9),true,(196919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[440, 17, 24, 479, 34, 463, 38],⟨areaIndex (2,7,9),true,(62893/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[440, 449, 29, 479, 56, 471, 27],⟨areaIndex (1,7,8),true,(118909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[441, 450, 30, 480, 16, 10],⟨areaIndex (3,4,8),true,(11711/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[442, 451, 31, 481, 35, 455, 34],⟨areaIndex (3,8,9),true,(6411/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[443, 452, 32, 482, 15, 10],⟨areaIndex (4,8,9),true,(63071/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[442, 450, 28, 29, 19, 13, 457],⟨areaIndex (3,4,7),true,(2703/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[443, 451, 29, 30, 51, 457, 2],⟨areaIndex (3,7,8),true,(7/50)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,5, true⟩,[444, 452, 30, 31, 446, 12],⟨areaIndex (4,5,7),false,(278933/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(278933/500000)⟩, ⟨areaIndex (3,7,8),true,(7/50)⟩, ⟨areaIndex (3,4,7),true,(2703/15625)⟩,
   ⟨areaIndex (4,8,9),true,(63071/500000)⟩, ⟨areaIndex (3,8,9),true,(6411/50000)⟩, ⟨areaIndex (3,4,8),true,(11711/125000)⟩,
   ⟨areaIndex (1,7,8),true,(118909/1000000)⟩, ⟨areaIndex (2,7,9),true,(62893/500000)⟩, ⟨areaIndex (1,7,9),true,(196919/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(821863/1000000)⟩, ⟨areaIndex (2,3,5),false,(720381/1000000)⟩, ⟨areaIndex (0,2,5),true,(413169/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[56, 29, 31, 65, 499, 49, 482],⟨areaIndex (1,2,7),true,(41149/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[445, 60, 479, 0, 495, 24, 487],⟨areaIndex (0,7,8),true,(187413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,9, true⟩,[63, 466, 8, 1, 49, 43, 5],⟨areaIndex (4,7,9),true,(102333/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[12, 18, 470, 62, 502, 500, 499],⟨areaIndex (0,1,7),true,(62281/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[13, 460, 21, 423, 15, 24],⟨areaIndex (0,5,8),true,(227629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, true⟩,[14, 461, 22, 424, 449, 448],⟨areaIndex (1,2,8),false,(493951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[15, 462, 23, 425, 15],⟨areaIndex (2,5,8),false,(17459/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[0, 37, 471, 474, 477, 426],⟨areaIndex (2,4,7),true,(143851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[1, 38, 472, 475, 479, 47, 12],⟨areaIndex (3,7,9),true,(30363/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[9, 39, 463, 465, 50, 55, 16],⟨areaIndex (2,8,9),true,(33887/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[23, 34, 13, 466, 456, 455],⟨areaIndex (0,8,9),false,(377861/500000)⟩⟩, .regular ⟨.polynomial 68,[44, 9, 475],⟨areaIndex (0,2,8),true,(479271/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(479271/1000000)⟩, ⟨areaIndex (0,8,9),false,(377861/500000)⟩, ⟨areaIndex (2,8,9),true,(33887/200000)⟩,
   ⟨areaIndex (3,7,9),true,(30363/250000)⟩, ⟨areaIndex (2,4,7),true,(143851/1000000)⟩, ⟨areaIndex (2,5,8),false,(17459/31250)⟩,
   ⟨areaIndex (1,2,8),false,(493951/1000000)⟩, ⟨areaIndex (0,5,8),true,(227629/1000000)⟩, ⟨areaIndex (0,1,7),true,(62281/500000)⟩,
   ⟨areaIndex (4,7,9),true,(102333/500000)⟩, ⟨areaIndex (0,7,8),true,(187413/1000000)⟩, ⟨areaIndex (1,2,7),true,(41149/250000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 39,[499, 39, 14],⟨areaIndex (0,3,4),true,(461049/1000000)⟩⟩, .regular ⟨.polynomial 41,[500, 11, 14],⟨areaIndex (0,3,8),true,(420413/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[500, 9, 470],⟨areaIndex (0,4,5),true,(413629/1000000)⟩⟩, .regular ⟨.polynomial 63,[42, 46, 12],⟨areaIndex (0,4,9),true,(591019/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[15, 494, 8],⟨areaIndex (1,2,4),true,(401447/1000000)⟩⟩, .regular ⟨.polynomial 43,[16, 23, 481],⟨areaIndex (1,2,8),true,(75301/200000)⟩⟩,
   .regular ⟨.polynomial 69,[44, 24, 19],⟨areaIndex (1,3,8),true,(9607/25000)⟩⟩, .regular ⟨.polynomial 44,[497, 27, 16],⟨areaIndex (1,4,9),true,(98917/200000)⟩⟩,
   .regular ⟨.polynomial 45,[487, 27, 473],⟨areaIndex (2,5,9),true,(155893/500000)⟩⟩, .regular ⟨.polynomial 74,[26, 480, 477],⟨areaIndex (3,4,5),true,(34961/125000)⟩⟩,
   .regular ⟨.polynomial 64,[478, 25, 46],⟨areaIndex (4,5,9),true,(203663/500000)⟩⟩, .regular ⟨.polynomial 46,[522, 3, 520, 505, 467],⟨areaIndex (0,1,9),true,(6887/50000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(6887/50000)⟩, ⟨areaIndex (4,5,9),true,(203663/500000)⟩, ⟨areaIndex (3,4,5),true,(34961/125000)⟩,
   ⟨areaIndex (2,5,9),true,(155893/500000)⟩, ⟨areaIndex (1,4,9),true,(98917/200000)⟩, ⟨areaIndex (1,3,8),true,(9607/25000)⟩,
   ⟨areaIndex (1,2,8),true,(75301/200000)⟩, ⟨areaIndex (1,2,4),true,(401447/1000000)⟩, ⟨areaIndex (0,4,9),true,(591019/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(413629/1000000)⟩, ⟨areaIndex (0,3,8),true,(420413/1000000)⟩, ⟨areaIndex (0,3,4),true,(461049/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 2,[523, 65, 515, 506, 468],⟨areaIndex (0,2,9),true,(34111/250000)⟩⟩, .regular ⟨.polynomial 4,[37, 4, 496, 495, 35],⟨areaIndex (2,4,9),true,(166693/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[518, 486, 13, 497, 419],⟨areaIndex (0,3,9),true,(117927/500000)⟩⟩, .regular ⟨.polynomial 9,[500, 487, 498, 5, 420],⟨areaIndex (3,5,9),true,(183/800)⟩⟩,
   .regular ⟨.polynomial 70,[15, 484, 514, 6, 475],⟨areaIndex (3,4,8),true,(93737/1000000)⟩⟩, .regular ⟨.polynomial 13,[515, 6, 13, 485, 476],⟨areaIndex (4,8,9),true,(1974/15625)⟩⟩,
   .regular ⟨.polynomial 47,[41, 486, 15, 47, 39],⟨areaIndex (0,5,8),true,(227831/1000000)⟩⟩, .regular ⟨.polynomial 65,[513, 491, 11, 502, 429],⟨areaIndex (1,3,9),true,(178579/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[511, 519, 47, 530, 510, 53, 481],⟨areaIndex (1,5,7),true,(53267/200000)⟩⟩, .regular ⟨.polynomial 18,[525, 511, 61, 530, 520, 16, 474],⟨areaIndex (0,2,7),true,(199471/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[55, 512, 59, 531, 521, 513, 475],⟨areaIndex (0,5,7),true,(60601/200000)⟩⟩, .regular ⟨.polynomial 21,[522, 15, 26, 532, 8, 513, 476],⟨areaIndex (0,7,9),true,(191827/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(191827/1000000)⟩, ⟨areaIndex (0,5,7),true,(60601/200000)⟩, ⟨areaIndex (0,2,7),true,(199471/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(53267/200000)⟩, ⟨areaIndex (1,3,9),true,(178579/1000000)⟩, ⟨areaIndex (0,5,8),true,(227831/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(1974/15625)⟩, ⟨areaIndex (3,4,8),true,(93737/1000000)⟩, ⟨areaIndex (3,5,9),true,(183/800)⟩,
   ⟨areaIndex (0,3,9),true,(117927/500000)⟩, ⟨areaIndex (2,4,9),true,(166693/1000000)⟩, ⟨areaIndex (0,2,9),true,(34111/250000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 22,[503, 456, 500, 515, 53, 514, 480],⟨areaIndex (5,7,8),true,(34759/200000)⟩⟩, .regular ⟨.polynomial 66,[501, 17, 27, 515, 44, 457, 481],⟨areaIndex (7,8,9),true,(136531/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[19, 45, 42, 37, 6, 502, 477],⟨areaIndex (2,3,7),true,(27783/200000)⟩⟩, .regular ⟨.polynomial 72,[536, 503, 517, 27, 35, 458, 33],⟨areaIndex (0,4,7),true,(39069/200000)⟩⟩,
   .regular ⟨.polynomial 67,[537, 31, 20, 527, 16, 42, 486],⟨areaIndex (1,3,7),true,(125831/1000000)⟩⟩, .regular ⟨.polynomial 51,[53, 494, 501, 508, 512, 56, 439],⟨areaIndex (3,5,7),true,(191753/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[502, 59, 16, 501, 513, 498, 435],⟨areaIndex (5,8,9),true,(7531/40000)⟩⟩, .regular ⟨.polynomial 25,[9, 41, 507],⟨areaIndex (0,2,8),true,(119971/250000)⟩⟩,
   .regular ⟨.polynomial 26,[531, 4, 46],⟨areaIndex (0,3,4),true,(461337/1000000)⟩⟩, .regular ⟨.polynomial 55,[532, 10, 3],⟨areaIndex (0,3,5),true,(293879/500000)⟩⟩,
   .regular ⟨.polynomial 56,[532, 15, 502],⟨areaIndex (0,4,5),true,(413831/1000000)⟩⟩, .regular ⟨.polynomial 57,[7, 11, 44],⟨areaIndex (0,4,9),true,(295919/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(295919/500000)⟩, ⟨areaIndex (0,4,5),true,(413831/1000000)⟩, ⟨areaIndex (0,3,5),true,(293879/500000)⟩,
   ⟨areaIndex (0,3,4),true,(461337/1000000)⟩, ⟨areaIndex (0,2,8),true,(119971/250000)⟩, ⟨areaIndex (5,8,9),true,(7531/40000)⟩,
   ⟨areaIndex (3,5,7),true,(191753/1000000)⟩, ⟨areaIndex (1,3,7),true,(125831/1000000)⟩, ⟨areaIndex (0,4,7),true,(39069/200000)⟩,
   ⟨areaIndex (2,3,7),true,(27783/200000)⟩, ⟨areaIndex (7,8,9),true,(136531/1000000)⟩, ⟨areaIndex (5,7,8),true,(34759/200000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 58,[7, 526, 50],⟨areaIndex (1,3,4),true,(391823/1000000)⟩⟩, .regular ⟨.polynomial 31,[516, 513, 12],⟨areaIndex (2,5,8),true,(71959/200000)⟩⟩,
   .regular ⟨.polynomial 73,[21, 509, 506],⟨areaIndex (3,4,5),true,(279737/1000000)⟩⟩, .regular ⟨.polynomial 32,[507, 505, 14],⟨areaIndex (4,5,7),true,(71959/200000)⟩⟩,
   .regular ⟨.polynomial 60,[508, 22, 9],⟨areaIndex (4,5,9),true,(407611/1000000)⟩⟩, .regular ⟨.polynomial 61,[32],⟨areaIndex (4,5,9),false,(344107/500000)⟩⟩,
   .support 62 ⟨areaIndex (1,3,4), areaIndex (1,2,4), areaIndex (2,3,4), (1023/1000)⟩ [5, 498] ⟨areaIndex (2,3,4),true,(178493/1000000)⟩, .regular ⟨.polynomial 36,[8],⟨areaIndex (0,2,5),true,(413831/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[5],⟨areaIndex (2,3,5),false,(720263/1000000)⟩⟩, .regular ⟨.polynomial 38,[2],⟨areaIndex (2,4,5),false,(821507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[507, 60, 18, 545, 34, 26, 38],⟨areaIndex (1,7,9),true,(24729/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[507, 17, 24, 546, 34, 530, 38],⟨areaIndex (2,7,9),true,(125819/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(125819/1000000)⟩, ⟨areaIndex (1,7,9),true,(24729/125000)⟩, ⟨areaIndex (2,4,5),false,(821507/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(720263/1000000)⟩, ⟨areaIndex (0,2,5),true,(413831/1000000)⟩, ⟨areaIndex (2,3,4),true,(178493/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(344107/500000)⟩, ⟨areaIndex (4,5,9),true,(407611/1000000)⟩, ⟨areaIndex (4,5,7),true,(71959/200000)⟩,
   ⟨areaIndex (3,4,5),true,(279737/1000000)⟩, ⟨areaIndex (2,5,8),true,(71959/200000)⟩, ⟨areaIndex (1,3,4),true,(391823/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[507, 516, 29, 546, 56, 538, 27],⟨areaIndex (1,7,8),true,(7433/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[508, 517, 30, 547, 16, 10],⟨areaIndex (3,4,8),true,(4689/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[509, 518, 31, 548, 35, 522, 34],⟨areaIndex (3,8,9),true,(2004/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[510, 519, 32, 549, 15, 10],⟨areaIndex (4,8,9),true,(31619/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[509, 517, 28, 29, 19, 13, 524],⟨areaIndex (3,4,7),true,(43299/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[510, 518, 29, 30, 51, 524, 2],⟨areaIndex (3,7,8),true,(17509/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,5, true⟩,[511, 519, 30, 31, 513, 12],⟨areaIndex (4,5,7),false,(557383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[56, 29, 31, 65, 566, 49, 549],⟨areaIndex (1,2,7),true,(82481/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[512, 60, 546, 0, 562, 24, 554],⟨areaIndex (0,7,8),true,(93799/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,9, true⟩,[63, 533, 8, 1, 49, 43, 5],⟨areaIndex (4,7,9),true,(41093/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[12, 18, 537, 62, 569, 567, 566],⟨areaIndex (0,1,7),true,(6229/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[13, 527, 21, 490, 15, 24],⟨areaIndex (0,5,8),true,(228093/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(228093/1000000)⟩, ⟨areaIndex (0,1,7),true,(6229/50000)⟩, ⟨areaIndex (4,7,9),true,(41093/200000)⟩,
   ⟨areaIndex (0,7,8),true,(93799/500000)⟩, ⟨areaIndex (1,2,7),true,(82481/500000)⟩, ⟨areaIndex (4,5,7),false,(557383/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(17509/125000)⟩, ⟨areaIndex (3,4,7),true,(43299/250000)⟩, ⟨areaIndex (4,8,9),true,(31619/250000)⟩,
   ⟨areaIndex (3,8,9),true,(2004/15625)⟩, ⟨areaIndex (3,4,8),true,(4689/50000)⟩, ⟨areaIndex (1,7,8),true,(7433/62500)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,1,2, true⟩,[14, 528, 22, 491, 516, 515],⟨areaIndex (1,2,8),false,(123481/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[15, 529, 23, 492, 15],⟨areaIndex (2,5,8),false,(139583/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[0, 37, 538, 541, 544, 493],⟨areaIndex (2,4,7),true,(143943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[1, 38, 539, 542, 546, 47, 12],⟨areaIndex (3,7,9),true,(30371/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[9, 39, 530, 532, 50, 55, 16],⟨areaIndex (2,8,9),true,(21199/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[23, 34, 13, 533, 523, 522],⟨areaIndex (0,8,9),false,(755713/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[44, 9, 542],⟨areaIndex (0,2,8),true,(480069/1000000)⟩⟩, .regular ⟨.polynomial 39,[566, 39, 14],⟨areaIndex (0,3,4),true,(461541/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[567, 11, 14],⟨areaIndex (0,3,8),true,(42067/100000)⟩⟩, .regular ⟨.polynomial 0,[567, 9, 537],⟨areaIndex (0,4,5),true,(414093/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[42, 46, 12],⟨areaIndex (0,4,9),true,(592637/1000000)⟩⟩, .regular ⟨.polynomial 42,[15, 561, 8],⟨areaIndex (1,2,4),true,(80381/200000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(80381/200000)⟩, ⟨areaIndex (0,4,9),true,(592637/1000000)⟩, ⟨areaIndex (0,4,5),true,(414093/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(42067/100000)⟩, ⟨areaIndex (0,3,4),true,(461541/1000000)⟩, ⟨areaIndex (0,2,8),true,(480069/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(755713/1000000)⟩, ⟨areaIndex (2,8,9),true,(21199/125000)⟩, ⟨areaIndex (3,7,9),true,(30371/250000)⟩,
   ⟨areaIndex (2,4,7),true,(143943/1000000)⟩, ⟨areaIndex (2,5,8),false,(139583/250000)⟩, ⟨areaIndex (1,2,8),false,(123481/250000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 43,[16, 23, 548],⟨areaIndex (1,2,8),true,(37689/100000)⟩⟩, .regular ⟨.polynomial 44,[563, 26, 15],⟨areaIndex (1,4,9),true,(496297/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[553, 26, 539],⟨areaIndex (2,5,9),true,(311819/1000000)⟩⟩, .regular ⟨.polynomial 74,[25, 546, 543],⟨areaIndex (3,4,5),true,(13989/50000)⟩⟩,
   .regular ⟨.polynomial 64,[544, 24, 45],⟨areaIndex (4,5,9),true,(407751/1000000)⟩⟩, .regular ⟨.polynomial 46,[588, 3, 586, 571, 533],⟨areaIndex (0,1,9),true,(5521/40000)⟩⟩,
   .regular ⟨.polynomial 4,[35, 3, 561, 560, 33],⟨areaIndex (2,4,9),true,(83441/500000)⟩⟩, .regular ⟨.polynomial 7,[583, 551, 11, 562, 484],⟨areaIndex (0,3,9),true,(59001/250000)⟩⟩,
   .regular ⟨.polynomial 9,[565, 552, 563, 4, 485],⟨areaIndex (3,5,9),true,(114389/500000)⟩⟩, .regular ⟨.polynomial 70,[13, 549, 579, 5, 540],⟨areaIndex (3,4,8),true,(93811/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[580, 5, 11, 550, 541],⟨areaIndex (4,8,9),true,(25319/200000)⟩⟩, .regular ⟨.polynomial 47,[39, 551, 13, 45, 37],⟨areaIndex (0,5,8),true,(14263/62500)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(14263/62500)⟩, ⟨areaIndex (4,8,9),true,(25319/200000)⟩, ⟨areaIndex (3,4,8),true,(93811/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(114389/500000)⟩, ⟨areaIndex (0,3,9),true,(59001/250000)⟩, ⟨areaIndex (2,4,9),true,(83441/500000)⟩,
   ⟨areaIndex (0,1,9),true,(5521/40000)⟩, ⟨areaIndex (4,5,9),true,(407751/1000000)⟩, ⟨areaIndex (3,4,5),true,(13989/50000)⟩,
   ⟨areaIndex (2,5,9),true,(311819/1000000)⟩, ⟨areaIndex (1,4,9),true,(496297/1000000)⟩, ⟨areaIndex (1,2,8),true,(37689/100000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 65,[578, 556, 10, 567, 494],⟨areaIndex (1,3,9),true,(1791/10000)⟩⟩, .regular ⟨.polynomial 15,[576, 584, 45, 595, 575, 51, 546],⟨areaIndex (1,5,7),true,(133201/500000)⟩⟩,
   .regular ⟨.polynomial 18,[590, 576, 59, 595, 585, 14, 539],⟨areaIndex (0,2,7),true,(24979/125000)⟩⟩, .regular ⟨.polynomial 20,[53, 577, 57, 596, 586, 578, 540],⟨areaIndex (0,5,7),true,(75797/250000)⟩⟩,
   .regular ⟨.polynomial 21,[587, 14, 24, 597, 8, 578, 541],⟨areaIndex (0,7,9),true,(192153/1000000)⟩⟩, .regular ⟨.polynomial 66,[565, 15, 24, 579, 41, 521, 545],⟨areaIndex (7,8,9),true,(136849/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[599, 566, 580, 23, 31, 521, 29],⟨areaIndex (0,4,7),true,(24439/125000)⟩⟩, .regular ⟨.polynomial 67,[600, 27, 17, 590, 13, 38, 549],⟨areaIndex (1,3,7),true,(63057/500000)⟩⟩,
   .regular ⟨.polynomial 51,[49, 557, 564, 571, 575, 52, 502],⟨areaIndex (3,5,7),true,(95931/500000)⟩⟩, .regular ⟨.polynomial 52,[565, 55, 14, 564, 576, 561, 498],⟨areaIndex (5,8,9),true,(188333/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 37, 570],⟨areaIndex (0,2,8),true,(48043/100000)⟩⟩, .regular ⟨.polynomial 26,[594, 4, 42],⟨areaIndex (0,3,4),true,(115427/250000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(115427/250000)⟩, ⟨areaIndex (0,2,8),true,(48043/100000)⟩, ⟨areaIndex (5,8,9),true,(188333/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(95931/500000)⟩, ⟨areaIndex (1,3,7),true,(63057/500000)⟩, ⟨areaIndex (0,4,7),true,(24439/125000)⟩,
   ⟨areaIndex (7,8,9),true,(136849/1000000)⟩, ⟨areaIndex (0,7,9),true,(192153/1000000)⟩, ⟨areaIndex (0,5,7),true,(75797/250000)⟩,
   ⟨areaIndex (0,2,7),true,(24979/125000)⟩, ⟨areaIndex (1,5,7),true,(133201/500000)⟩, ⟨areaIndex (1,3,9),true,(1791/10000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 55,[595, 8, 3],⟨areaIndex (0,3,5),true,(11761/20000)⟩⟩, .regular ⟨.polynomial 56,[595, 13, 565],⟨areaIndex (0,4,5),true,(6472/15625)⟩⟩,
   .regular ⟨.polynomial 57,[7, 9, 40],⟨areaIndex (0,4,9),true,(59313/100000)⟩⟩, .regular ⟨.polynomial 58,[7, 589, 46],⟨areaIndex (1,3,4),true,(39231/100000)⟩⟩,
   .regular ⟨.polynomial 73,[18, 571, 568],⟨areaIndex (3,4,5),true,(279811/1000000)⟩⟩, .regular ⟨.polynomial 60,[569, 18, 7],⟨areaIndex (4,5,9),true,(50991/125000)⟩⟩,
   .support 62 ⟨areaIndex (1,3,4), areaIndex (1,2,4), areaIndex (2,3,4), (1023/1000)⟩ [2, 558] ⟨areaIndex (2,3,4),true,(35743/200000)⟩, .regular ⟨.polynomial 36,[5],⟨areaIndex (0,2,5),true,(6472/15625)⟩⟩,
   .regular ⟨.polynomial 38,[1],⟨areaIndex (2,4,5),false,(164257/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[566, 52, 14, 604, 27, 20, 31],⟨areaIndex (1,7,9),true,(49597/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[565, 574, 22, 604, 47, 596, 20],⟨areaIndex (1,7,8),true,(118939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[566, 575, 23, 605, 11, 6],⟨areaIndex (3,4,8),true,(23459/250000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(23459/250000)⟩, ⟨areaIndex (1,7,8),true,(118939/1000000)⟩, ⟨areaIndex (1,7,9),true,(49597/250000)⟩,
   ⟨areaIndex (2,4,5),false,(164257/200000)⟩, ⟨areaIndex (0,2,5),true,(6472/15625)⟩, ⟨areaIndex (2,3,4),true,(35743/200000)⟩,
   ⟨areaIndex (4,5,9),true,(50991/125000)⟩, ⟨areaIndex (3,4,5),true,(279811/1000000)⟩, ⟨areaIndex (1,3,4),true,(39231/100000)⟩,
   ⟨areaIndex (0,4,9),true,(59313/100000)⟩, ⟨areaIndex (0,4,5),true,(6472/15625)⟩, ⟨areaIndex (0,3,5),true,(11761/20000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[567, 576, 24, 606, 28, 580, 27],⟨areaIndex (3,8,9),true,(64139/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[568, 577, 25, 607, 10, 7],⟨areaIndex (4,8,9),true,(3167/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[567, 575, 21, 22, 14, 9, 582],⟨areaIndex (3,4,7),true,(86661/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[568, 576, 22, 23, 42, 582, 2],⟨areaIndex (3,7,8),true,(70057/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[46, 22, 23, 55, 623, 39, 606],⟨areaIndex (1,2,7),true,(165183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[569, 50, 603, 0, 619, 18, 611],⟨areaIndex (0,7,8),true,(187709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,9, true⟩,[53, 590, 7, 1, 40, 35, 4],⟨areaIndex (4,7,9),true,(41191/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[10, 75, 594, 52, 626, 624, 623],⟨areaIndex (0,1,7),true,(7787/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[11, 584, 78, 547, 12, 18],⟨areaIndex (0,5,8),true,(228363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[12, 585, 79, 548, 12],⟨areaIndex (2,5,8),false,(55811/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[0, 93, 594, 597, 600, 549],⟨areaIndex (2,4,7),true,(18/125)⟩⟩, .regular ⟨.polynomial 39,[618, 28, 8],⟨areaIndex (0,3,4),true,(230917/500000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(230917/500000)⟩, ⟨areaIndex (2,4,7),true,(18/125)⟩, ⟨areaIndex (2,5,8),false,(55811/100000)⟩,
   ⟨areaIndex (0,5,8),true,(228363/1000000)⟩, ⟨areaIndex (0,1,7),true,(7787/62500)⟩, ⟨areaIndex (4,7,9),true,(41191/200000)⟩,
   ⟨areaIndex (0,7,8),true,(187709/1000000)⟩, ⟨areaIndex (1,2,7),true,(165183/1000000)⟩, ⟨areaIndex (3,7,8),true,(70057/500000)⟩,
   ⟨areaIndex (3,4,7),true,(86661/500000)⟩, ⟨areaIndex (4,8,9),true,(3167/25000)⟩, ⟨areaIndex (3,8,9),true,(64139/500000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 41,[619, 6, 8],⟨areaIndex (0,3,8),true,(420823/1000000)⟩⟩, .regular ⟨.polynomial 0,[619, 4, 589],⟨areaIndex (0,4,5),true,(414363/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 612, 3],⟨areaIndex (1,2,4),true,(402183/1000000)⟩⟩, .regular ⟨.polynomial 43,[10, 16, 599],⟨areaIndex (1,2,8),true,(188561/500000)⟩⟩,
   .regular ⟨.polynomial 44,[614, 18, 9],⟨areaIndex (1,4,9),true,(497343/1000000)⟩⟩, .regular ⟨.polynomial 74,[17, 596, 593],⟨areaIndex (3,4,5),true,(69959/250000)⟩⟩,
   .regular ⟨.polynomial 70,[6, 594, 624, 0, 585],⟨areaIndex (3,4,8),true,(18771/200000)⟩⟩, .regular ⟨.polynomial 47,[23, 595, 5, 89, 22],⟨areaIndex (0,5,8),true,(228431/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[622, 600, 3, 611, 538],⟨areaIndex (1,3,9),true,(179417/1000000)⟩⟩, .regular ⟨.polynomial 15,[620, 628, 89, 639, 619, 32, 590],⟨areaIndex (1,5,7),true,(133221/500000)⟩⟩,
   .regular ⟨.polynomial 73,[3, 601, 598],⟨areaIndex (3,4,5),true,(55971/200000)⟩⟩, .regular ⟨.polynomial 37,[0],⟨areaIndex (2,3,5),false,(144029/200000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(144029/200000)⟩, ⟨areaIndex (3,4,5),true,(55971/200000)⟩, ⟨areaIndex (1,5,7),true,(133221/500000)⟩,
   ⟨areaIndex (1,3,9),true,(179417/1000000)⟩, ⟨areaIndex (0,5,8),true,(228431/1000000)⟩, ⟨areaIndex (3,4,8),true,(18771/200000)⟩,
   ⟨areaIndex (3,4,5),true,(69959/250000)⟩, ⟨areaIndex (1,4,9),true,(497343/1000000)⟩, ⟨areaIndex (1,2,8),true,(188561/500000)⟩,
   ⟨areaIndex (1,2,4),true,(402183/1000000)⟩, ⟨areaIndex (0,4,5),true,(414363/1000000)⟩, ⟨areaIndex (0,3,8),true,(420823/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[591, 600, 4, 630, 16, 622, 2],⟨areaIndex (1,7,8),true,(59473/500000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(59473/500000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(14988947407/125000000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(420823/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(402183/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(1113953/2000000)⟩, ⟨areaIndex (1,2,8),true,(188561/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(179417/1000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(59473/500000)⟩,
   ⟨areaIndex (2,3,5),false,(144029/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(55971/200000)⟩, ⟨areaIndex (4,5,7),true,(71959/200000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state48.contains) = true := by decide +kernel
  intro e he
  exact hb49 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmplhlhhStage0
