module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rpmpmmpLHLHL-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmplhlhlStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((126191/1000000),(140267/400000)), ((10643/100000),(568129/2000000)), ((650769/1000000),(841041/1000000)), ((416307/1000000),(711211/1000000)), ((650769/1000000),(841041/1000000)), ((1545591/2000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((377899/1000000),(167599/250000)), ((65573/200000),(315427/500000)), ((845329/2000000),(19687/31250)), ((168681/250000),(44483/50000)), ((843071/1000000),(1)), ((126287/1000000),(840139/2000000))]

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
   ⟨areaIndex (2,4,5),false,(841041/1000000)⟩, ⟨areaIndex (2,3,4),false,(349231/1000000)⟩, ⟨areaIndex (1,5,9),false,(187655599377/200000000000)⟩,
   ⟨areaIndex (1,3,4),false,(666957863927/1000000000000)⟩, ⟨areaIndex (1,2,4),false,(734611/1000000)⟩, ⟨areaIndex (0,5,9),false,(873809/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(734909195169/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(873809/1000000)⟩, ⟨areaIndex (0,3,4),false,(171252625199/250000000000)⟩,
   ⟨areaIndex (0,2,8),false,(721607042173/1000000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(945948110943/2000000000000)⟩, ⟨areaIndex (2,3,4),true,(158959/1000000)⟩, ⟨areaIndex (1,5,9),true,(1871485444729/4000000000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(1054185459349/2000000000000)⟩,
   ⟨areaIndex (1,3,5),true,(2686119089967/4000000000000)⟩, ⟨areaIndex (1,3,4),true,(639615372917/2000000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(733409/2000000)⟩, ⟨areaIndex (1,2,3),true,(305323300563/2000000000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(22302315007/125000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(26383/62500)⟩, ⟨areaIndex (0,3,4),true,(692201268433/2000000000000)⟩,
   ⟨areaIndex (0,2,9),true,(21290089277/200000000000)⟩, ⟨areaIndex (0,2,4),true,(650769/1000000)⟩, ⟨areaIndex (0,2,3),true,(78747374801/250000000000)⟩,
   ⟨areaIndex (0,1,9),true,(106398189841/1000000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(175120682749/1000000000000)⟩,
   ⟨areaIndex (0,1,3),true,(3926701147/25000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (841041/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (187655599377/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (666957863927/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (734611/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (1871485444729/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (1054185459349/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (2686119089967/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (639615372917/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (733409/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true true
      [((-1),[2, 3]), ((1),[1, 3])] (305323300563/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (22302315007/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (21290089277/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (106398189841/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (175120682749/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (3926701147/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,2,3,4,7⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,1,2,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 3 1 4 5 7

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 4 2 5 7 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 4 8 0 1 3 5

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (2,4,5,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (2,5,7,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (4,5,7,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def terms14 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((1),[(0,4,5),(4,5,7)]), ((-1023/1000),[(0,4,5)]), ((-1023/1000),[(0,5,7)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms16 : SignedPoly := [((1),[(4,5,7),(3,4,5)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(3,5,7)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms17 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation20 : Relation := .fan (0,3,4) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (1,2,4) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (1,3,4) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (2,5,9) 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 0 7 2 3 4 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 5 7 2 3 4 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 7 9 2 3 4 5

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,3,4,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,3,5,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,4,7,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,3,5) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (1,4,9) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   clause14_holds S hbox hs,
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[40, 39, 15],⟨areaIndex (0,4,5),true,(182209/500000)⟩⟩, .regular ⟨.polynomial 1,[48, 42, 47, 43, 12],⟨areaIndex (0,2,7),true,(26223/200000)⟩⟩,
   .regular ⟨.polynomial 2,[27, 22, 26, 25, 4],⟨areaIndex (2,4,7),true,(125083/1000000)⟩⟩, .regular ⟨.polynomial 3,[50, 20, 47, 29, 7],⟨areaIndex (0,3,9),true,(176047/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[41, 21, 38, 30, 8],⟨areaIndex (1,3,9),true,(62909/500000)⟩⟩, .regular ⟨.polynomial 5,[32, 22, 31, 24, 9],⟨areaIndex (3,5,9),true,(801/4000)⟩⟩,
   .regular ⟨.polynomial 6,[56, 3, 52, 37, 13],⟨areaIndex (0,4,7),true,(112203/1000000)⟩⟩, .regular ⟨.polynomial 7,[53, 22, 47, 32, 16],⟨areaIndex (2,4,8),true,(6807/40000)⟩⟩,
   .regular ⟨.polynomial 8,[40, 50, 24, 59, 39, 51, 19],⟨areaIndex (1,5,7),true,(192843/1000000)⟩⟩, .regular ⟨.polynomial 9,[32, 39, 29, 41, 31, 40, 16],⟨areaIndex (5,7,8),true,(56911/500000)⟩⟩,
   .regular ⟨.polynomial 10,[61, 25, 43, 50, 59, 28, 20],⟨areaIndex (1,4,8),true,(49043/500000)⟩⟩, .regular ⟨.polynomial 11,[14, 3, 26],⟨areaIndex (2,5,8),false,(288933/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(288933/500000)⟩, ⟨areaIndex (1,4,8),true,(49043/500000)⟩, ⟨areaIndex (5,7,8),true,(56911/500000)⟩,
   ⟨areaIndex (1,5,7),true,(192843/1000000)⟩, ⟨areaIndex (2,4,8),true,(6807/40000)⟩, ⟨areaIndex (0,4,7),true,(112203/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(801/4000)⟩, ⟨areaIndex (1,3,9),true,(62909/500000)⟩, ⟨areaIndex (0,3,9),true,(176047/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(125083/1000000)⟩, ⟨areaIndex (0,2,7),true,(26223/200000)⟩, ⟨areaIndex (0,4,5),true,(182209/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[35, 32, 2],⟨areaIndex (2,5,8),true,(149911/500000)⟩⟩, .regular ⟨.polynomial 13,[28, 27, 3],⟨areaIndex (4,5,7),true,(149911/500000)⟩⟩,
   .regular ⟨.polynomial 14,[39],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .support 15 ⟨areaIndex (0,4,5), areaIndex (4,5,7), areaIndex (0,5,7), (1023/1000)⟩ [14, 15] ⟨areaIndex (0,5,7),true,(81523/500000)⟩,
   .support 16 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [2, 17] ⟨areaIndex (3,5,7),true,(1817/12500)⟩, .regular ⟨.polynomial 17,[16],⟨areaIndex (0,2,5),true,(182209/500000)⟩⟩,
   .regular ⟨.polynomial 18,[37],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 19,[44],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[32, 40, 58, 18, 64, 48, 38],⟨areaIndex (3,4,7),true,(3353/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,2, false⟩,[32, 0, 14, 63, 68, 67],⟨areaIndex (0,2,7),true,(27989/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[33, 1, 15, 64, 74, 59, 58],⟨areaIndex (1,2,7),true,(139931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[33, 6, 7, 65, 74, 56],⟨areaIndex (1,3,7),true,(97599/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(97599/1000000)⟩, ⟨areaIndex (1,2,7),true,(139931/1000000)⟩, ⟨areaIndex (0,2,7),true,(27989/200000)⟩,
   ⟨areaIndex (3,4,7),true,(3353/25000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (0,2,5),true,(182209/500000)⟩, ⟨areaIndex (3,5,7),true,(1817/12500)⟩, ⟨areaIndex (0,5,7),true,(81523/500000)⟩,
   ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (4,5,7),true,(149911/500000)⟩, ⟨areaIndex (2,5,8),true,(149911/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[34, 7, 8, 66, 72, 19, 53],⟨areaIndex (1,7,9),true,(148493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[35, 8, 9, 67, 70, 51, 46],⟨areaIndex (2,7,9),true,(115033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[35, 41, 65, 66, 22, 43, 20],⟨areaIndex (3,8,9),true,(117081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,5, true⟩,[34, 24, 58, 4, 76, 9, 26],⟨areaIndex (0,5,7),true,(179061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[33, 41, 3, 19, 62, 47, 45],⟨areaIndex (3,4,7),true,(144917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[32, 15, 52, 26, 81, 79, 78],⟨areaIndex (0,1,7),true,(319/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[18, 20, 50, 53, 55, 22],⟨areaIndex (2,4,7),true,(139077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[19, 21, 51, 54, 57, 25, 4],⟨areaIndex (3,7,9),true,(14267/125000)⟩⟩,
   .regular ⟨.polynomial 20,[74, 25, 3],⟨areaIndex (0,3,4),true,(8753/25000)⟩⟩, .regular ⟨.polynomial 21,[10, 64, 2],⟨areaIndex (1,2,4),true,(46501/125000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 65, 5],⟨areaIndex (1,3,4),true,(83879/250000)⟩⟩, .regular ⟨.polynomial 23,[58, 9, 48],⟨areaIndex (2,5,9),true,(301033/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(301033/1000000)⟩, ⟨areaIndex (1,3,4),true,(83879/250000)⟩, ⟨areaIndex (1,2,4),true,(46501/125000)⟩,
   ⟨areaIndex (0,3,4),true,(8753/25000)⟩, ⟨areaIndex (3,7,9),true,(14267/125000)⟩, ⟨areaIndex (2,4,7),true,(139077/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(319/3125)⟩, ⟨areaIndex (3,4,7),true,(144917/1000000)⟩, ⟨areaIndex (0,5,7),true,(179061/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(117081/1000000)⟩, ⟨areaIndex (2,7,9),true,(115033/1000000)⟩, ⟨areaIndex (1,7,9),true,(148493/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 24,[2, 62, 71, 64, 21],⟨areaIndex (1,2,3),true,(40343/250000)⟩⟩, .regular ⟨.polynomial 25,[65, 1, 63, 62, 18],⟨areaIndex (2,4,9),true,(77943/500000)⟩⟩,
   .regular ⟨.polynomial 3,[85, 55, 5, 64, 18],⟨areaIndex (0,3,9),true,(202141/1000000)⟩⟩, .regular ⟨.polynomial 4,[2, 56, 4, 65, 19],⟨areaIndex (1,3,9),true,(75507/500000)⟩⟩,
   .regular ⟨.polynomial 5,[67, 57, 66, 59, 20],⟨areaIndex (3,5,9),true,(228541/1000000)⟩⟩, .regular ⟨.polynomial 6,[91, 10, 87, 72, 48],⟨areaIndex (0,4,7),true,(115539/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[74, 84, 28, 93, 73, 85, 53],⟨areaIndex (1,5,7),true,(197617/1000000)⟩⟩, .regular ⟨.polynomial 26,[60, 21, 5, 85, 69, 1, 23],⟨areaIndex (0,7,9),true,(3907/31250)⟩⟩,
   .regular ⟨.polynomial 9,[67, 33, 64, 76, 31, 75, 51],⟨areaIndex (5,7,8),true,(58551/500000)⟩⟩, .regular ⟨.polynomial 27,[73, 58, 62, 68, 71, 31, 30],⟨areaIndex (3,5,7),true,(83849/500000)⟩⟩,
   .regular ⟨.polynomial 28,[74, 59, 65, 20, 71, 14, 27],⟨areaIndex (4,7,9),true,(174879/1000000)⟩⟩, .regular ⟨.polynomial 29,[89, 5, 18],⟨areaIndex (0,3,4),true,(22091/62500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(22091/62500)⟩, ⟨areaIndex (4,7,9),true,(174879/1000000)⟩, ⟨areaIndex (3,5,7),true,(83849/500000)⟩,
   ⟨areaIndex (5,7,8),true,(58551/500000)⟩, ⟨areaIndex (0,7,9),true,(3907/31250)⟩, ⟨areaIndex (1,5,7),true,(197617/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(115539/1000000)⟩, ⟨areaIndex (3,5,9),true,(228541/1000000)⟩, ⟨areaIndex (1,3,9),true,(75507/500000)⟩,
   ⟨areaIndex (0,3,9),true,(202141/1000000)⟩, ⟨areaIndex (2,4,9),true,(77943/500000)⟩, ⟨areaIndex (1,2,3),true,(40343/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[90, 20, 2],⟨areaIndex (0,3,5),true,(439759/1000000)⟩⟩, .regular ⟨.polynomial 31,[80, 24, 2],⟨areaIndex (1,4,9),true,(104093/250000)⟩⟩,
   .regular ⟨.polynomial 12,[73, 70, 5],⟨areaIndex (2,5,8),true,(151551/500000)⟩⟩, .regular ⟨.polynomial 13,[66, 65, 6],⟨areaIndex (4,5,7),true,(151551/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[63, 23, 10, 94, 100, 12, 2],⟨areaIndex (1,7,9),true,(78003/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[63, 7, 25, 95, 104, 86],⟨areaIndex (1,3,7),true,(20323/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[64, 8, 26, 96, 99, 80, 18],⟨areaIndex (2,7,9),true,(58861/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[64, 70, 94, 95, 16, 72, 14],⟨areaIndex (3,8,9),true,(123963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[64, 69, 12, 28, 8, 75, 73],⟨areaIndex (3,4,7),true,(147333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[63, 0, 88, 3, 106, 8, 56],⟨areaIndex (0,5,7),true,(182703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[63, 71, 5, 15, 23, 77, 75],⟨areaIndex (3,4,7),true,(147963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[47, 14, 79, 82, 85, 18, 3],⟨areaIndex (3,7,9),true,(29949/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(29949/250000)⟩, ⟨areaIndex (3,4,7),true,(147963/1000000)⟩, ⟨areaIndex (0,5,7),true,(182703/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(147333/1000000)⟩, ⟨areaIndex (3,8,9),true,(123963/1000000)⟩, ⟨areaIndex (2,7,9),true,(58861/500000)⟩,
   ⟨areaIndex (1,3,7),true,(20323/200000)⟩, ⟨areaIndex (1,7,9),true,(78003/500000)⟩, ⟨areaIndex (4,5,7),true,(151551/500000)⟩,
   ⟨areaIndex (2,5,8),true,(151551/500000)⟩, ⟨areaIndex (1,4,9),true,(104093/250000)⟩, ⟨areaIndex (0,3,5),true,(439759/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 20,[102, 18, 1],⟨areaIndex (0,3,4),true,(178251/500000)⟩⟩, .regular ⟨.polynomial 32,[103, 3, 15],⟨areaIndex (0,3,5),true,(443401/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[8, 93, 3],⟨areaIndex (1,3,4),true,(171289/500000)⟩⟩, .regular ⟨.polynomial 33,[94, 10, 16],⟨areaIndex (1,4,9),true,(84777/200000)⟩⟩,
   .regular ⟨.polynomial 23,[87, 9, 77],⟨areaIndex (2,5,9),true,(151861/500000)⟩⟩, .regular ⟨.polynomial 3,[112, 82, 4, 91, 45],⟨areaIndex (0,3,9),true,(2551/12500)⟩⟩,
   .regular ⟨.polynomial 34,[101, 83, 2, 92, 51],⟨areaIndex (1,3,9),true,(39273/250000)⟩⟩, .regular ⟨.polynomial 8,[99, 109, 15, 118, 98, 5, 78],⟨areaIndex (1,5,7),true,(201257/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[91, 57, 88, 100, 17, 99, 75],⟨areaIndex (5,7,8),true,(58759/500000)⟩⟩, .regular ⟨.polynomial 27,[97, 82, 86, 92, 95, 17, 54],⟨areaIndex (3,5,7),true,(33739/200000)⟩⟩,
   .regular ⟨.polynomial 28,[98, 83, 89, 15, 95, 10, 51],⟨areaIndex (4,7,9),true,(181367/1000000)⟩⟩, .regular ⟨.polynomial 30,[113, 13, 1],⟨areaIndex (0,3,5),true,(222199/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(222199/500000)⟩, ⟨areaIndex (4,7,9),true,(181367/1000000)⟩, ⟨areaIndex (3,5,7),true,(33739/200000)⟩,
   ⟨areaIndex (5,7,8),true,(58759/500000)⟩, ⟨areaIndex (1,5,7),true,(201257/1000000)⟩, ⟨areaIndex (1,3,9),true,(39273/250000)⟩,
   ⟨areaIndex (0,3,9),true,(2551/12500)⟩, ⟨areaIndex (2,5,9),true,(151861/500000)⟩, ⟨areaIndex (1,4,9),true,(84777/200000)⟩,
   ⟨areaIndex (1,3,4),true,(171289/500000)⟩, ⟨areaIndex (0,3,5),true,(443401/1000000)⟩, ⟨areaIndex (0,3,4),true,(178251/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 31,[103, 19, 1],⟨areaIndex (1,4,9),true,(430373/1000000)⟩⟩, .regular ⟨.polynomial 12,[96, 93, 4],⟨areaIndex (2,5,8),true,(151759/500000)⟩⟩,
   .regular ⟨.polynomial 13,[89, 88, 5],⟨areaIndex (4,5,7),true,(151759/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[86, 16, 33, 117, 123, 8, 2],⟨areaIndex (1,7,9),true,(39733/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[86, 6, 18, 118, 127, 109],⟨areaIndex (1,3,7),true,(50897/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[87, 7, 19, 119, 122, 103, 12],⟨areaIndex (2,7,9),true,(118023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[87, 93, 117, 118, 12, 95, 37],⟨areaIndex (3,8,9),true,(7763/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[85, 20, 110, 2, 128, 7, 78],⟨areaIndex (0,5,7),true,(183423/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[85, 93, 4, 12, 17, 99, 97],⟨areaIndex (3,4,7),true,(149243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[69, 12, 101, 104, 107, 40, 2],⟨areaIndex (3,7,9),true,(29959/250000)⟩⟩,
   .regular ⟨.polynomial 20,[124, 40, 1],⟨areaIndex (0,3,4),true,(178891/500000)⟩⟩, .regular ⟨.polynomial 32,[125, 3, 13],⟨areaIndex (0,3,5),true,(222559/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(222559/500000)⟩, ⟨areaIndex (0,3,4),true,(178891/500000)⟩, ⟨areaIndex (3,7,9),true,(29959/250000)⟩,
   ⟨areaIndex (3,4,7),true,(149243/1000000)⟩, ⟨areaIndex (0,5,7),true,(183423/1000000)⟩, ⟨areaIndex (3,8,9),true,(7763/62500)⟩,
   ⟨areaIndex (2,7,9),true,(118023/1000000)⟩, ⟨areaIndex (1,3,7),true,(50897/500000)⟩, ⟨areaIndex (1,7,9),true,(39733/250000)⟩,
   ⟨areaIndex (4,5,7),true,(151759/500000)⟩, ⟨areaIndex (2,5,8),true,(151759/500000)⟩, ⟨areaIndex (1,4,9),true,(430373/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 22,[7, 115, 3],⟨areaIndex (1,3,4),true,(344037/1000000)⟩⟩, .regular ⟨.polynomial 33,[116, 9, 14],⟨areaIndex (1,4,9),true,(433299/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[109, 8, 99],⟨areaIndex (2,5,9),true,(304023/1000000)⟩⟩, .regular ⟨.polynomial 3,[134, 104, 4, 113, 67],⟨areaIndex (0,3,9),true,(204469/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[123, 105, 2, 114, 73],⟨areaIndex (1,3,9),true,(159953/1000000)⟩⟩, .regular ⟨.polynomial 8,[121, 131, 14, 140, 120, 5, 100],⟨areaIndex (1,5,7),true,(100793/500000)⟩⟩,
   .regular ⟨.polynomial 9,[113, 79, 110, 122, 16, 121, 97],⟨areaIndex (5,7,8),true,(11757/100000)⟩⟩, .regular ⟨.polynomial 27,[119, 104, 108, 114, 117, 16, 76],⟨areaIndex (3,5,7),true,(168821/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[120, 105, 111, 14, 117, 10, 73],⟨areaIndex (4,7,9),true,(90761/500000)⟩⟩, .regular ⟨.polynomial 30,[135, 13, 1],⟨areaIndex (0,3,5),true,(111311/250000)⟩⟩,
   .regular ⟨.polynomial 31,[125, 18, 1],⟨areaIndex (1,4,9),true,(216727/500000)⟩⟩, .regular ⟨.polynomial 12,[118, 115, 4],⟨areaIndex (2,5,8),true,(30357/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(30357/100000)⟩, ⟨areaIndex (1,4,9),true,(216727/500000)⟩, ⟨areaIndex (0,3,5),true,(111311/250000)⟩,
   ⟨areaIndex (4,7,9),true,(90761/500000)⟩, ⟨areaIndex (3,5,7),true,(168821/1000000)⟩, ⟨areaIndex (5,7,8),true,(11757/100000)⟩,
   ⟨areaIndex (1,5,7),true,(100793/500000)⟩, ⟨areaIndex (1,3,9),true,(159953/1000000)⟩, ⟨areaIndex (0,3,9),true,(204469/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(304023/1000000)⟩, ⟨areaIndex (1,4,9),true,(433299/1000000)⟩, ⟨areaIndex (1,3,4),true,(344037/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 13,[111, 110, 5],⟨areaIndex (4,5,7),true,(30357/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[108, 16, 55, 139, 145, 8, 2],⟨areaIndex (1,7,9),true,(159833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[108, 6, 18, 140, 149, 131],⟨areaIndex (1,3,7),true,(101817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[109, 7, 19, 141, 144, 125, 12],⟨areaIndex (2,7,9),true,(118057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[109, 115, 139, 140, 12, 117, 59],⟨areaIndex (3,8,9),true,(62129/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[107, 20, 132, 2, 150, 7, 100],⟨areaIndex (0,5,7),true,(3671/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[107, 115, 4, 12, 17, 121, 119],⟨areaIndex (3,4,7),true,(74783/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[91, 12, 123, 126, 129, 62, 2],⟨areaIndex (3,7,9),true,(29961/250000)⟩⟩,
   .regular ⟨.polynomial 32,[146, 2, 12],⟨areaIndex (0,3,5),true,(445371/1000000)⟩⟩, .regular ⟨.polynomial 22,[6, 136, 2],⟨areaIndex (1,3,4),true,(344383/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[137, 8, 13],⟨areaIndex (1,4,9),true,(86871/200000)⟩⟩, .regular ⟨.polynomial 34,[142, 124, 0, 133, 92],⟨areaIndex (1,3,9),true,(80137/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(80137/500000)⟩, ⟨areaIndex (1,4,9),true,(86871/200000)⟩, ⟨areaIndex (1,3,4),true,(344383/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(445371/1000000)⟩, ⟨areaIndex (3,7,9),true,(29961/250000)⟩, ⟨areaIndex (3,4,7),true,(74783/500000)⟩,
   ⟨areaIndex (0,5,7),true,(3671/20000)⟩, ⟨areaIndex (3,8,9),true,(62129/500000)⟩, ⟨areaIndex (2,7,9),true,(118057/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(101817/1000000)⟩, ⟨areaIndex (1,7,9),true,(159833/1000000)⟩, ⟨areaIndex (4,5,7),true,(30357/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 8,[140, 150, 11, 159, 139, 3, 119],⟨areaIndex (1,5,7),true,(6301/31250)⟩⟩, .regular ⟨.polynomial 9,[132, 98, 129, 141, 13, 140, 116],⟨areaIndex (5,7,8),true,(117577/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[138, 123, 127, 133, 136, 13, 95],⟨areaIndex (3,5,7),true,(168837/1000000)⟩⟩, .regular ⟨.polynomial 28,[139, 124, 130, 11, 136, 7, 92],⟨areaIndex (4,7,9),true,(181543/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[154, 10, 1],⟨areaIndex (0,3,5),true,(445387/1000000)⟩⟩, .regular ⟨.polynomial 31,[144, 15, 1],⟨areaIndex (1,4,9),true,(54297/125000)⟩⟩,
   .regular ⟨.polynomial 12,[137, 134, 4],⟨areaIndex (2,5,8),true,(303577/1000000)⟩⟩, .regular ⟨.polynomial 13,[130, 129, 5],⟨areaIndex (4,5,7),true,(303577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[127, 13, 74, 158, 164, 8, 2],⟨areaIndex (1,7,9),true,(40003/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[127, 6, 15, 159, 168, 150],⟨areaIndex (1,3,7),true,(101819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[124, 15, 149, 0, 167, 5, 117],⟨areaIndex (0,5,7),true,(183571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[124, 132, 2, 10, 13, 138, 136],⟨areaIndex (3,4,7),true,(37409/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(37409/250000)⟩, ⟨areaIndex (0,5,7),true,(183571/1000000)⟩, ⟨areaIndex (1,3,7),true,(101819/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(40003/250000)⟩, ⟨areaIndex (4,5,7),true,(303577/1000000)⟩, ⟨areaIndex (2,5,8),true,(303577/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(54297/125000)⟩, ⟨areaIndex (0,3,5),true,(445387/1000000)⟩, ⟨areaIndex (4,7,9),true,(181543/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(168837/1000000)⟩, ⟨areaIndex (5,7,8),true,(117577/1000000)⟩, ⟨areaIndex (1,5,7),true,(6301/31250)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 9,[143, 109, 140, 152, 5, 151, 127],⟨areaIndex (5,7,8),true,(58789/500000)⟩⟩, .regular ⟨.polynomial 27,[149, 134, 138, 144, 147, 5, 106],⟨areaIndex (3,5,7),true,(168839/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[164, 3, 0],⟨areaIndex (0,3,5),true,(44541/100000)⟩⟩, .regular ⟨.polynomial 13,[138, 137, 2],⟨areaIndex (4,5,7),true,(151789/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[134, 2, 5, 166, 175, 157],⟨areaIndex (1,3,7),true,(5091/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[131, 5, 156, 0, 174, 2, 124],⟨areaIndex (0,5,7),true,(7343/40000)⟩⟩,
   .regular ⟨.polynomial 32,[168, 0, 4],⟨areaIndex (0,3,5),true,(222707/500000)⟩⟩, .regular ⟨.polynomial 8,[159, 169, 3, 178, 158, 0, 138],⟨areaIndex (1,5,7),true,(5041/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[137, 143, 167, 168, 98, 159, 0],⟨areaIndex (1,7,8),true,(107897/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(107897/1000000)⟩, ⟨areaIndex (1,5,7),true,(5041/25000)⟩, ⟨areaIndex (0,3,5),true,(222707/500000)⟩,
   ⟨areaIndex (0,5,7),true,(7343/40000)⟩, ⟨areaIndex (1,3,7),true,(5091/50000)⟩, ⟨areaIndex (4,5,7),true,(151789/500000)⟩,
   ⟨areaIndex (0,3,5),true,(44541/100000)⟩, ⟨areaIndex (3,5,7),true,(168839/1000000)⟩, ⟨areaIndex (5,7,8),true,(58789/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (1,2,4),false,(734611/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(107897/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state10.contains) = true := by decide +kernel
  intro e he
  exact hb11 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmplhlhlStage0
