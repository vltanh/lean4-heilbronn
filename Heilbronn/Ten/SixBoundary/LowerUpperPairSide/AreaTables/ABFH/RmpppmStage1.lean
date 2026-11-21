module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay

/-! The scalar stage AB_FH/rmpppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmpppmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(526251/1000000)), ((21139/200000),(589857/1000000)), ((703031/1000000),(881577/1000000)), ((314017/500000),(907/1000)), ((703031/1000000),(881577/1000000)), ((314017/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((49219/200000),(8318/15625)), ((35587/125000),(79493/125000)), ((280309/1000000),(656453/1000000)), ((171589/250000),(27523/31250)), ((211203/250000),(1)), ((119863/1000000),(283509/500000))]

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
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) true, Bracket.fact (1,4,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (4,7,9) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (0,8,9) false,
   Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(819957865667/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(200392371/250000000)⟩, ⟨areaIndex (3,4,9),false,(248187771753/1000000000000)⟩,
   ⟨areaIndex (2,5,9),false,(347800115779/500000000000)⟩, ⟨areaIndex (2,4,9),false,(296969/1000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,9),false,(233755287753/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(934618117/1000000000)⟩, ⟨areaIndex (1,5,9),false,(95423596751/100000000000)⟩,
   ⟨areaIndex (1,5,8),false,(4024046197/6250000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),false,(3660489783/7812500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(562190249559/1000000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(861910561173/1000000000000)⟩, ⟨areaIndex (0,1,9),false,(550297700319/1000000000000)⟩, ⟨areaIndex (0,1,8),false,(138638626587/250000000000)⟩,
   ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(18584373543/25000000000)⟩, ⟨areaIndex (0,1,3),false,(750838462893/1000000000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(152199884221/500000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(170679/1000000)⟩, ⟨areaIndex (2,4,5),true,(703031/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(55666465701/250000000000)⟩, ⟨areaIndex (2,3,7),true,(19173810151/100000000000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,8,9),true,(34307190813/250000000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(230822438061/1000000000000)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(454853/3125000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(56587/500000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(349348735809/1000000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(703031/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(477122966301/1000000000000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (819957865667/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (200392371/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (248187771753/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (347800115779/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (296969/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (233755287753/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (934618117/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (95423596751/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (4024046197/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (3660489783/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (562190249559/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (861910561173/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (550297700319/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (138638626587/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (18584373543/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (750838462893/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (152199884221/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,7) true true
      [((-1),[4, 9]), ((1),[2, 9]), ((1),[8]), ((-1),[2])] (170679/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (703031/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (55666465701/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,7) true true
      [((-1),[9]), ((1),[2, 9]), ((1),[3, 8]), ((-1),[2, 3])] (19173810151/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false true
      [((1),[10, 13]), ((-1),[1, 13]), ((-1),[11, 12]), ((1),[1, 11])] (34307190813/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (230822438061/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (454853/3125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (56587/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (349348735809/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (703031/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (477122966301/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (1,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (2,4,5) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨1,4,5,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨4,1,5,7,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,1,2,4,7⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨8,0,1,4,5⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 4 1 2 7 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 4 1 3 5 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 4 2 3 5 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 8 0 3 7 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 3 1 4 5 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 5 0 3 4 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 5 0 3 4 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 5 1 3 7 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 2 5 1 4 7 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 3 5 0 2 4 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 7 8 0 1 2 4

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 7 8 1 3 4 5

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,3,5,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,3,7,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,5,7,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (3,5,7,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (4,5,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def terms33 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((1),[(1,7,8)]), ((1),[(4,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation39 : Relation := .fan (0,1,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,3,5) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,3,9) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (1,5,8) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (4,5,7) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 0 3 1 5 7 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 3 5 1 4 7 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 3 5 2 4 7 8

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (0,4,7,9)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (1,4,5,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def terms51 : SignedPoly := [((-1),[(2,4,8),(2,8,9)]), ((-1023/1000),[(2,4,8)]), ((1023/1000),[(4,8,9)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 3) (d := 9) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation52 : Relation := .six 2 5 0 1 7 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 2 5 0 4 7 8

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (0,1,7,8)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (0,4,5,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (3,5,7) 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨7,1,2,4,5⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (1,2,4,7)

def clause59 : Clause := [(relation59.index facts false).getD []]

def terms60 : SignedPoly := [((1),[(1,3,7),(3,7,9)]), ((-1023/1000),[(1,3,7)]), ((-1023/1000),[(1,7,9)])]

def clause60 : Clause := [(terms60.index facts).getD []]

theorem clause60_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause60).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms60 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms60,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms61 : SignedPoly := [((1),[(1,3,8),(3,8,9)]), ((-1023/1000),[(1,3,8)]), ((-1023/1000),[(1,8,9)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms62 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation63 : Relation := .fan (0,4,9) 7

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨2,0,3,5,9⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 0 4 1 7 8 9

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 7 8 0 1 2 9

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (1,5,7,8)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .fan (0,4,5) 8

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .fan (1,3,5) 8

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 0 4 1 5 7 8

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 1 9 0 2 3 5

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 4 7 2 3 5 8

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (1,3,5,8)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .fan (0,2,3) 7

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .fan (1,4,5) 7

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .six 1 8 2 4 5 7

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .six 4 8 0 2 3 5

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .affine (0,2,5,7)

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .affine (2,4,5,7)

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .fan (0,2,8) 7

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .plucker ⟨0,2,4,5,9⟩

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .plucker ⟨2,0,1,8,9⟩

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨5,0,2,3,7⟩

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .six 4 7 1 3 5 8

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .six 7 8 0 1 4 9

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .affine (0,1,2,7)

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .affine (0,1,3,7)

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .affine (0,1,4,7)

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .affine (0,1,5,7)

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .affine (0,2,7,8)

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .affine (0,3,4,8)

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .affine (0,7,8,9)

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .affine (1,2,3,7)

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .affine (1,2,3,9)

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .affine (1,2,4,9)

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .affine (1,2,5,7)

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .affine (1,2,8,9)

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .affine (1,4,5,7)

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .affine (2,3,5,8)

def clause105 : Clause := [(relation105.index facts true).getD []]

def terms106 : SignedPoly := [((-1),[(1,2,9),(2,7,9)]), ((-1023/1000),[(1,2,9)]), ((1023/1000),[(1,2,7)])]

def clause106 : Clause := [(terms106.index facts).getD []]

theorem clause106_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause106).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms106 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 7) (e := 9) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms106,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms107 : SignedPoly := [((1),[(7,8,9),(2,8,9)]), ((1023/1000),[(7,8,9)]), ((-1023/1000),[(2,7,8)])]

def clause107 : Clause := [(terms107.index facts).getD []]

theorem clause107_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause107).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms107 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 7) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms107,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms108 : SignedPoly := [((1),[(1,3,4),(1,3,7)]), ((-1023/1000),[(1,3,4)]), ((1023/1000),[(3,4,7)])]

def clause108 : Clause := [(terms108.index facts).getD []]

theorem clause108_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause108).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms108 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 8) (d := 7) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms108,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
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
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   clause51_holds S hs,
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   clause60_holds S hs,
   clause61_holds S hs,
   clause62_holds S hs,
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   clause106_holds S hs,
   clause107_holds S hs,
   clause108_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 29],⟨areaIndex (2,7,8),false,(281727/1000000)⟩⟩, .regular ⟨.polynomial 1,[11, 53, 32],⟨areaIndex (1,4,8),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 41, 36],⟨areaIndex (2,3,8),false,(562619/1000000)⟩⟩, .regular ⟨.polynomial 2,[10, 48, 37],⟨areaIndex (2,5,8),false,(618953/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[9, 46, 44],⟨areaIndex (4,5,7),false,(308949/500000)⟩⟩, .regular ⟨.polynomial 4,[10, 44, 36],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[82, 73, 81, 77, 31],⟨areaIndex (0,2,5),true,(122857/1000000)⟩⟩, .regular ⟨.polynomial 6,[83, 62, 82, 68, 32],⟨areaIndex (1,2,5),true,(100981/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[63, 58, 62, 61, 17],⟨areaIndex (1,4,7),true,(113677/1000000)⟩⟩, .regular ⟨.polynomial 8,[85, 50, 80, 67, 27],⟨areaIndex (1,2,4),true,(65841/500000)⟩⟩,
   .regular ⟨.polynomial 9,[81, 50, 3, 52, 15],⟨areaIndex (0,2,7),true,(1959/20000)⟩⟩, .regular ⟨.polynomial 10,[3, 55, 69, 58, 14],⟨areaIndex (1,2,3),true,(53143/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(53143/500000)⟩, ⟨areaIndex (0,2,7),true,(1959/20000)⟩, ⟨areaIndex (1,2,4),true,(65841/500000)⟩,
   ⟨areaIndex (1,4,7),true,(113677/1000000)⟩, ⟨areaIndex (1,2,5),true,(100981/1000000)⟩, ⟨areaIndex (0,2,5),true,(122857/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(509577/1000000)⟩, ⟨areaIndex (4,5,7),false,(308949/500000)⟩, ⟨areaIndex (2,5,8),false,(618953/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(562619/1000000)⟩, ⟨areaIndex (1,4,8),false,(509577/1000000)⟩, ⟨areaIndex (2,7,8),false,(281727/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[83, 48, 77, 60, 6],⟨areaIndex (0,3,4),true,(74959/500000)⟩⟩, .regular ⟨.polynomial 12,[68, 42, 4, 44, 8],⟨areaIndex (1,4,8),true,(121563/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[6, 46, 69, 54, 19],⟨areaIndex (1,5,7),true,(10517/100000)⟩⟩, .regular ⟨.polynomial 14,[58, 49, 54, 53, 22],⟨areaIndex (4,5,8),true,(97717/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[89, 0, 81, 68, 14],⟨areaIndex (0,5,8),true,(5221/50000)⟩⟩, .regular ⟨.polynomial 16,[77, 82, 67, 88, 76, 83, 16],⟨areaIndex (0,1,4),true,(11739/40000)⟩⟩,
   .regular ⟨.polynomial 17,[74, 83, 52, 0, 70, 5, 33],⟨areaIndex (1,3,8),true,(34453/200000)⟩⟩, .regular ⟨.polynomial 18,[66, 84, 53, 90, 58, 6, 16],⟨areaIndex (0,4,5),true,(30527/100000)⟩⟩,
   .regular ⟨.polynomial 19,[89, 69, 82, 1, 88, 70, 43],⟨areaIndex (3,7,9),true,(98691/1000000)⟩⟩, .regular ⟨.polynomial 20,[76, 65, 51, 9, 72, 69, 28],⟨areaIndex (1,4,9),true,(3323/25000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 62, 59, 15, 91, 65, 29],⟨areaIndex (0,4,7),true,(48549/500000)⟩⟩, .regular ⟨.polynomial 22,[10, 62, 59, 16, 88, 70, 28],⟨areaIndex (0,3,8),true,(66809/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(66809/500000)⟩, ⟨areaIndex (0,4,7),true,(48549/500000)⟩, ⟨areaIndex (1,4,9),true,(3323/25000)⟩,
   ⟨areaIndex (3,7,9),true,(98691/1000000)⟩, ⟨areaIndex (0,4,5),true,(30527/100000)⟩, ⟨areaIndex (1,3,8),true,(34453/200000)⟩,
   ⟨areaIndex (0,1,4),true,(11739/40000)⟩, ⟨areaIndex (0,5,8),true,(5221/50000)⟩, ⟨areaIndex (4,5,8),true,(97717/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(10517/100000)⟩, ⟨areaIndex (1,4,8),true,(121563/1000000)⟩, ⟨areaIndex (0,3,4),true,(74959/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[57, 16, 74, 71, 5, 64, 20],⟨areaIndex (1,3,7),true,(36333/250000)⟩⟩, .regular ⟨.polynomial 24,[54, 17, 75, 68, 11, 65, 21],⟨areaIndex (1,4,7),true,(139071/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[97, 60, 91, 73, 96, 64, 43],⟨areaIndex (2,4,8),true,(88549/500000)⟩⟩, .regular ⟨.polynomial 26,[103, 56, 17, 90, 98, 77, 52],⟨areaIndex (2,7,8),true,(116061/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[85, 55, 66, 78, 84, 57, 38],⟨areaIndex (3,7,8),true,(98377/1000000)⟩⟩, .regular ⟨.polynomial 28,[5, 12, 63],⟨areaIndex (0,3,5),true,(165519/500000)⟩⟩,
   .regular ⟨.polynomial 29,[99, 92, 9],⟨areaIndex (0,3,9),true,(284691/1000000)⟩⟩, .regular ⟨.polynomial 30,[71, 3, 58],⟨areaIndex (2,5,8),true,(302061/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[66, 3, 59],⟨areaIndex (3,5,7),true,(284377/1000000)⟩⟩, .regular ⟨.polynomial 32,[17, 62, 60],⟨areaIndex (4,5,7),true,(283717/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[22],⟨areaIndex (1,2,5),true,(53143/500000)⟩⟩, .regular ⟨.polynomial 34,[15],⟨areaIndex (0,2,5),true,(30527/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(30527/100000)⟩, ⟨areaIndex (1,2,5),true,(53143/500000)⟩, ⟨areaIndex (4,5,7),true,(283717/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(284377/1000000)⟩, ⟨areaIndex (2,5,8),true,(302061/1000000)⟩, ⟨areaIndex (0,3,9),true,(284691/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(165519/500000)⟩, ⟨areaIndex (3,7,8),true,(98377/1000000)⟩, ⟨areaIndex (2,7,8),true,(116061/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(88549/500000)⟩, ⟨areaIndex (1,4,7),true,(139071/1000000)⟩, ⟨areaIndex (1,3,7),true,(36333/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[74],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[60, 87, 100, 111, 108, 27, 10],⟨areaIndex (2,4,7),true,(117557/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[61, 88, 101, 112, 25, 95, 74],⟨areaIndex (3,4,7),true,(55679/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[62, 89, 102, 113, 103, 17, 67],⟨areaIndex (4,7,9),true,(35671/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[61, 86, 109, 29, 105, 13, 76],⟨areaIndex (4,7,8),true,(51037/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[61, 3, 18, 30, 10, 85, 76],⟨areaIndex (3,7,9),true,(144123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[57, 26, 25, 107, 114, 90, 89],⟨areaIndex (2,3,8),true,(46517/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[58, 27, 26, 108, 112, 4, 10],⟨areaIndex (3,7,8),true,(14801/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[58, 4, 106, 21, 120, 34, 102],⟨areaIndex (1,2,7),true,(97087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[54, 72, 95, 30, 33, 92, 2],⟨areaIndex (2,3,7),true,(6619/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[9, 80, 14, 3, 10, 16],⟨areaIndex (0,5,8),true,(141547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[10, 81, 15, 4, 10],⟨areaIndex (2,3,8),false,(511939/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(511939/1000000)⟩, ⟨areaIndex (0,5,8),true,(141547/1000000)⟩, ⟨areaIndex (2,3,7),true,(6619/31250)⟩,
   ⟨areaIndex (1,2,7),true,(97087/1000000)⟩, ⟨areaIndex (3,7,8),true,(14801/125000)⟩, ⟨areaIndex (2,3,8),true,(46517/200000)⟩,
   ⟨areaIndex (3,7,9),true,(144123/1000000)⟩, ⟨areaIndex (4,7,8),true,(51037/500000)⟩, ⟨areaIndex (4,7,9),true,(35671/250000)⟩,
   ⟨areaIndex (3,4,7),true,(55679/500000)⟩, ⟨areaIndex (2,4,7),true,(117557/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[11, 82, 16, 5, 96, 53],⟨areaIndex (2,4,8),false,(458151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[12, 83, 17, 6, 12],⟨areaIndex (2,5,8),false,(116283/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[13, 84, 18, 7, 56, 53],⟨areaIndex (2,8,9),false,(470467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[14, 85, 19, 8, 94, 89],⟨areaIndex (4,5,8),true,(103057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[57, 18, 92, 14, 123, 16],⟨areaIndex (0,2,7),true,(155579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,5, true⟩,[58, 19, 93, 15, 18, 108],⟨areaIndex (1,5,7),true,(107417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[59, 20, 94, 16, 17, 92],⟨areaIndex (3,5,7),false,(559613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[60, 21, 95, 17, 60],⟨areaIndex (4,5,7),false,(553463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[6, 83, 28, 96, 132, 131, 129],⟨areaIndex (0,1,7),true,(122751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[1, 84, 16, 5, 114, 113, 32],⟨areaIndex (1,3,8),true,(123279/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[2, 85, 17, 6, 106, 105, 12],⟨areaIndex (2,3,8),true,(60491/250000)⟩⟩, .regular ⟨.polynomial 36,[109, 15],⟨areaIndex (1,3,5),true,(359129/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(359129/500000)⟩, ⟨areaIndex (2,3,8),true,(60491/250000)⟩, ⟨areaIndex (1,3,8),true,(123279/500000)⟩,
   ⟨areaIndex (0,1,7),true,(122751/1000000)⟩, ⟨areaIndex (4,5,7),false,(553463/1000000)⟩, ⟨areaIndex (3,5,7),false,(559613/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(107417/1000000)⟩, ⟨areaIndex (0,2,7),true,(155579/1000000)⟩, ⟨areaIndex (4,5,8),true,(103057/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(470467/1000000)⟩, ⟨areaIndex (2,5,8),false,(116283/200000)⟩, ⟨areaIndex (2,4,8),false,(458151/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[110, 19],⟨areaIndex (1,4,5),true,(175481/250000)⟩⟩, .regular ⟨.polynomial 38,[33, 17],⟨areaIndex (2,3,5),true,(741319/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[34, 21],⟨areaIndex (2,4,5),true,(144997/200000)⟩⟩, .regular ⟨.polynomial 39,[6, 126, 113],⟨areaIndex (0,1,8),true,(308751/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[40, 17, 98],⟨areaIndex (0,3,5),true,(73633/200000)⟩⟩, .regular ⟨.polynomial 41,[134, 127, 23],⟨areaIndex (0,3,9),true,(330123/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[12, 116, 93],⟨areaIndex (1,5,8),true,(293417/1000000)⟩⟩, .regular ⟨.polynomial 2,[30, 8, 101],⟨areaIndex (2,5,8),false,(143009/250000)⟩⟩,
   .regular ⟨.polynomial 43,[16, 27, 95],⟨areaIndex (4,5,7),true,(298131/1000000)⟩⟩, .regular ⟨.polynomial 44,[145, 6, 33, 59, 89],⟨areaIndex (1,2,5),true,(122079/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 114, 128, 8, 73],⟨areaIndex (1,2,3),true,(57717/500000)⟩⟩, .regular ⟨.polynomial 11,[142, 107, 136, 119, 22],⟨areaIndex (0,3,4),true,(83373/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(83373/500000)⟩, ⟨areaIndex (1,2,3),true,(57717/500000)⟩, ⟨areaIndex (1,2,5),true,(122079/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(298131/1000000)⟩, ⟨areaIndex (2,5,8),false,(143009/250000)⟩, ⟨areaIndex (1,5,8),true,(293417/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(330123/1000000)⟩, ⟨areaIndex (0,3,5),true,(73633/200000)⟩, ⟨areaIndex (0,1,8),true,(308751/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(144997/200000)⟩, ⟨areaIndex (2,3,5),true,(741319/1000000)⟩, ⟨areaIndex (1,4,5),true,(175481/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 12,[11, 31, 46, 20, 16],⟨areaIndex (1,4,8),true,(155349/1000000)⟩⟩, .regular ⟨.polynomial 45,[37, 107, 8, 41, 36],⟨areaIndex (0,5,8),true,(19239/125000)⟩⟩,
   .regular ⟨.polynomial 13,[4, 5, 13, 114, 79],⟨areaIndex (1,5,7),true,(28833/250000)⟩⟩, .regular ⟨.polynomial 14,[12, 109, 43, 113, 38],⟨areaIndex (4,5,8),true,(105309/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[1, 52, 126, 11, 9, 145, 102],⟨areaIndex (5,7,8),true,(25617/250000)⟩⟩, .regular ⟨.polynomial 18,[15, 142, 111, 148, 45, 5, 29],⟨areaIndex (0,4,5),true,(360769/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[17, 122, 108, 7, 129, 126, 41],⟨areaIndex (1,4,9),true,(2817/20000)⟩⟩, .regular ⟨.polynomial 21,[7, 119, 40, 43, 148, 16, 42],⟨areaIndex (0,4,7),true,(64457/500000)⟩⟩,
   .regular ⟨.polynomial 22,[8, 48, 116, 44, 145, 18, 85],⟨areaIndex (0,3,8),true,(8377/50000)⟩⟩, .regular ⟨.polynomial 23,[37, 11, 131, 19, 23, 121, 13],⟨areaIndex (1,3,7),true,(1487/8000)⟩⟩,
   .regular ⟨.polynomial 24,[41, 12, 132, 19, 9, 122, 14],⟨areaIndex (1,4,7),true,(32981/200000)⟩⟩, .regular ⟨.polynomial 47,[0, 117, 42, 23, 133, 121, 28],⟨areaIndex (1,4,8),true,(173871/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(173871/1000000)⟩, ⟨areaIndex (1,4,7),true,(32981/200000)⟩, ⟨areaIndex (1,3,7),true,(1487/8000)⟩,
   ⟨areaIndex (0,3,8),true,(8377/50000)⟩, ⟨areaIndex (0,4,7),true,(64457/500000)⟩, ⟨areaIndex (1,4,9),true,(2817/20000)⟩,
   ⟨areaIndex (0,4,5),true,(360769/1000000)⟩, ⟨areaIndex (5,7,8),true,(25617/250000)⟩, ⟨areaIndex (4,5,8),true,(105309/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(28833/250000)⟩, ⟨areaIndex (0,5,8),true,(19239/125000)⟩, ⟨areaIndex (1,4,8),true,(155349/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 48,[46, 118, 43, 22, 56, 122, 29],⟨areaIndex (2,4,8),true,(193577/1000000)⟩⟩, .regular ⟨.polynomial 26,[161, 44, 75, 148, 156, 135, 110],⟨areaIndex (2,7,8),true,(29299/250000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 12, 120],⟨areaIndex (0,3,5),true,(103613/250000)⟩⟩, .regular ⟨.polynomial 49,[7, 149, 47],⟨areaIndex (0,4,9),true,(182299/500000)⟩⟩,
   .regular ⟨.polynomial 50,[98, 4, 12],⟨areaIndex (1,5,8),false,(602397/1000000)⟩⟩, .regular ⟨.polynomial 30,[129, 3, 12],⟨areaIndex (2,5,8),true,(39083/125000)⟩⟩,
   .regular ⟨.polynomial 31,[124, 46, 13],⟨areaIndex (3,5,7),true,(78469/250000)⟩⟩, .regular ⟨.polynomial 32,[15, 50, 14],⟨areaIndex (4,5,7),true,(309851/1000000)⟩⟩,
   .support 51 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [7, 41] ⟨areaIndex (4,8,9),true,(13069/125000)⟩, .regular ⟨.polynomial 34,[15],⟨areaIndex (0,2,5),true,(360769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[117, 144, 157, 37, 165, 84, 9],⟨areaIndex (2,4,7),true,(120599/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[118, 145, 158, 38, 23, 152, 131],⟨areaIndex (3,4,7),true,(5709/50000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(5709/50000)⟩, ⟨areaIndex (2,4,7),true,(120599/500000)⟩, ⟨areaIndex (0,2,5),true,(360769/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(13069/125000)⟩, ⟨areaIndex (4,5,7),true,(309851/1000000)⟩, ⟨areaIndex (3,5,7),true,(78469/250000)⟩,
   ⟨areaIndex (2,5,8),true,(39083/125000)⟩, ⟨areaIndex (1,5,8),false,(602397/1000000)⟩, ⟨areaIndex (0,4,9),true,(182299/500000)⟩,
   ⟨areaIndex (0,3,5),true,(103613/250000)⟩, ⟨areaIndex (2,7,8),true,(29299/250000)⟩, ⟨areaIndex (2,4,8),true,(193577/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[119, 146, 159, 39, 8, 17, 3],⟨areaIndex (4,7,9),true,(154249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[118, 51, 166, 44, 162, 12, 133],⟨areaIndex (4,7,8),true,(25963/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[118, 3, 18, 45, 32, 142, 133],⟨areaIndex (3,7,9),true,(39469/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[114, 23, 25, 164, 168, 3, 8],⟨areaIndex (3,7,8),true,(4947/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[11, 23, 150, 25, 29, 38, 41],⟨areaIndex (2,3,7),true,(59071/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[64, 135, 11, 42, 7, 14],⟨areaIndex (0,5,8),true,(89931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[65, 136, 12, 43, 150, 107],⟨areaIndex (2,4,8),false,(446461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[66, 137, 13, 44, 109, 106],⟨areaIndex (2,8,9),false,(116267/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[67, 138, 14, 45, 41, 142],⟨areaIndex (4,5,8),true,(26599/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[110, 13, 145, 10, 176, 11],⟨areaIndex (0,2,7),true,(17287/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,5, true⟩,[111, 14, 146, 11, 36, 45],⟨areaIndex (1,5,7),true,(23391/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[112, 15, 147, 12, 70, 145],⟨areaIndex (3,5,7),false,(276677/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(276677/500000)⟩, ⟨areaIndex (1,5,7),true,(23391/200000)⟩, ⟨areaIndex (0,2,7),true,(17287/100000)⟩,
   ⟨areaIndex (4,5,8),true,(26599/250000)⟩, ⟨areaIndex (2,8,9),false,(116267/250000)⟩, ⟨areaIndex (2,4,8),false,(446461/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(89931/500000)⟩, ⟨areaIndex (2,3,7),true,(59071/250000)⟩, ⟨areaIndex (3,7,8),true,(4947/40000)⟩,
   ⟨areaIndex (3,7,9),true,(39469/250000)⟩, ⟨areaIndex (4,7,8),true,(25963/250000)⟩, ⟨areaIndex (4,7,9),true,(154249/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[113, 16, 148, 13, 113],⟨areaIndex (4,5,7),false,(547379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[41, 32, 23, 149, 185, 184, 45],⟨areaIndex (0,1,7),true,(32019/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[1, 33, 12, 5, 125, 123],⟨areaIndex (0,5,8),false,(113791/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 34, 13, 6, 101, 41, 66],⟨areaIndex (1,2,8),true,(6769/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[3, 35, 14, 7, 169, 52, 30],⟨areaIndex (1,3,8),true,(262047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[4, 36, 15, 8, 161, 51, 12],⟨areaIndex (2,3,8),true,(259511/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[164, 14],⟨areaIndex (1,3,5),true,(28941/40000)⟩⟩, .regular ⟨.polynomial 37,[165, 17],⟨areaIndex (1,4,5),true,(351851/500000)⟩⟩,
   .regular ⟨.polynomial 38,[30, 16],⟨areaIndex (2,3,5),true,(747721/1000000)⟩⟩, .regular ⟨.polynomial 0,[31, 19],⟨areaIndex (2,4,5),true,(363949/500000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 181, 168],⟨areaIndex (0,1,8),true,(78519/250000)⟩⟩, .regular ⟨.polynomial 40,[38, 17, 153],⟨areaIndex (0,3,5),true,(220201/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(220201/500000)⟩, ⟨areaIndex (0,1,8),true,(78519/250000)⟩, ⟨areaIndex (2,4,5),true,(363949/500000)⟩,
   ⟨areaIndex (2,3,5),true,(747721/1000000)⟩, ⟨areaIndex (1,4,5),true,(351851/500000)⟩, ⟨areaIndex (1,3,5),true,(28941/40000)⟩,
   ⟨areaIndex (2,3,8),true,(259511/1000000)⟩, ⟨areaIndex (1,3,8),true,(262047/1000000)⟩, ⟨areaIndex (1,2,8),true,(6769/62500)⟩,
   ⟨areaIndex (0,5,8),false,(113791/200000)⟩, ⟨areaIndex (0,1,7),true,(32019/250000)⟩, ⟨areaIndex (4,5,7),false,(547379/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 41,[189, 182, 21],⟨areaIndex (0,3,9),true,(85969/250000)⟩⟩, .regular ⟨.polynomial 42,[14, 171, 44],⟨areaIndex (1,5,8),true,(312423/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[85, 8, 156],⟨areaIndex (2,5,8),false,(554489/1000000)⟩⟩, .regular ⟨.polynomial 43,[18, 25, 46],⟨areaIndex (4,5,7),true,(78179/250000)⟩⟩,
   .regular ⟨.polynomial 44,[200, 6, 30, 114, 144],⟨areaIndex (1,2,5),true,(32669/250000)⟩⟩, .regular ⟨.polynomial 10,[0, 169, 183, 8, 128],⟨areaIndex (1,2,3),true,(117439/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[197, 162, 191, 174, 23],⟨areaIndex (0,3,4),true,(21389/125000)⟩⟩, .regular ⟨.polynomial 45,[33, 161, 7, 37, 90],⟨areaIndex (0,5,8),true,(23601/125000)⟩⟩,
   .regular ⟨.polynomial 13,[3, 4, 12, 168, 133],⟨areaIndex (1,5,7),true,(120589/1000000)⟩⟩, .regular ⟨.polynomial 14,[11, 163, 39, 167, 92],⟨areaIndex (4,5,8),true,(53347/500000)⟩⟩,
   .regular ⟨.polynomial 46,[1, 49, 180, 10, 8, 199, 156],⟨areaIndex (5,7,8),true,(120153/1000000)⟩⟩, .regular ⟨.polynomial 16,[86, 196, 181, 202, 19, 51, 156],⟨areaIndex (2,7,8),true,(743/6250)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(743/6250)⟩, ⟨areaIndex (5,7,8),true,(120153/1000000)⟩, ⟨areaIndex (4,5,8),true,(53347/500000)⟩,
   ⟨areaIndex (1,5,7),true,(120589/1000000)⟩, ⟨areaIndex (0,5,8),true,(23601/125000)⟩, ⟨areaIndex (0,3,4),true,(21389/125000)⟩,
   ⟨areaIndex (1,2,3),true,(117439/1000000)⟩, ⟨areaIndex (1,2,5),true,(32669/250000)⟩, ⟨areaIndex (4,5,7),true,(78179/250000)⟩,
   ⟨areaIndex (2,5,8),false,(554489/1000000)⟩, ⟨areaIndex (1,5,8),true,(312423/1000000)⟩, ⟨areaIndex (0,3,9),true,(85969/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 20,[16, 176, 162, 6, 183, 180, 95],⟨areaIndex (1,4,9),true,(70853/500000)⟩⟩, .regular ⟨.polynomial 52,[183, 39, 196, 8, 14, 173, 10],⟨areaIndex (0,1,7),true,(135103/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 174, 38, 40, 203, 16, 97],⟨areaIndex (0,4,7),true,(137597/1000000)⟩⟩, .regular ⟨.polynomial 22,[8, 45, 171, 41, 200, 18, 140],⟨areaIndex (0,3,8),true,(1421/8000)⟩⟩,
   .regular ⟨.polynomial 53,[1, 46, 38, 42, 201, 176, 141],⟨areaIndex (0,7,8),true,(101111/1000000)⟩⟩, .regular ⟨.polynomial 23,[37, 12, 187, 20, 24, 177, 14],⟨areaIndex (1,3,7),true,(99253/500000)⟩⟩,
   .regular ⟨.polynomial 24,[40, 13, 188, 20, 54, 178, 15],⟨areaIndex (1,4,7),true,(175721/1000000)⟩⟩, .regular ⟨.polynomial 47,[0, 173, 41, 24, 189, 177, 31],⟨areaIndex (1,4,8),true,(22619/125000)⟩⟩,
   .regular ⟨.polynomial 48,[45, 174, 42, 23, 8, 178, 32],⟨areaIndex (2,4,8),true,(200847/1000000)⟩⟩, .regular ⟨.polynomial 54,[7, 4, 191],⟨areaIndex (0,1,8),true,(164607/500000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 14, 176],⟨areaIndex (0,3,5),true,(459433/1000000)⟩⟩, .regular ⟨.polynomial 55,[208, 15, 13],⟨areaIndex (0,4,5),true,(194251/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(194251/500000)⟩, ⟨areaIndex (0,3,5),true,(459433/1000000)⟩, ⟨areaIndex (0,1,8),true,(164607/500000)⟩,
   ⟨areaIndex (2,4,8),true,(200847/1000000)⟩, ⟨areaIndex (1,4,8),true,(22619/125000)⟩, ⟨areaIndex (1,4,7),true,(175721/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(99253/500000)⟩, ⟨areaIndex (0,7,8),true,(101111/1000000)⟩, ⟨areaIndex (0,3,8),true,(1421/8000)⟩,
   ⟨areaIndex (0,4,7),true,(137597/1000000)⟩, ⟨areaIndex (0,1,7),true,(135103/1000000)⟩, ⟨areaIndex (1,4,9),true,(70853/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 49,[9, 206, 47],⟨areaIndex (0,4,9),true,(192423/500000)⟩⟩, .regular ⟨.polynomial 50,[155, 5, 15],⟨areaIndex (1,5,8),false,(593931/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[186, 14, 15],⟨areaIndex (2,5,8),true,(332033/1000000)⟩⟩, .regular ⟨.polynomial 31,[181, 47, 16],⟨areaIndex (3,5,7),true,(84207/250000)⟩⟩,
   .regular ⟨.polynomial 32,[18, 50, 17],⟨areaIndex (4,5,7),true,(330699/1000000)⟩⟩, .support 51 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [8, 45] ⟨areaIndex (4,8,9),true,(109539/1000000)⟩,
   .regular ⟨.polynomial 34,[6],⟨areaIndex (0,2,5),true,(194251/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[174, 201, 14, 17, 175, 40],⟨areaIndex (0,5,7),false,(464461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[175, 202, 15, 18, 223, 142, 11],⟨areaIndex (2,4,7),true,(61087/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[176, 203, 16, 19, 26, 210, 189],⟨areaIndex (3,4,7),true,(115681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[177, 204, 17, 20, 9, 21, 4],⟨areaIndex (4,7,9),true,(161573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[176, 54, 224, 49, 220, 14, 191],⟨areaIndex (4,7,8),true,(26159/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(26159/250000)⟩, ⟨areaIndex (4,7,9),true,(161573/1000000)⟩, ⟨areaIndex (3,4,7),true,(115681/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(61087/250000)⟩, ⟨areaIndex (0,5,7),false,(464461/1000000)⟩, ⟨areaIndex (0,2,5),true,(194251/500000)⟩,
   ⟨areaIndex (4,8,9),true,(109539/1000000)⟩, ⟨areaIndex (4,5,7),true,(330699/1000000)⟩, ⟨areaIndex (3,5,7),true,(84207/250000)⟩,
   ⟨areaIndex (2,5,8),true,(332033/1000000)⟩, ⟨areaIndex (1,5,8),false,(593931/1000000)⟩, ⟨areaIndex (0,4,9),true,(192423/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[176, 3, 21, 50, 35, 200, 191],⟨areaIndex (3,7,9),true,(32507/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[172, 27, 29, 222, 226, 3, 9],⟨areaIndex (3,7,8),true,(1996/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[12, 27, 208, 29, 32, 41, 44],⟨areaIndex (2,3,7),true,(15311/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[122, 193, 12, 45, 8, 16],⟨areaIndex (0,5,8),true,(208023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[123, 194, 13, 46, 208, 165],⟨areaIndex (2,4,8),false,(212553/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[124, 195, 14, 47, 167, 164],⟨areaIndex (2,8,9),false,(91041/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[125, 196, 15, 48, 44, 200],⟨areaIndex (4,5,8),true,(2717/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[168, 14, 203, 10, 234, 12],⟨areaIndex (0,2,7),true,(90923/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,5, true⟩,[169, 15, 204, 11, 39, 48],⟨areaIndex (1,5,7),true,(61627/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[170, 16, 205, 12, 128, 203],⟨areaIndex (3,5,7),false,(550113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[171, 17, 206, 13, 171],⟨areaIndex (4,5,7),false,(544229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[0, 36, 11, 4, 182, 15],⟨areaIndex (0,5,8),false,(112907/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(112907/200000)⟩, ⟨areaIndex (4,5,7),false,(544229/1000000)⟩, ⟨areaIndex (3,5,7),false,(550113/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(61627/500000)⟩, ⟨areaIndex (0,2,7),true,(90923/500000)⟩, ⟨areaIndex (4,5,8),true,(2717/25000)⟩,
   ⟨areaIndex (2,8,9),false,(91041/200000)⟩, ⟨areaIndex (2,4,8),false,(212553/500000)⟩, ⟨areaIndex (0,5,8),true,(208023/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(15311/62500)⟩, ⟨areaIndex (3,7,8),true,(1996/15625)⟩, ⟨areaIndex (3,7,9),true,(32507/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 37, 12, 5, 158, 43, 123],⟨areaIndex (1,2,8),true,(55591/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[2, 38, 13, 6, 226, 54, 31],⟨areaIndex (1,3,8),true,(267251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[3, 39, 14, 7, 218, 53, 11],⟨areaIndex (2,3,8),true,(132343/500000)⟩⟩, .regular ⟨.polynomial 36,[221, 13],⟨areaIndex (1,3,5),true,(363797/500000)⟩⟩,
   .regular ⟨.polynomial 37,[222, 16],⟨areaIndex (1,4,5),true,(352243/500000)⟩⟩, .regular ⟨.polynomial 38,[41, 15],⟨areaIndex (2,3,5),true,(376737/500000)⟩⟩,
   .regular ⟨.polynomial 0,[42, 18],⟨areaIndex (2,4,5),true,(365183/500000)⟩⟩, .regular ⟨.polynomial 40,[39, 15, 209],⟨areaIndex (0,3,5),true,(59831/125000)⟩⟩,
   .regular ⟨.polynomial 41,[245, 238, 19],⟨areaIndex (0,3,9),true,(69707/200000)⟩⟩, .regular ⟨.polynomial 42,[12, 227, 46],⟨areaIndex (1,5,8),true,(336407/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[141, 7, 212],⟨areaIndex (2,5,8),false,(274657/500000)⟩⟩, .regular ⟨.polynomial 43,[16, 23, 48],⟨areaIndex (4,5,7),true,(333469/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(333469/1000000)⟩, ⟨areaIndex (2,5,8),false,(274657/500000)⟩, ⟨areaIndex (1,5,8),true,(336407/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(69707/200000)⟩, ⟨areaIndex (0,3,5),true,(59831/125000)⟩, ⟨areaIndex (2,4,5),true,(365183/500000)⟩,
   ⟨areaIndex (2,3,5),true,(376737/500000)⟩, ⟨areaIndex (1,4,5),true,(352243/500000)⟩, ⟨areaIndex (1,3,5),true,(363797/500000)⟩,
   ⟨areaIndex (2,3,8),true,(132343/500000)⟩, ⟨areaIndex (1,3,8),true,(267251/1000000)⟩, ⟨areaIndex (1,2,8),true,(55591/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 44,[256, 5, 29, 170, 200],⟨areaIndex (1,2,5),true,(135079/1000000)⟩⟩, .regular ⟨.polynomial 10,[0, 225, 239, 7, 184],⟨areaIndex (1,2,3),true,(118797/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[253, 218, 247, 230, 21],⟨areaIndex (0,3,4),true,(44927/250000)⟩⟩, .regular ⟨.polynomial 45,[32, 217, 7, 36, 146],⟨areaIndex (0,5,8),true,(107529/500000)⟩⟩,
   .regular ⟨.polynomial 13,[3, 4, 11, 224, 189],⟨areaIndex (1,5,7),true,(125413/1000000)⟩⟩, .regular ⟨.polynomial 14,[10, 219, 38, 223, 148],⟨areaIndex (4,5,8),true,(108933/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[1, 50, 236, 10, 8, 255, 212],⟨areaIndex (5,7,8),true,(65311/500000)⟩⟩, .regular ⟨.polynomial 16,[142, 252, 237, 258, 18, 52, 212],⟨areaIndex (2,7,8),true,(60339/500000)⟩⟩,
   .regular ⟨.polynomial 20,[15, 232, 218, 6, 239, 236, 151],⟨areaIndex (1,4,9),true,(71121/500000)⟩⟩, .regular ⟨.polynomial 52,[239, 38, 52, 8, 47, 229, 10],⟨areaIndex (0,1,7),true,(73187/500000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 230, 36, 39, 259, 15, 153],⟨areaIndex (0,4,7),true,(28573/200000)⟩⟩, .regular ⟨.polynomial 22,[8, 44, 227, 40, 256, 17, 196],⟨areaIndex (0,3,8),true,(94077/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(94077/500000)⟩, ⟨areaIndex (0,4,7),true,(28573/200000)⟩, ⟨areaIndex (0,1,7),true,(73187/500000)⟩,
   ⟨areaIndex (1,4,9),true,(71121/500000)⟩, ⟨areaIndex (2,7,8),true,(60339/500000)⟩, ⟨areaIndex (5,7,8),true,(65311/500000)⟩,
   ⟨areaIndex (4,5,8),true,(108933/1000000)⟩, ⟨areaIndex (1,5,7),true,(125413/1000000)⟩, ⟨areaIndex (0,5,8),true,(107529/500000)⟩,
   ⟨areaIndex (0,3,4),true,(44927/250000)⟩, ⟨areaIndex (1,2,3),true,(118797/1000000)⟩, ⟨areaIndex (1,2,5),true,(135079/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 53,[1, 45, 36, 41, 257, 232, 197],⟨areaIndex (0,7,8),true,(10973/100000)⟩⟩, .regular ⟨.polynomial 23,[35, 12, 243, 19, 23, 233, 14],⟨areaIndex (1,3,7),true,(204223/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[38, 13, 244, 19, 54, 234, 15],⟨areaIndex (1,4,7),true,(90009/500000)⟩⟩, .regular ⟨.polynomial 47,[0, 229, 39, 23, 245, 233, 29],⟨areaIndex (1,4,8),true,(184549/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[43, 230, 40, 22, 8, 234, 30],⟨areaIndex (2,4,8),true,(102513/500000)⟩⟩, .regular ⟨.polynomial 54,[7, 4, 247],⟨areaIndex (0,1,8),true,(21819/62500)⟩⟩,
   .regular ⟨.polynomial 28,[6, 14, 232],⟨areaIndex (0,3,5),true,(124053/250000)⟩⟩, .regular ⟨.polynomial 55,[264, 15, 13],⟨areaIndex (0,4,5),true,(416991/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[9, 262, 45],⟨areaIndex (0,4,9),true,(198719/500000)⟩⟩, .regular ⟨.polynomial 50,[211, 5, 15],⟨areaIndex (1,5,8),false,(117619/200000)⟩⟩,
   .regular ⟨.polynomial 30,[242, 14, 15],⟨areaIndex (2,5,8),true,(3443/10000)⟩⟩, .regular ⟨.polynomial 31,[237, 45, 16],⟨areaIndex (3,5,7),true,(175683/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(175683/500000)⟩, ⟨areaIndex (2,5,8),true,(3443/10000)⟩, ⟨areaIndex (1,5,8),false,(117619/200000)⟩,
   ⟨areaIndex (0,4,9),true,(198719/500000)⟩, ⟨areaIndex (0,4,5),true,(416991/1000000)⟩, ⟨areaIndex (0,3,5),true,(124053/250000)⟩,
   ⟨areaIndex (0,1,8),true,(21819/62500)⟩, ⟨areaIndex (2,4,8),true,(102513/500000)⟩, ⟨areaIndex (1,4,8),true,(184549/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(90009/500000)⟩, ⟨areaIndex (1,3,7),true,(204223/1000000)⟩, ⟨areaIndex (0,7,8),true,(10973/100000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 32,[18, 48, 17],⟨areaIndex (4,5,7),true,(344191/1000000)⟩⟩, .support 51 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [8, 43] ⟨areaIndex (4,8,9),true,(22759/200000)⟩,
   .regular ⟨.polynomial 34,[6],⟨areaIndex (0,2,5),true,(416991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[230, 257, 14, 17, 231, 39],⟨areaIndex (0,5,7),false,(230441/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[231, 258, 15, 18, 279, 198, 11],⟨areaIndex (2,4,7),true,(246857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[232, 259, 16, 19, 26, 266, 245],⟨areaIndex (3,4,7),true,(117939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[233, 260, 17, 20, 9, 21, 4],⟨areaIndex (4,7,9),true,(166991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[232, 52, 280, 47, 276, 14, 247],⟨areaIndex (4,7,8),true,(105087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[232, 3, 21, 48, 35, 256, 247],⟨areaIndex (3,7,9),true,(82277/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[228, 27, 29, 278, 282, 3, 9],⟨areaIndex (3,7,8),true,(130879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[224, 9, 29, 19, 224],⟨areaIndex (1,5,7),false,(44671/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[13, 28, 265, 30, 33, 41, 44],⟨areaIndex (2,3,7),true,(125137/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(125137/500000)⟩, ⟨areaIndex (1,5,7),false,(44671/125000)⟩, ⟨areaIndex (3,7,8),true,(130879/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(82277/500000)⟩, ⟨areaIndex (4,7,8),true,(105087/1000000)⟩, ⟨areaIndex (4,7,9),true,(166991/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(117939/1000000)⟩, ⟨areaIndex (2,4,7),true,(246857/1000000)⟩, ⟨areaIndex (0,5,7),false,(230441/500000)⟩,
   ⟨areaIndex (0,2,5),true,(416991/1000000)⟩, ⟨areaIndex (4,8,9),true,(22759/200000)⟩, ⟨areaIndex (4,5,7),true,(344191/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[179, 12, 256, 0, 264, 221],⟨areaIndex (2,4,7),false,(109381/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, false⟩,[180, 13, 257, 1, 223, 218],⟨areaIndex (3,7,9),false,(499413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[181, 252, 15, 47, 11, 19],⟨areaIndex (0,5,8),true,(2889/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[182, 253, 16, 48, 267, 224],⟨areaIndex (2,4,8),false,(411581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[183, 254, 17, 49, 226, 223],⟨areaIndex (2,8,9),false,(448959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[184, 255, 18, 50, 227, 222],⟨areaIndex (3,8,9),false,(43907/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[185, 256, 19, 51, 47, 260],⟨areaIndex (4,5,8),true,(110191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[228, 18, 263, 14, 294, 16],⟨areaIndex (0,2,7),true,(190929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,5, true⟩,[229, 19, 264, 15, 43, 51],⟨areaIndex (1,5,7),true,(7941/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[230, 20, 265, 16, 188, 263],⟨areaIndex (3,5,7),false,(136883/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[231, 21, 266, 17, 231],⟨areaIndex (4,5,7),false,(13543/25000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[0, 40, 15, 4, 242, 19],⟨areaIndex (0,5,8),false,(561313/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(561313/1000000)⟩, ⟨areaIndex (4,5,7),false,(13543/25000)⟩, ⟨areaIndex (3,5,7),false,(136883/250000)⟩,
   ⟨areaIndex (1,5,7),true,(7941/62500)⟩, ⟨areaIndex (0,2,7),true,(190929/1000000)⟩, ⟨areaIndex (4,5,8),true,(110191/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(43907/100000)⟩, ⟨areaIndex (2,8,9),false,(448959/1000000)⟩, ⟨areaIndex (2,4,8),false,(411581/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(2889/12500)⟩, ⟨areaIndex (3,7,9),false,(499413/1000000)⟩, ⟨areaIndex (2,4,7),false,(109381/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 41, 16, 5, 218, 47, 183],⟨areaIndex (1,2,8),true,(56399/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[2, 42, 17, 6, 286, 57, 35],⟨areaIndex (1,3,8),true,(54079/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[3, 43, 18, 7, 278, 56, 14],⟨areaIndex (2,3,8),true,(134217/500000)⟩⟩, .regular ⟨.polynomial 36,[281, 17],⟨areaIndex (1,3,5),true,(730729/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[282, 20],⟨areaIndex (1,4,5),true,(704937/1000000)⟩⟩, .regular ⟨.polynomial 38,[45, 19],⟨areaIndex (2,3,5),true,(758407/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[46, 22],⟨areaIndex (2,4,5),true,(146523/200000)⟩⟩, .regular ⟨.polynomial 40,[43, 16, 269],⟨areaIndex (0,3,5),true,(256137/500000)⟩⟩,
   .regular ⟨.polynomial 41,[305, 298, 23],⟨areaIndex (0,3,9),true,(175277/500000)⟩⟩, .regular ⟨.polynomial 42,[12, 287, 50],⟨areaIndex (1,5,8),true,(175339/500000)⟩⟩,
   .regular ⟨.polynomial 2,[201, 7, 272],⟨areaIndex (2,5,8),false,(272783/500000)⟩⟩, .regular ⟨.polynomial 56,[273, 25, 52],⟨areaIndex (3,5,7),true,(354501/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(354501/1000000)⟩, ⟨areaIndex (2,5,8),false,(272783/500000)⟩, ⟨areaIndex (1,5,8),true,(175339/500000)⟩,
   ⟨areaIndex (0,3,9),true,(175277/500000)⟩, ⟨areaIndex (0,3,5),true,(256137/500000)⟩, ⟨areaIndex (2,4,5),true,(146523/200000)⟩,
   ⟨areaIndex (2,3,5),true,(758407/1000000)⟩, ⟨areaIndex (1,4,5),true,(704937/1000000)⟩, ⟨areaIndex (1,3,5),true,(730729/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(134217/500000)⟩, ⟨areaIndex (1,3,8),true,(54079/200000)⟩, ⟨areaIndex (1,2,8),true,(56399/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 43,[17, 28, 53],⟨areaIndex (4,5,7),true,(3459/10000)⟩⟩, .regular ⟨.polynomial 44,[317, 6, 34, 231, 261],⟨areaIndex (1,2,5),true,(139571/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 286, 300, 8, 245],⟨areaIndex (1,2,3),true,(120057/1000000)⟩⟩, .regular ⟨.polynomial 11,[314, 279, 308, 291, 23],⟨areaIndex (0,3,4),true,(92807/500000)⟩⟩,
   .regular ⟨.polynomial 45,[37, 278, 8, 41, 207],⟨areaIndex (0,5,8),true,(237217/1000000)⟩⟩, .regular ⟨.polynomial 57,[3, 5, 13, 285, 208],⟨areaIndex (1,5,7),true,(129477/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 280, 43, 284, 209],⟨areaIndex (4,5,8),true,(55211/500000)⟩⟩, .regular ⟨.polynomial 58,[32, 30, 52, 287, 6],⟨areaIndex (1,2,7),false,(40363/100000)⟩⟩,
   .regular ⟨.polynomial 46,[2, 56, 298, 12, 10, 317, 274],⟨areaIndex (5,7,8),true,(34833/250000)⟩⟩, .regular ⟨.polynomial 16,[204, 314, 299, 320, 20, 58, 274],⟨areaIndex (2,7,8),true,(7611/62500)⟩⟩,
   .regular ⟨.polynomial 20,[17, 294, 280, 7, 301, 298, 213],⟨areaIndex (1,4,9),true,(142711/1000000)⟩⟩, .regular ⟨.polynomial 52,[301, 44, 58, 9, 53, 291, 12],⟨areaIndex (0,1,7),true,(19833/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(19833/125000)⟩, ⟨areaIndex (1,4,9),true,(142711/1000000)⟩, ⟨areaIndex (2,7,8),true,(7611/62500)⟩,
   ⟨areaIndex (5,7,8),true,(34833/250000)⟩, ⟨areaIndex (1,2,7),false,(40363/100000)⟩, ⟨areaIndex (4,5,8),true,(55211/500000)⟩,
   ⟨areaIndex (1,5,7),true,(129477/1000000)⟩, ⟨areaIndex (0,5,8),true,(237217/1000000)⟩, ⟨areaIndex (0,3,4),true,(92807/500000)⟩,
   ⟨areaIndex (1,2,3),true,(120057/1000000)⟩, ⟨areaIndex (1,2,5),true,(139571/1000000)⟩, ⟨areaIndex (4,5,7),true,(3459/10000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 21,[8, 292, 42, 45, 321, 17, 215],⟨areaIndex (0,4,7),true,(148373/1000000)⟩⟩, .regular ⟨.polynomial 22,[9, 50, 289, 46, 318, 19, 258],⟨areaIndex (0,3,8),true,(196487/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[1, 51, 42, 47, 319, 294, 259],⟨areaIndex (0,7,8),true,(14683/125000)⟩⟩, .regular ⟨.polynomial 23,[41, 13, 305, 21, 25, 295, 16],⟨areaIndex (1,3,7),true,(208857/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[44, 14, 306, 21, 60, 296, 17],⟨areaIndex (1,4,7),true,(45807/250000)⟩⟩, .regular ⟨.polynomial 47,[0, 291, 45, 25, 307, 295, 31],⟨areaIndex (1,4,8),true,(37433/200000)⟩⟩,
   .regular ⟨.polynomial 48,[49, 292, 46, 24, 8, 296, 32],⟨areaIndex (2,4,8),true,(208173/1000000)⟩⟩, .regular ⟨.polynomial 26,[335, 47, 249, 4, 330, 309, 284],⟨areaIndex (2,7,8),true,(121907/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[8, 5, 310],⟨areaIndex (0,1,8),true,(46141/125000)⟩⟩, .regular ⟨.polynomial 28,[7, 16, 295],⟨areaIndex (0,3,5),true,(32919/62500)⟩⟩,
   .regular ⟨.polynomial 55,[327, 17, 15],⟨areaIndex (0,4,5),true,(440639/1000000)⟩⟩, .regular ⟨.polynomial 49,[10, 325, 52],⟨areaIndex (0,4,9),true,(102091/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(102091/250000)⟩, ⟨areaIndex (0,4,5),true,(440639/1000000)⟩, ⟨areaIndex (0,3,5),true,(32919/62500)⟩,
   ⟨areaIndex (0,1,8),true,(46141/125000)⟩, ⟨areaIndex (2,7,8),true,(121907/1000000)⟩, ⟨areaIndex (2,4,8),true,(208173/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(37433/200000)⟩, ⟨areaIndex (1,4,7),true,(45807/250000)⟩, ⟨areaIndex (1,3,7),true,(208857/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(14683/125000)⟩, ⟨areaIndex (0,3,8),true,(196487/1000000)⟩, ⟨areaIndex (0,4,7),true,(148373/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 59,[16, 7, 47],⟨areaIndex (1,2,4),false,(328963/500000)⟩⟩, .regular ⟨.polynomial 50,[275, 7, 18],⟨areaIndex (1,5,8),false,(58399/100000)⟩⟩,
   .regular ⟨.polynomial 30,[306, 6, 17],⟨areaIndex (2,5,8),true,(354239/1000000)⟩⟩, .regular ⟨.polynomial 31,[301, 53, 18],⟨areaIndex (3,5,7),true,(363211/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[21, 56, 19],⟨areaIndex (4,5,7),true,(354841/1000000)⟩⟩, .support 60 ⟨areaIndex (1,3,7), areaIndex (3,7,9), areaIndex (1,7,9), (1023/1000)⟩ [13, 51] ⟨areaIndex (1,7,9),true,(6681/62500)⟩,
   .support 61 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [40, 48] ⟨areaIndex (1,8,9),true,(154341/1000000)⟩, .support 51 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [12, 50] ⟨areaIndex (4,8,9),true,(116813/1000000)⟩,
   .regular ⟨.polynomial 34,[9],⟨areaIndex (0,2,5),true,(440639/1000000)⟩⟩, .regular ⟨.polynomial 62,[38],⟨areaIndex (2,3,4),false,(53477/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[297, 324, 19, 22, 298, 46],⟨areaIndex (0,5,7),false,(1833/4000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[298, 325, 20, 23, 346, 265, 16],⟨areaIndex (2,4,7),true,(249383/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(249383/1000000)⟩, ⟨areaIndex (0,5,7),false,(1833/4000)⟩, ⟨areaIndex (2,3,4),false,(53477/200000)⟩,
   ⟨areaIndex (0,2,5),true,(440639/1000000)⟩, ⟨areaIndex (4,8,9),true,(116813/1000000)⟩, ⟨areaIndex (1,8,9),true,(154341/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(6681/62500)⟩, ⟨areaIndex (4,5,7),true,(354841/1000000)⟩, ⟨areaIndex (3,5,7),true,(363211/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(354239/1000000)⟩, ⟨areaIndex (1,5,8),false,(58399/100000)⟩, ⟨areaIndex (1,2,4),false,(328963/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[299, 326, 21, 24, 32, 333, 312],⟨areaIndex (3,4,7),true,(119663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[300, 327, 22, 25, 13, 26, 5],⟨areaIndex (4,7,9),true,(21399/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[299, 62, 347, 54, 343, 19, 314],⟨areaIndex (4,7,8),true,(105427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[299, 3, 26, 55, 42, 323, 314],⟨areaIndex (3,7,9),true,(165857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[295, 33, 35, 345, 349, 3, 12],⟨areaIndex (3,7,8),true,(66769/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[291, 12, 35, 24, 291],⟨areaIndex (1,5,7),false,(85877/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[16, 33, 332, 36, 39, 48, 51],⟨areaIndex (2,3,7),true,(25461/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[246, 15, 323, 0, 41, 51],⟨areaIndex (1,5,7),true,(130817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[247, 16, 324, 1, 332, 289],⟨areaIndex (2,4,7),false,(426011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, false⟩,[248, 17, 325, 2, 291, 286],⟨areaIndex (3,7,9),false,(491997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[249, 320, 19, 55, 13, 24],⟨areaIndex (0,5,8),true,(250891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[250, 321, 20, 56, 250],⟨areaIndex (2,3,8),false,(459761/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(459761/1000000)⟩, ⟨areaIndex (0,5,8),true,(250891/1000000)⟩, ⟨areaIndex (3,7,9),false,(491997/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(426011/1000000)⟩, ⟨areaIndex (1,5,7),true,(130817/1000000)⟩, ⟨areaIndex (2,3,7),true,(25461/100000)⟩,
   ⟨areaIndex (1,5,7),false,(85877/250000)⟩, ⟨areaIndex (3,7,8),true,(66769/500000)⟩, ⟨areaIndex (3,7,9),true,(165857/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(105427/1000000)⟩, ⟨areaIndex (4,7,9),true,(21399/125000)⟩, ⟨areaIndex (3,4,7),true,(119663/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[251, 322, 21, 57, 336, 293],⟨areaIndex (2,4,8),false,(400623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[252, 323, 22, 58, 295, 292],⟨areaIndex (2,8,9),false,(221949/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[253, 324, 23, 59, 296, 291],⟨areaIndex (3,8,9),false,(430287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[254, 325, 24, 60, 56, 329],⟨areaIndex (4,5,8),true,(111441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[297, 23, 332, 16, 363, 19],⟨areaIndex (0,2,7),true,(198813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[298, 24, 333, 17, 256, 331],⟨areaIndex (3,5,7),false,(544933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[299, 25, 334, 18, 299],⟨areaIndex (4,5,7),false,(269597/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[0, 46, 16, 3, 310, 20],⟨areaIndex (0,5,8),false,(34909/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 47, 17, 4, 286, 54, 251],⟨areaIndex (1,2,8),true,(114333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[2, 48, 18, 5, 354, 65, 41],⟨areaIndex (1,3,8),true,(136527/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[3, 49, 19, 6, 346, 64, 15],⟨areaIndex (2,3,8),true,(33963/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,7, false⟩,[4, 50, 20, 7, 14, 339],⟨areaIndex (2,7,8),false,(236483/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,7,8),false,(236483/1000000)⟩, ⟨areaIndex (2,3,8),true,(33963/125000)⟩, ⟨areaIndex (1,3,8),true,(136527/500000)⟩,
   ⟨areaIndex (1,2,8),true,(114333/1000000)⟩, ⟨areaIndex (0,5,8),false,(34909/62500)⟩, ⟨areaIndex (4,5,7),false,(269597/500000)⟩,
   ⟨areaIndex (3,5,7),false,(544933/1000000)⟩, ⟨areaIndex (0,2,7),true,(198813/1000000)⟩, ⟨areaIndex (4,5,8),true,(111441/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(430287/1000000)⟩, ⟨areaIndex (2,8,9),false,(221949/500000)⟩, ⟨areaIndex (2,4,8),false,(400623/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 36,[350, 19],⟨areaIndex (1,3,5),true,(183347/250000)⟩⟩, .regular ⟨.polynomial 37,[351, 22],⟨areaIndex (1,4,5),true,(705277/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[42, 21],⟨areaIndex (2,3,5),true,(152459/200000)⟩⟩, .regular ⟨.polynomial 0,[43, 24],⟨areaIndex (2,4,5),true,(91773/125000)⟩⟩,
   .regular ⟨.polynomial 40,[50, 17, 338],⟨areaIndex (0,3,5),true,(270189/500000)⟩⟩, .regular ⟨.polynomial 41,[374, 367, 25],⟨areaIndex (0,3,9),true,(351857/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[53, 368, 28],⟨areaIndex (0,4,9),true,(82513/200000)⟩⟩, .regular ⟨.polynomial 42,[23, 357, 58],⟨areaIndex (1,5,8),true,(363149/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[271, 9, 342],⟨areaIndex (2,5,8),false,(67787/125000)⟩⟩, .regular ⟨.polynomial 56,[343, 28, 60],⟨areaIndex (3,5,7),true,(36587/100000)⟩⟩,
   .regular ⟨.polynomial 43,[18, 31, 61],⟨areaIndex (4,5,7),true,(1781/5000)⟩⟩, .regular ⟨.polynomial 64,[387, 8, 38, 68, 332],⟨areaIndex (1,2,5),true,(35907/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(35907/250000)⟩, ⟨areaIndex (4,5,7),true,(1781/5000)⟩, ⟨areaIndex (3,5,7),true,(36587/100000)⟩,
   ⟨areaIndex (2,5,8),false,(67787/125000)⟩, ⟨areaIndex (1,5,8),true,(363149/1000000)⟩, ⟨areaIndex (0,4,9),true,(82513/200000)⟩,
   ⟨areaIndex (0,3,9),true,(351857/1000000)⟩, ⟨areaIndex (0,3,5),true,(270189/500000)⟩, ⟨areaIndex (2,4,5),true,(91773/125000)⟩,
   ⟨areaIndex (2,3,5),true,(152459/200000)⟩, ⟨areaIndex (1,4,5),true,(705277/1000000)⟩, ⟨areaIndex (1,3,5),true,(183347/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 8,[388, 353, 383, 370, 47],⟨areaIndex (0,2,9),true,(112521/1000000)⟩⟩, .regular ⟨.polynomial 65,[40, 357, 0, 10, 334],⟨areaIndex (2,5,9),true,(147061/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[2, 358, 372, 11, 317],⟨areaIndex (1,2,3),true,(121119/1000000)⟩⟩, .regular ⟨.polynomial 66,[363, 1, 359, 11, 278],⟨areaIndex (2,4,9),true,(94481/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[13, 351, 360, 354, 42],⟨areaIndex (3,5,9),true,(148741/500000)⟩⟩, .regular ⟨.polynomial 11,[388, 353, 382, 365, 28],⟨areaIndex (0,3,4),true,(190691/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[45, 352, 13, 51, 281],⟨areaIndex (0,5,8),true,(256231/1000000)⟩⟩, .regular ⟨.polynomial 57,[7, 9, 18, 359, 282],⟨areaIndex (1,5,7),true,(26627/200000)⟩⟩,
   .regular ⟨.polynomial 58,[38, 35, 63, 360, 9],⟨areaIndex (1,2,7),false,(362993/1000000)⟩⟩, .regular ⟨.polynomial 68,[62, 355, 54, 357, 33],⟨areaIndex (4,5,8),true,(28441/250000)⟩⟩,
   .regular ⟨.polynomial 46,[2, 68, 372, 17, 14, 391, 348],⟨areaIndex (5,7,8),true,(2293/15625)⟩⟩, .regular ⟨.polynomial 16,[278, 388, 373, 394, 26, 70, 348],⟨areaIndex (2,7,8),true,(61459/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(61459/500000)⟩, ⟨areaIndex (5,7,8),true,(2293/15625)⟩, ⟨areaIndex (4,5,8),true,(28441/250000)⟩,
   ⟨areaIndex (1,2,7),false,(362993/1000000)⟩, ⟨areaIndex (1,5,7),true,(26627/200000)⟩, ⟨areaIndex (0,5,8),true,(256231/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(190691/1000000)⟩, ⟨areaIndex (3,5,9),true,(148741/500000)⟩, ⟨areaIndex (2,4,9),true,(94481/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(121119/1000000)⟩, ⟨areaIndex (2,5,9),true,(147061/1000000)⟩, ⟨areaIndex (0,2,9),true,(112521/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 69,[374, 17, 53, 71, 54, 389, 349],⟨areaIndex (7,8,9),true,(5987/62500)⟩⟩, .regular ⟨.polynomial 20,[23, 369, 355, 10, 376, 373, 288],⟨areaIndex (1,4,9),true,(71551/500000)⟩⟩,
   .regular ⟨.polynomial 52,[376, 53, 71, 14, 65, 366, 17],⟨areaIndex (0,1,7),true,(169979/1000000)⟩⟩, .regular ⟨.polynomial 21,[9, 367, 50, 54, 396, 23, 290],⟨areaIndex (0,4,7),true,(152967/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 61, 364, 55, 393, 25, 333],⟨areaIndex (0,3,8),true,(8141/40000)⟩⟩, .regular ⟨.polynomial 53,[1, 62, 50, 56, 394, 369, 334],⟨areaIndex (0,7,8),true,(30993/250000)⟩⟩,
   .regular ⟨.polynomial 23,[49, 18, 380, 27, 32, 370, 21],⟨areaIndex (1,3,7),true,(106461/500000)⟩⟩, .regular ⟨.polynomial 24,[52, 19, 381, 27, 73, 371, 22],⟨areaIndex (1,4,7),true,(185927/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[0, 366, 53, 31, 382, 370, 38],⟨areaIndex (1,4,8),true,(189489/1000000)⟩⟩, .regular ⟨.polynomial 48,[57, 367, 54, 30, 9, 371, 39],⟨areaIndex (2,4,8),true,(211017/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[410, 55, 324, 4, 405, 384, 359],⟨areaIndex (2,7,8),true,(61551/500000)⟩⟩, .regular ⟨.polynomial 70,[411, 10, 393, 5, 22, 385, 35],⟨areaIndex (0,1,9),true,(5227/40000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(5227/40000)⟩, ⟨areaIndex (2,7,8),true,(61551/500000)⟩, ⟨areaIndex (2,4,8),true,(211017/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(189489/1000000)⟩, ⟨areaIndex (1,4,7),true,(185927/1000000)⟩, ⟨areaIndex (1,3,7),true,(106461/500000)⟩,
   ⟨areaIndex (0,7,8),true,(30993/250000)⟩, ⟨areaIndex (0,3,8),true,(8141/40000)⟩, ⟨areaIndex (0,4,7),true,(152967/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(169979/1000000)⟩, ⟨areaIndex (1,4,9),true,(71551/500000)⟩, ⟨areaIndex (7,8,9),true,(5987/62500)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 54,[9, 6, 386],⟨areaIndex (0,1,8),true,(386951/1000000)⟩⟩, .regular ⟨.polynomial 28,[8, 18, 371],⟨areaIndex (0,3,5),true,(138189/250000)⟩⟩,
   .regular ⟨.polynomial 55,[403, 19, 16],⟨areaIndex (0,4,5),true,(92599/200000)⟩⟩, .regular ⟨.polynomial 49,[11, 401, 61],⟨areaIndex (0,4,9),true,(417159/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[19, 8, 55],⟨areaIndex (1,2,4),false,(603077/1000000)⟩⟩, .regular ⟨.polynomial 50,[351, 8, 19],⟨areaIndex (1,5,8),false,(144581/250000)⟩⟩,
   .regular ⟨.polynomial 71,[22, 392, 19],⟨areaIndex (1,5,8),true,(372887/1000000)⟩⟩, .regular ⟨.polynomial 30,[383, 8, 20],⟨areaIndex (2,5,8),true,(181427/500000)⟩⟩,
   .regular ⟨.polynomial 31,[378, 63, 21],⟨areaIndex (3,5,7),true,(37329/100000)⟩⟩, .regular ⟨.polynomial 32,[23, 66, 22],⟨areaIndex (4,5,7),true,(365943/1000000)⟩⟩,
   .support 60 ⟨areaIndex (1,3,7), areaIndex (3,7,9), areaIndex (1,7,9), (1023/1000)⟩ [15, 60] ⟨areaIndex (1,7,9),true,(2763/25000)⟩, .support 61 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [49, 56] ⟨areaIndex (1,8,9),true,(158203/1000000)⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(158203/1000000)⟩, ⟨areaIndex (1,7,9),true,(2763/25000)⟩, ⟨areaIndex (4,5,7),true,(365943/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(37329/100000)⟩, ⟨areaIndex (2,5,8),true,(181427/500000)⟩, ⟨areaIndex (1,5,8),true,(372887/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(144581/250000)⟩, ⟨areaIndex (1,2,4),false,(603077/1000000)⟩, ⟨areaIndex (0,4,9),true,(417159/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(92599/200000)⟩, ⟨areaIndex (0,3,5),true,(138189/250000)⟩, ⟨areaIndex (0,1,8),true,(386951/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.support 51 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [14, 58] ⟨areaIndex (4,8,9),true,(29863/250000)⟩, .regular ⟨.polynomial 34,[10],⟨areaIndex (0,2,5),true,(92599/200000)⟩⟩,
   .regular ⟨.polynomial 62,[46],⟨areaIndex (2,3,4),false,(33227/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[374, 401, 21, 24, 375, 55],⟨areaIndex (0,5,7),false,(45607/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[375, 402, 22, 25, 423, 342, 18],⟨areaIndex (2,4,7),true,(50363/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[376, 403, 23, 26, 35, 410, 389],⟨areaIndex (3,4,7),true,(121131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[377, 404, 24, 27, 14, 28, 5],⟨areaIndex (4,7,9),true,(34933/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[376, 72, 424, 62, 420, 21, 391],⟨areaIndex (4,7,8),true,(52867/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[376, 3, 28, 63, 50, 400, 391],⟨areaIndex (3,7,9),true,(8347/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[372, 35, 38, 422, 426, 3, 12],⟨areaIndex (3,7,8),true,(27177/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[373, 36, 39, 423, 52, 393, 41],⟨areaIndex (3,8,9),true,(77731/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[369, 13, 39, 27, 369],⟨areaIndex (1,5,7),false,(329707/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(329707/1000000)⟩, ⟨areaIndex (3,8,9),true,(77731/500000)⟩, ⟨areaIndex (3,7,8),true,(27177/200000)⟩,
   ⟨areaIndex (3,7,9),true,(8347/50000)⟩, ⟨areaIndex (4,7,8),true,(52867/500000)⟩, ⟨areaIndex (4,7,9),true,(34933/200000)⟩,
   ⟨areaIndex (3,4,7),true,(121131/1000000)⟩, ⟨areaIndex (2,4,7),true,(50363/200000)⟩, ⟨areaIndex (0,5,7),false,(45607/100000)⟩,
   ⟨areaIndex (2,3,4),false,(33227/125000)⟩, ⟨areaIndex (0,2,5),true,(92599/200000)⟩, ⟨areaIndex (4,8,9),true,(29863/250000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[18, 37, 410, 40, 45, 57, 61],⟨areaIndex (2,3,7),true,(64723/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[324, 16, 401, 0, 49, 60],⟨areaIndex (1,5,7),true,(13431/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[325, 17, 402, 1, 410, 367],⟨areaIndex (2,4,7),false,(83243/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, false⟩,[326, 18, 403, 2, 369, 364],⟨areaIndex (3,7,9),false,(60711/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[327, 398, 20, 65, 14, 26],⟨areaIndex (0,5,8),true,(4197/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[328, 399, 21, 66, 328],⟨areaIndex (2,3,8),false,(225573/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[329, 400, 22, 67, 414, 371],⟨areaIndex (2,4,8),false,(3129/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[330, 401, 23, 68, 373, 370],⟨areaIndex (2,8,9),false,(439511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[331, 402, 24, 69, 374, 369],⟨areaIndex (3,8,9),false,(422673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[374, 23, 409, 16, 440, 19],⟨areaIndex (0,2,7),true,(41283/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[375, 24, 410, 17, 333, 408],⟨areaIndex (3,5,7),false,(542431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[376, 25, 411, 18, 376],⟨areaIndex (4,5,7),false,(268381/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(268381/500000)⟩, ⟨areaIndex (3,5,7),false,(542431/1000000)⟩, ⟨areaIndex (0,2,7),true,(41283/200000)⟩,
   ⟨areaIndex (3,8,9),false,(422673/1000000)⟩, ⟨areaIndex (2,8,9),false,(439511/1000000)⟩, ⟨areaIndex (2,4,8),false,(3129/8000)⟩,
   ⟨areaIndex (2,3,8),false,(225573/500000)⟩, ⟨areaIndex (0,5,8),true,(4197/15625)⟩, ⟨areaIndex (3,7,9),false,(60711/125000)⟩,
   ⟨areaIndex (2,4,7),false,(83243/200000)⟩, ⟨areaIndex (1,5,7),true,(13431/100000)⟩, ⟨areaIndex (2,3,7),true,(64723/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[0, 49, 16, 50, 387, 20],⟨areaIndex (0,5,8),false,(555279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 50, 17, 51, 363, 61, 328],⟨areaIndex (1,2,8),true,(115713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[2, 51, 18, 52, 431, 73, 43],⟨areaIndex (1,3,8),true,(137813/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[3, 52, 19, 53, 423, 72, 14],⟨areaIndex (2,3,8),true,(275027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,7, false⟩,[4, 53, 20, 54, 13, 416],⟨areaIndex (2,7,8),false,(227693/1000000)⟩⟩, .regular ⟨.polynomial 37,[427, 21],⟨areaIndex (1,4,5),true,(44099/62500)⟩⟩,
   .regular ⟨.polynomial 38,[43, 20],⟨areaIndex (2,3,5),true,(765837/1000000)⟩⟩, .regular ⟨.polynomial 0,[44, 23],⟨areaIndex (2,4,5),true,(367843/500000)⟩⟩,
   .regular ⟨.polynomial 40,[51, 15, 414],⟨areaIndex (0,3,5),true,(565133/1000000)⟩⟩, .regular ⟨.polynomial 41,[450, 443, 24],⟨areaIndex (0,3,9),true,(17647/50000)⟩⟩,
   .regular ⟨.polynomial 72,[447, 17, 60],⟨areaIndex (0,4,5),true,(118843/250000)⟩⟩, .regular ⟨.polynomial 63,[55, 445, 28],⟨areaIndex (0,4,9),true,(52579/125000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(52579/125000)⟩, ⟨areaIndex (0,4,5),true,(118843/250000)⟩, ⟨areaIndex (0,3,9),true,(17647/50000)⟩,
   ⟨areaIndex (0,3,5),true,(565133/1000000)⟩, ⟨areaIndex (2,4,5),true,(367843/500000)⟩, ⟨areaIndex (2,3,5),true,(765837/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(44099/62500)⟩, ⟨areaIndex (2,7,8),false,(227693/1000000)⟩, ⟨areaIndex (2,3,8),true,(275027/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(137813/500000)⟩, ⟨areaIndex (1,2,8),true,(115713/1000000)⟩, ⟨areaIndex (0,5,8),false,(555279/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 73,[9, 41, 418],⟨areaIndex (1,3,5),true,(741513/1000000)⟩⟩, .regular ⟨.polynomial 42,[23, 435, 62],⟨areaIndex (1,5,8),true,(187031/500000)⟩⟩,
   .regular ⟨.polynomial 2,[349, 10, 420],⟨areaIndex (2,5,8),false,(538973/1000000)⟩⟩, .regular ⟨.polynomial 56,[421, 29, 64],⟨areaIndex (3,5,7),true,(375637/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[66, 32, 65],⟨areaIndex (4,5,7),true,(293/800)⟩⟩, .regular ⟨.polynomial 64,[465, 10, 39, 74, 410],⟨areaIndex (1,2,5),true,(29539/200000)⟩⟩,
   .regular ⟨.polynomial 8,[466, 74, 461, 448, 49],⟨areaIndex (0,2,9),true,(122983/1000000)⟩⟩, .regular ⟨.polynomial 8,[467, 75, 462, 449, 409],⟨areaIndex (1,2,4),true,(131927/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[42, 436, 1, 13, 413],⟨areaIndex (2,5,9),true,(159231/1000000)⟩⟩, .regular ⟨.polynomial 10,[3, 437, 451, 14, 396],⟨areaIndex (1,2,3),true,(15267/125000)⟩⟩,
   .regular ⟨.polynomial 66,[442, 1, 438, 14, 357],⟨areaIndex (2,4,9),true,(3007/31250)⟩⟩, .regular ⟨.polynomial 74,[1, 78, 10, 439, 358],⟨areaIndex (1,3,9),true,(11609/100000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(11609/100000)⟩, ⟨areaIndex (2,4,9),true,(3007/31250)⟩, ⟨areaIndex (1,2,3),true,(15267/125000)⟩,
   ⟨areaIndex (2,5,9),true,(159231/1000000)⟩, ⟨areaIndex (1,2,4),true,(131927/1000000)⟩, ⟨areaIndex (0,2,9),true,(122983/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(29539/200000)⟩, ⟨areaIndex (4,5,7),true,(293/800)⟩, ⟨areaIndex (3,5,7),true,(375637/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(538973/1000000)⟩, ⟨areaIndex (1,5,8),true,(187031/500000)⟩, ⟨areaIndex (1,3,5),true,(741513/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 67,[17, 431, 440, 434, 45],⟨areaIndex (3,5,9),true,(300477/1000000)⟩⟩, .regular ⟨.polynomial 11,[468, 433, 462, 445, 30],⟨areaIndex (0,3,4),true,(195321/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[48, 432, 17, 54, 361],⟨areaIndex (0,5,8),true,(6839/25000)⟩⟩, .regular ⟨.polynomial 57,[9, 11, 14, 439, 362],⟨areaIndex (1,5,7),true,(343/2500)⟩⟩,
   .regular ⟨.polynomial 58,[40, 37, 68, 440, 11],⟨areaIndex (1,2,7),false,(81869/250000)⟩⟩, .regular ⟨.polynomial 68,[67, 435, 57, 437, 35],⟨areaIndex (4,5,8),true,(59149/500000)⟩⟩,
   .regular ⟨.polynomial 16,[357, 467, 452, 473, 28, 74, 427],⟨areaIndex (2,7,8),true,(123909/1000000)⟩⟩, .regular ⟨.polynomial 75,[3, 468, 453, 20, 17, 75, 428],⟨areaIndex (5,7,8),true,(153607/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[454, 20, 56, 76, 57, 469, 429],⟨areaIndex (7,8,9),true,(99003/1000000)⟩⟩, .regular ⟨.polynomial 76,[26, 69, 24, 463, 55, 9, 426],⟨areaIndex (1,5,9),true,(239447/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[28, 450, 436, 12, 0, 454, 369],⟨areaIndex (1,4,9),true,(144601/1000000)⟩⟩, .regular ⟨.polynomial 52,[457, 57, 77, 17, 70, 447, 20],⟨areaIndex (0,1,7),true,(18063/100000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(18063/100000)⟩, ⟨areaIndex (1,4,9),true,(144601/1000000)⟩, ⟨areaIndex (1,5,9),true,(239447/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(99003/1000000)⟩, ⟨areaIndex (5,7,8),true,(153607/1000000)⟩, ⟨areaIndex (2,7,8),true,(123909/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(59149/500000)⟩, ⟨areaIndex (1,2,7),false,(81869/250000)⟩, ⟨areaIndex (1,5,7),true,(343/2500)⟩,
   ⟨areaIndex (0,5,8),true,(6839/25000)⟩, ⟨areaIndex (0,3,4),true,(195321/1000000)⟩, ⟨areaIndex (3,5,9),true,(300477/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 21,[10, 448, 54, 58, 477, 28, 371],⟨areaIndex (0,4,7),true,(31459/200000)⟩⟩, .regular ⟨.polynomial 22,[11, 65, 445, 59, 474, 30, 414],⟨areaIndex (0,3,8),true,(105013/500000)⟩⟩,
   .regular ⟨.polynomial 53,[1, 66, 54, 60, 475, 450, 415],⟨areaIndex (0,7,8),true,(130083/1000000)⟩⟩, .regular ⟨.polynomial 23,[53, 21, 461, 32, 36, 451, 24],⟨areaIndex (1,3,7),true,(216941/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[56, 22, 462, 32, 79, 452, 25],⟨areaIndex (1,4,7),true,(188613/1000000)⟩⟩, .regular ⟨.polynomial 47,[0, 447, 57, 28, 463, 451, 42],⟨areaIndex (1,4,8),true,(96411/500000)⟩⟩,
   .regular ⟨.polynomial 48,[61, 448, 58, 35, 11, 452, 43],⟨areaIndex (2,4,8),true,(213699/1000000)⟩⟩, .regular ⟨.polynomial 77,[36, 59, 449, 62, 71, 61, 43],⟨areaIndex (2,3,8),true,(276373/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[492, 60, 24, 5, 487, 466, 441],⟨areaIndex (2,7,8),true,(62133/500000)⟩⟩, .regular ⟨.polynomial 70,[493, 12, 475, 6, 26, 467, 40],⟨areaIndex (0,1,9),true,(719/5000)⟩⟩,
   .regular ⟨.polynomial 54,[10, 7, 468],⟨areaIndex (0,1,8),true,(403713/1000000)⟩⟩, .regular ⟨.polynomial 28,[9, 20, 453],⟨areaIndex (0,3,5),true,(288293/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(288293/500000)⟩, ⟨areaIndex (0,1,8),true,(403713/1000000)⟩, ⟨areaIndex (0,1,9),true,(719/5000)⟩,
   ⟨areaIndex (2,7,8),true,(62133/500000)⟩, ⟨areaIndex (2,3,8),true,(276373/1000000)⟩, ⟨areaIndex (2,4,8),true,(213699/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(96411/500000)⟩, ⟨areaIndex (1,4,7),true,(188613/1000000)⟩, ⟨areaIndex (1,3,7),true,(216941/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(130083/1000000)⟩, ⟨areaIndex (0,3,8),true,(105013/500000)⟩, ⟨areaIndex (0,4,7),true,(31459/200000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 55,[485, 21, 18],⟨areaIndex (0,4,5),true,(242429/500000)⟩⟩, .regular ⟨.polynomial 49,[12, 483, 66],⟨areaIndex (0,4,9),true,(1328/3125)⟩⟩,
   .regular ⟨.polynomial 59,[21, 9, 59],⟨areaIndex (1,2,4),false,(277539/500000)⟩⟩, .regular ⟨.polynomial 78,[48, 37, 457],⟨areaIndex (1,3,5),true,(23209/31250)⟩⟩,
   .regular ⟨.polynomial 50,[434, 10, 22],⟨areaIndex (1,5,8),false,(570457/1000000)⟩⟩, .regular ⟨.polynomial 71,[25, 475, 21],⟨areaIndex (1,5,8),true,(383807/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[466, 9, 22],⟨areaIndex (2,5,8),true,(370873/1000000)⟩⟩, .regular ⟨.polynomial 31,[461, 69, 23],⟨areaIndex (3,5,7),true,(95623/250000)⟩⟩,
   .regular ⟨.polynomial 32,[26, 72, 24],⟨areaIndex (4,5,7),true,(377639/1000000)⟩⟩, .support 60 ⟨areaIndex (1,3,7), areaIndex (3,7,9), areaIndex (1,7,9), (1023/1000)⟩ [17, 65] ⟨areaIndex (1,7,9),true,(14243/125000)⟩,
   .support 61 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [55, 61] ⟨areaIndex (1,8,9),true,(32349/200000)⟩, .support 51 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [16, 63] ⟨areaIndex (4,8,9),true,(121887/1000000)⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(121887/1000000)⟩, ⟨areaIndex (1,8,9),true,(32349/200000)⟩, ⟨areaIndex (1,7,9),true,(14243/125000)⟩,
   ⟨areaIndex (4,5,7),true,(377639/1000000)⟩, ⟨areaIndex (3,5,7),true,(95623/250000)⟩, ⟨areaIndex (2,5,8),true,(370873/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(383807/1000000)⟩, ⟨areaIndex (1,5,8),false,(570457/1000000)⟩, ⟨areaIndex (1,3,5),true,(23209/31250)⟩,
   ⟨areaIndex (1,2,4),false,(277539/500000)⟩, ⟨areaIndex (0,4,9),true,(1328/3125)⟩, ⟨areaIndex (0,4,5),true,(242429/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 34,[11],⟨areaIndex (0,2,5),true,(242429/500000)⟩⟩, .regular ⟨.polynomial 62,[53],⟨areaIndex (2,3,4),false,(132157/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[457, 484, 23, 26, 458, 61],⟨areaIndex (0,5,7),false,(113421/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[458, 485, 24, 27, 506, 43, 20],⟨areaIndex (2,4,7),true,(254337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[459, 486, 25, 28, 38, 493, 472],⟨areaIndex (3,4,7),true,(61243/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[460, 487, 26, 29, 55, 41, 78],⟨areaIndex (3,7,9),true,(84317/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[461, 488, 27, 30, 16, 31, 6],⟨areaIndex (4,7,9),true,(178041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[460, 78, 508, 69, 504, 24, 475],⟨areaIndex (4,7,8),true,(106023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[455, 38, 41, 505, 509, 3, 12],⟨areaIndex (3,7,8),true,(69047/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[456, 39, 42, 506, 59, 476, 44],⟨areaIndex (3,8,9),true,(157499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[456, 3, 504, 33, 518, 50, 500],⟨areaIndex (1,2,7),true,(97113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[453, 14, 43, 30, 453],⟨areaIndex (1,5,7),false,(12613/40000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(12613/40000)⟩, ⟨areaIndex (1,2,7),true,(97113/1000000)⟩, ⟨areaIndex (3,8,9),true,(157499/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(69047/500000)⟩, ⟨areaIndex (4,7,8),true,(106023/1000000)⟩, ⟨areaIndex (4,7,9),true,(178041/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(84317/500000)⟩, ⟨areaIndex (3,4,7),true,(61243/500000)⟩, ⟨areaIndex (2,4,7),true,(254337/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(113421/250000)⟩, ⟨areaIndex (2,3,4),false,(132157/500000)⟩, ⟨areaIndex (0,2,5),true,(242429/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[454, 42, 18, 30, 520, 464, 463],⟨areaIndex (0,2,8),false,(90961/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[20, 41, 495, 45, 51, 66, 29],⟨areaIndex (2,3,7),true,(66043/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[409, 18, 486, 0, 56, 22],⟨areaIndex (1,5,7),true,(34609/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[410, 19, 487, 1, 495, 452],⟨areaIndex (2,4,7),false,(407271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, false⟩,[411, 20, 488, 2, 454, 449],⟨areaIndex (3,7,9),false,(479927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[412, 483, 22, 33, 16, 29],⟨areaIndex (0,5,8),true,(285481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[413, 484, 23, 34, 413],⟨areaIndex (2,3,8),false,(443127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[414, 485, 24, 35, 499, 456],⟨areaIndex (2,4,8),false,(382283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[415, 486, 25, 36, 458, 453],⟨areaIndex (3,8,9),false,(207793/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[458, 24, 493, 17, 524, 20],⟨areaIndex (0,2,7),true,(214047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[459, 25, 494, 18, 417, 492],⟨areaIndex (3,5,7),false,(134959/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[460, 26, 495, 19, 460],⟨areaIndex (4,5,7),false,(3339/6250)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(3339/6250)⟩, ⟨areaIndex (3,5,7),false,(134959/250000)⟩, ⟨areaIndex (0,2,7),true,(214047/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(207793/500000)⟩, ⟨areaIndex (2,4,8),false,(382283/1000000)⟩, ⟨areaIndex (2,3,8),false,(443127/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(285481/1000000)⟩, ⟨areaIndex (3,7,9),false,(479927/1000000)⟩, ⟨areaIndex (2,4,7),false,(407271/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(34609/250000)⟩, ⟨areaIndex (2,3,7),true,(66043/250000)⟩, ⟨areaIndex (0,2,8),false,(90961/125000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[461, 54, 29, 41, 460, 459],⟨areaIndex (2,8,9),false,(217279/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 53, 16, 491, 63, 67, 14],⟨areaIndex (1,2,8),true,(29293/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[2, 54, 18, 56, 473, 23],⟨areaIndex (0,5,8),false,(22023/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[3, 55, 19, 57, 516, 35, 47],⟨areaIndex (1,3,8),true,(55973/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[4, 56, 20, 58, 508, 81, 14],⟨areaIndex (2,3,8),true,(279179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,7, false⟩,[5, 57, 21, 59, 13, 501],⟨areaIndex (2,7,8),false,(217807/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[512, 22],⟨areaIndex (1,4,5),true,(705873/1000000)⟩⟩, .regular ⟨.polynomial 38,[46, 22],⟨areaIndex (2,3,5),true,(76921/100000)⟩⟩,
   .regular ⟨.polynomial 0,[47, 24],⟨areaIndex (2,4,5),true,(737139/1000000)⟩⟩, .regular ⟨.polynomial 40,[55, 15, 499],⟨areaIndex (0,3,5),true,(588507/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[535, 528, 28],⟨areaIndex (0,3,9),true,(177317/500000)⟩⟩, .regular ⟨.polynomial 72,[532, 17, 65],⟨areaIndex (0,4,5),true,(496779/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(496779/1000000)⟩, ⟨areaIndex (0,3,9),true,(177317/500000)⟩, ⟨areaIndex (0,3,5),true,(588507/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(737139/1000000)⟩, ⟨areaIndex (2,3,5),true,(76921/100000)⟩, ⟨areaIndex (1,4,5),true,(705873/1000000)⟩,
   ⟨areaIndex (2,7,8),false,(217807/1000000)⟩, ⟨areaIndex (2,3,8),true,(279179/1000000)⟩, ⟨areaIndex (1,3,8),true,(55973/200000)⟩,
   ⟨areaIndex (0,5,8),false,(22023/40000)⟩, ⟨areaIndex (1,2,8),true,(29293/250000)⟩, ⟨areaIndex (2,8,9),false,(217279/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 63,[59, 530, 29],⟨areaIndex (0,4,9),true,(26771/62500)⟩⟩, .regular ⟨.polynomial 73,[9, 43, 503],⟨areaIndex (1,3,5),true,(11823/15625)⟩⟩,
   .regular ⟨.polynomial 42,[23, 520, 66],⟨areaIndex (1,5,8),true,(385043/1000000)⟩⟩, .regular ⟨.polynomial 2,[434, 10, 505],⟨areaIndex (2,5,8),false,(534821/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[506, 31, 68],⟨areaIndex (3,5,7),true,(384701/1000000)⟩⟩, .regular ⟨.polynomial 43,[71, 33, 69],⟨areaIndex (4,5,7),true,(47241/125000)⟩⟩,
   .regular ⟨.polynomial 64,[550, 10, 41, 80, 495],⟨areaIndex (1,2,5),true,(151703/1000000)⟩⟩, .regular ⟨.polynomial 8,[551, 80, 546, 533, 52],⟨areaIndex (0,2,9),true,(13391/100000)⟩⟩,
   .regular ⟨.polynomial 8,[552, 81, 547, 534, 494],⟨areaIndex (1,2,4),true,(16527/125000)⟩⟩, .regular ⟨.polynomial 65,[44, 521, 1, 13, 498],⟨areaIndex (2,5,9),true,(171823/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 522, 536, 14, 481],⟨areaIndex (1,2,3),true,(123123/1000000)⟩⟩, .regular ⟨.polynomial 66,[527, 1, 523, 14, 442],⟨areaIndex (2,4,9),true,(98017/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(98017/1000000)⟩, ⟨areaIndex (1,2,3),true,(123123/1000000)⟩, ⟨areaIndex (2,5,9),true,(171823/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(16527/125000)⟩, ⟨areaIndex (0,2,9),true,(13391/100000)⟩, ⟨areaIndex (1,2,5),true,(151703/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(47241/125000)⟩, ⟨areaIndex (3,5,7),true,(384701/1000000)⟩, ⟨areaIndex (2,5,8),false,(534821/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(385043/1000000)⟩, ⟨areaIndex (1,3,5),true,(11823/15625)⟩, ⟨areaIndex (0,4,9),true,(26771/62500)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 74,[1, 83, 10, 524, 443],⟨areaIndex (1,3,9),true,(947/8000)⟩⟩, .regular ⟨.polynomial 67,[17, 516, 525, 519, 47],⟨areaIndex (3,5,9),true,(75843/250000)⟩⟩,
   .regular ⟨.polynomial 11,[553, 518, 547, 530, 30],⟨areaIndex (0,3,4),true,(199839/1000000)⟩⟩, .regular ⟨.polynomial 45,[50, 517, 17, 56, 446],⟨areaIndex (0,5,8),true,(72589/250000)⟩⟩,
   .regular ⟨.polynomial 57,[9, 11, 14, 524, 447],⟨areaIndex (1,5,7),true,(14193/100000)⟩⟩, .regular ⟨.polynomial 58,[41, 37, 72, 525, 11],⟨areaIndex (1,2,7),false,(146697/500000)⟩⟩,
   .regular ⟨.polynomial 68,[71, 520, 59, 522, 35],⟨areaIndex (4,5,8),true,(24537/200000)⟩⟩, .regular ⟨.polynomial 16,[44, 552, 537, 558, 29, 78, 512],⟨areaIndex (2,7,8),true,(24979/200000)⟩⟩,
   .regular ⟨.polynomial 75,[3, 553, 538, 20, 17, 79, 513],⟨areaIndex (5,7,8),true,(161379/1000000)⟩⟩, .regular ⟨.polynomial 69,[539, 20, 58, 80, 59, 554, 514],⟨areaIndex (7,8,9),true,(51033/500000)⟩⟩,
   .regular ⟨.polynomial 76,[26, 72, 24, 548, 57, 9, 511],⟨areaIndex (1,5,9),true,(32303/125000)⟩⟩, .regular ⟨.polynomial 20,[28, 535, 521, 12, 0, 539, 454],⟨areaIndex (1,4,9),true,(1843/12500)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(1843/12500)⟩, ⟨areaIndex (1,5,9),true,(32303/125000)⟩, ⟨areaIndex (7,8,9),true,(51033/500000)⟩,
   ⟨areaIndex (5,7,8),true,(161379/1000000)⟩, ⟨areaIndex (2,7,8),true,(24979/200000)⟩, ⟨areaIndex (4,5,8),true,(24537/200000)⟩,
   ⟨areaIndex (1,2,7),false,(146697/500000)⟩, ⟨areaIndex (1,5,7),true,(14193/100000)⟩, ⟨areaIndex (0,5,8),true,(72589/250000)⟩,
   ⟨areaIndex (0,3,4),true,(199839/1000000)⟩, ⟨areaIndex (3,5,9),true,(75843/250000)⟩, ⟨areaIndex (1,3,9),true,(947/8000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 52,[542, 59, 81, 17, 73, 532, 20],⟨areaIndex (0,1,7),true,(191411/1000000)⟩⟩, .regular ⟨.polynomial 21,[10, 533, 56, 60, 562, 28, 456],⟨areaIndex (0,4,7),true,(161551/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[11, 67, 530, 61, 559, 30, 499],⟨areaIndex (0,3,8),true,(43273/200000)⟩⟩, .regular ⟨.polynomial 53,[1, 68, 55, 62, 560, 535, 500],⟨areaIndex (0,7,8),true,(27217/200000)⟩⟩,
   .regular ⟨.polynomial 23,[55, 21, 546, 32, 36, 536, 24],⟨areaIndex (1,3,7),true,(110797/500000)⟩⟩, .regular ⟨.polynomial 24,[57, 22, 547, 32, 83, 537, 25],⟨areaIndex (1,4,7),true,(23973/125000)⟩⟩,
   .regular ⟨.polynomial 47,[0, 532, 58, 28, 548, 536, 43],⟨areaIndex (1,4,8),true,(19767/100000)⟩⟩, .regular ⟨.polynomial 48,[63, 533, 59, 35, 11, 537, 44],⟨areaIndex (2,4,8),true,(216403/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[36, 60, 534, 64, 73, 63, 44],⟨areaIndex (2,3,8),true,(281959/1000000)⟩⟩, .regular ⟨.polynomial 26,[577, 61, 24, 5, 572, 551, 526],⟨areaIndex (2,7,8),true,(6271/50000)⟩⟩,
   .regular ⟨.polynomial 70,[578, 12, 560, 6, 26, 552, 40],⟨areaIndex (0,1,9),true,(158863/1000000)⟩⟩, .regular ⟨.polynomial 54,[10, 7, 553],⟨areaIndex (0,1,8),true,(26281/62500)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(26281/62500)⟩, ⟨areaIndex (0,1,9),true,(158863/1000000)⟩, ⟨areaIndex (2,7,8),true,(6271/50000)⟩,
   ⟨areaIndex (2,3,8),true,(281959/1000000)⟩, ⟨areaIndex (2,4,8),true,(216403/1000000)⟩, ⟨areaIndex (1,4,8),true,(19767/100000)⟩,
   ⟨areaIndex (1,4,7),true,(23973/125000)⟩, ⟨areaIndex (1,3,7),true,(110797/500000)⟩, ⟨areaIndex (0,7,8),true,(27217/200000)⟩,
   ⟨areaIndex (0,3,8),true,(43273/200000)⟩, ⟨areaIndex (0,4,7),true,(161551/1000000)⟩, ⟨areaIndex (0,1,7),true,(191411/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 28,[9, 20, 538],⟨areaIndex (0,3,5),true,(599721/1000000)⟩⟩, .regular ⟨.polynomial 55,[570, 21, 18],⟨areaIndex (0,4,5),true,(506041/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[12, 568, 67],⟨areaIndex (0,4,9),true,(27037/62500)⟩⟩, .regular ⟨.polynomial 59,[21, 9, 59],⟨areaIndex (1,2,4),false,(508881/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[48, 37, 542],⟨areaIndex (1,3,5),true,(189477/250000)⟩⟩, .regular ⟨.polynomial 50,[519, 10, 22],⟨areaIndex (1,5,8),false,(280611/500000)⟩⟩,
   .regular ⟨.polynomial 71,[25, 560, 21],⟨areaIndex (1,5,8),true,(396309/1000000)⟩⟩, .regular ⟨.polynomial 30,[551, 9, 22],⟨areaIndex (2,5,8),true,(379799/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[546, 71, 23],⟨areaIndex (3,5,7),true,(392473/1000000)⟩⟩, .regular ⟨.polynomial 32,[26, 73, 24],⟨areaIndex (4,5,7),true,(390087/1000000)⟩⟩,
   .support 60 ⟨areaIndex (1,3,7), areaIndex (3,7,9), areaIndex (1,7,9), (1023/1000)⟩ [17, 65] ⟨areaIndex (1,7,9),true,(29409/250000)⟩, .support 61 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [55, 62] ⟨areaIndex (1,8,9),true,(166171/1000000)⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(166171/1000000)⟩, ⟨areaIndex (1,7,9),true,(29409/250000)⟩, ⟨areaIndex (4,5,7),true,(390087/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(392473/1000000)⟩, ⟨areaIndex (2,5,8),true,(379799/1000000)⟩, ⟨areaIndex (1,5,8),true,(396309/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(280611/500000)⟩, ⟨areaIndex (1,3,5),true,(189477/250000)⟩, ⟨areaIndex (1,2,4),false,(508881/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(27037/62500)⟩, ⟨areaIndex (0,4,5),true,(506041/1000000)⟩, ⟨areaIndex (0,3,5),true,(599721/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.support 51 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [16, 59] ⟨areaIndex (4,8,9),true,(124477/1000000)⟩, .regular ⟨.polynomial 34,[11],⟨areaIndex (0,2,5),true,(506041/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[53],⟨areaIndex (2,3,4),false,(262861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,2, true⟩,[542, 569, 23, 26, 595, 74],⟨areaIndex (0,2,7),false,(404261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[543, 570, 24, 27, 591, 43, 20],⟨areaIndex (2,4,7),true,(257001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[544, 571, 25, 28, 38, 578, 557],⟨areaIndex (3,4,7),true,(123813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[545, 572, 26, 29, 55, 41, 80],⟨areaIndex (3,7,9),true,(343/2000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[546, 573, 27, 30, 16, 31, 6],⟨areaIndex (4,7,9),true,(181783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[545, 78, 593, 70, 589, 24, 560],⟨areaIndex (4,7,8),true,(21263/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[540, 38, 41, 590, 594, 3, 12],⟨areaIndex (3,7,8),true,(5617/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[541, 39, 42, 591, 59, 561, 44],⟨areaIndex (3,8,9),true,(4987/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[537, 40, 16, 28, 603, 547, 546],⟨areaIndex (0,2,8),false,(722257/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(722257/1000000)⟩, ⟨areaIndex (3,8,9),true,(4987/31250)⟩, ⟨areaIndex (3,7,8),true,(5617/40000)⟩,
   ⟨areaIndex (4,7,8),true,(21263/200000)⟩, ⟨areaIndex (4,7,9),true,(181783/1000000)⟩, ⟨areaIndex (3,7,9),true,(343/2000)⟩,
   ⟨areaIndex (3,4,7),true,(123813/1000000)⟩, ⟨areaIndex (2,4,7),true,(257001/1000000)⟩, ⟨areaIndex (0,2,7),false,(404261/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(262861/1000000)⟩, ⟨areaIndex (0,2,5),true,(506041/1000000)⟩, ⟨areaIndex (4,8,9),true,(124477/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[18, 39, 578, 43, 552, 69],⟨areaIndex (0,5,7),false,(90061/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[19, 40, 579, 44, 50, 65, 28],⟨areaIndex (2,3,7),true,(135177/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[493, 17, 570, 0, 55, 21],⟨areaIndex (1,5,7),true,(35839/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[494, 18, 571, 1, 579, 536],⟨areaIndex (2,4,7),false,(39757/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, false⟩,[495, 19, 572, 2, 538, 533],⟨areaIndex (3,7,9),false,(236839/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[496, 567, 21, 32, 15, 28],⟨areaIndex (0,5,8),true,(60603/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[497, 568, 22, 33, 497],⟨areaIndex (2,3,8),false,(434201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[498, 569, 23, 34, 583, 540],⟨areaIndex (2,4,8),false,(186221/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[541, 22, 576, 15, 607, 18],⟨areaIndex (0,2,7),true,(221687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[542, 23, 577, 16, 500, 575],⟨areaIndex (3,5,7),false,(107419/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[543, 24, 578, 17, 543],⟨areaIndex (4,5,7),false,(66447/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[544, 52, 27, 39, 543, 542],⟨areaIndex (2,8,9),false,(21353/50000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(21353/50000)⟩, ⟨areaIndex (4,5,7),false,(66447/125000)⟩, ⟨areaIndex (3,5,7),false,(107419/200000)⟩,
   ⟨areaIndex (0,2,7),true,(221687/1000000)⟩, ⟨areaIndex (2,4,8),false,(186221/500000)⟩, ⟨areaIndex (2,3,8),false,(434201/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(60603/200000)⟩, ⟨areaIndex (3,7,9),false,(236839/500000)⟩, ⟨areaIndex (2,4,7),false,(39757/100000)⟩,
   ⟨areaIndex (1,5,7),true,(35839/250000)⟩, ⟨areaIndex (2,3,7),true,(135177/500000)⟩, ⟨areaIndex (0,5,7),false,(90061/200000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[1, 51, 15, 53, 597, 31, 43],⟨areaIndex (1,3,8),true,(285573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[2, 52, 16, 54, 589, 77, 11],⟨areaIndex (2,3,8),true,(56729/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,7, false⟩,[3, 53, 17, 55, 10, 582],⟨areaIndex (2,7,8),false,(2077/10000)⟩⟩, .regular ⟨.polynomial 38,[41, 17],⟨areaIndex (2,3,5),true,(154539/200000)⟩⟩,
   .regular ⟨.polynomial 79,[7, 613, 14],⟨areaIndex (0,2,3),true,(585041/1000000)⟩⟩, .regular ⟨.polynomial 40,[50, 11, 579],⟨areaIndex (0,3,5),true,(30619/50000)⟩⟩,
   .regular ⟨.polynomial 41,[615, 608, 23],⟨areaIndex (0,3,9),true,(143/400)⟩⟩, .regular ⟨.polynomial 72,[612, 13, 60],⟨areaIndex (0,4,5),true,(5187/10000)⟩⟩,
   .regular ⟨.polynomial 63,[54, 610, 24],⟨areaIndex (0,4,9),true,(218167/500000)⟩⟩, .regular ⟨.polynomial 73,[8, 38, 583],⟨areaIndex (1,3,5),true,(387441/500000)⟩⟩,
   .regular ⟨.polynomial 80,[52, 19, 36],⟨areaIndex (1,4,5),true,(725227/1000000)⟩⟩, .regular ⟨.polynomial 42,[20, 601, 62],⟨areaIndex (1,5,8),true,(79547/200000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(79547/200000)⟩, ⟨areaIndex (1,4,5),true,(725227/1000000)⟩, ⟨areaIndex (1,3,5),true,(387441/500000)⟩,
   ⟨areaIndex (0,4,9),true,(218167/500000)⟩, ⟨areaIndex (0,4,5),true,(5187/10000)⟩, ⟨areaIndex (0,3,9),true,(143/400)⟩,
   ⟨areaIndex (0,3,5),true,(30619/50000)⟩, ⟨areaIndex (0,2,3),true,(585041/1000000)⟩, ⟨areaIndex (2,3,5),true,(154539/200000)⟩,
   ⟨areaIndex (2,7,8),false,(2077/10000)⟩, ⟨areaIndex (2,3,8),true,(56729/200000)⟩, ⟨areaIndex (1,3,8),true,(285573/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 2,[515, 10, 586],⟨areaIndex (2,5,8),false,(106071/200000)⟩⟩, .regular ⟨.polynomial 3,[32, 593, 39],⟨areaIndex (2,4,5),true,(92511/125000)⟩⟩,
   .regular ⟨.polynomial 56,[588, 28, 65],⟨areaIndex (3,5,7),true,(98701/250000)⟩⟩, .regular ⟨.polynomial 43,[68, 30, 66],⟨areaIndex (4,5,7),true,(390379/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[632, 12, 38, 77, 577],⟨areaIndex (1,2,5),true,(155661/1000000)⟩⟩, .regular ⟨.polynomial 8,[633, 77, 628, 615, 49],⟨areaIndex (0,2,9),true,(73197/500000)⟩⟩,
   .regular ⟨.polynomial 8,[634, 78, 629, 616, 576],⟨areaIndex (1,2,4),true,(4141/31250)⟩⟩, .regular ⟨.polynomial 65,[41, 603, 1, 15, 580],⟨areaIndex (2,5,9),true,(92921/500000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 604, 618, 16, 563],⟨areaIndex (1,2,3),true,(62059/500000)⟩⟩, .regular ⟨.polynomial 66,[609, 1, 605, 7, 524],⟨areaIndex (2,4,9),true,(2003/20000)⟩⟩,
   .regular ⟨.polynomial 74,[1, 80, 12, 606, 525],⟨areaIndex (1,3,9),true,(120967/1000000)⟩⟩, .regular ⟨.polynomial 67,[19, 598, 607, 601, 44],⟨areaIndex (3,5,9),true,(153141/500000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(153141/500000)⟩, ⟨areaIndex (1,3,9),true,(120967/1000000)⟩, ⟨areaIndex (2,4,9),true,(2003/20000)⟩,
   ⟨areaIndex (1,2,3),true,(62059/500000)⟩, ⟨areaIndex (2,5,9),true,(92921/500000)⟩, ⟨areaIndex (1,2,4),true,(4141/31250)⟩,
   ⟨areaIndex (0,2,9),true,(73197/500000)⟩, ⟨areaIndex (1,2,5),true,(155661/1000000)⟩, ⟨areaIndex (4,5,7),true,(390379/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(98701/250000)⟩, ⟨areaIndex (2,4,5),true,(92511/125000)⟩, ⟨areaIndex (2,5,8),false,(106071/200000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 11,[635, 600, 629, 612, 28],⟨areaIndex (0,3,4),true,(205119/1000000)⟩⟩, .regular ⟨.polynomial 45,[47, 599, 19, 53, 528],⟨areaIndex (0,5,8),true,(77079/250000)⟩⟩,
   .regular ⟨.polynomial 57,[9, 11, 16, 606, 529],⟨areaIndex (1,5,7),true,(14721/100000)⟩⟩, .regular ⟨.polynomial 68,[67, 601, 55, 603, 32],⟨areaIndex (4,5,8),true,(63849/500000)⟩⟩,
   .regular ⟨.polynomial 75,[1, 633, 618, 20, 16, 74, 593],⟨areaIndex (5,7,8),true,(10609/62500)⟩⟩, .regular ⟨.polynomial 69,[619, 20, 53, 75, 54, 634, 594],⟨areaIndex (7,8,9),true,(13177/125000)⟩⟩,
   .regular ⟨.polynomial 81,[38, 60, 16, 620, 610, 71, 14],⟨areaIndex (1,2,8),false,(174079/500000)⟩⟩, .regular ⟨.polynomial 76,[27, 68, 25, 629, 53, 8, 592],⟨areaIndex (1,5,9),true,(69879/250000)⟩⟩,
   .regular ⟨.polynomial 20,[21, 616, 602, 11, 0, 620, 535],⟨areaIndex (1,4,9),true,(2383/15625)⟩⟩, .regular ⟨.polynomial 52,[623, 55, 77, 16, 69, 613, 20],⟨areaIndex (0,1,7),true,(202413/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 614, 52, 56, 643, 20, 537],⟨areaIndex (0,4,7),true,(41499/250000)⟩⟩, .regular ⟨.polynomial 22,[10, 63, 611, 57, 640, 31, 580],⟨areaIndex (0,3,8),true,(111633/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(111633/500000)⟩, ⟨areaIndex (0,4,7),true,(41499/250000)⟩, ⟨areaIndex (0,1,7),true,(202413/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(2383/15625)⟩, ⟨areaIndex (1,5,9),true,(69879/250000)⟩, ⟨areaIndex (1,2,8),false,(174079/500000)⟩,
   ⟨areaIndex (7,8,9),true,(13177/125000)⟩, ⟨areaIndex (5,7,8),true,(10609/62500)⟩, ⟨areaIndex (4,5,8),true,(63849/500000)⟩,
   ⟨areaIndex (1,5,7),true,(14721/100000)⟩, ⟨areaIndex (0,5,8),true,(77079/250000)⟩, ⟨areaIndex (0,3,4),true,(205119/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 53,[1, 64, 51, 58, 641, 616, 581],⟨areaIndex (0,7,8),true,(142351/1000000)⟩⟩, .regular ⟨.polynomial 23,[51, 20, 627, 33, 36, 617, 24],⟨areaIndex (1,3,7),true,(226787/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[53, 21, 628, 24, 79, 618, 25],⟨areaIndex (1,4,7),true,(195643/1000000)⟩⟩, .regular ⟨.polynomial 47,[0, 613, 54, 29, 629, 617, 41],⟨areaIndex (1,4,8),true,(203363/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[36, 55, 614, 59, 68, 58, 41],⟨areaIndex (2,3,8),true,(143981/500000)⟩⟩, .regular ⟨.polynomial 82,[36, 13, 37, 646, 63, 617, 598],⟨areaIndex (2,4,8),true,(11/50)⟩⟩,
   .regular ⟨.polynomial 26,[658, 57, 23, 5, 653, 632, 607],⟨areaIndex (2,7,8),true,(31657/250000)⟩⟩, .regular ⟨.polynomial 70,[659, 13, 641, 6, 25, 633, 40],⟨areaIndex (0,1,9),true,(17649/100000)⟩⟩,
   .regular ⟨.polynomial 54,[607, 7, 634],⟨areaIndex (0,1,7),false,(79801/250000)⟩⟩, .regular ⟨.polynomial 54,[11, 8, 635],⟨areaIndex (0,1,8),true,(109441/250000)⟩⟩,
   .regular ⟨.polynomial 83,[66, 57, 626],⟨areaIndex (0,2,5),false,(380783/500000)⟩⟩, .regular ⟨.polynomial 28,[11, 21, 621],⟨areaIndex (0,3,5),true,(312291/500000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(312291/500000)⟩, ⟨areaIndex (0,2,5),false,(380783/500000)⟩, ⟨areaIndex (0,1,8),true,(109441/250000)⟩,
   ⟨areaIndex (0,1,7),false,(79801/250000)⟩, ⟨areaIndex (0,1,9),true,(17649/100000)⟩, ⟨areaIndex (2,7,8),true,(31657/250000)⟩,
   ⟨areaIndex (2,4,8),true,(11/50)⟩, ⟨areaIndex (2,3,8),true,(143981/500000)⟩, ⟨areaIndex (1,4,8),true,(203363/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(195643/1000000)⟩, ⟨areaIndex (1,3,7),true,(226787/1000000)⟩, ⟨areaIndex (0,7,8),true,(142351/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 55,[653, 22, 20],⟨areaIndex (0,4,5),true,(264507/500000)⟩⟩, .regular ⟨.polynomial 49,[14, 651, 65],⟨areaIndex (0,4,9),true,(440779/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[49, 38, 624],⟨areaIndex (1,3,5),true,(194077/250000)⟩⟩, .regular ⟨.polynomial 50,[601, 11, 23],⟨areaIndex (1,5,8),false,(137629/250000)⟩⟩,
   .regular ⟨.polynomial 71,[25, 642, 23],⟨areaIndex (1,5,8),true,(204977/500000)⟩⟩, .regular ⟨.polynomial 84,[72, 633, 37],⟨areaIndex (2,4,5),true,(37019/50000)⟩⟩,
   .regular ⟨.polynomial 30,[634, 11, 25],⟨areaIndex (2,5,8),true,(97343/250000)⟩⟩, .regular ⟨.polynomial 31,[629, 69, 26],⟨areaIndex (3,5,7),true,(403169/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[28, 71, 27],⟨areaIndex (4,5,7),true,(403757/1000000)⟩⟩, .support 60 ⟨areaIndex (1,3,7), areaIndex (3,7,9), areaIndex (1,7,9), (1023/1000)⟩ [19, 64] ⟨areaIndex (1,7,9),true,(60889/500000)⟩,
   .support 51 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [16, 58] ⟨areaIndex (4,8,9),true,(128159/1000000)⟩, .regular ⟨.polynomial 34,[10],⟨areaIndex (0,2,5),true,(264507/500000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(264507/500000)⟩, ⟨areaIndex (4,8,9),true,(128159/1000000)⟩, ⟨areaIndex (1,7,9),true,(60889/500000)⟩,
   ⟨areaIndex (4,5,7),true,(403757/1000000)⟩, ⟨areaIndex (3,5,7),true,(403169/1000000)⟩, ⟨areaIndex (2,5,8),true,(97343/250000)⟩,
   ⟨areaIndex (2,4,5),true,(37019/50000)⟩, ⟨areaIndex (1,5,8),true,(204977/500000)⟩, ⟨areaIndex (1,5,8),false,(137629/250000)⟩,
   ⟨areaIndex (1,3,5),true,(194077/250000)⟩, ⟨areaIndex (0,4,9),true,(440779/1000000)⟩, ⟨areaIndex (0,4,5),true,(264507/500000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 34,[13],⟨areaIndex (0,4,5),false,(380783/500000)⟩⟩, .regular ⟨.polynomial 35,[57],⟨areaIndex (3,4,5),false,(45461/200000)⟩⟩,
   .regular ⟨.polynomial 62,[8],⟨areaIndex (2,3,4),false,(12981/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,2, true⟩,[626, 653, 26, 29, 679, 75],⟨areaIndex (0,2,7),false,(195931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[627, 654, 27, 30, 675, 45, 22],⟨areaIndex (2,4,7),true,(130061/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[628, 655, 28, 31, 40, 662, 641],⟨areaIndex (3,4,7),true,(31323/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[629, 656, 29, 32, 59, 43, 79],⟨areaIndex (3,7,9),true,(174729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[630, 657, 30, 33, 17, 34, 8],⟨areaIndex (4,7,9),true,(186837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[629, 78, 677, 71, 673, 26, 644],⟨areaIndex (4,7,8),true,(106703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[626, 643, 43, 33, 51, 653, 49],⟨areaIndex (2,8,9),true,(122193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,0,5, false⟩,[9, 42, 44, 675, 9],⟨areaIndex (0,5,8),false,(135217/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,9, false⟩,[10, 43, 45, 676, 27, 38, 39],⟨areaIndex (1,8,9),true,(172041/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(172041/1000000)⟩, ⟨areaIndex (0,5,8),false,(135217/250000)⟩, ⟨areaIndex (2,8,9),true,(122193/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(106703/1000000)⟩, ⟨areaIndex (4,7,9),true,(186837/1000000)⟩, ⟨areaIndex (3,7,9),true,(174729/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(31323/250000)⟩, ⟨areaIndex (2,4,7),true,(130061/500000)⟩, ⟨areaIndex (0,2,7),false,(195931/500000)⟩,
   ⟨areaIndex (2,3,4),false,(12981/50000)⟩, ⟨areaIndex (3,4,5),false,(45461/200000)⟩, ⟨areaIndex (0,4,5),false,(380783/500000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[11, 44, 46, 677, 681, 6, 16],⟨areaIndex (3,7,8),true,(2879/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[12, 45, 47, 678, 66, 648, 49],⟨areaIndex (3,8,9),true,(40849/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[624, 17, 47, 35, 624],⟨areaIndex (1,5,7),false,(282177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[625, 47, 22, 35, 691, 635, 28],⟨areaIndex (0,2,8),false,(178181/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,0,9, true⟩,[626, 48, 23, 36, 32, 630, 628],⟨areaIndex (0,8,9),false,(727083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[25, 48, 667, 50, 641, 6],⟨areaIndex (0,5,7),false,(442803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[26, 49, 668, 51, 57, 74, 37],⟨areaIndex (2,3,7),true,(34687/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,3, true⟩,[582, 23, 659, 0, 58, 630],⟨areaIndex (1,3,7),false,(393333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[583, 24, 660, 1, 63, 29],⟨areaIndex (1,5,7),true,(148791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[584, 25, 661, 2, 584],⟨areaIndex (2,3,7),false,(410831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, false⟩,[585, 26, 662, 3, 628, 623],⟨areaIndex (3,7,9),false,(233491/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[586, 657, 28, 42, 78, 640],⟨areaIndex (0,3,8),false,(5501/15625)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(5501/15625)⟩, ⟨areaIndex (3,7,9),false,(233491/500000)⟩, ⟨areaIndex (2,3,7),false,(410831/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(148791/1000000)⟩, ⟨areaIndex (1,3,7),false,(393333/1000000)⟩, ⟨areaIndex (2,3,7),true,(34687/125000)⟩,
   ⟨areaIndex (0,5,7),false,(442803/1000000)⟩, ⟨areaIndex (0,8,9),false,(727083/1000000)⟩, ⟨areaIndex (0,2,8),false,(178181/250000)⟩,
   ⟨areaIndex (1,5,7),false,(282177/1000000)⟩, ⟨areaIndex (3,8,9),true,(40849/250000)⟩, ⟨areaIndex (3,7,8),true,(2879/20000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[587, 658, 29, 43, 24, 36],⟨areaIndex (0,5,8),true,(322373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[588, 659, 30, 44, 588],⟨areaIndex (2,3,8),false,(106157/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[589, 660, 31, 45, 674, 631],⟨areaIndex (2,4,8),false,(11309/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[632, 30, 667, 22, 698, 27],⟨areaIndex (0,2,7),true,(230257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[633, 31, 668, 23, 633],⟨areaIndex (2,4,7),false,(19241/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, true⟩,[634, 32, 669, 24, 633, 632],⟨areaIndex (2,7,9),false,(334967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[635, 33, 670, 25, 27, 28],⟨areaIndex (3,4,7),false,(222697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[636, 34, 671, 26, 594, 669],⟨areaIndex (3,5,7),false,(133471/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[637, 35, 672, 27, 637],⟨areaIndex (4,5,7),false,(105691/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[638, 65, 38, 51, 637, 636],⟨areaIndex (2,8,9),false,(52347/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[639, 66, 39, 52, 31, 32],⟨areaIndex (3,4,8),false,(17111/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[2, 66, 26, 67, 692, 44, 57],⟨areaIndex (1,3,8),true,(292541/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(292541/1000000)⟩, ⟨areaIndex (3,4,8),false,(17111/125000)⟩, ⟨areaIndex (2,8,9),false,(52347/125000)⟩,
   ⟨areaIndex (4,5,7),false,(105691/200000)⟩, ⟨areaIndex (3,5,7),false,(133471/250000)⟩, ⟨areaIndex (3,4,7),false,(222697/1000000)⟩,
   ⟨areaIndex (2,7,9),false,(334967/1000000)⟩, ⟨areaIndex (2,4,7),false,(19241/50000)⟩, ⟨areaIndex (0,2,7),true,(230257/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(11309/31250)⟩, ⟨areaIndex (2,3,8),false,(106157/250000)⟩, ⟨areaIndex (0,5,8),true,(322373/1000000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[3, 67, 27, 68, 684, 92, 17],⟨areaIndex (2,3,8),true,(288969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,7, false⟩,[4, 68, 28, 69, 8, 677],⟨areaIndex (2,7,8),false,(24419/125000)⟩⟩,
   .regular ⟨.polynomial 38,[55, 25],⟨areaIndex (2,3,5),true,(194357/250000)⟩⟩, .regular ⟨.polynomial 79,[11, 708, 20],⟨areaIndex (0,2,3),true,(600753/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[12, 63, 57],⟨areaIndex (0,2,8),true,(124809/250000)⟩⟩, .regular ⟨.polynomial 40,[65, 16, 675],⟨areaIndex (0,3,5),true,(638639/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[711, 704, 35],⟨areaIndex (0,3,9),true,(360729/1000000)⟩⟩, .regular ⟨.polynomial 72,[708, 18, 75],⟨areaIndex (0,4,5),true,(543071/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[69, 706, 36],⟨areaIndex (0,4,9),true,(445833/1000000)⟩⟩, .regular ⟨.polynomial 73,[9, 52, 679],⟨areaIndex (1,3,5),true,(159099/200000)⟩⟩,
   .regular ⟨.polynomial 80,[67, 25, 49],⟨areaIndex (1,4,5),true,(748191/1000000)⟩⟩, .regular ⟨.polynomial 42,[26, 697, 78],⟨areaIndex (1,5,8),true,(82307/200000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(82307/200000)⟩, ⟨areaIndex (1,4,5),true,(748191/1000000)⟩, ⟨areaIndex (1,3,5),true,(159099/200000)⟩,
   ⟨areaIndex (0,4,9),true,(445833/1000000)⟩, ⟨areaIndex (0,4,5),true,(543071/1000000)⟩, ⟨areaIndex (0,3,9),true,(360729/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(638639/1000000)⟩, ⟨areaIndex (0,2,8),true,(124809/250000)⟩, ⟨areaIndex (0,2,3),true,(600753/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(194357/250000)⟩, ⟨areaIndex (2,7,8),false,(24419/125000)⟩, ⟨areaIndex (2,3,8),true,(288969/1000000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 2,[611, 11, 682],⟨areaIndex (2,5,8),false,(525031/1000000)⟩⟩, .regular ⟨.polynomial 3,[44, 689, 52],⟨areaIndex (2,4,5),true,(756879/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[684, 37, 81],⟨areaIndex (3,5,7),true,(203347/500000)⟩⟩, .regular ⟨.polynomial 43,[83, 42, 82],⟨areaIndex (4,5,7),true,(80829/200000)⟩⟩,
   .regular ⟨.polynomial 86,[52, 7, 94, 8, 672],⟨areaIndex (0,5,9),true,(89429/250000)⟩⟩, .regular ⟨.polynomial 64,[729, 14, 53, 92, 674],⟨areaIndex (1,2,5),true,(2501/15625)⟩⟩,
   .regular ⟨.polynomial 8,[730, 92, 725, 712, 672],⟨areaIndex (1,2,4),true,(26573/200000)⟩⟩, .regular ⟨.polynomial 87,[731, 45, 14, 713, 84],⟨areaIndex (0,2,9),true,(41499/250000)⟩⟩,
   .regular ⟨.polynomial 65,[56, 700, 0, 17, 677],⟨areaIndex (2,5,9),true,(41361/200000)⟩⟩, .regular ⟨.polynomial 10,[3, 701, 715, 18, 660],⟨areaIndex (1,2,3),true,(6267/50000)⟩⟩,
   .regular ⟨.polynomial 66,[706, 1, 702, 8, 621],⟨areaIndex (2,4,9),true,(3269/31250)⟩⟩, .regular ⟨.polynomial 74,[1, 95, 13, 703, 622],⟨areaIndex (1,3,9),true,(30973/250000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(30973/250000)⟩, ⟨areaIndex (2,4,9),true,(3269/31250)⟩, ⟨areaIndex (1,2,3),true,(6267/50000)⟩,
   ⟨areaIndex (2,5,9),true,(41361/200000)⟩, ⟨areaIndex (0,2,9),true,(41499/250000)⟩, ⟨areaIndex (1,2,4),true,(26573/200000)⟩,
   ⟨areaIndex (1,2,5),true,(2501/15625)⟩, ⟨areaIndex (0,5,9),true,(89429/250000)⟩, ⟨areaIndex (4,5,7),true,(80829/200000)⟩,
   ⟨areaIndex (3,5,7),true,(203347/500000)⟩, ⟨areaIndex (2,4,5),true,(756879/1000000)⟩, ⟨areaIndex (2,5,8),false,(525031/1000000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 67,[21, 695, 704, 698, 57],⟨areaIndex (3,5,9),true,(311801/1000000)⟩⟩, .regular ⟨.polynomial 11,[732, 697, 726, 709, 34],⟨areaIndex (0,3,4),true,(211101/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[12, 697, 3, 700, 59],⟨areaIndex (4,5,9),true,(154299/500000)⟩⟩, .regular ⟨.polynomial 89,[63, 12, 21, 703, 626],⟨areaIndex (0,5,7),true,(30269/100000)⟩⟩,
   .regular ⟨.polynomial 45,[64, 698, 22, 69, 627],⟨areaIndex (0,5,8),true,(41051/125000)⟩⟩, .regular ⟨.polynomial 57,[11, 14, 19, 705, 628],⟨areaIndex (1,5,7),true,(76669/500000)⟩⟩,
   .regular ⟨.polynomial 58,[51, 37, 87, 706, 14],⟨areaIndex (1,2,7),false,(13979/62500)⟩⟩, .regular ⟨.polynomial 68,[85, 701, 72, 703, 41],⟨areaIndex (4,5,8),true,(133461/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[2, 733, 718, 24, 20, 93, 693],⟨areaIndex (5,7,8),true,(8951/50000)⟩⟩, .regular ⟨.polynomial 69,[719, 24, 57, 94, 71, 734, 694],⟨areaIndex (7,8,9),true,(109427/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[41, 78, 20, 720, 710, 90, 18],⟨areaIndex (1,2,8),false,(151613/500000)⟩⟩, .regular ⟨.polynomial 76,[32, 87, 29, 729, 71, 11, 692],⟨areaIndex (1,5,9),true,(15207/50000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(15207/50000)⟩, ⟨areaIndex (1,2,8),false,(151613/500000)⟩, ⟨areaIndex (7,8,9),true,(109427/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(8951/50000)⟩, ⟨areaIndex (4,5,8),true,(133461/1000000)⟩, ⟨areaIndex (1,2,7),false,(13979/62500)⟩,
   ⟨areaIndex (1,5,7),true,(76669/500000)⟩, ⟨areaIndex (0,5,8),true,(41051/125000)⟩, ⟨areaIndex (0,5,7),true,(30269/100000)⟩,
   ⟨areaIndex (4,5,9),true,(154299/500000)⟩, ⟨areaIndex (0,3,4),true,(211101/1000000)⟩, ⟨areaIndex (3,5,9),true,(311801/1000000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.polynomial 20,[25, 716, 9, 14, 0, 720, 635],⟨areaIndex (1,4,9),true,(4971/31250)⟩⟩, .regular ⟨.polynomial 52,[723, 73, 96, 19, 87, 713, 24],⟨areaIndex (0,1,7),true,(42929/200000)⟩⟩,
   .regular ⟨.polynomial 21,[12, 714, 68, 74, 743, 24, 637],⟨areaIndex (0,4,7),true,(17233/100000)⟩⟩, .regular ⟨.polynomial 22,[13, 80, 711, 75, 740, 36, 680],⟨areaIndex (0,3,8),true,(115529/500000)⟩⟩,
   .regular ⟨.polynomial 53,[1, 81, 67, 76, 741, 716, 681],⟨areaIndex (0,7,8),true,(74977/500000)⟩⟩, .regular ⟨.polynomial 23,[64, 23, 727, 38, 41, 717, 28],⟨areaIndex (1,3,7),true,(233411/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[69, 24, 728, 28, 98, 718, 29],⟨areaIndex (1,4,7),true,(10131/50000)⟩⟩, .regular ⟨.polynomial 47,[0, 713, 70, 33, 729, 717, 47],⟨areaIndex (1,4,8),true,(52621/250000)⟩⟩,
   .regular ⟨.polynomial 90,[34, 71, 714, 1, 32, 74, 47],⟨areaIndex (1,3,8),true,(293851/1000000)⟩⟩, .regular ⟨.polynomial 77,[42, 72, 715, 76, 86, 75, 48],⟨areaIndex (2,3,8),true,(73767/250000)⟩⟩,
   .regular ⟨.polynomial 82,[42, 14, 43, 747, 82, 718, 699],⟨areaIndex (2,4,8),true,(229141/1000000)⟩⟩, .regular ⟨.polynomial 26,[759, 74, 28, 6, 754, 733, 708],⟨areaIndex (2,7,8),true,(128103/1000000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(128103/1000000)⟩, ⟨areaIndex (2,4,8),true,(229141/1000000)⟩, ⟨areaIndex (2,3,8),true,(73767/250000)⟩,
   ⟨areaIndex (1,3,8),true,(293851/1000000)⟩, ⟨areaIndex (1,4,8),true,(52621/250000)⟩, ⟨areaIndex (1,4,7),true,(10131/50000)⟩,
   ⟨areaIndex (1,3,7),true,(233411/1000000)⟩, ⟨areaIndex (0,7,8),true,(74977/500000)⟩, ⟨areaIndex (0,3,8),true,(115529/500000)⟩,
   ⟨areaIndex (0,4,7),true,(17233/100000)⟩, ⟨areaIndex (0,1,7),true,(42929/200000)⟩, ⟨areaIndex (1,4,9),true,(4971/31250)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.polynomial 70,[760, 14, 742, 7, 28, 734, 46],⟨areaIndex (0,1,9),true,(101253/500000)⟩⟩, .regular ⟨.polynomial 91,[12, 8, 40, 735, 0, 76, 710],⟨areaIndex (7,8,9),true,(116931/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[101, 58, 19],⟨areaIndex (0,1,2),false,(312611/1000000)⟩⟩, .regular ⟨.polynomial 93,[13, 756, 9],⟨areaIndex (0,1,3),true,(8454/15625)⟩⟩,
   .regular ⟨.polynomial 94,[14, 13, 9],⟨areaIndex (0,1,4),true,(117919/200000)⟩⟩, .regular ⟨.polynomial 95,[15, 25, 74],⟨areaIndex (0,1,5),true,(117579/500000)⟩⟩,
   .regular ⟨.polynomial 54,[713, 13, 740],⟨areaIndex (0,1,7),false,(311601/1000000)⟩⟩, .regular ⟨.polynomial 54,[17, 14, 741],⟨areaIndex (0,1,8),true,(457599/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[88, 74, 732],⟨areaIndex (0,2,5),false,(148333/200000)⟩⟩, .regular ⟨.polynomial 96,[65, 16, 9],⟨areaIndex (0,2,8),true,(254157/500000)⟩⟩,
   .regular ⟨.polynomial 97,[70, 759, 59],⟨areaIndex (0,3,4),false,(24747/62500)⟩⟩, .regular ⟨.polynomial 28,[19, 30, 729],⟨areaIndex (0,3,5),true,(326233/500000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(326233/500000)⟩, ⟨areaIndex (0,3,4),false,(24747/62500)⟩, ⟨areaIndex (0,2,8),true,(254157/500000)⟩,
   ⟨areaIndex (0,2,5),false,(148333/200000)⟩, ⟨areaIndex (0,1,8),true,(457599/1000000)⟩, ⟨areaIndex (0,1,7),false,(311601/1000000)⟩,
   ⟨areaIndex (0,1,5),true,(117579/500000)⟩, ⟨areaIndex (0,1,4),true,(117919/200000)⟩, ⟨areaIndex (0,1,3),true,(8454/15625)⟩,
   ⟨areaIndex (0,1,2),false,(312611/1000000)⟩, ⟨areaIndex (7,8,9),true,(116931/1000000)⟩, ⟨areaIndex (0,1,9),true,(101253/500000)⟩] ++ state56

theorem steps57_checked : replay facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.polynomial 55,[761, 31, 28],⟨areaIndex (0,4,5),true,(554869/1000000)⟩⟩, .regular ⟨.polynomial 49,[22, 759, 89],⟨areaIndex (0,4,9),true,(452167/1000000)⟩⟩,
   .regular ⟨.polynomial 98,[21, 760, 12],⟨areaIndex (0,8,9),true,(71977/200000)⟩⟩, .regular ⟨.polynomial 99,[32, 21, 77],⟨areaIndex (1,2,3),false,(100271/250000)⟩⟩,
   .regular ⟨.polynomial 100,[0, 758, 706],⟨areaIndex (1,3,9),false,(6773/12500)⟩⟩, .regular ⟨.polynomial 59,[34, 22, 72],⟨areaIndex (1,2,4),false,(50733/125000)⟩⟩,
   .regular ⟨.polynomial 101,[0, 760, 706],⟨areaIndex (1,4,9),false,(609833/1000000)⟩⟩, .regular ⟨.polynomial 102,[36, 88, 743],⟨areaIndex (1,2,5),false,(412841/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[33, 762, 70],⟨areaIndex (1,8,9),false,(314501/500000)⟩⟩, .regular ⟨.polynomial 78,[24, 57, 739],⟨areaIndex (1,3,5),true,(399193/500000)⟩⟩,
   .regular ⟨.polynomial 104,[27, 40, 54],⟨areaIndex (1,4,5),true,(760103/1000000)⟩⟩, .regular ⟨.polynomial 50,[717, 27, 39],⟨areaIndex (1,5,8),false,(16801/31250)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(16801/31250)⟩, ⟨areaIndex (1,4,5),true,(760103/1000000)⟩, ⟨areaIndex (1,3,5),true,(399193/500000)⟩,
   ⟨areaIndex (1,8,9),false,(314501/500000)⟩, ⟨areaIndex (1,2,5),false,(412841/1000000)⟩, ⟨areaIndex (1,4,9),false,(609833/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(50733/125000)⟩, ⟨areaIndex (1,3,9),false,(6773/12500)⟩, ⟨areaIndex (1,2,3),false,(100271/250000)⟩,
   ⟨areaIndex (0,8,9),true,(71977/200000)⟩, ⟨areaIndex (0,4,9),true,(452167/1000000)⟩, ⟨areaIndex (0,4,5),true,(554869/1000000)⟩] ++ state57

theorem steps58_checked : replay facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.polynomial 71,[42, 758, 39],⟨areaIndex (1,5,8),true,(212679/500000)⟩⟩, .regular ⟨.polynomial 105,[27, 114, 743],⟨areaIndex (2,3,5),true,(4859/6250)⟩⟩,
   .regular ⟨.polynomial 105,[673, 28, 744],⟨areaIndex (2,5,8),false,(129733/250000)⟩⟩, .regular ⟨.polynomial 84,[106, 751, 59],⟨areaIndex (2,4,5),true,(757267/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[752, 28, 43],⟨areaIndex (2,5,8),true,(400123/1000000)⟩⟩, .regular ⟨.polynomial 31,[747, 100, 44],⟨areaIndex (3,5,7),true,(41597/100000)⟩⟩,
   .regular ⟨.polynomial 32,[46, 105, 45],⟨areaIndex (4,5,7),true,(26199/62500)⟩⟩, .support 106 ⟨areaIndex (1,2,9), areaIndex (2,7,9), areaIndex (1,2,7), (1023/1000)⟩ [48, 85] ⟨areaIndex (1,2,9),false,(66511/200000)⟩,
   .support 60 ⟨areaIndex (1,3,7), areaIndex (3,7,9), areaIndex (1,7,9), (1023/1000)⟩ [38, 93] ⟨areaIndex (1,7,9),true,(63431/500000)⟩, .support 107 ⟨areaIndex (7,8,9), areaIndex (2,8,9), areaIndex (2,7,8), (1023/1000)⟩ [79, 83] ⟨areaIndex (7,8,9),false,(330747/1000000)⟩,
   .support 108 ⟨areaIndex (1,3,4), areaIndex (1,3,7), areaIndex (3,4,7), (1023/1000)⟩ [87, 98] ⟨areaIndex (1,3,4),false,(361809/1000000)⟩, .support 51 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [36, 85] ⟨areaIndex (4,8,9),true,(135339/1000000)⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(135339/1000000)⟩, ⟨areaIndex (1,3,4),false,(361809/1000000)⟩, ⟨areaIndex (7,8,9),false,(330747/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(63431/500000)⟩, ⟨areaIndex (1,2,9),false,(66511/200000)⟩, ⟨areaIndex (4,5,7),true,(26199/62500)⟩,
   ⟨areaIndex (3,5,7),true,(41597/100000)⟩, ⟨areaIndex (2,5,8),true,(400123/1000000)⟩, ⟨areaIndex (2,4,5),true,(757267/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(129733/250000)⟩, ⟨areaIndex (2,3,5),true,(4859/6250)⟩, ⟨areaIndex (1,5,8),true,(212679/500000)⟩] ++ state58

theorem steps59_checked : replay facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.polynomial 34,[23],⟨areaIndex (0,2,5),true,(554869/1000000)⟩⟩, .regular ⟨.polynomial 34,[28],⟨areaIndex (0,4,5),false,(148333/200000)⟩⟩,
   .regular ⟨.polynomial 35,[12],⟨areaIndex (3,4,5),false,(1391/6250)⟩⟩, .regular ⟨.polynomial 62,[11],⟨areaIndex (2,3,4),false,(242733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,2, true⟩,[747, 774, 47, 50, 800, 108],⟨areaIndex (0,2,7),false,(11729/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,9, true⟩,[748, 775, 48, 51, 40, 108],⟨areaIndex (0,7,9),false,(70757/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,5, false⟩,[749, 776, 49, 52, 5, 72, 15],⟨areaIndex (2,5,7),false,(621/4000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[750, 777, 50, 53, 65, 784, 763],⟨areaIndex (3,4,7),true,(15877/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[751, 778, 51, 54, 85, 68, 114],⟨areaIndex (3,7,9),true,(1789/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[752, 779, 52, 55, 31, 56, 9],⟨areaIndex (4,7,9),true,(194889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[751, 111, 799, 102, 795, 47, 766],⟨areaIndex (4,7,8),true,(107689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[748, 765, 66, 55, 75, 775, 74],⟨areaIndex (2,8,9),true,(130589/1000000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(130589/1000000)⟩, ⟨areaIndex (4,7,8),true,(107689/1000000)⟩, ⟨areaIndex (4,7,9),true,(194889/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(1789/10000)⟩, ⟨areaIndex (3,4,7),true,(15877/125000)⟩, ⟨areaIndex (2,5,7),false,(621/4000)⟩,
   ⟨areaIndex (0,7,9),false,(70757/200000)⟩, ⟨areaIndex (0,2,7),false,(11729/31250)⟩, ⟨areaIndex (2,3,4),false,(242733/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(1391/6250)⟩, ⟨areaIndex (0,4,5),false,(148333/200000)⟩, ⟨areaIndex (0,2,5),true,(554869/1000000)⟩] ++ state59

theorem steps60_checked : replay facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,0,5, false⟩,[10, 64, 67, 797, 10],⟨areaIndex (0,5,8),false,(128801/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,9, false⟩,[11, 65, 68, 798, 48, 60, 61],⟨areaIndex (1,8,9),true,(92539/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[12, 66, 69, 799, 13, 739],⟨areaIndex (2,5,8),false,(128137/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[13, 67, 70, 800, 804, 7, 21],⟨areaIndex (3,7,8),true,(1857/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[14, 68, 71, 801, 93, 771, 75],⟨areaIndex (3,8,9),true,(168613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[751, 7, 799, 62, 813, 82, 795],⟨areaIndex (1,2,7),true,(24303/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,1,2, true⟩,[748, 23, 72, 59, 36, 34],⟨areaIndex (1,2,7),false,(8613/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[749, 24, 73, 60, 749],⟨areaIndex (1,5,7),false,(259773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[750, 72, 31, 60, 816, 760, 47],⟨areaIndex (0,2,8),false,(87579/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,0,9, true⟩,[751, 73, 32, 61, 56, 755, 753],⟨areaIndex (0,8,9),false,(716237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,1,4, true⟩,[752, 74, 33, 62, 752],⟨areaIndex (1,4,8),false,(161379/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,3, false⟩,[35, 74, 793, 77, 769, 47, 67],⟨areaIndex (0,3,7),false,(14253/62500)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(14253/62500)⟩, ⟨areaIndex (1,4,8),false,(161379/500000)⟩, ⟨areaIndex (0,8,9),false,(716237/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(87579/125000)⟩, ⟨areaIndex (1,5,7),false,(259773/1000000)⟩, ⟨areaIndex (1,2,7),false,(8613/40000)⟩,
   ⟨areaIndex (1,2,7),true,(24303/250000)⟩, ⟨areaIndex (3,8,9),true,(168613/1000000)⟩, ⟨areaIndex (3,7,8),true,(1857/12500)⟩,
   ⟨areaIndex (2,5,8),false,(128137/250000)⟩, ⟨areaIndex (1,8,9),true,(92539/500000)⟩, ⟨areaIndex (0,5,8),false,(128801/250000)⟩] ++ state60

theorem steps61_checked : replay facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,0,4, false⟩,[36, 75, 794, 78, 769, 47, 809],⟨areaIndex (0,4,7),false,(140131/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[37, 76, 795, 79, 769, 12],⟨areaIndex (0,5,7),false,(17129/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,8, false⟩,[38, 77, 796, 80, 769, 81],⟨areaIndex (0,7,8),false,(48731/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[39, 78, 797, 81, 89, 37, 65],⟨areaIndex (2,3,7),true,(71637/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[40, 79, 798, 82, 93, 36, 65],⟨areaIndex (2,4,7),true,(268333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[41, 80, 799, 83, 807, 92, 17],⟨areaIndex (2,7,9),true,(61703/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,4,8, true⟩,[42, 81, 800, 84, 7, 82],⟨areaIndex (4,7,8),false,(37947/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,3, true⟩,[714, 37, 791, 3, 93, 762],⟨areaIndex (1,3,7),false,(188523/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[715, 38, 792, 4, 715],⟨areaIndex (2,3,7),false,(39803/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, false⟩,[716, 39, 793, 5, 759, 754],⟨areaIndex (3,7,9),false,(57371/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[717, 788, 41, 72, 114, 771],⟨areaIndex (0,3,8),false,(340021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,4, true⟩,[718, 789, 42, 73, 826, 93, 33],⟨areaIndex (0,4,8),false,(8661/50000)⟩⟩]

def state62 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(8661/50000)⟩, ⟨areaIndex (0,3,8),false,(340021/1000000)⟩, ⟨areaIndex (3,7,9),false,(57371/125000)⟩,
   ⟨areaIndex (2,3,7),false,(39803/100000)⟩, ⟨areaIndex (1,3,7),false,(188523/500000)⟩, ⟨areaIndex (4,7,8),false,(37947/250000)⟩,
   ⟨areaIndex (2,7,9),true,(61703/500000)⟩, ⟨areaIndex (2,4,7),true,(268333/1000000)⟩, ⟨areaIndex (2,3,7),true,(71637/250000)⟩,
   ⟨areaIndex (0,7,8),false,(48731/200000)⟩, ⟨areaIndex (0,5,7),false,(17129/40000)⟩, ⟨areaIndex (0,4,7),false,(140131/500000)⟩] ++ state61

theorem steps62_checked : replay facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[719, 790, 43, 74, 35, 60],⟨areaIndex (0,5,8),true,(344729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[720, 791, 44, 75, 99, 768],⟨areaIndex (1,3,8),false,(438977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[721, 792, 45, 76, 721],⟨areaIndex (2,3,8),false,(413877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[722, 793, 46, 77, 765, 760],⟨areaIndex (3,8,9),false,(48717/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[723, 794, 47, 78, 764, 795, 760],⟨areaIndex (4,8,9),false,(181791/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[766, 46, 801, 12, 832, 40],⟨areaIndex (0,2,7),true,(121527/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,5, true⟩,[767, 47, 802, 13, 41, 65],⟨areaIndex (0,5,7),true,(322371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,4, true⟩,[768, 48, 803, 14, 108, 773],⟨areaIndex (1,4,7),false,(306217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,5, true⟩,[769, 49, 804, 15, 110, 57],⟨areaIndex (1,5,7),true,(78147/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,9, true⟩,[770, 50, 805, 16, 823, 62, 773],⟨areaIndex (1,7,9),false,(419951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[771, 51, 806, 17, 771],⟨areaIndex (2,4,7),false,(369393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, true⟩,[772, 52, 807, 18, 771, 770],⟨areaIndex (2,7,9),false,(64559/200000)⟩⟩]

def state63 : List Endpoint :=
  [⟨areaIndex (2,7,9),false,(64559/200000)⟩, ⟨areaIndex (2,4,7),false,(369393/1000000)⟩, ⟨areaIndex (1,7,9),false,(419951/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(78147/500000)⟩, ⟨areaIndex (1,4,7),false,(306217/1000000)⟩, ⟨areaIndex (0,5,7),true,(322371/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(121527/500000)⟩, ⟨areaIndex (4,8,9),false,(181791/500000)⟩, ⟨areaIndex (3,8,9),false,(48717/125000)⟩,
   ⟨areaIndex (2,3,8),false,(413877/1000000)⟩, ⟨areaIndex (1,3,8),false,(438977/1000000)⟩, ⟨areaIndex (0,5,8),true,(344729/1000000)⟩] ++ state62

theorem steps63_checked : replay facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[773, 53, 808, 19, 44, 45],⟨areaIndex (3,4,7),false,(210987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[774, 54, 809, 20, 732, 807],⟨areaIndex (3,5,7),false,(525437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,8, true⟩,[775, 55, 810, 21, 11, 806, 804],⟨areaIndex (3,7,8),false,(206123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[776, 56, 811, 22, 776],⟨areaIndex (4,5,7),false,(130061/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[777, 57, 812, 23, 776, 772],⟨areaIndex (4,7,9),false,(484781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[778, 105, 60, 90, 778],⟨areaIndex (2,4,8),false,(347993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[779, 106, 61, 91, 778, 777],⟨areaIndex (2,8,9),false,(409367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[780, 107, 62, 92, 51, 52],⟨areaIndex (3,4,8),false,(3183/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[6, 107, 40, 810, 118, 122, 38],⟨areaIndex (1,2,8),true,(24913/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,5, true⟩,[7, 108, 41, 811, 7],⟨areaIndex (3,5,8),false,(197857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[6, 109, 47, 110, 56, 32],⟨areaIndex (0,5,8),false,(101547/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[7, 110, 48, 111, 836, 73, 101],⟨areaIndex (1,3,8),true,(151613/500000)⟩⟩]

def state64 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(151613/500000)⟩, ⟨areaIndex (0,5,8),false,(101547/200000)⟩, ⟨areaIndex (3,5,8),false,(197857/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(24913/200000)⟩, ⟨areaIndex (3,4,8),false,(3183/25000)⟩, ⟨areaIndex (2,8,9),false,(409367/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(347993/1000000)⟩, ⟨areaIndex (4,7,9),false,(484781/1000000)⟩, ⟨areaIndex (4,5,7),false,(130061/250000)⟩,
   ⟨areaIndex (3,7,8),false,(206123/1000000)⟩, ⟨areaIndex (3,5,7),false,(525437/1000000)⟩, ⟨areaIndex (3,4,7),false,(210987/1000000)⟩] ++ state63

theorem steps64_checked : replay facts clauses state63 steps64 = some state64 := by decide +kernel

def steps65 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[8, 111, 49, 112, 16, 15],⟨areaIndex (1,7,8),false,(32981/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[9, 112, 50, 113, 829, 71, 33],⟨areaIndex (2,3,8),true,(297967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,7, false⟩,[10, 113, 51, 114, 15, 822],⟨areaIndex (2,7,8),false,(178917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[11, 114, 52, 115, 11],⟨areaIndex (4,5,8),false,(46707/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,7, true⟩,[12, 115, 53, 116, 12],⟨areaIndex (5,7,8),false,(139547/500000)⟩⟩]

def state65 : List Endpoint :=
  [⟨areaIndex (5,7,8),false,(139547/500000)⟩, ⟨areaIndex (4,5,8),false,(46707/200000)⟩, ⟨areaIndex (2,7,8),false,(178917/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(297967/1000000)⟩, ⟨areaIndex (1,7,8),false,(32981/250000)⟩] ++ state64

theorem steps65_checked : replay facts clauses state64 steps65 = some state65 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(312611/1000000)⟩, ⟨areaIndex (0,1,3),true,(8454/15625)⟩,
   ⟨areaIndex (0,1,3),false,(750838462893/1000000000000)⟩, ⟨areaIndex (0,1,4),true,(117919/200000)⟩, ⟨areaIndex (0,1,4),false,(18584373543/25000000000)⟩,
   ⟨areaIndex (0,1,5),true,(117579/500000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(42929/200000)⟩,
   ⟨areaIndex (0,1,7),false,(311601/1000000)⟩, ⟨areaIndex (0,1,8),true,(457599/1000000)⟩, ⟨areaIndex (0,1,8),false,(138638626587/250000000000)⟩,
   ⟨areaIndex (0,1,9),true,(101253/500000)⟩, ⟨areaIndex (0,1,9),false,(550297700319/1000000000000)⟩, ⟨areaIndex (0,2,3),true,(600753/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(861910561173/1000000000000)⟩, ⟨areaIndex (0,2,4),true,(703031/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(554869/1000000)⟩, ⟨areaIndex (0,2,5),false,(148333/200000)⟩, ⟨areaIndex (0,2,7),true,(121527/500000)⟩,
   ⟨areaIndex (0,2,7),false,(11729/31250)⟩, ⟨areaIndex (0,2,8),true,(254157/500000)⟩, ⟨areaIndex (0,2,8),false,(87579/125000)⟩,
   ⟨areaIndex (0,2,9),true,(41499/250000)⟩, ⟨areaIndex (0,2,9),false,(562190249559/1000000000000)⟩, ⟨areaIndex (0,3,4),true,(211101/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(24747/62500)⟩, ⟨areaIndex (0,3,5),true,(326233/500000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,7),false,(14253/62500)⟩, ⟨areaIndex (0,3,8),true,(115529/500000)⟩,
   ⟨areaIndex (0,3,8),false,(340021/1000000)⟩, ⟨areaIndex (0,3,9),true,(360729/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(554869/1000000)⟩, ⟨areaIndex (0,4,5),false,(148333/200000)⟩, ⟨areaIndex (0,4,7),true,(17233/100000)⟩,
   ⟨areaIndex (0,4,7),false,(140131/500000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),false,(8661/50000)⟩,
   ⟨areaIndex (0,4,9),true,(452167/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),true,(322371/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(17129/40000)⟩, ⟨areaIndex (0,5,8),true,(344729/1000000)⟩, ⟨areaIndex (0,5,8),false,(101547/200000)⟩,
   ⟨areaIndex (0,5,9),true,(89429/250000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,8),true,(74977/500000)⟩,
   ⟨areaIndex (0,7,8),false,(48731/200000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),false,(70757/200000)⟩,
   ⟨areaIndex (0,8,9),true,(71977/200000)⟩, ⟨areaIndex (0,8,9),false,(716237/1000000)⟩, ⟨areaIndex (1,2,3),true,(6267/50000)⟩,
   ⟨areaIndex (1,2,3),false,(100271/250000)⟩, ⟨areaIndex (1,2,4),true,(26573/200000)⟩, ⟨areaIndex (1,2,4),false,(50733/125000)⟩,
   ⟨areaIndex (1,2,5),true,(2501/15625)⟩, ⟨areaIndex (1,2,5),false,(412841/1000000)⟩, ⟨areaIndex (1,2,7),true,(24303/250000)⟩,
   ⟨areaIndex (1,2,7),false,(8613/40000)⟩, ⟨areaIndex (1,2,8),true,(24913/200000)⟩, ⟨areaIndex (1,2,8),false,(151613/500000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(66511/200000)⟩, ⟨areaIndex (1,3,4),true,(454853/3125000)⟩,
   ⟨areaIndex (1,3,4),false,(361809/1000000)⟩, ⟨areaIndex (1,3,5),true,(399193/500000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(233411/1000000)⟩, ⟨areaIndex (1,3,7),false,(188523/500000)⟩, ⟨areaIndex (1,3,8),true,(151613/500000)⟩,
   ⟨areaIndex (1,3,8),false,(438977/1000000)⟩, ⟨areaIndex (1,3,9),true,(30973/250000)⟩, ⟨areaIndex (1,3,9),false,(6773/12500)⟩,
   ⟨areaIndex (1,4,5),true,(760103/1000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,7),true,(10131/50000)⟩,
   ⟨areaIndex (1,4,7),false,(306217/1000000)⟩, ⟨areaIndex (1,4,8),true,(52621/250000)⟩, ⟨areaIndex (1,4,8),false,(161379/500000)⟩,
   ⟨areaIndex (1,4,9),true,(4971/31250)⟩, ⟨areaIndex (1,4,9),false,(609833/1000000)⟩, ⟨areaIndex (1,5,7),true,(78147/500000)⟩,
   ⟨areaIndex (1,5,7),false,(259773/1000000)⟩, ⟨areaIndex (1,5,8),true,(212679/500000)⟩, ⟨areaIndex (1,5,8),false,(16801/31250)⟩,
   ⟨areaIndex (1,5,9),true,(15207/50000)⟩, ⟨areaIndex (1,5,9),false,(95423596751/100000000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),false,(32981/250000)⟩, ⟨areaIndex (1,7,9),true,(63431/500000)⟩, ⟨areaIndex (1,7,9),false,(419951/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(92539/500000)⟩, ⟨areaIndex (1,8,9),false,(314501/500000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(242733/1000000)⟩, ⟨areaIndex (2,3,5),true,(4859/6250)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,7),true,(71637/250000)⟩, ⟨areaIndex (2,3,7),false,(39803/100000)⟩, ⟨areaIndex (2,3,8),true,(297967/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(413877/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(233755287753/1000000000000)⟩,
   ⟨areaIndex (2,4,5),true,(757267/1000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,4,7),true,(268333/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(369393/1000000)⟩, ⟨areaIndex (2,4,8),true,(229141/1000000)⟩, ⟨areaIndex (2,4,8),false,(347993/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(3269/31250)⟩, ⟨areaIndex (2,4,9),false,(296969/1000000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),false,(621/4000)⟩, ⟨areaIndex (2,5,8),true,(400123/1000000)⟩, ⟨areaIndex (2,5,8),false,(128137/250000)⟩,
   ⟨areaIndex (2,5,9),true,(41361/200000)⟩, ⟨areaIndex (2,5,9),false,(347800115779/500000000000)⟩, ⟨areaIndex (2,7,8),true,(128103/1000000)⟩,
   ⟨areaIndex (2,7,8),false,(178917/1000000)⟩, ⟨areaIndex (2,7,9),true,(61703/500000)⟩, ⟨areaIndex (2,7,9),false,(64559/200000)⟩,
   ⟨areaIndex (2,8,9),true,(130589/1000000)⟩, ⟨areaIndex (2,8,9),false,(409367/1000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(1391/6250)⟩, ⟨areaIndex (3,4,7),true,(15877/125000)⟩, ⟨areaIndex (3,4,7),false,(210987/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),false,(3183/25000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),false,(248187771753/1000000000000)⟩, ⟨areaIndex (3,5,7),true,(41597/100000)⟩, ⟨areaIndex (3,5,7),false,(525437/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),false,(197857/1000000)⟩, ⟨areaIndex (3,5,9),true,(311801/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(200392371/250000000)⟩, ⟨areaIndex (3,7,8),true,(1857/12500)⟩, ⟨areaIndex (3,7,8),false,(206123/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(1789/10000)⟩, ⟨areaIndex (3,7,9),false,(57371/125000)⟩, ⟨areaIndex (3,8,9),true,(168613/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(48717/125000)⟩, ⟨areaIndex (4,5,7),true,(26199/62500)⟩, ⟨areaIndex (4,5,7),false,(130061/250000)⟩,
   ⟨areaIndex (4,5,8),true,(133461/1000000)⟩, ⟨areaIndex (4,5,8),false,(46707/200000)⟩, ⟨areaIndex (4,5,9),true,(154299/500000)⟩,
   ⟨areaIndex (4,5,9),false,(819957865667/1000000000000)⟩, ⟨areaIndex (4,7,8),true,(107689/1000000)⟩, ⟨areaIndex (4,7,8),false,(37947/250000)⟩,
   ⟨areaIndex (4,7,9),true,(194889/1000000)⟩, ⟨areaIndex (4,7,9),false,(484781/1000000)⟩, ⟨areaIndex (4,8,9),true,(135339/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(181791/500000)⟩, ⟨areaIndex (5,7,8),true,(8951/50000)⟩, ⟨areaIndex (5,7,8),false,(139547/500000)⟩,
   ⟨areaIndex (7,8,9),true,(116931/1000000)⟩, ⟨areaIndex (7,8,9),false,(330747/1000000)⟩]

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
  have hb59 := replay_sound hs hx hr hb58 steps58_checked
  have hb60 := replay_sound hs hx hr hb59 steps59_checked
  have hb61 := replay_sound hs hx hr hb60 steps60_checked
  have hb62 := replay_sound hs hx hr hb61 steps61_checked
  have hb63 := replay_sound hs hx hr hb62 steps62_checked
  have hb64 := replay_sound hs hx hr hb63 steps63_checked
  have hb65 := replay_sound hs hx hr hb64 steps64_checked
  have hb66 := replay_sound hs hx hr hb65 steps65_checked
  have hsub : exported.all (state65.contains) = true := by decide +kernel
  intro e he
  exact hb66 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmpppmStage1
