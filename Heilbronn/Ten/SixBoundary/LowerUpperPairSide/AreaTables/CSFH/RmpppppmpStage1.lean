module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpppppmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmpStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(341761/500000)), ((21139/200000),(589857/1000000)), ((698323/1000000),(881577/1000000)), ((561807/1000000),(907/1000)), ((698323/1000000),(881577/1000000)), ((561807/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((268031/1000000),(688097/1000000)), ((212863/1000000),(16389/25000)), ((21133/200000),(541677/1000000)), ((420179/1000000),(223627/250000)), ((420363/500000),(1)), ((119863/1000000),(149681/250000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(693921875049/1000000000000)⟩, ⟨areaIndex (2,5,9),false,(179944934963/250000000000)⟩, ⟨areaIndex (2,4,9),false,(301677/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,9),false,(237461128749/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(935055961/1000000000)⟩,
   ⟨areaIndex (1,8,9),false,(39999046933/50000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,9),false,(312152803123/500000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(440267532403/500000000000)⟩, ⟨areaIndex (0,1,4),false,(9865675473/12500000000)⟩, ⟨areaIndex (0,1,3),false,(407671031323/500000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(70055065037/250000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(698323/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(105820994937/500000000000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(454853/3125000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(54233/500000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(59732467597/500000000000)⟩, ⟨areaIndex (0,2,4),true,(698323/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(53560332489/125000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (693921875049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (179944934963/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (301677/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (237461128749/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (935055961/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (39999046933/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (312152803123/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (440267532403/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (9865675473/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (407671031323/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (70055065037/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (698323/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (105820994937/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (454853/3125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (54233/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (59732467597/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (698323/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (53560332489/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,4,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,1,2,4,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,1,4,7,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 4 2 3 5 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 4 2 5 7 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 2 3 1 4 5 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 5 0 3 4 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 5 1 3 4 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 8 1 4 5 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 7 8 1 2 4 5

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 7 8 2 3 4 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,1,3,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,4,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,3,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (2,4,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,4,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (3,5,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def terms27 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms28 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation32 : Relation := .fan (1,4,5) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,3,5) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (2,3,8) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (2,8,9) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (3,5,7) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (4,5,7) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 1 7 2 3 4 5

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (0,1,4,7)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (1,4,7,8)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 7 8 0 2 4 5

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (0,7,8,9)

def clause44 : Clause := [(relation44.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 40, 20],⟨areaIndex (1,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 31, 21],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[59, 52, 58, 55, 15],⟨areaIndex (0,2,5),true,(2879/25000)⟩⟩, .regular ⟨.polynomial 3,[60, 45, 59, 49, 16],⟨areaIndex (1,2,5),true,(23639/250000)⟩⟩,
   .regular ⟨.polynomial 4,[61, 35, 57, 48, 14],⟨areaIndex (1,2,4),true,(117879/1000000)⟩⟩, .regular ⟨.polynomial 5,[58, 35, 2, 37, 8],⟨areaIndex (0,2,8),true,(110113/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[59, 35, 0, 39, 4],⟨areaIndex (0,2,7),true,(108089/1000000)⟩⟩, .regular ⟨.polynomial 7,[3, 42, 51, 43, 8],⟨areaIndex (1,2,3),true,(50943/500000)⟩⟩,
   .regular ⟨.polynomial 8,[42, 37, 41, 38, 6],⟨areaIndex (2,5,7),true,(105801/1000000)⟩⟩, .regular ⟨.polynomial 9,[4, 30, 50, 43, 16],⟨areaIndex (2,4,7),true,(55487/500000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 31, 52, 1, 13],⟨areaIndex (1,5,7),true,(56607/500000)⟩⟩, .regular ⟨.polynomial 11,[53, 27, 0, 31, 11],⟨areaIndex (1,5,8),true,(108183/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(108183/1000000)⟩, ⟨areaIndex (1,5,7),true,(56607/500000)⟩, ⟨areaIndex (2,4,7),true,(55487/500000)⟩,
   ⟨areaIndex (2,5,7),true,(105801/1000000)⟩, ⟨areaIndex (1,2,3),true,(50943/500000)⟩, ⟨areaIndex (0,2,7),true,(108089/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(110113/1000000)⟩, ⟨areaIndex (1,2,4),true,(117879/1000000)⟩, ⟨areaIndex (1,2,5),true,(23639/250000)⟩,
   ⟨areaIndex (0,2,5),true,(2879/25000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (1,4,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[46, 28, 3, 32, 12],⟨areaIndex (2,5,8),true,(107769/1000000)⟩⟩, .regular ⟨.polynomial 13,[49, 54, 36, 8, 4, 56, 20],⟨areaIndex (2,3,7),true,(63993/500000)⟩⟩,
   .regular ⟨.polynomial 14,[30, 9, 43, 56, 1, 55, 13],⟨areaIndex (2,5,7),true,(61479/500000)⟩⟩, .regular ⟨.polynomial 15,[57, 50, 34, 7, 54, 52, 20],⟨areaIndex (1,4,9),true,(63181/500000)⟩⟩,
   .regular ⟨.polynomial 16,[68, 1, 42, 13, 67, 50, 21],⟨areaIndex (0,4,7),true,(96617/1000000)⟩⟩, .regular ⟨.polynomial 17,[60, 2, 43, 13, 58, 53, 20],⟨areaIndex (1,3,7),true,(103487/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[60, 47, 39, 63, 59, 5, 16],⟨areaIndex (1,5,7),true,(289/2000)⟩⟩, .regular ⟨.polynomial 19,[14, 35, 61, 48, 15, 37, 22],⟨areaIndex (1,7,8),true,(47811/500000)⟩⟩,
   .regular ⟨.polynomial 20,[57, 35, 44, 49, 55, 38, 22],⟨areaIndex (3,7,8),true,(46923/500000)⟩⟩, .regular ⟨.polynomial 21,[76, 72, 3],⟨areaIndex (0,1,3),true,(289487/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[29, 10, 42],⟨areaIndex (1,4,8),false,(340197/500000)⟩⟩, .regular ⟨.polynomial 23,[9, 52, 2],⟨areaIndex (2,3,8),true,(19677/62500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(19677/62500)⟩, ⟨areaIndex (1,4,8),false,(340197/500000)⟩, ⟨areaIndex (0,1,3),true,(289487/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(46923/500000)⟩, ⟨areaIndex (1,7,8),true,(47811/500000)⟩, ⟨areaIndex (1,5,7),true,(289/2000)⟩,
   ⟨areaIndex (1,3,7),true,(103487/1000000)⟩, ⟨areaIndex (0,4,7),true,(96617/1000000)⟩, ⟨areaIndex (1,4,9),true,(63181/500000)⟩,
   ⟨areaIndex (2,5,7),true,(61479/500000)⟩, ⟨areaIndex (2,3,7),true,(63993/500000)⟩, ⟨areaIndex (2,5,8),true,(107769/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[27, 11, 44],⟨areaIndex (2,4,8),false,(85101/125000)⟩⟩, .regular ⟨.polynomial 25,[15, 54, 43],⟨areaIndex (2,4,8),true,(148487/500000)⟩⟩,
   .regular ⟨.polynomial 26,[48, 5, 42],⟨areaIndex (3,5,7),true,(139923/500000)⟩⟩, .support 27 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [55, 2] ⟨areaIndex (2,4,9),true,(3733/40000)⟩,
   .regular ⟨.polynomial 28,[20],⟨areaIndex (1,2,5),true,(50943/500000)⟩⟩, .regular ⟨.polynomial 29,[79],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 30,[57],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 30,[67],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[45, 73, 15, 87, 86, 24, 69],⟨areaIndex (2,3,7),true,(71159/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[45, 0, 84, 26, 82, 7, 58],⟨areaIndex (4,7,8),true,(114543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[43, 54, 82, 83, 85, 60, 7],⟨areaIndex (3,7,8),true,(23079/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[43, 52, 82, 18, 92, 30, 79],⟨areaIndex (1,2,7),true,(23907/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(23907/250000)⟩, ⟨areaIndex (3,7,8),true,(23079/200000)⟩, ⟨areaIndex (4,7,8),true,(114543/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(71159/500000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(50943/500000)⟩, ⟨areaIndex (2,4,9),true,(3733/40000)⟩,
   ⟨areaIndex (3,5,7),true,(139923/500000)⟩, ⟨areaIndex (2,4,8),true,(148487/500000)⟩, ⟨areaIndex (2,4,8),false,(85101/125000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[43, 57, 17, 77, 28, 73, 72],⟨areaIndex (2,3,7),true,(8353/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[14, 3, 17, 78, 81, 9, 65],⟨areaIndex (2,7,9),true,(118469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[44, 53, 76, 18, 81, 63, 62],⟨areaIndex (3,4,7),true,(99109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[8, 12, 24, 2, 8],⟨areaIndex (3,5,7),false,(308491/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[9, 62, 27, 16, 97, 18, 96],⟨areaIndex (0,1,8),true,(58173/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[10, 63, 28, 17, 36, 84, 48],⟨areaIndex (1,4,8),false,(131411/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[11, 64, 29, 18, 11],⟨areaIndex (2,3,8),false,(706231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[12, 65, 30, 19, 80, 46],⟨areaIndex (2,4,8),false,(134473/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[13, 66, 31, 20, 48, 45],⟨areaIndex (2,8,9),false,(147167/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[2, 10, 74, 8, 102, 23, 4],⟨areaIndex (0,1,7),true,(31099/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[2, 12, 75, 36, 17, 88, 34],⟨areaIndex (1,5,7),true,(7393/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[2, 62, 9, 76, 42, 5, 31],⟨areaIndex (1,4,7),false,(410861/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(410861/1000000)⟩, ⟨areaIndex (1,5,7),true,(7393/40000)⟩, ⟨areaIndex (0,1,7),true,(31099/250000)⟩,
   ⟨areaIndex (2,8,9),false,(147167/250000)⟩, ⟨areaIndex (2,4,8),false,(134473/200000)⟩, ⟨areaIndex (2,3,8),false,(706231/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(131411/200000)⟩, ⟨areaIndex (0,1,8),true,(58173/500000)⟩, ⟨areaIndex (3,5,7),false,(308491/500000)⟩,
   ⟨areaIndex (3,4,7),true,(99109/1000000)⟩, ⟨areaIndex (2,7,9),true,(118469/1000000)⟩, ⟨areaIndex (2,3,7),true,(8353/50000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,4, true⟩,[8, 64, 13, 70, 91, 55, 0],⟨areaIndex (1,4,8),false,(327901/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[9, 65, 14, 71, 85, 34],⟨areaIndex (2,5,8),true,(123143/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[30, 66],⟨areaIndex (1,4,5),true,(43467/62500)⟩⟩, .regular ⟨.polynomial 32,[58, 92, 4],⟨areaIndex (4,5,7),false,(75469/125000)⟩⟩,
   .regular ⟨.polynomial 33,[21, 2, 74],⟨areaIndex (2,3,8),false,(690857/1000000)⟩⟩, .regular ⟨.polynomial 34,[16, 82, 18],⟨areaIndex (2,3,8),true,(75091/200000)⟩⟩,
   .regular ⟨.polynomial 35,[83, 16, 69],⟨areaIndex (2,8,9),true,(304469/1000000)⟩⟩, .regular ⟨.polynomial 36,[77, 20, 71],⟨areaIndex (3,5,7),true,(60279/200000)⟩⟩,
   .regular ⟨.polynomial 37,[76, 22, 72],⟨areaIndex (4,5,7),true,(300543/1000000)⟩⟩, .regular ⟨.polynomial 38,[114, 91, 27, 52, 68],⟨areaIndex (1,2,5),true,(55487/500000)⟩⟩,
   .regular ⟨.polynomial 4,[115, 30, 111, 102, 68],⟨areaIndex (1,2,4),true,(14741/125000)⟩⟩, .regular ⟨.polynomial 7,[1, 94, 103, 95, 60],⟨areaIndex (1,2,3),true,(104007/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(104007/1000000)⟩, ⟨areaIndex (1,2,4),true,(14741/125000)⟩, ⟨areaIndex (1,2,5),true,(55487/500000)⟩,
   ⟨areaIndex (4,5,7),true,(300543/1000000)⟩, ⟨areaIndex (3,5,7),true,(60279/200000)⟩, ⟨areaIndex (2,8,9),true,(304469/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(75091/200000)⟩, ⟨areaIndex (2,3,8),false,(690857/1000000)⟩, ⟨areaIndex (4,5,7),false,(75469/125000)⟩,
   ⟨areaIndex (1,4,5),true,(43467/62500)⟩, ⟨areaIndex (2,5,8),true,(123143/1000000)⟩, ⟨areaIndex (1,4,8),false,(327901/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[96, 89, 23, 10, 7],⟨areaIndex (2,5,7),true,(77/625)⟩⟩, .regular ⟨.polynomial 9,[2, 4, 102, 95, 68],⟨areaIndex (2,4,7),true,(113871/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[11, 78, 15, 82, 10],⟨areaIndex (1,5,8),true,(67799/500000)⟩⟩, .regular ⟨.polynomial 12,[97, 79, 2, 83, 11],⟨areaIndex (2,5,8),true,(7909/62500)⟩⟩,
   .regular ⟨.polynomial 14,[80, 5, 93, 13, 0, 105, 15],⟨areaIndex (2,5,7),true,(66647/500000)⟩⟩, .regular ⟨.polynomial 40,[102, 18, 92, 29, 101, 106, 68],⟨areaIndex (1,3,7),true,(108127/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[118, 1, 27, 36, 117, 100, 35],⟨areaIndex (0,4,7),true,(59823/500000)⟩⟩, .regular ⟨.polynomial 19,[8, 83, 16, 96, 9, 33, 70],⟨areaIndex (1,7,8),true,(50113/500000)⟩⟩,
   .regular ⟨.polynomial 41,[22, 1, 109],⟨areaIndex (0,1,4),true,(168521/500000)⟩⟩, .regular ⟨.polynomial 22,[76, 6, 89],⟨areaIndex (1,4,8),false,(652979/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[111, 2, 36],⟨areaIndex (1,4,8),true,(307769/1000000)⟩⟩, .regular ⟨.polynomial 24,[74, 7, 91],⟨areaIndex (2,4,8),false,(662033/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(662033/1000000)⟩, ⟨areaIndex (1,4,8),true,(307769/1000000)⟩, ⟨areaIndex (1,4,8),false,(652979/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(168521/500000)⟩, ⟨areaIndex (1,7,8),true,(50113/500000)⟩, ⟨areaIndex (0,4,7),true,(59823/500000)⟩,
   ⟨areaIndex (1,3,7),true,(108127/1000000)⟩, ⟨areaIndex (2,5,7),true,(66647/500000)⟩, ⟨areaIndex (2,5,8),true,(7909/62500)⟩,
   ⟨areaIndex (1,5,8),true,(67799/500000)⟩, ⟨areaIndex (2,4,7),true,(113871/1000000)⟩, ⟨areaIndex (2,5,7),true,(77/625)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 25,[10, 101, 38],⟨areaIndex (2,4,8),true,(160707/500000)⟩⟩, .support 27 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [18, 1] ⟨areaIndex (2,4,9),true,(13429/125000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[88, 8, 125, 28, 123, 3, 99],⟨areaIndex (4,7,8),true,(117497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[84, 95, 123, 124, 126, 36, 19],⟨areaIndex (3,7,8),true,(11871/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[84, 93, 123, 9, 133, 17, 120],⟨areaIndex (1,2,7),true,(47817/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[84, 20, 30, 118, 17, 114, 113],⟨areaIndex (2,3,7),true,(169269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[8, 3, 10, 119, 122, 4, 23],⟨areaIndex (2,7,9),true,(125333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[48, 101, 15, 25, 20, 122, 86],⟨areaIndex (1,4,8),false,(158947/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[49, 102, 16, 26, 117, 83],⟨areaIndex (2,4,8),false,(130333/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[84, 101, 17, 8, 138, 12, 137],⟨areaIndex (0,1,8),true,(12803/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[1, 7, 111, 20, 139, 13, 0],⟨areaIndex (0,1,7),true,(33487/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[2, 8, 112, 21, 25, 32, 20],⟨areaIndex (1,5,7),true,(198691/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(198691/1000000)⟩, ⟨areaIndex (0,1,7),true,(33487/250000)⟩, ⟨areaIndex (0,1,8),true,(12803/100000)⟩,
   ⟨areaIndex (2,4,8),false,(130333/200000)⟩, ⟨areaIndex (1,4,8),false,(158947/250000)⟩, ⟨areaIndex (2,7,9),true,(125333/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(169269/1000000)⟩, ⟨areaIndex (1,2,7),true,(47817/500000)⟩, ⟨areaIndex (3,7,8),true,(11871/100000)⟩,
   ⟨areaIndex (4,7,8),true,(117497/1000000)⟩, ⟨areaIndex (2,4,9),true,(13429/125000)⟩, ⟨areaIndex (2,4,8),true,(160707/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[32, 100, 9, 104, 15, 140, 1],⟨areaIndex (0,1,8),true,(68449/500000)⟩⟩, .regular ⟨.polynomial 31,[17, 101],⟨areaIndex (1,4,5),true,(175019/250000)⟩⟩,
   .regular ⟨.polynomial 32,[93, 127, 2],⟨areaIndex (4,5,7),false,(294943/500000)⟩⟩, .regular ⟨.polynomial 34,[9, 116, 11],⟨areaIndex (2,3,8),true,(380979/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[117, 9, 103],⟨areaIndex (2,8,9),true,(311333/1000000)⟩⟩, .regular ⟨.polynomial 36,[111, 13, 105],⟨areaIndex (3,5,7),true,(30471/100000)⟩⟩,
   .regular ⟨.polynomial 37,[110, 15, 106],⟨areaIndex (4,5,7),true,(303497/1000000)⟩⟩, .regular ⟨.polynomial 38,[148, 125, 61, 32, 102],⟨areaIndex (1,2,5),true,(110989/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[149, 18, 145, 136, 102],⟨areaIndex (1,2,4),true,(120029/1000000)⟩⟩, .regular ⟨.polynomial 7,[1, 128, 137, 129, 94],⟨areaIndex (1,2,3),true,(104009/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[1, 3, 135, 128, 101],⟨areaIndex (2,4,7),true,(114989/1000000)⟩⟩, .regular ⟨.polynomial 11,[9, 111, 11, 115, 8],⟨areaIndex (1,5,8),true,(141697/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(141697/1000000)⟩, ⟨areaIndex (2,4,7),true,(114989/1000000)⟩, ⟨areaIndex (1,2,3),true,(104009/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(120029/1000000)⟩, ⟨areaIndex (1,2,5),true,(110989/1000000)⟩, ⟨areaIndex (4,5,7),true,(303497/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(30471/100000)⟩, ⟨areaIndex (2,8,9),true,(311333/1000000)⟩, ⟨areaIndex (2,3,8),true,(380979/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(294943/500000)⟩, ⟨areaIndex (1,4,5),true,(175019/250000)⟩, ⟨areaIndex (0,1,8),true,(68449/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 12,[130, 112, 31, 116, 9],⟨areaIndex (2,5,8),true,(13111/100000)⟩⟩, .regular ⟨.polynomial 14,[113, 4, 126, 11, 0, 138, 17],⟨areaIndex (2,5,7),true,(139139/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[135, 14, 125, 21, 134, 139, 101],⟨areaIndex (1,3,7),true,(109991/1000000)⟩⟩, .regular ⟨.polynomial 16,[151, 1, 60, 69, 150, 133, 68],⟨areaIndex (0,4,7),true,(3763/31250)⟩⟩,
   .regular ⟨.polynomial 19,[7, 116, 14, 129, 8, 25, 103],⟨areaIndex (1,7,8),true,(101307/1000000)⟩⟩, .regular ⟨.polynomial 41,[18, 1, 142],⟨areaIndex (0,1,4),true,(86841/250000)⟩⟩,
   .regular ⟨.polynomial 42,[143, 1, 27],⟨areaIndex (1,4,8),true,(77951/250000)⟩⟩, .support 27 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [14, 22] ⟨areaIndex (2,4,9),true,(113009/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[118, 5, 155, 21, 153, 1, 129],⟨areaIndex (4,7,8),true,(117957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[114, 125, 153, 154, 156, 66, 15],⟨areaIndex (3,7,8),true,(119107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[114, 123, 153, 6, 163, 13, 150],⟨areaIndex (1,2,7),true,(5991/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[114, 16, 23, 148, 13, 144, 143],⟨areaIndex (2,3,7),true,(169497/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(169497/1000000)⟩, ⟨areaIndex (1,2,7),true,(5991/62500)⟩, ⟨areaIndex (3,7,8),true,(119107/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(117957/1000000)⟩, ⟨areaIndex (2,4,9),true,(113009/1000000)⟩, ⟨areaIndex (1,4,8),true,(77951/250000)⟩,
   ⟨areaIndex (0,1,4),true,(86841/250000)⟩, ⟨areaIndex (1,7,8),true,(101307/1000000)⟩, ⟨areaIndex (0,4,7),true,(3763/31250)⟩,
   ⟨areaIndex (1,3,7),true,(109991/1000000)⟩, ⟨areaIndex (2,5,7),true,(139139/1000000)⟩, ⟨areaIndex (2,5,8),true,(13111/100000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[28, 3, 7, 149, 152, 4, 19],⟨areaIndex (2,7,9),true,(32031/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[78, 131, 12, 21, 16, 152, 116],⟨areaIndex (1,4,8),false,(315201/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[79, 132, 13, 22, 147, 113],⟨areaIndex (2,4,8),false,(646631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[0, 6, 140, 16, 168, 9, 26],⟨areaIndex (0,1,7),true,(137389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[1, 7, 141, 17, 20, 26, 16],⟨areaIndex (1,5,7),true,(201173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[26, 129, 8, 133, 11, 169, 1],⟨areaIndex (0,1,8),true,(1401/10000)⟩⟩,
   .regular ⟨.polynomial 31,[13, 130],⟨areaIndex (1,4,5),true,(701157/1000000)⟩⟩, .regular ⟨.polynomial 32,[122, 156, 2],⟨areaIndex (4,5,7),false,(146851/250000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 145, 10],⟨areaIndex (2,3,8),true,(95401/250000)⟩⟩, .regular ⟨.polynomial 35,[146, 8, 132],⟨areaIndex (2,8,9),true,(78531/250000)⟩⟩,
   .regular ⟨.polynomial 36,[140, 12, 134],⟨areaIndex (3,5,7),true,(305107/1000000)⟩⟩, .regular ⟨.polynomial 37,[139, 14, 135],⟨areaIndex (4,5,7),true,(303957/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(303957/1000000)⟩, ⟨areaIndex (3,5,7),true,(305107/1000000)⟩, ⟨areaIndex (2,8,9),true,(78531/250000)⟩,
   ⟨areaIndex (2,3,8),true,(95401/250000)⟩, ⟨areaIndex (4,5,7),false,(146851/250000)⟩, ⟨areaIndex (1,4,5),true,(701157/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(1401/10000)⟩, ⟨areaIndex (1,5,7),true,(201173/1000000)⟩, ⟨areaIndex (0,1,7),true,(137389/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(646631/1000000)⟩, ⟨areaIndex (1,4,8),false,(315201/500000)⟩, ⟨areaIndex (2,7,9),true,(32031/250000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 38,[177, 154, 90, 27, 131],⟨areaIndex (1,2,5),true,(55827/500000)⟩⟩, .regular ⟨.polynomial 4,[178, 17, 174, 165, 131],⟨areaIndex (1,2,4),true,(6043/50000)⟩⟩,
   .regular ⟨.polynomial 7,[1, 157, 166, 158, 123],⟨areaIndex (1,2,3),true,(20819/200000)⟩⟩, .regular ⟨.polynomial 9,[1, 3, 164, 157, 130],⟨areaIndex (2,4,7),true,(115339/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[9, 140, 11, 144, 8],⟨areaIndex (1,5,8),true,(7143/50000)⟩⟩, .regular ⟨.polynomial 12,[159, 141, 27, 145, 9],⟨areaIndex (2,5,8),true,(13259/100000)⟩⟩,
   .regular ⟨.polynomial 14,[142, 4, 155, 11, 0, 167, 16],⟨areaIndex (2,5,7),true,(35207/250000)⟩⟩, .regular ⟨.polynomial 40,[164, 14, 154, 20, 163, 168, 130],⟨areaIndex (1,3,7),true,(110347/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[180, 1, 89, 98, 179, 162, 97],⟨areaIndex (0,4,7),true,(60319/500000)⟩⟩, .regular ⟨.polynomial 19,[7, 145, 14, 158, 8, 24, 132],⟨areaIndex (1,7,8),true,(12707/125000)⟩⟩,
   .regular ⟨.polynomial 41,[18, 1, 171],⟨areaIndex (0,1,4),true,(351027/1000000)⟩⟩, .regular ⟨.polynomial 42,[172, 1, 26],⟨areaIndex (1,4,8),true,(312613/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(312613/1000000)⟩, ⟨areaIndex (0,1,4),true,(351027/1000000)⟩, ⟨areaIndex (1,7,8),true,(12707/125000)⟩,
   ⟨areaIndex (0,4,7),true,(60319/500000)⟩, ⟨areaIndex (1,3,7),true,(110347/1000000)⟩, ⟨areaIndex (2,5,7),true,(35207/250000)⟩,
   ⟨areaIndex (2,5,8),true,(13259/100000)⟩, ⟨areaIndex (1,5,8),true,(7143/50000)⟩, ⟨areaIndex (2,4,7),true,(115339/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(20819/200000)⟩, ⟨areaIndex (1,2,4),true,(6043/50000)⟩, ⟨areaIndex (1,2,5),true,(55827/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.support 27 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [14, 21] ⟨areaIndex (2,4,9),true,(7223/62500)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[147, 5, 184, 21, 182, 1, 158],⟨areaIndex (4,7,8),true,(118049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[143, 154, 182, 183, 185, 95, 15],⟨areaIndex (3,7,8),true,(23831/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[143, 152, 182, 6, 192, 13, 179],⟨areaIndex (1,2,7),true,(95943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[143, 16, 23, 177, 13, 173, 172],⟨areaIndex (2,3,7),true,(33919/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[27, 3, 7, 178, 181, 4, 19],⟨areaIndex (2,7,9),true,(6463/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[107, 160, 12, 21, 16, 181, 145],⟨areaIndex (1,4,8),false,(628641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[108, 161, 13, 22, 176, 142],⟨areaIndex (2,4,8),false,(644999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[0, 6, 169, 16, 197, 9, 26],⟨areaIndex (0,1,7),true,(69313/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[1, 7, 170, 17, 20, 26, 16],⟨areaIndex (1,5,7),true,(25279/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[26, 158, 8, 162, 11, 198, 1],⟨areaIndex (0,1,8),true,(5643/40000)⟩⟩, .regular ⟨.polynomial 31,[13, 159],⟨areaIndex (1,4,5),true,(350753/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(350753/500000)⟩, ⟨areaIndex (0,1,8),true,(5643/40000)⟩, ⟨areaIndex (1,5,7),true,(25279/125000)⟩,
   ⟨areaIndex (0,1,7),true,(69313/500000)⟩, ⟨areaIndex (2,4,8),false,(644999/1000000)⟩, ⟨areaIndex (1,4,8),false,(628641/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(6463/50000)⟩, ⟨areaIndex (2,3,7),true,(33919/200000)⟩, ⟨areaIndex (1,2,7),true,(95943/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(23831/200000)⟩, ⟨areaIndex (4,7,8),true,(118049/1000000)⟩, ⟨areaIndex (2,4,9),true,(7223/62500)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 32,[151, 185, 2],⟨areaIndex (4,5,7),false,(117269/200000)⟩⟩, .regular ⟨.polynomial 34,[8, 174, 10],⟨areaIndex (2,3,8),true,(1527/4000)⟩⟩,
   .regular ⟨.polynomial 35,[175, 8, 161],⟨areaIndex (2,8,9),true,(15763/50000)⟩⟩, .regular ⟨.polynomial 36,[169, 12, 163],⟨areaIndex (3,5,7),true,(61031/200000)⟩⟩,
   .regular ⟨.polynomial 37,[168, 14, 164],⟨areaIndex (4,5,7),true,(304049/1000000)⟩⟩, .regular ⟨.polynomial 38,[206, 183, 119, 27, 160],⟨areaIndex (1,2,5),true,(111917/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[207, 17, 203, 194, 160],⟨areaIndex (1,2,4),true,(121241/1000000)⟩⟩, .regular ⟨.polynomial 7,[1, 186, 195, 187, 152],⟨areaIndex (1,2,3),true,(104129/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[1, 3, 193, 186, 159],⟨areaIndex (2,4,7),true,(115483/1000000)⟩⟩, .regular ⟨.polynomial 11,[9, 169, 11, 173, 8],⟨areaIndex (1,5,8),true,(143341/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[188, 170, 27, 174, 9],⟨areaIndex (2,5,8),true,(133097/1000000)⟩⟩, .regular ⟨.polynomial 14,[171, 4, 184, 11, 0, 196, 16],⟨areaIndex (2,5,7),true,(28281/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(28281/200000)⟩, ⟨areaIndex (2,5,8),true,(133097/1000000)⟩, ⟨areaIndex (1,5,8),true,(143341/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(115483/1000000)⟩, ⟨areaIndex (1,2,3),true,(104129/1000000)⟩, ⟨areaIndex (1,2,4),true,(121241/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(111917/1000000)⟩, ⟨areaIndex (4,5,7),true,(304049/1000000)⟩, ⟨areaIndex (3,5,7),true,(61031/200000)⟩,
   ⟨areaIndex (2,8,9),true,(15763/50000)⟩, ⟨areaIndex (2,3,8),true,(1527/4000)⟩, ⟨areaIndex (4,5,7),false,(117269/200000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 40,[193, 14, 183, 20, 192, 197, 159],⟨areaIndex (1,3,7),true,(110499/1000000)⟩⟩, .regular ⟨.polynomial 16,[209, 1, 118, 127, 208, 191, 126],⟨areaIndex (0,4,7),true,(60357/500000)⟩⟩,
   .regular ⟨.polynomial 19,[7, 174, 14, 187, 8, 24, 161],⟨areaIndex (1,7,8),true,(5089/50000)⟩⟩, .regular ⟨.polynomial 41,[18, 1, 200],⟨areaIndex (0,1,4),true,(17617/50000)⟩⟩,
   .regular ⟨.polynomial 42,[201, 1, 26],⟨areaIndex (1,4,8),true,(312829/1000000)⟩⟩, .support 27 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [14, 21] ⟨areaIndex (2,4,9),true,(116489/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[176, 5, 213, 21, 211, 1, 187],⟨areaIndex (4,7,8),true,(59037/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[172, 183, 211, 212, 214, 124, 15],⟨areaIndex (3,7,8),true,(119161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[172, 181, 211, 6, 221, 13, 208],⟨areaIndex (1,2,7),true,(5999/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[172, 16, 23, 206, 13, 202, 201],⟨areaIndex (2,3,7),true,(33927/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[27, 3, 7, 207, 210, 4, 19],⟨areaIndex (2,7,9),true,(129683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[136, 189, 12, 21, 16, 210, 174],⟨areaIndex (1,4,8),false,(628027/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(628027/1000000)⟩, ⟨areaIndex (2,7,9),true,(129683/1000000)⟩, ⟨areaIndex (2,3,7),true,(33927/200000)⟩,
   ⟨areaIndex (1,2,7),true,(5999/62500)⟩, ⟨areaIndex (3,7,8),true,(119161/1000000)⟩, ⟨areaIndex (4,7,8),true,(59037/500000)⟩,
   ⟨areaIndex (2,4,9),true,(116489/1000000)⟩, ⟨areaIndex (1,4,8),true,(312829/1000000)⟩, ⟨areaIndex (0,1,4),true,(17617/50000)⟩,
   ⟨areaIndex (1,7,8),true,(5089/50000)⟩, ⟨areaIndex (0,4,7),true,(60357/500000)⟩, ⟨areaIndex (1,3,7),true,(110499/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[137, 190, 13, 22, 205, 171],⟨areaIndex (2,4,8),false,(16111/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[0, 6, 198, 16, 226, 9, 26],⟨areaIndex (0,1,7),true,(869/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[1, 7, 199, 17, 20, 26, 16],⟨areaIndex (1,5,7),true,(25329/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[26, 187, 8, 191, 11, 227, 1],⟨areaIndex (0,1,8),true,(35359/250000)⟩⟩,
   .regular ⟨.polynomial 31,[13, 188],⟨areaIndex (1,4,5),true,(70163/100000)⟩⟩, .regular ⟨.polynomial 32,[180, 214, 2],⟨areaIndex (4,5,7),false,(117189/200000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 203, 10],⟨areaIndex (2,3,8),true,(95449/250000)⟩⟩, .regular ⟨.polynomial 35,[204, 8, 190],⟨areaIndex (2,8,9),true,(315683/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[196, 13, 192],⟨areaIndex (4,5,7),true,(152037/500000)⟩⟩, .regular ⟨.polynomial 38,[234, 211, 147, 26, 188],⟨areaIndex (1,2,5),true,(56019/500000)⟩⟩,
   .regular ⟨.polynomial 4,[235, 16, 231, 222, 188],⟨areaIndex (1,2,4),true,(60689/500000)⟩⟩, .regular ⟨.polynomial 7,[1, 214, 223, 215, 180],⟨areaIndex (1,2,3),true,(20829/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(20829/200000)⟩, ⟨areaIndex (1,2,4),true,(60689/500000)⟩, ⟨areaIndex (1,2,5),true,(56019/500000)⟩,
   ⟨areaIndex (4,5,7),true,(152037/500000)⟩, ⟨areaIndex (2,8,9),true,(315683/1000000)⟩, ⟨areaIndex (2,3,8),true,(95449/250000)⟩,
   ⟨areaIndex (4,5,7),false,(117189/200000)⟩, ⟨areaIndex (1,4,5),true,(70163/100000)⟩, ⟨areaIndex (0,1,8),true,(35359/250000)⟩,
   ⟨areaIndex (1,5,7),true,(25329/125000)⟩, ⟨areaIndex (0,1,7),true,(869/6250)⟩, ⟨areaIndex (2,4,8),false,(16111/25000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 9,[1, 3, 221, 214, 187],⟨areaIndex (2,4,7),true,(115533/1000000)⟩⟩, .regular ⟨.polynomial 11,[8, 197, 10, 201, 7],⟨areaIndex (1,5,8),true,(71761/500000)⟩⟩,
   .regular ⟨.polynomial 12,[216, 198, 26, 202, 8],⟨areaIndex (2,5,8),true,(133279/1000000)⟩⟩, .regular ⟨.polynomial 14,[199, 4, 212, 10, 0, 224, 15],⟨areaIndex (2,5,7),true,(141609/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[221, 13, 211, 19, 220, 225, 187],⟨areaIndex (1,3,7),true,(110557/1000000)⟩⟩, .regular ⟨.polynomial 16,[237, 1, 146, 155, 236, 219, 154],⟨areaIndex (0,4,7),true,(120741/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[7, 202, 13, 215, 8, 23, 189],⟨areaIndex (1,7,8),true,(101827/1000000)⟩⟩, .regular ⟨.polynomial 41,[17, 1, 228],⟨areaIndex (0,1,4),true,(352781/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[229, 1, 25],⟨areaIndex (1,4,8),true,(312901/1000000)⟩⟩, .support 27 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [13, 20] ⟨areaIndex (2,4,9),true,(58409/500000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[204, 5, 241, 20, 239, 1, 215],⟨areaIndex (4,7,8),true,(59041/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[199, 208, 238, 5, 248, 12, 235],⟨areaIndex (1,2,7),true,(47999/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(47999/500000)⟩, ⟨areaIndex (4,7,8),true,(59041/500000)⟩, ⟨areaIndex (2,4,9),true,(58409/500000)⟩,
   ⟨areaIndex (1,4,8),true,(312901/1000000)⟩, ⟨areaIndex (0,1,4),true,(352781/1000000)⟩, ⟨areaIndex (1,7,8),true,(101827/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(120741/1000000)⟩, ⟨areaIndex (1,3,7),true,(110557/1000000)⟩, ⟨areaIndex (2,5,7),true,(141609/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(133279/1000000)⟩, ⟨areaIndex (1,5,8),true,(71761/500000)⟩, ⟨areaIndex (2,4,7),true,(115533/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[199, 15, 21, 233, 12, 229, 228],⟨areaIndex (2,3,7),true,(42413/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[25, 2, 6, 234, 237, 3, 17],⟨areaIndex (2,7,9),true,(129837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[163, 216, 11, 19, 15, 237, 201],⟨areaIndex (1,4,8),false,(627807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[164, 217, 12, 20, 232, 198],⟨areaIndex (2,4,8),false,(644239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[0, 5, 225, 15, 253, 8, 24],⟨areaIndex (0,1,7),true,(139187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[1, 6, 226, 16, 19, 24, 15],⟨areaIndex (1,5,7),true,(40559/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[24, 214, 7, 218, 10, 254, 1],⟨areaIndex (0,1,8),true,(70781/500000)⟩⟩, .regular ⟨.polynomial 31,[12, 215],⟨areaIndex (1,4,5),true,(701677/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[207, 241, 2],⟨areaIndex (4,5,7),false,(292891/500000)⟩⟩, .regular ⟨.polynomial 34,[8, 230, 37],⟨areaIndex (2,3,8),true,(381813/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[231, 8, 217],⟨areaIndex (2,8,9),true,(315837/1000000)⟩⟩, .regular ⟨.polynomial 37,[223, 12, 219],⟨areaIndex (4,5,7),true,(152041/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(152041/500000)⟩, ⟨areaIndex (2,8,9),true,(315837/1000000)⟩, ⟨areaIndex (2,3,8),true,(381813/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(292891/500000)⟩, ⟨areaIndex (1,4,5),true,(701677/1000000)⟩, ⟨areaIndex (0,1,8),true,(70781/500000)⟩,
   ⟨areaIndex (1,5,7),true,(40559/200000)⟩, ⟨areaIndex (0,1,7),true,(139187/1000000)⟩, ⟨areaIndex (2,4,8),false,(644239/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(627807/1000000)⟩, ⟨areaIndex (2,7,9),true,(129837/1000000)⟩, ⟨areaIndex (2,3,7),true,(42413/250000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 38,[261, 238, 174, 25, 215],⟨areaIndex (1,2,5),true,(112081/1000000)⟩⟩, .regular ⟨.polynomial 4,[262, 15, 258, 249, 215],⟨areaIndex (1,2,4),true,(121427/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[1, 241, 250, 242, 207],⟨areaIndex (1,2,3),true,(2083/20000)⟩⟩, .regular ⟨.polynomial 9,[1, 3, 248, 241, 214],⟨areaIndex (2,4,7),true,(115551/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[8, 224, 10, 228, 7],⟨areaIndex (1,5,8),true,(28719/200000)⟩⟩, .regular ⟨.polynomial 12,[243, 225, 25, 229, 8],⟨areaIndex (2,5,8),true,(133349/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[226, 4, 239, 10, 0, 251, 15],⟨areaIndex (2,5,7),true,(141683/1000000)⟩⟩, .regular ⟨.polynomial 40,[248, 13, 238, 19, 247, 252, 214],⟨areaIndex (1,3,7),true,(5529/50000)⟩⟩,
   .regular ⟨.polynomial 16,[264, 1, 173, 182, 263, 246, 181],⟨areaIndex (0,4,7),true,(120751/1000000)⟩⟩, .regular ⟨.polynomial 19,[7, 229, 13, 242, 8, 22, 216],⟨areaIndex (1,7,8),true,(25461/250000)⟩⟩,
   .regular ⟨.polynomial 41,[17, 1, 255],⟨areaIndex (0,1,4),true,(176469/500000)⟩⟩, .regular ⟨.polynomial 42,[256, 1, 24],⟨areaIndex (1,4,8),true,(156463/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(156463/500000)⟩, ⟨areaIndex (0,1,4),true,(176469/500000)⟩, ⟨areaIndex (1,7,8),true,(25461/250000)⟩,
   ⟨areaIndex (0,4,7),true,(120751/1000000)⟩, ⟨areaIndex (1,3,7),true,(5529/50000)⟩, ⟨areaIndex (2,5,7),true,(141683/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(133349/1000000)⟩, ⟨areaIndex (1,5,8),true,(28719/200000)⟩, ⟨areaIndex (2,4,7),true,(115551/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(2083/20000)⟩, ⟨areaIndex (1,2,4),true,(121427/1000000)⟩, ⟨areaIndex (1,2,5),true,(112081/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.support 27 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [13, 20] ⟨areaIndex (2,4,9),true,(116937/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[231, 5, 268, 20, 266, 1, 242],⟨areaIndex (4,7,8),true,(23617/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[226, 235, 265, 5, 275, 12, 262],⟨areaIndex (1,2,7),true,(96003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[226, 15, 21, 260, 12, 256, 255],⟨areaIndex (2,3,7),true,(84829/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[25, 2, 6, 261, 264, 3, 17],⟨areaIndex (2,7,9),true,(32473/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[190, 243, 11, 19, 15, 264, 228],⟨areaIndex (1,4,8),false,(627723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[191, 244, 12, 20, 259, 225],⟨areaIndex (2,4,8),false,(322081/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[0, 5, 252, 15, 280, 8, 24],⟨areaIndex (0,1,7),true,(139239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[1, 6, 253, 16, 19, 24, 15],⟨areaIndex (1,5,7),true,(25357/125000)⟩⟩, .regular ⟨.polynomial 31,[11, 241],⟨areaIndex (1,4,5),true,(350847/500000)⟩⟩,
   .regular ⟨.polynomial 32,[233, 267, 1],⟨areaIndex (4,5,7),false,(585721/1000000)⟩⟩, .regular ⟨.polynomial 34,[7, 256, 63],⟨areaIndex (2,3,8),true,(381819/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(381819/1000000)⟩, ⟨areaIndex (4,5,7),false,(585721/1000000)⟩, ⟨areaIndex (1,4,5),true,(350847/500000)⟩,
   ⟨areaIndex (1,5,7),true,(25357/125000)⟩, ⟨areaIndex (0,1,7),true,(139239/1000000)⟩, ⟨areaIndex (2,4,8),false,(322081/500000)⟩,
   ⟨areaIndex (1,4,8),false,(627723/1000000)⟩, ⟨areaIndex (2,7,9),true,(32473/250000)⟩, ⟨areaIndex (2,3,7),true,(84829/500000)⟩,
   ⟨areaIndex (1,2,7),true,(96003/1000000)⟩, ⟨areaIndex (4,7,8),true,(23617/200000)⟩, ⟨areaIndex (2,4,9),true,(116937/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 35,[257, 7, 243],⟨areaIndex (2,8,9),true,(78973/250000)⟩⟩, .regular ⟨.polynomial 37,[249, 11, 245],⟨areaIndex (4,5,7),true,(60817/200000)⟩⟩,
   .regular ⟨.polynomial 38,[287, 264, 200, 24, 241],⟨areaIndex (1,2,5),true,(112097/1000000)⟩⟩, .regular ⟨.polynomial 4,[288, 14, 284, 275, 241],⟨areaIndex (1,2,4),true,(24289/200000)⟩⟩,
   .regular ⟨.polynomial 7,[1, 267, 276, 268, 233],⟨areaIndex (1,2,3),true,(13019/125000)⟩⟩, .regular ⟨.polynomial 9,[1, 3, 274, 267, 240],⟨areaIndex (2,4,7),true,(57779/500000)⟩⟩,
   .regular ⟨.polynomial 11,[8, 250, 9, 254, 7],⟨areaIndex (1,5,8),true,(143623/1000000)⟩⟩, .regular ⟨.polynomial 12,[269, 251, 24, 255, 8],⟨areaIndex (2,5,8),true,(1067/8000)⟩⟩,
   .regular ⟨.polynomial 14,[252, 4, 265, 10, 0, 277, 14],⟨areaIndex (2,5,7),true,(141711/1000000)⟩⟩, .regular ⟨.polynomial 40,[274, 12, 264, 18, 273, 278, 240],⟨areaIndex (1,3,7),true,(110589/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 254, 12, 267, 7, 20, 241],⟨areaIndex (1,7,8),true,(2037/20000)⟩⟩, .regular ⟨.polynomial 42,[280, 0, 21],⟨areaIndex (1,4,8),true,(62587/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(62587/200000)⟩, ⟨areaIndex (1,7,8),true,(2037/20000)⟩, ⟨areaIndex (1,3,7),true,(110589/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(141711/1000000)⟩, ⟨areaIndex (2,5,8),true,(1067/8000)⟩, ⟨areaIndex (1,5,8),true,(143623/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(57779/500000)⟩, ⟨areaIndex (1,2,3),true,(13019/125000)⟩, ⟨areaIndex (1,2,4),true,(24289/200000)⟩,
   ⟨areaIndex (1,2,5),true,(112097/1000000)⟩, ⟨areaIndex (4,5,7),true,(60817/200000)⟩, ⟨areaIndex (2,8,9),true,(78973/250000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.support 27 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [11, 17] ⟨areaIndex (2,4,9),true,(116981/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[255, 3, 292, 17, 290, 1, 266],⟨areaIndex (4,7,8),true,(59043/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[249, 12, 17, 283, 9, 279, 278],⟨areaIndex (2,3,7),true,(8483/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[21, 1, 4, 284, 287, 2, 14],⟨areaIndex (2,7,9),true,(129913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[213, 266, 8, 16, 12, 287, 251],⟨areaIndex (1,4,8),false,(156923/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[214, 267, 9, 17, 282, 248],⟨areaIndex (2,4,8),false,(322067/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[0, 4, 275, 12, 15, 20, 11],⟨areaIndex (1,5,7),true,(101439/500000)⟩⟩, .regular ⟨.polynomial 31,[8, 263],⟨areaIndex (1,4,5),true,(7017/10000)⟩⟩,
   .regular ⟨.polynomial 32,[255, 289, 1],⟨areaIndex (4,5,7),false,(585699/1000000)⟩⟩, .regular ⟨.polynomial 34,[6, 278, 85],⟨areaIndex (2,3,8),true,(381821/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[279, 6, 265],⟨areaIndex (2,8,9),true,(315913/1000000)⟩⟩, .regular ⟨.polynomial 37,[271, 9, 267],⟨areaIndex (4,5,7),true,(152043/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(152043/500000)⟩, ⟨areaIndex (2,8,9),true,(315913/1000000)⟩, ⟨areaIndex (2,3,8),true,(381821/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(585699/1000000)⟩, ⟨areaIndex (1,4,5),true,(7017/10000)⟩, ⟨areaIndex (1,5,7),true,(101439/500000)⟩,
   ⟨areaIndex (2,4,8),false,(322067/500000)⟩, ⟨areaIndex (1,4,8),false,(156923/250000)⟩, ⟨areaIndex (2,7,9),true,(129913/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(8483/50000)⟩, ⟨areaIndex (4,7,8),true,(59043/500000)⟩, ⟨areaIndex (2,4,9),true,(116981/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 38,[309, 286, 222, 20, 263],⟨areaIndex (1,2,5),true,(56051/500000)⟩⟩, .regular ⟨.polynomial 4,[310, 12, 306, 297, 263],⟨areaIndex (1,2,4),true,(30363/250000)⟩⟩,
   .regular ⟨.polynomial 7,[1, 289, 298, 290, 255],⟨areaIndex (1,2,3),true,(104153/1000000)⟩⟩, .regular ⟨.polynomial 9,[1, 3, 296, 289, 262],⟨areaIndex (2,4,7),true,(2889/25000)⟩⟩,
   .regular ⟨.polynomial 11,[8, 272, 9, 276, 7],⟨areaIndex (1,5,8),true,(143633/1000000)⟩⟩, .regular ⟨.polynomial 12,[291, 273, 20, 277, 8],⟨areaIndex (2,5,8),true,(16673/125000)⟩⟩,
   .regular ⟨.polynomial 14,[274, 4, 287, 10, 0, 299, 13],⟨areaIndex (2,5,7),true,(70861/500000)⟩⟩, .regular ⟨.polynomial 43,[312, 275, 309, 288, 229, 17, 262],⟨areaIndex (0,7,8),true,(17559/125000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 276, 12, 289, 7, 18, 263],⟨areaIndex (1,7,8),true,(25463/250000)⟩⟩, .regular ⟨.polynomial 44,[1, 308, 276],⟨areaIndex (0,8,9),true,(40809/125000)⟩⟩,
   .support 27 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [11, 16] ⟨areaIndex (2,4,9),true,(116997/1000000)⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[270, 11, 16, 304, 8, 300, 299],⟨areaIndex (2,3,7),true,(169661/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(169661/1000000)⟩, ⟨areaIndex (2,4,9),true,(116997/1000000)⟩, ⟨areaIndex (0,8,9),true,(40809/125000)⟩,
   ⟨areaIndex (1,7,8),true,(25463/250000)⟩, ⟨areaIndex (0,7,8),true,(17559/125000)⟩, ⟨areaIndex (2,5,7),true,(70861/500000)⟩,
   ⟨areaIndex (2,5,8),true,(16673/125000)⟩, ⟨areaIndex (1,5,8),true,(143633/1000000)⟩, ⟨areaIndex (2,4,7),true,(2889/25000)⟩,
   ⟨areaIndex (1,2,3),true,(104153/1000000)⟩, ⟨areaIndex (1,2,4),true,(30363/250000)⟩, ⟨areaIndex (1,2,5),true,(56051/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[19, 22, 3, 305, 308, 1, 13],⟨areaIndex (2,7,9),true,(129921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[234, 287, 7, 15, 11, 308, 272],⟨areaIndex (1,4,8),false,(627681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[235, 288, 8, 16, 303, 269],⟨areaIndex (2,4,8),false,(161031/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[0, 25, 296, 11, 14, 19, 10],⟨areaIndex (1,5,7),true,(101443/500000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 284],⟨areaIndex (1,4,5),true,(350851/500000)⟩⟩, .regular ⟨.polynomial 32,[276, 310, 1],⟨areaIndex (4,5,7),false,(585691/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 299, 106],⟨areaIndex (2,3,8),true,(190911/500000)⟩⟩, .regular ⟨.polynomial 35,[300, 6, 286],⟨areaIndex (2,8,9),true,(315921/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[329, 306, 242, 18, 283],⟨areaIndex (1,2,5),true,(14013/125000)⟩⟩, .regular ⟨.polynomial 4,[330, 10, 326, 317, 283],⟨areaIndex (1,2,4),true,(60727/500000)⟩⟩,
   .regular ⟨.polynomial 12,[308, 290, 15, 294, 4],⟨areaIndex (2,5,8),true,(33347/250000)⟩⟩, .regular ⟨.polynomial 14,[291, 1, 304, 6, 0, 316, 9],⟨areaIndex (2,5,7),true,(5669/40000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(5669/40000)⟩, ⟨areaIndex (2,5,8),true,(33347/250000)⟩, ⟨areaIndex (1,2,4),true,(60727/500000)⟩,
   ⟨areaIndex (1,2,5),true,(14013/125000)⟩, ⟨areaIndex (2,8,9),true,(315921/1000000)⟩, ⟨areaIndex (2,3,8),true,(190911/500000)⟩,
   ⟨areaIndex (4,5,7),false,(585691/1000000)⟩, ⟨areaIndex (1,4,5),true,(350851/500000)⟩, ⟨areaIndex (1,5,7),true,(101443/500000)⟩,
   ⟨areaIndex (2,4,8),false,(161031/250000)⟩, ⟨areaIndex (1,4,8),false,(627681/1000000)⟩, ⟨areaIndex (2,7,9),true,(129921/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 19,[2, 292, 7, 305, 3, 34, 279],⟨areaIndex (1,7,8),true,(101853/1000000)⟩⟩, .regular ⟨.polynomial 42,[318, 0, 35],⟨areaIndex (1,4,8),true,(312939/1000000)⟩⟩,
   .support 27 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [6, 11] ⟨areaIndex (2,4,9),true,(117003/1000000)⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[13, 37, 2, 320, 323, 0, 7],⟨areaIndex (2,7,9),true,(129923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[249, 302, 5, 9, 317, 283],⟨areaIndex (2,4,8),false,(644119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[250, 303, 6, 10, 285, 282],⟨areaIndex (2,8,9),false,(115009/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[0, 297, 2, 311, 1, 3],⟨areaIndex (2,4,7),false,(83371/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(83371/200000)⟩, ⟨areaIndex (2,8,9),false,(115009/200000)⟩, ⟨areaIndex (2,4,8),false,(644119/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(129923/1000000)⟩, ⟨areaIndex (2,4,9),true,(117003/1000000)⟩, ⟨areaIndex (1,4,8),true,(312939/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(101853/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(40809/125000)⟩, ⟨areaIndex (1,4,5),true,(350851/500000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(312939/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),false,(83371/200000)⟩,
   ⟨areaIndex (2,5,7),true,(5669/40000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (4,5,7),true,(152043/500000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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
  have hsub : exported.all (state23.contains) = true := by decide +kernel
  intro e he
  exact hb24 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmpStage1
