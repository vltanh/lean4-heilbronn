module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLLmpmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllmpmpStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((1211/10000),(55023/250000)), ((52907/500000),(182657/500000)), ((339011/500000),(873099/1000000)), ((303071/500000),(853971/1000000)), ((339011/500000),(873099/1000000)), ((918917/1000000),(1)), ((96317/500000),(1027/2000)), ((307519/1000000),(158057/250000)), ((456693/1000000),(780399/1000000)), ((53527/250000),(268449/500000)), ((181697/1000000),(679461/2000000)), ((815103/1000000),(880467/1000000)), ((913923/1000000),(1)), ((60559/500000),(176669/500000))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,6) true,
   Bracket.fact (1,2,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,6,9) true,
   Bracket.fact (3,4,6) true, Bracket.fact (4,5,6) true, Bracket.fact (0,5,6) false,
   Bracket.fact (2,5,6) true, Bracket.fact (0,1,7) true, Bracket.fact (1,2,7) true,
   Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,4,7) true,
   Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false,
   Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true, Bracket.fact (1,2,8) true,
   Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (3,4,8) true,
   Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false, Bracket.fact (2,5,8) false,
   Bracket.fact (2,3,8) true, Bracket.fact (2,3,6) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,6) false, Bracket.fact (0,2,6) true, Bracket.fact (1,5,6) false,
   Bracket.fact (0,3,6) true, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true,
   Bracket.fact (0,6,8) true, Bracket.fact (0,6,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (2,4,6) true, Bracket.fact (3,5,6) true, Bracket.fact (3,6,8) false,
   Bracket.fact (4,6,8) false, Bracket.fact (4,6,9) true, Bracket.fact (5,6,8) true,
   Bracket.fact (5,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (6,8,9) false,
   Bracket.fact (2,6,7) false, Bracket.fact (5,6,7) true, Bracket.fact (3,6,7) true,
   Bracket.fact (4,6,7) true, Bracket.fact (0,6,7) false, Bracket.fact (1,6,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(161433385803/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(745422738233/1000000000000)⟩, ⟨areaIndex (3,5,8),false,(158363968787/1000000000000)⟩,
   ⟨areaIndex (3,4,9),false,(248532281467/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(873099/1000000)⟩, ⟨areaIndex (2,3,5),false,(450494562681/500000000000)⟩,
   ⟨areaIndex (1,8,9),false,(194527616917/250000000000)⟩, ⟨areaIndex (1,3,5),false,(492274043697/500000000000)⟩, ⟨areaIndex (1,2,3),false,(131047827747/200000000000)⟩,
   ⟨areaIndex (0,8,9),false,(379681864727/500000000000)⟩, ⟨areaIndex (0,5,9),false,(8789/10000)⟩, ⟨areaIndex (0,5,8),false,(5971782729/20000000000)⟩,
   ⟨areaIndex (0,4,9),false,(219721948901/250000000000)⟩, ⟨areaIndex (0,4,5),false,(7673667111/10000000000)⟩, ⟨areaIndex (0,3,9),false,(732853/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(8789/10000)⟩, ⟨areaIndex (0,3,4),false,(137507713269/250000000000)⟩, ⟨areaIndex (0,2,5),false,(7673667111/10000000000)⟩,
   ⟨areaIndex (0,2,4),false,(873099/1000000)⟩, ⟨areaIndex (0,2,3),false,(773531121021/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(23853670811/50000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,8),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(109612765641/250000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,6),true,(99182516943/1000000000000)⟩, ⟨areaIndex (3,4,5),true,(49505437319/500000000000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(676583/2000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(42673443513/100000000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(126901/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,3,8),true,(1058191567473/2000000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(16093118273/20000000000)⟩, ⟨areaIndex (1,3,4),true,(40210467153/200000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(347/500)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(279/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(17309001681/125000000000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(9476374483/20000000000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(759325940781/2000000000000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(27953/40000)⟩,
   ⟨areaIndex (0,2,8),true,(221710302183/500000000000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(112492286731/250000000000)⟩,
   ⟨areaIndex (0,1,9),true,(6917373747/62500000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(109442743/625000000)⟩, ⟨areaIndex (0,1,3),true,(43106058547/250000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,8) true false
      [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10])] (161433385803/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (745422738233/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,8) true false
      [((-1),[11]), ((-1),[5, 10]), ((1),[5]), ((1),[3, 10])] (158363968787/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (248532281467/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (873099/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (450494562681/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (194527616917/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (492274043697/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (131047827747/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (379681864727/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (8789/10000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (5971782729/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (219721948901/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (7673667111/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (732853/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (8789/10000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (137507713269/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (7673667111/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (873099/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (773531121021/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (23853670811/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (109612765641/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,6) true true
      [((-1),[4, 7]), ((1),[3, 4]), ((1),[7]), ((1),[6]), ((-1),[]), ((-1),[3, 6])] (99182516943/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true true
      [((-1),[4, 5]), ((1),[3, 4]), ((1),[5]), ((-1),[])] (49505437319/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,8) true true
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (676583/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (42673443513/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (126901/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (1058191567473/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (16093118273/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (40210467153/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,8) true true
      [((-1),[4, 11]), ((1),[0, 4]), ((1),[10]), ((-1),[0, 10])] (17309001681/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,5) true true
      [((-1),[4, 5]), ((1),[0, 4])] (9476374483/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,8) true true
      [((-1),[11]), ((1),[0]), ((1),[3, 10]), ((-1),[0, 10])] (759325940781/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (27953/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (221710302183/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (112492286731/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (6917373747/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (109442743/625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (43106058547/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,5,9) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,2,3,4,6⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,3,4,5,6⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,3,4,6,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨0,4,6,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨8,0,3,5,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨9,0,1,2,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 9 2 5 7 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 3 2 4 7 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 7 0 3 4 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 5 0 3 4 6

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 2 5 0 3 6 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 5 0 4 6 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 2 5 0 4 6 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 2 7 0 5 8 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,3,4,6)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,3,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,3,8,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,4,6,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,6,7,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,2,4,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,3,5,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,3,5,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,5,7,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (3,5,6,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (3,5,7,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (3,5,8,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (4,5,7,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def terms36 : SignedPoly := [((1),[(0,3,4),(0,1,4)]), ((-88209/62500),[(0,3,4)]), ((88209/62500),[(1,3,4)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 1)
        (c := 2) (d := 3) (e := 4) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := box_seed hbox hs (2,3,4) true true
          [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (126901/1000000) (by decide) (by decide +kernel) (by decide +kernel)
          (by
            norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
            all_goals ring)
          (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((89/250) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (89/250)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((1),[(0,6,7)]), ((1),[(2,6,7)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((-1),[(0,6,8)]), ((-1),[(5,6,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 0 6 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation39 : Relation := .fan (0,4,7) 6

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (0,7,8) 6

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,3,5) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (3,5,7) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨3,1,5,7,8⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 1 7 0 2 3 4

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 2 7 0 3 4 9

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 4 7 2 3 5 9

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 8 9 0 1 3 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (0,3,4,9)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (2,4,6,7)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (2,4,7,8)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨0,3,4,8,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 0 4 3 6 8 9

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 4 6 2 3 5 9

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

def relation56 : Relation := .fan (0,5,7) 6

def clause56 : Clause := [(relation56.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   clause36_holds S hbox hs,
   clause37_holds S hs,
   clause38_holds S hs,
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   clause55_holds S hs,
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[70, 66, 33],⟨areaIndex (0,3,4),true,(142591/500000)⟩⟩, .regular ⟨.polynomial 1,[5, 41, 29],⟨areaIndex (2,4,8),false,(687099/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 32, 25],⟨areaIndex (3,8,9),false,(559423/1000000)⟩⟩, .regular ⟨.polynomial 3,[77, 69, 76, 73, 19],⟨areaIndex (0,2,6),true,(193423/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[75, 70, 74, 71, 20],⟨areaIndex (0,5,6),true,(3098/15625)⟩⟩, .regular ⟨.polynomial 5,[75, 68, 73, 71, 21],⟨areaIndex (0,6,9),true,(41129/250000)⟩⟩,
   .regular ⟨.polynomial 6,[72, 64, 70, 0, 18],⟨areaIndex (0,6,8),true,(24839/250000)⟩⟩, .regular ⟨.polynomial 7,[80, 44, 79, 50, 5],⟨areaIndex (0,2,7),true,(153951/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[57, 47, 53, 52, 13],⟨areaIndex (2,4,9),true,(11093/100000)⟩⟩, .regular ⟨.polynomial 9,[63, 32, 60, 39, 10],⟨areaIndex (1,5,8),true,(93487/500000)⟩⟩,
   .regular ⟨.polynomial 10,[58, 33, 49, 40, 11],⟨areaIndex (2,5,8),true,(7587/62500)⟩⟩, .regular ⟨.polynomial 11,[80, 36, 71, 41, 22],⟨areaIndex (3,7,8),true,(4103/20000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(4103/20000)⟩, ⟨areaIndex (2,5,8),true,(7587/62500)⟩, ⟨areaIndex (1,5,8),true,(93487/500000)⟩,
   ⟨areaIndex (2,4,9),true,(11093/100000)⟩, ⟨areaIndex (0,2,7),true,(153951/1000000)⟩, ⟨areaIndex (0,6,8),true,(24839/250000)⟩,
   ⟨areaIndex (0,6,9),true,(41129/250000)⟩, ⟨areaIndex (0,5,6),true,(3098/15625)⟩, ⟨areaIndex (0,2,6),true,(193423/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(559423/1000000)⟩, ⟨areaIndex (2,4,8),false,(687099/1000000)⟩, ⟨areaIndex (0,3,4),true,(142591/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[81, 35, 70, 42, 9],⟨areaIndex (0,5,8),true,(22311/125000)⟩⟩, .regular ⟨.polynomial 12,[82, 36, 71, 43, 24],⟨areaIndex (3,8,9),true,(41801/125000)⟩⟩,
   .regular ⟨.polynomial 13,[89, 49, 72, 70, 20],⟨areaIndex (0,2,9),true,(122631/1000000)⟩⟩, .regular ⟨.polynomial 14,[78, 39, 74, 42, 25],⟨areaIndex (4,7,9),true,(119829/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[41, 1, 53, 78, 5, 75, 25],⟨areaIndex (2,5,7),true,(359/3125)⟩⟩, .regular ⟨.polynomial 16,[60, 69, 54, 72, 59, 70, 25],⟨areaIndex (4,7,8),true,(75823/500000)⟩⟩,
   .regular ⟨.polynomial 17,[17, 68, 49, 94, 81, 71, 32],⟨areaIndex (1,4,7),true,(136061/1000000)⟩⟩, .regular ⟨.polynomial 18,[18, 60, 85, 67, 89, 63, 36],⟨areaIndex (3,4,6),true,(202779/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[90, 9, 13, 68, 89, 61, 37],⟨areaIndex (3,6,8),true,(150581/1000000)⟩⟩, .regular ⟨.polynomial 20,[87, 4, 82, 65, 86, 62, 38],⟨areaIndex (4,6,7),true,(32961/250000)⟩⟩,
   .regular ⟨.polynomial 21,[88, 61, 16, 66, 85, 63, 39],⟨areaIndex (4,6,9),true,(66677/250000)⟩⟩, .regular ⟨.polynomial 22,[10, 59, 46, 15, 85, 60, 32],⟨areaIndex (2,5,7),true,(31427/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(31427/250000)⟩, ⟨areaIndex (4,6,9),true,(66677/250000)⟩, ⟨areaIndex (4,6,7),true,(32961/250000)⟩,
   ⟨areaIndex (3,6,8),true,(150581/1000000)⟩, ⟨areaIndex (3,4,6),true,(202779/1000000)⟩, ⟨areaIndex (1,4,7),true,(136061/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(75823/500000)⟩, ⟨areaIndex (2,5,7),true,(359/3125)⟩, ⟨areaIndex (4,7,9),true,(119829/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(122631/1000000)⟩, ⟨areaIndex (3,8,9),true,(41801/125000)⟩, ⟨areaIndex (0,5,8),true,(22311/125000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[94, 90, 4],⟨areaIndex (0,3,4),true,(388779/1000000)⟩⟩, .regular ⟨.polynomial 24,[40, 12, 55],⟨areaIndex (0,3,8),false,(151853/250000)⟩⟩,
   .regular ⟨.polynomial 25,[0, 84, 12],⟨areaIndex (0,3,9),true,(105249/250000)⟩⟩, .regular ⟨.polynomial 26,[93, 88, 5],⟨areaIndex (0,4,7),true,(79461/250000)⟩⟩,
   .regular ⟨.polynomial 27,[89, 21, 50],⟨areaIndex (0,7,8),true,(71339/250000)⟩⟩, .regular ⟨.polynomial 28,[86, 10, 72],⟨areaIndex (1,2,4),true,(322061/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[82, 20, 60],⟨areaIndex (1,3,5),true,(809069/1000000)⟩⟩, .regular ⟨.polynomial 30,[36, 20, 61],⟨areaIndex (2,3,8),false,(343299/500000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 68, 56],⟨areaIndex (2,5,9),true,(77927/250000)⟩⟩, .regular ⟨.polynomial 32,[63, 12, 59],⟨areaIndex (3,5,6),true,(336581/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[64, 22, 59],⟨areaIndex (3,5,7),true,(7823/20000)⟩⟩, .regular ⟨.polynomial 34,[65, 21, 58],⟨areaIndex (3,5,9),true,(65051/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(65051/125000)⟩, ⟨areaIndex (3,5,7),true,(7823/20000)⟩, ⟨areaIndex (3,5,6),true,(336581/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(77927/250000)⟩, ⟨areaIndex (2,3,8),false,(343299/500000)⟩, ⟨areaIndex (1,3,5),true,(809069/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(322061/1000000)⟩, ⟨areaIndex (0,7,8),true,(71339/250000)⟩, ⟨areaIndex (0,4,7),true,(79461/250000)⟩,
   ⟨areaIndex (0,3,9),true,(105249/250000)⟩, ⟨areaIndex (0,3,8),false,(151853/250000)⟩, ⟨areaIndex (0,3,4),true,(388779/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[64, 18, 61],⟨areaIndex (4,5,7),true,(168823/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,5, false⟩,[55, 80, 9, 29, 54, 50],⟨areaIndex (0,5,7),false,(68563/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[55, 79, 33, 34, 9, 75, 63],⟨areaIndex (6,7,8),true,(14539/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,0,9, false⟩,[55, 19, 105, 109, 12, 102],⟨areaIndex (0,6,9),true,(7541/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,2,4, true⟩,[56, 20, 106, 110, 58, 89],⟨areaIndex (2,4,6),false,(556393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, true⟩,[56, 71, 28, 110, 55, 51],⟨areaIndex (0,8,9),false,(756241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 6,0,8, true⟩,[54, 19, 2, 108, 106, 100],⟨areaIndex (0,6,8),true,(51569/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[55, 27, 102, 15, 124, 13, 99],⟨areaIndex (1,2,7),true,(58619/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[2, 65, 103, 15, 19, 76, 75],⟨areaIndex (3,4,7),true,(129373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[53, 92, 98, 1, 122, 41, 115],⟨areaIndex (0,6,7),true,(107253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,3,7, true⟩,[53, 76, 36, 98, 99, 11],⟨areaIndex (3,7,8),true,(54747/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[52, 77, 36, 93, 96, 51],⟨areaIndex (2,4,8),false,(324123/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(324123/500000)⟩, ⟨areaIndex (3,7,8),true,(54747/250000)⟩, ⟨areaIndex (0,6,7),true,(107253/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(129373/1000000)⟩, ⟨areaIndex (1,2,7),true,(58619/500000)⟩, ⟨areaIndex (0,6,8),true,(51569/500000)⟩,
   ⟨areaIndex (0,8,9),false,(756241/1000000)⟩, ⟨areaIndex (2,4,6),false,(556393/1000000)⟩, ⟨areaIndex (0,6,9),true,(7541/40000)⟩,
   ⟨areaIndex (6,7,8),true,(14539/125000)⟩, ⟨areaIndex (0,5,7),false,(68563/100000)⟩, ⟨areaIndex (4,5,7),true,(168823/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[16, 1, 85, 95, 89, 14, 74],⟨areaIndex (5,6,7),true,(125993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[53, 12, 25, 92, 94, 80, 13],⟨areaIndex (3,7,9),true,(69263/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,0,1, false⟩,[9, 28, 88, 93, 131, 129, 127],⟨areaIndex (0,1,7),true,(26681/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[3, 33, 88, 94, 55, 51],⟨areaIndex (4,5,7),false,(645743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,3, true⟩,[53, 75, 38, 82, 67, 25],⟨areaIndex (0,3,8),false,(607071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,9, true⟩,[54, 76, 39, 83, 67, 63],⟨areaIndex (0,8,9),false,(751027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,5, true⟩,[55, 77, 40, 84, 23, 105],⟨areaIndex (1,5,8),true,(7501/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[56, 78, 41, 85, 60, 100],⟨areaIndex (2,3,8),false,(664569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[57, 79, 42, 86, 105, 60, 47],⟨areaIndex (2,4,8),false,(625569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[5, 82, 39, 85, 136, 135, 6],⟨areaIndex (0,1,8),true,(106801/1000000)⟩⟩,
   .support 36 ⟨areaIndex (0,3,4), areaIndex (0,1,4), areaIndex (1,3,4), (88209/62500)⟩ [33, 78] ⟨areaIndex (1,3,4),true,(3217/12500)⟩, .regular ⟨.polynomial 37,[13, 97],⟨areaIndex (0,2,4),true,(707103/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(707103/1000000)⟩, ⟨areaIndex (1,3,4),true,(3217/12500)⟩, ⟨areaIndex (0,1,8),true,(106801/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(625569/1000000)⟩, ⟨areaIndex (2,3,8),false,(664569/1000000)⟩, ⟨areaIndex (1,5,8),true,(7501/40000)⟩,
   ⟨areaIndex (0,8,9),false,(751027/1000000)⟩, ⟨areaIndex (0,3,8),false,(607071/1000000)⟩, ⟨areaIndex (4,5,7),false,(645743/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(26681/250000)⟩, ⟨areaIndex (3,7,9),true,(69263/500000)⟩, ⟨areaIndex (5,6,7),true,(125993/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[17, 86],⟨areaIndex (0,3,5),true,(175747/250000)⟩⟩, .regular ⟨.polynomial 39,[127, 15, 39],⟨areaIndex (0,4,7),true,(332097/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[16, 19, 23],⟨areaIndex (0,7,8),true,(326703/1000000)⟩⟩, .regular ⟨.polynomial 41,[115, 8, 93],⟨areaIndex (1,3,5),true,(40481/50000)⟩⟩,
   .regular ⟨.polynomial 42,[94, 17, 89],⟨areaIndex (3,5,7),true,(101247/250000)⟩⟩, .regular ⟨.polynomial 3,[139, 131, 5, 135, 81],⟨areaIndex (0,2,6),true,(195639/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 132, 136, 133, 82],⟨areaIndex (0,5,6),true,(3109/15625)⟩⟩, .regular ⟨.polynomial 7,[7, 104, 139, 110, 10],⟨areaIndex (0,2,7),true,(85521/500000)⟩⟩,
   .regular ⟨.polynomial 8,[117, 35, 113, 112, 73],⟨areaIndex (2,4,9),true,(115537/1000000)⟩⟩, .regular ⟨.polynomial 43,[122, 99, 121, 4, 76],⟨areaIndex (3,7,8),true,(9057/40000)⟩⟩,
   .regular ⟨.polynomial 9,[6, 93, 121, 100, 71],⟨areaIndex (1,5,8),true,(187593/1000000)⟩⟩, .regular ⟨.polynomial 16,[114, 123, 108, 12, 113, 124, 79],⟨areaIndex (4,7,8),true,(79819/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(79819/500000)⟩, ⟨areaIndex (1,5,8),true,(187593/1000000)⟩, ⟨areaIndex (3,7,8),true,(9057/40000)⟩,
   ⟨areaIndex (2,4,9),true,(115537/1000000)⟩, ⟨areaIndex (0,2,7),true,(85521/500000)⟩, ⟨areaIndex (0,5,6),true,(3109/15625)⟩,
   ⟨areaIndex (0,2,6),true,(195639/1000000)⟩, ⟨areaIndex (3,5,7),true,(101247/250000)⟩, ⟨areaIndex (1,3,5),true,(40481/50000)⟩,
   ⟨areaIndex (0,7,8),true,(326703/1000000)⟩, ⟨areaIndex (0,4,7),true,(332097/1000000)⟩, ⟨areaIndex (0,3,5),true,(175747/250000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 44,[121, 21, 47, 28, 12, 125, 91],⟨areaIndex (1,4,7),true,(80723/500000)⟩⟩, .regular ⟨.polynomial 18,[48, 114, 139, 121, 143, 117, 90],⟨areaIndex (3,4,6),true,(107667/500000)⟩⟩,
   .regular ⟨.polynomial 20,[140, 50, 28, 118, 12, 115, 91],⟨areaIndex (4,6,7),true,(152481/1000000)⟩⟩, .regular ⟨.polynomial 45,[50, 111, 106, 7, 48, 118, 87],⟨areaIndex (2,3,7),true,(20757/200000)⟩⟩,
   .regular ⟨.polynomial 22,[63, 112, 99, 8, 138, 113, 22],⟨areaIndex (2,5,7),true,(6461/50000)⟩⟩, .regular ⟨.polynomial 46,[41, 120, 44, 32, 122, 40, 82],⟨areaIndex (4,7,9),true,(66663/500000)⟩⟩,
   .regular ⟨.polynomial 47,[158, 99, 131, 136, 27, 64, 84],⟨areaIndex (0,3,7),true,(149421/1000000)⟩⟩, .regular ⟨.polynomial 23,[149, 145, 5],⟨areaIndex (0,3,4),true,(200667/500000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 92, 83],⟨areaIndex (0,3,9),false,(726087/1000000)⟩⟩, .regular ⟨.polynomial 25,[28, 139, 67],⟨areaIndex (0,3,9),true,(421337/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[148, 36, 7],⟨areaIndex (0,4,7),true,(176367/500000)⟩⟩, .regular ⟨.polynomial 28,[39, 10, 126],⟨areaIndex (1,2,4),true,(92921/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(92921/250000)⟩, ⟨areaIndex (0,4,7),true,(176367/500000)⟩, ⟨areaIndex (0,3,9),true,(421337/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(726087/1000000)⟩, ⟨areaIndex (0,3,4),true,(200667/500000)⟩, ⟨areaIndex (0,3,7),true,(149421/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(66663/500000)⟩, ⟨areaIndex (2,5,7),true,(6461/50000)⟩, ⟨areaIndex (2,3,7),true,(20757/200000)⟩,
   ⟨areaIndex (4,6,7),true,(152481/1000000)⟩, ⟨areaIndex (3,4,6),true,(107667/500000)⟩, ⟨areaIndex (1,4,7),true,(80723/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 29,[136, 13, 114],⟨areaIndex (1,3,5),true,(101211/125000)⟩⟩, .regular ⟨.polynomial 49,[128, 123, 10],⟨areaIndex (2,4,6),true,(338481/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[129, 123, 14],⟨areaIndex (2,4,8),true,(172819/500000)⟩⟩, .regular ⟨.polynomial 31,[10, 123, 111],⟨areaIndex (2,5,9),true,(15761/50000)⟩⟩,
   .regular ⟨.polynomial 33,[118, 18, 113],⟨areaIndex (3,5,7),true,(16497/40000)⟩⟩, .regular ⟨.polynomial 35,[117, 17, 114],⟨areaIndex (4,5,7),true,(172819/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[107, 131, 23, 24, 148, 125, 113],⟨areaIndex (6,8,9),true,(107033/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[103, 13, 150, 8, 172, 7, 147],⟨areaIndex (1,2,7),true,(122489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 6,3,9, true⟩,[54, 43, 46, 25, 10, 56, 42],⟨areaIndex (3,6,9),true,(250233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[39, 114, 152, 30, 13, 125, 124],⟨areaIndex (3,4,7),true,(131181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[102, 18, 147, 2, 171, 28, 164],⟨areaIndex (0,6,7),true,(107567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,7, true⟩,[102, 125, 24, 147, 148, 6],⟨areaIndex (3,7,8),true,(230421/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(230421/1000000)⟩, ⟨areaIndex (0,6,7),true,(107567/1000000)⟩, ⟨areaIndex (3,4,7),true,(131181/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(250233/1000000)⟩, ⟨areaIndex (1,2,7),true,(122489/1000000)⟩, ⟨areaIndex (6,8,9),true,(107033/500000)⟩,
   ⟨areaIndex (4,5,7),true,(172819/500000)⟩, ⟨areaIndex (3,5,7),true,(16497/40000)⟩, ⟨areaIndex (2,5,9),true,(15761/50000)⟩,
   ⟨areaIndex (2,4,8),true,(172819/500000)⟩, ⟨areaIndex (2,4,6),true,(338481/1000000)⟩, ⟨areaIndex (1,3,5),true,(101211/125000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[39, 24, 133, 139, 177, 175, 38],⟨areaIndex (0,1,7),true,(53629/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[40, 25, 134, 140, 102, 131, 99],⟨areaIndex (3,5,7),false,(641923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[41, 26, 135, 141, 102, 98],⟨areaIndex (4,5,7),false,(637501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,3, true⟩,[1, 124, 3, 129, 114, 20],⟨areaIndex (0,3,8),false,(150647/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,9, true⟩,[101, 123, 86, 130, 19, 110],⟨areaIndex (0,8,9),false,(750183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,5, true⟩,[102, 124, 87, 131, 16, 152],⟨areaIndex (1,5,8),true,(93801/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[103, 125, 88, 132, 151, 106, 33],⟨areaIndex (2,4,8),false,(312497/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[4, 128, 31, 131, 182, 181, 6],⟨areaIndex (0,1,8),true,(53529/500000)⟩⟩,
   .support 36 ⟨areaIndex (0,3,4), areaIndex (0,1,4), areaIndex (1,3,4), (88209/62500)⟩ [24, 124] ⟨areaIndex (1,3,4),true,(265671/1000000)⟩, .regular ⟨.polynomial 37,[10, 143],⟨areaIndex (0,2,4),true,(707417/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[172, 11, 31],⟨areaIndex (0,4,7),true,(44131/125000)⟩⟩, .regular ⟨.polynomial 41,[159, 5, 137],⟨areaIndex (1,3,5),true,(809697/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(809697/1000000)⟩, ⟨areaIndex (0,4,7),true,(44131/125000)⟩, ⟨areaIndex (0,2,4),true,(707417/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(265671/1000000)⟩, ⟨areaIndex (0,1,8),true,(53529/500000)⟩, ⟨areaIndex (2,4,8),false,(312497/500000)⟩,
   ⟨areaIndex (1,5,8),true,(93801/500000)⟩, ⟨areaIndex (0,8,9),false,(750183/1000000)⟩, ⟨areaIndex (0,3,8),false,(150647/250000)⟩,
   ⟨areaIndex (4,5,7),false,(637501/1000000)⟩, ⟨areaIndex (3,5,7),false,(641923/1000000)⟩, ⟨areaIndex (0,1,7),true,(53629/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 42,[138, 12, 133],⟨areaIndex (3,5,7),true,(416421/1000000)⟩⟩, .regular ⟨.polynomial 3,[183, 175, 3, 179, 125],⟨areaIndex (0,2,6),true,(48923/250000)⟩⟩,
   .regular ⟨.polynomial 51,[30, 168, 28, 174, 122],⟨areaIndex (0,3,8),true,(38329/100000)⟩⟩, .regular ⟨.polynomial 7,[5, 148, 183, 154, 8],⟨areaIndex (0,2,7),true,(85623/500000)⟩⟩,
   .regular ⟨.polynomial 8,[161, 24, 157, 156, 117],⟨areaIndex (2,4,9),true,(1813/15625)⟩⟩, .regular ⟨.polynomial 43,[166, 143, 165, 4, 120],⟨areaIndex (3,7,8),true,(232569/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[8, 145, 34, 1, 126],⟨areaIndex (2,3,4),true,(799/6250)⟩⟩, .regular ⟨.polynomial 9,[7, 138, 166, 145, 116],⟨areaIndex (1,5,8),true,(187603/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[5, 139, 174, 146, 113],⟨areaIndex (0,5,8),true,(179091/1000000)⟩⟩, .regular ⟨.polynomial 12,[6, 140, 175, 147, 128],⟨areaIndex (3,8,9),true,(335537/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[27, 38, 0, 184, 25, 182, 130],⟨areaIndex (3,6,8),true,(4317/25000)⟩⟩, .regular ⟨.polynomial 16,[162, 171, 156, 14, 32, 172, 127],⟨areaIndex (4,7,8),true,(8093/50000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(8093/50000)⟩, ⟨areaIndex (3,6,8),true,(4317/25000)⟩, ⟨areaIndex (3,8,9),true,(335537/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(179091/1000000)⟩, ⟨areaIndex (1,5,8),true,(187603/1000000)⟩, ⟨areaIndex (2,3,4),true,(799/6250)⟩,
   ⟨areaIndex (3,7,8),true,(232569/1000000)⟩, ⟨areaIndex (2,4,9),true,(1813/15625)⟩, ⟨areaIndex (0,2,7),true,(85623/500000)⟩,
   ⟨areaIndex (0,3,8),true,(38329/100000)⟩, ⟨areaIndex (0,2,6),true,(48923/250000)⟩, ⟨areaIndex (3,5,7),true,(416421/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 44,[5, 23, 40, 28, 14, 173, 139],⟨areaIndex (1,4,7),true,(20791/125000)⟩⟩, .regular ⟨.polynomial 18,[41, 162, 187, 169, 191, 165, 138],⟨areaIndex (3,4,6),true,(43371/200000)⟩⟩,
   .regular ⟨.polynomial 20,[188, 45, 27, 166, 15, 163, 139],⟨areaIndex (4,6,7),true,(15573/100000)⟩⟩, .regular ⟨.polynomial 45,[43, 159, 154, 11, 41, 166, 135],⟨areaIndex (2,3,7),true,(105171/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[7, 160, 147, 12, 186, 161, 23],⟨areaIndex (2,5,7),true,(64733/500000)⟩⟩, .regular ⟨.polynomial 54,[89, 39, 37, 3, 170, 154, 130],⟨areaIndex (4,6,9),true,(75043/250000)⟩⟩,
   .regular ⟨.polynomial 46,[90, 169, 38, 32, 171, 36, 131],⟨areaIndex (4,7,9),true,(16911/125000)⟩⟩, .regular ⟨.polynomial 47,[207, 148, 180, 185, 30, 9, 133],⟨areaIndex (0,3,7),true,(149807/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[198, 194, 6],⟨areaIndex (0,3,4),true,(80571/200000)⟩⟩, .regular ⟨.polynomial 48,[0, 141, 132],⟨areaIndex (0,3,9),false,(362283/500000)⟩⟩,
   .regular ⟨.polynomial 25,[30, 188, 12],⟨areaIndex (0,3,9),true,(426949/1000000)⟩⟩, .regular ⟨.polynomial 26,[197, 36, 8],⟨areaIndex (0,4,7),true,(356297/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(356297/1000000)⟩, ⟨areaIndex (0,3,9),true,(426949/1000000)⟩, ⟨areaIndex (0,3,9),false,(362283/500000)⟩,
   ⟨areaIndex (0,3,4),true,(80571/200000)⟩, ⟨areaIndex (0,3,7),true,(149807/1000000)⟩, ⟨areaIndex (4,7,9),true,(16911/125000)⟩,
   ⟨areaIndex (4,6,9),true,(75043/250000)⟩, ⟨areaIndex (2,5,7),true,(64733/500000)⟩, ⟨areaIndex (2,3,7),true,(105171/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(15573/100000)⟩, ⟨areaIndex (3,4,6),true,(43371/200000)⟩, ⟨areaIndex (1,4,7),true,(20791/125000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 28,[40, 11, 175],⟨areaIndex (1,2,4),true,(381817/1000000)⟩⟩, .regular ⟨.polynomial 50,[176, 170, 13],⟨areaIndex (2,4,8),true,(17393/50000)⟩⟩,
   .regular ⟨.polynomial 31,[9, 170, 158],⟨areaIndex (2,5,9),true,(157733/500000)⟩⟩, .regular ⟨.polynomial 32,[165, 16, 161],⟨areaIndex (3,5,6),true,(8967/25000)⟩⟩,
   .regular ⟨.polynomial 33,[166, 22, 161],⟨areaIndex (3,5,7),true,(418569/1000000)⟩⟩, .regular ⟨.polynomial 34,[167, 19, 160],⟨areaIndex (3,5,9),true,(521537/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[166, 18, 163],⟨areaIndex (4,5,7),true,(17393/50000)⟩⟩, .regular ⟨.polynomial 55,[24],⟨areaIndex (2,4,5),false,(5451/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,0,9, false⟩,[156, 18, 206, 210, 9, 203],⟨areaIndex (0,6,9),true,(189531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 6,0,8, true⟩,[153, 15, 0, 207, 205, 199],⟨areaIndex (0,6,8),true,(103297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[154, 15, 201, 10, 223, 9, 198],⟨areaIndex (1,2,7),true,(123561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[151, 19, 196, 0, 220, 33, 213],⟨areaIndex (0,6,7),true,(4303/40000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(4303/40000)⟩, ⟨areaIndex (1,2,7),true,(123561/1000000)⟩, ⟨areaIndex (0,6,8),true,(103297/1000000)⟩,
   ⟨areaIndex (0,6,9),true,(189531/1000000)⟩, ⟨areaIndex (2,4,5),false,(5451/6250)⟩, ⟨areaIndex (4,5,7),true,(17393/50000)⟩,
   ⟨areaIndex (3,5,9),true,(521537/1000000)⟩, ⟨areaIndex (3,5,7),true,(418569/1000000)⟩, ⟨areaIndex (3,5,6),true,(8967/25000)⟩,
   ⟨areaIndex (2,5,9),true,(157733/500000)⟩, ⟨areaIndex (2,4,8),true,(17393/50000)⟩, ⟨areaIndex (1,2,4),true,(381817/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,3,7, true⟩,[151, 174, 28, 196, 197, 7],⟨areaIndex (3,7,8),true,(233723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[89, 0, 182, 21, 186, 9, 171],⟨areaIndex (5,6,7),true,(130179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,5, false⟩,[6, 7, 21, 189, 163, 159],⟨areaIndex (0,5,7),false,(342771/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[7, 8, 22, 190, 192, 178, 9],⟨areaIndex (3,7,9),true,(27739/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[45, 28, 185, 191, 229, 227, 44],⟨areaIndex (0,1,7),true,(107309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[46, 29, 186, 192, 154, 183, 151],⟨areaIndex (3,5,7),false,(128337/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[47, 30, 187, 193, 10, 150],⟨areaIndex (4,5,7),false,(5093/8000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,3, true⟩,[1, 176, 6, 181, 166, 23],⟨areaIndex (0,3,8),false,(602429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,9, true⟩,[153, 175, 34, 182, 22, 162],⟨areaIndex (0,8,9),false,(749993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[154, 176, 35, 183, 38, 13, 40],⟨areaIndex (2,4,8),false,(624111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 179, 34, 182, 233, 232, 5],⟨areaIndex (0,1,8),true,(26771/250000)⟩⟩, .support 36 ⟨areaIndex (0,3,4), areaIndex (0,1,4), areaIndex (1,3,4), (88209/62500)⟩ [26, 175] ⟨areaIndex (1,3,4),true,(133339/500000)⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(133339/500000)⟩, ⟨areaIndex (0,1,8),true,(26771/250000)⟩, ⟨areaIndex (2,4,8),false,(624111/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(749993/1000000)⟩, ⟨areaIndex (0,3,8),false,(602429/1000000)⟩, ⟨areaIndex (4,5,7),false,(5093/8000)⟩,
   ⟨areaIndex (3,5,7),false,(128337/200000)⟩, ⟨areaIndex (0,1,7),true,(107309/1000000)⟩, ⟨areaIndex (3,7,9),true,(27739/200000)⟩,
   ⟨areaIndex (0,5,7),false,(342771/500000)⟩, ⟨areaIndex (5,6,7),true,(130179/1000000)⟩, ⟨areaIndex (3,7,8),true,(233723/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 37,[12, 194],⟨areaIndex (0,2,4),true,(28297/40000)⟩⟩, .regular ⟨.polynomial 38,[15, 183],⟨areaIndex (0,3,5),true,(703147/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[224, 14, 35],⟨areaIndex (0,4,7),true,(71261/200000)⟩⟩, .regular ⟨.polynomial 42,[189, 14, 184],⟨areaIndex (3,5,7),true,(419723/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[234, 226, 3, 230, 176],⟨areaIndex (0,2,6),true,(195693/1000000)⟩⟩, .regular ⟨.polynomial 4,[3, 227, 231, 228, 177],⟨areaIndex (0,5,6),true,(199003/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[33, 220, 31, 226, 174],⟨areaIndex (0,3,8),true,(3083/8000)⟩⟩, .regular ⟨.polynomial 7,[6, 200, 235, 206, 9],⟨areaIndex (0,2,7),true,(171489/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[49, 29, 209, 208, 169],⟨areaIndex (2,4,9),true,(23279/200000)⟩⟩, .regular ⟨.polynomial 43,[218, 195, 217, 5, 172],⟨areaIndex (3,7,8),true,(234343/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[9, 197, 37, 1, 178],⟨areaIndex (2,3,4),true,(8013/62500)⟩⟩, .regular ⟨.polynomial 12,[4, 190, 225, 197, 164],⟨areaIndex (0,5,8),true,(89719/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(89719/500000)⟩, ⟨areaIndex (2,3,4),true,(8013/62500)⟩, ⟨areaIndex (3,7,8),true,(234343/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(23279/200000)⟩, ⟨areaIndex (0,2,7),true,(171489/1000000)⟩, ⟨areaIndex (0,3,8),true,(3083/8000)⟩,
   ⟨areaIndex (0,5,6),true,(199003/1000000)⟩, ⟨areaIndex (0,2,6),true,(195693/1000000)⟩, ⟨areaIndex (3,5,7),true,(419723/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(71261/200000)⟩, ⟨areaIndex (0,3,5),true,(703147/1000000)⟩, ⟨areaIndex (0,2,4),true,(28297/40000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 12,[5, 191, 226, 198, 179],⟨areaIndex (3,8,9),true,(336187/1000000)⟩⟩, .regular ⟨.polynomial 16,[212, 221, 206, 13, 35, 222, 177],⟨areaIndex (4,7,8),true,(162319/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[41, 211, 236, 218, 240, 214, 187],⟨areaIndex (3,4,6),true,(2713/12500)⟩⟩, .regular ⟨.polynomial 20,[237, 46, 27, 215, 12, 212, 188],⟨areaIndex (4,6,7),true,(78081/500000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 208, 195, 8, 234, 209, 19],⟨areaIndex (2,5,7),true,(32393/250000)⟩⟩, .regular ⟨.polynomial 47,[253, 194, 226, 231, 24, 4, 179],⟨areaIndex (0,3,7),true,(74959/500000)⟩⟩,
   .regular ⟨.polynomial 23,[244, 240, 3],⟨areaIndex (0,3,4),true,(2519/6250)⟩⟩, .regular ⟨.polynomial 48,[0, 187, 178],⟨areaIndex (0,3,9),false,(724381/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[24, 234, 7],⟨areaIndex (0,3,9),true,(213879/500000)⟩⟩, .regular ⟨.polynomial 26,[243, 33, 5],⟨areaIndex (0,4,7),true,(356737/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[221, 216, 6],⟨areaIndex (2,4,6),true,(171081/500000)⟩⟩, .regular ⟨.polynomial 50,[222, 216, 9],⟨areaIndex (2,4,8),true,(348319/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(348319/1000000)⟩, ⟨areaIndex (2,4,6),true,(171081/500000)⟩, ⟨areaIndex (0,4,7),true,(356737/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(213879/500000)⟩, ⟨areaIndex (0,3,9),false,(724381/1000000)⟩, ⟨areaIndex (0,3,4),true,(2519/6250)⟩,
   ⟨areaIndex (0,3,7),true,(74959/500000)⟩, ⟨areaIndex (2,5,7),true,(32393/250000)⟩, ⟨areaIndex (4,6,7),true,(78081/500000)⟩,
   ⟨areaIndex (3,4,6),true,(2713/12500)⟩, ⟨areaIndex (4,7,8),true,(162319/1000000)⟩, ⟨areaIndex (3,8,9),true,(336187/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 31,[7, 216, 204],⟨areaIndex (2,5,9),true,(78893/250000)⟩⟩, .regular ⟨.polynomial 33,[211, 15, 206],⟨areaIndex (3,5,7),true,(420343/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[212, 13, 205],⟨areaIndex (3,5,9),true,(522187/1000000)⟩⟩, .regular ⟨.polynomial 55,[16],⟨areaIndex (2,4,5),false,(54487/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[201, 225, 22, 23, 242, 219, 207],⟨areaIndex (6,8,9),true,(214073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,3,9, true⟩,[38, 39, 41, 23, 8, 2, 37],⟨areaIndex (3,6,9),true,(253763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,3,7, true⟩,[193, 216, 70, 238, 239, 4],⟨areaIndex (3,7,8),true,(58669/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[33, 17, 224, 230, 268, 266, 32],⟨areaIndex (0,1,7),true,(107333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[34, 18, 225, 231, 193, 222, 190],⟨areaIndex (3,5,7),false,(320659/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[35, 19, 226, 232, 5, 189],⟨areaIndex (4,5,7),false,(636033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,3, true⟩,[1, 215, 3, 220, 205, 16],⟨areaIndex (0,3,8),false,(120451/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,9, true⟩,[192, 214, 22, 221, 15, 201],⟨areaIndex (0,8,9),false,(74997/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(74997/100000)⟩, ⟨areaIndex (0,3,8),false,(120451/200000)⟩, ⟨areaIndex (4,5,7),false,(636033/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(320659/500000)⟩, ⟨areaIndex (0,1,7),true,(107333/1000000)⟩, ⟨areaIndex (3,7,8),true,(58669/250000)⟩,
   ⟨areaIndex (3,6,9),true,(253763/1000000)⟩, ⟨areaIndex (6,8,9),true,(214073/1000000)⟩, ⟨areaIndex (2,4,5),false,(54487/62500)⟩,
   ⟨areaIndex (3,5,9),true,(522187/1000000)⟩, ⟨areaIndex (3,5,7),true,(420343/1000000)⟩, ⟨areaIndex (2,5,9),true,(78893/250000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[193, 215, 23, 222, 25, 8, 27],⟨areaIndex (2,4,8),false,(623743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 218, 23, 221, 272, 271, 5],⟨areaIndex (0,1,8),true,(107101/1000000)⟩⟩,
   .support 36 ⟨areaIndex (0,3,4), areaIndex (0,1,4), areaIndex (1,3,4), (88209/62500)⟩ [19, 214] ⟨areaIndex (1,3,4),true,(266801/1000000)⟩, .regular ⟨.polynomial 42,[225, 8, 220],⟨areaIndex (3,5,7),true,(105169/250000)⟩⟩,
   .regular ⟨.polynomial 51,[21, 254, 19, 260, 208],⟨areaIndex (0,3,8),true,(385649/1000000)⟩⟩, .regular ⟨.polynomial 7,[40, 234, 269, 240, 4],⟨areaIndex (0,2,7),true,(17159/100000)⟩⟩,
   .regular ⟨.polynomial 8,[31, 17, 243, 242, 203],⟨areaIndex (2,4,9),true,(116539/1000000)⟩⟩, .regular ⟨.polynomial 43,[252, 229, 251, 3, 206],⟨areaIndex (3,7,8),true,(46971/200000)⟩⟩,
   .regular ⟨.polynomial 52,[43, 231, 25, 1, 212],⟨areaIndex (2,3,4),true,(64149/500000)⟩⟩, .regular ⟨.polynomial 12,[4, 224, 259, 231, 198],⟨areaIndex (0,5,8),true,(179483/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[5, 225, 260, 232, 213],⟨areaIndex (3,8,9),true,(21017/62500)⟩⟩, .regular ⟨.polynomial 53,[18, 28, 0, 269, 17, 267, 215],⟨areaIndex (3,6,8),true,(173733/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,6,8),true,(173733/1000000)⟩, ⟨areaIndex (3,8,9),true,(21017/62500)⟩, ⟨areaIndex (0,5,8),true,(179483/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(64149/500000)⟩, ⟨areaIndex (3,7,8),true,(46971/200000)⟩, ⟨areaIndex (2,4,9),true,(116539/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(17159/100000)⟩, ⟨areaIndex (0,3,8),true,(385649/1000000)⟩, ⟨areaIndex (3,5,7),true,(105169/250000)⟩,
   ⟨areaIndex (1,3,4),true,(266801/1000000)⟩, ⟨areaIndex (0,1,8),true,(107101/1000000)⟩, ⟨areaIndex (2,4,8),false,(623743/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 16,[247, 256, 241, 9, 24, 257, 212],⟨areaIndex (4,7,8),true,(162401/1000000)⟩⟩, .regular ⟨.polynomial 18,[30, 246, 271, 253, 275, 249, 222],⟨areaIndex (3,4,6),true,(108531/500000)⟩⟩,
   .regular ⟨.polynomial 20,[272, 33, 62, 250, 28, 247, 223],⟨areaIndex (4,6,7),true,(156227/1000000)⟩⟩, .regular ⟨.polynomial 45,[32, 243, 238, 9, 30, 250, 219],⟨areaIndex (2,3,7),true,(26517/250000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 244, 231, 10, 270, 245, 16],⟨areaIndex (2,5,7),true,(64797/500000)⟩⟩, .regular ⟨.polynomial 54,[26, 30, 28, 3, 254, 238, 214],⟨areaIndex (4,6,9),true,(303131/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[290, 231, 263, 268, 22, 7, 216],⟨areaIndex (0,3,7),true,(7497/50000)⟩⟩, .regular ⟨.polynomial 23,[281, 277, 5],⟨areaIndex (0,3,4),true,(201531/500000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 224, 215],⟨areaIndex (0,3,9),false,(724359/1000000)⟩⟩, .regular ⟨.polynomial 25,[22, 271, 10],⟨areaIndex (0,3,9),true,(428017/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[257, 252, 7],⟨areaIndex (2,4,6),true,(342227/1000000)⟩⟩, .regular ⟨.polynomial 50,[258, 252, 10],⟨areaIndex (2,4,8),true,(348401/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(348401/1000000)⟩, ⟨areaIndex (2,4,6),true,(342227/1000000)⟩, ⟨areaIndex (0,3,9),true,(428017/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(724359/1000000)⟩, ⟨areaIndex (0,3,4),true,(201531/500000)⟩, ⟨areaIndex (0,3,7),true,(7497/50000)⟩,
   ⟨areaIndex (4,6,9),true,(303131/1000000)⟩, ⟨areaIndex (2,5,7),true,(64797/500000)⟩, ⟨areaIndex (2,3,7),true,(26517/250000)⟩,
   ⟨areaIndex (4,6,7),true,(156227/1000000)⟩, ⟨areaIndex (3,4,6),true,(108531/500000)⟩, ⟨areaIndex (4,7,8),true,(162401/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 31,[7, 252, 240],⟨areaIndex (2,5,9),true,(157797/500000)⟩⟩, .regular ⟨.polynomial 32,[247, 13, 243],⟨areaIndex (3,5,6),true,(359733/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[248, 18, 243],⟨areaIndex (3,5,7),true,(84171/200000)⟩⟩, .regular ⟨.polynomial 34,[249, 16, 242],⟨areaIndex (3,5,9),true,(16321/31250)⟩⟩,
   .regular ⟨.polynomial 35,[248, 15, 245],⟨areaIndex (4,5,7),true,(348401/1000000)⟩⟩, .regular ⟨.polynomial 55,[20],⟨areaIndex (2,4,5),false,(435851/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,0,9, false⟩,[238, 16, 288, 292, 8, 285],⟨areaIndex (0,6,9),true,(11857/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 6,0,8, true⟩,[235, 13, 0, 289, 287, 281],⟨areaIndex (0,6,8),true,(4133/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,3,7, true⟩,[231, 254, 108, 276, 277, 5],⟨areaIndex (3,7,8),true,(29369/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[169, 0, 262, 17, 266, 7, 251],⟨areaIndex (5,6,7),true,(65163/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,5, false⟩,[4, 5, 17, 269, 243, 239],⟨areaIndex (0,5,7),false,(685499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[5, 6, 18, 270, 272, 258, 7],⟨areaIndex (3,7,9),true,(69399/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(69399/500000)⟩, ⟨areaIndex (0,5,7),false,(685499/1000000)⟩, ⟨areaIndex (5,6,7),true,(65163/500000)⟩,
   ⟨areaIndex (3,7,8),true,(29369/125000)⟩, ⟨areaIndex (0,6,8),true,(4133/40000)⟩, ⟨areaIndex (0,6,9),true,(11857/62500)⟩,
   ⟨areaIndex (2,4,5),false,(435851/500000)⟩, ⟨areaIndex (4,5,7),true,(348401/1000000)⟩, ⟨areaIndex (3,5,9),true,(16321/31250)⟩,
   ⟨areaIndex (3,5,7),true,(84171/200000)⟩, ⟨areaIndex (3,5,6),true,(359733/1000000)⟩, ⟨areaIndex (2,5,9),true,(157797/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[35, 23, 265, 271, 309, 307, 34],⟨areaIndex (0,1,7),true,(6709/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[36, 24, 266, 272, 234, 263, 231],⟨areaIndex (3,5,7),false,(160291/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[37, 25, 267, 273, 8, 230],⟨areaIndex (4,5,7),false,(635831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,3, true⟩,[1, 256, 6, 261, 246, 20],⟨areaIndex (0,3,8),false,(120437/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,9, true⟩,[233, 255, 29, 262, 19, 242],⟨areaIndex (0,8,9),false,(749967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[234, 256, 30, 263, 32, 11, 34],⟨areaIndex (2,4,8),false,(623647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 259, 29, 262, 313, 312, 5],⟨areaIndex (0,1,8),true,(107107/1000000)⟩⟩, .support 36 ⟨areaIndex (0,3,4), areaIndex (0,1,4), areaIndex (1,3,4), (88209/62500)⟩ [23, 255] ⟨areaIndex (1,3,4),true,(53363/200000)⟩,
   .regular ⟨.polynomial 38,[12, 262],⟨areaIndex (0,3,5),true,(28127/40000)⟩⟩, .regular ⟨.polynomial 42,[267, 12, 262],⟨areaIndex (3,5,7),true,(52619/125000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 304, 308, 305, 254],⟨areaIndex (0,5,6),true,(199007/1000000)⟩⟩, .regular ⟨.polynomial 51,[27, 297, 25, 303, 251],⟨areaIndex (0,3,8),true,(385707/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(385707/1000000)⟩, ⟨areaIndex (0,5,6),true,(199007/1000000)⟩, ⟨areaIndex (3,5,7),true,(52619/125000)⟩,
   ⟨areaIndex (0,3,5),true,(28127/40000)⟩, ⟨areaIndex (1,3,4),true,(53363/200000)⟩, ⟨areaIndex (0,1,8),true,(107107/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(623647/1000000)⟩, ⟨areaIndex (0,8,9),false,(749967/1000000)⟩, ⟨areaIndex (0,3,8),false,(120437/200000)⟩,
   ⟨areaIndex (4,5,7),false,(635831/1000000)⟩, ⟨areaIndex (3,5,7),false,(160291/250000)⟩, ⟨areaIndex (0,1,7),true,(6709/62500)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 7,[83, 277, 312, 283, 6],⟨areaIndex (0,2,7),true,(171617/1000000)⟩⟩, .regular ⟨.polynomial 8,[40, 24, 286, 285, 246],⟨areaIndex (2,4,9),true,(58287/500000)⟩⟩,
   .regular ⟨.polynomial 43,[295, 272, 294, 4, 249],⟨areaIndex (3,7,8),true,(58751/250000)⟩⟩, .regular ⟨.polynomial 52,[86, 274, 31, 1, 255],⟨areaIndex (2,3,4),true,(128317/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[4, 267, 302, 274, 241],⟨areaIndex (0,5,8),true,(179493/1000000)⟩⟩, .regular ⟨.polynomial 12,[5, 268, 303, 275, 256],⟨areaIndex (3,8,9),true,(33629/100000)⟩⟩,
   .regular ⟨.polynomial 16,[289, 298, 283, 10, 30, 299, 254],⟨areaIndex (4,7,8),true,(32483/200000)⟩⟩, .regular ⟨.polynomial 18,[35, 288, 313, 295, 317, 291, 264],⟨areaIndex (3,4,6),true,(43413/200000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 284, 271, 7, 310, 285, 15],⟨areaIndex (2,5,7),true,(129599/1000000)⟩⟩, .regular ⟨.polynomial 54,[29, 34, 32, 1, 294, 278, 254],⟨areaIndex (4,6,9),true,(303207/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[330, 271, 303, 308, 21, 4, 256],⟨areaIndex (0,3,7),true,(37487/250000)⟩⟩, .regular ⟨.polynomial 23,[321, 317, 3],⟨areaIndex (0,3,4),true,(80613/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(80613/200000)⟩, ⟨areaIndex (0,3,7),true,(37487/250000)⟩, ⟨areaIndex (4,6,9),true,(303207/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(129599/1000000)⟩, ⟨areaIndex (3,4,6),true,(43413/200000)⟩, ⟨areaIndex (4,7,8),true,(32483/200000)⟩,
   ⟨areaIndex (3,8,9),true,(33629/100000)⟩, ⟨areaIndex (0,5,8),true,(179493/1000000)⟩, ⟨areaIndex (2,3,4),true,(128317/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(58751/250000)⟩, ⟨areaIndex (2,4,9),true,(58287/500000)⟩, ⟨areaIndex (0,2,7),true,(171617/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 25,[20, 310, 6],⟨areaIndex (0,3,9),true,(85621/200000)⟩⟩, .regular ⟨.polynomial 50,[296, 290, 6],⟨areaIndex (2,4,8),true,(69683/200000)⟩⟩,
   .regular ⟨.polynomial 31,[5, 290, 278],⟨areaIndex (2,5,9),true,(315599/1000000)⟩⟩, .regular ⟨.polynomial 33,[285, 12, 280],⟨areaIndex (3,5,7),true,(105251/250000)⟩⟩,
   .regular ⟨.polynomial 34,[286, 10, 279],⟨areaIndex (3,5,9),true,(52229/100000)⟩⟩, .regular ⟨.polynomial 35,[285, 10, 282],⟨areaIndex (4,5,7),true,(69683/200000)⟩⟩,
   .regular ⟨.polynomial 55,[14],⟨areaIndex (2,4,5),false,(871683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[276, 300, 20, 98, 317, 294, 282],⟨areaIndex (6,8,9),true,(107037/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,0,9, false⟩,[276, 12, 326, 330, 7, 323],⟨areaIndex (0,6,9),true,(189727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 6,0,8, true⟩,[273, 11, 0, 327, 325, 319],⟨areaIndex (0,6,8),true,(3229/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 6,3,9, true⟩,[35, 36, 118, 23, 9, 5, 34],⟨areaIndex (3,6,9),true,(253981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,7, true⟩,[270, 293, 147, 315, 316, 7],⟨areaIndex (3,7,8),true,(29379/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(29379/125000)⟩, ⟨areaIndex (3,6,9),true,(253981/1000000)⟩, ⟨areaIndex (0,6,8),true,(3229/31250)⟩,
   ⟨areaIndex (0,6,9),true,(189727/1000000)⟩, ⟨areaIndex (6,8,9),true,(107037/500000)⟩, ⟨areaIndex (2,4,5),false,(871683/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(69683/200000)⟩, ⟨areaIndex (3,5,9),true,(52229/100000)⟩, ⟨areaIndex (3,5,7),true,(105251/250000)⟩,
   ⟨areaIndex (2,5,9),true,(315599/1000000)⟩, ⟨areaIndex (2,4,8),true,(69683/200000)⟩, ⟨areaIndex (0,3,9),true,(85621/200000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[5, 6, 15, 307, 309, 295, 7],⟨areaIndex (3,7,9),true,(138801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[31, 18, 302, 308, 346, 344, 30],⟨areaIndex (0,1,7),true,(107347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[32, 19, 303, 309, 271, 300, 268],⟨areaIndex (3,5,7),false,(160281/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,3, true⟩,[0, 292, 3, 297, 282, 16],⟨areaIndex (0,3,8),false,(602167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[269, 291, 22, 298, 24, 9, 26],⟨areaIndex (2,4,8),false,(311813/500000)⟩⟩, .support 36 ⟨areaIndex (0,3,4), areaIndex (0,1,4), areaIndex (1,3,4), (88209/62500)⟩ [17, 289] ⟨areaIndex (1,3,4),true,(266817/1000000)⟩,
   .regular ⟨.polynomial 38,[8, 296],⟨areaIndex (0,3,5),true,(351589/500000)⟩⟩, .regular ⟨.polynomial 42,[301, 7, 296],⟨areaIndex (3,5,7),true,(52629/125000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 338, 342, 339, 288],⟨areaIndex (0,5,6),true,(6219/31250)⟩⟩, .regular ⟨.polynomial 51,[21, 331, 20, 337, 285],⟨areaIndex (0,3,8),true,(385723/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[117, 311, 346, 317, 5],⟨areaIndex (0,2,7),true,(171623/1000000)⟩⟩, .regular ⟨.polynomial 8,[31, 20, 320, 319, 280],⟨areaIndex (2,4,9),true,(116581/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(116581/1000000)⟩, ⟨areaIndex (0,2,7),true,(171623/1000000)⟩, ⟨areaIndex (0,3,8),true,(385723/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(6219/31250)⟩, ⟨areaIndex (3,5,7),true,(52629/125000)⟩, ⟨areaIndex (0,3,5),true,(351589/500000)⟩,
   ⟨areaIndex (1,3,4),true,(266817/1000000)⟩, ⟨areaIndex (2,4,8),false,(311813/500000)⟩, ⟨areaIndex (0,3,8),false,(602167/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(160281/250000)⟩, ⟨areaIndex (0,1,7),true,(107347/1000000)⟩, ⟨areaIndex (3,7,9),true,(138801/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 43,[329, 306, 328, 4, 283],⟨areaIndex (3,7,8),true,(235047/1000000)⟩⟩, .regular ⟨.polynomial 52,[120, 308, 25, 1, 289],⟨areaIndex (2,3,4),true,(128321/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[4, 301, 336, 308, 275],⟨areaIndex (0,5,8),true,(22437/125000)⟩⟩, .regular ⟨.polynomial 12,[5, 302, 337, 309, 290],⟨areaIndex (3,8,9),true,(67259/200000)⟩⟩,
   .regular ⟨.polynomial 53,[20, 28, 0, 346, 17, 344, 292],⟨areaIndex (3,6,8),true,(10861/62500)⟩⟩, .regular ⟨.polynomial 16,[324, 333, 318, 11, 27, 334, 289],⟨areaIndex (4,7,8),true,(162417/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[30, 318, 313, 7, 29, 325, 294],⟨areaIndex (2,3,7),true,(106111/1000000)⟩⟩, .regular ⟨.polynomial 22,[4, 319, 306, 8, 345, 320, 50],⟨areaIndex (2,5,7),true,(81/625)⟩⟩,
   .regular ⟨.polynomial 47,[364, 305, 337, 342, 18, 4, 290],⟨areaIndex (0,3,7),true,(2999/20000)⟩⟩, .regular ⟨.polynomial 25,[17, 343, 5],⟨areaIndex (0,3,9),true,(13379/31250)⟩⟩,
   .regular ⟨.polynomial 50,[329, 323, 4],⟨areaIndex (2,4,8),true,(348417/1000000)⟩⟩, .regular ⟨.polynomial 32,[317, 6, 313],⟨areaIndex (3,5,6),true,(11243/31250)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(11243/31250)⟩, ⟨areaIndex (2,4,8),true,(348417/1000000)⟩, ⟨areaIndex (0,3,9),true,(13379/31250)⟩,
   ⟨areaIndex (0,3,7),true,(2999/20000)⟩, ⟨areaIndex (2,5,7),true,(81/625)⟩, ⟨areaIndex (2,3,7),true,(106111/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(162417/1000000)⟩, ⟨areaIndex (3,6,8),true,(10861/62500)⟩, ⟨areaIndex (3,8,9),true,(67259/200000)⟩,
   ⟨areaIndex (0,5,8),true,(22437/125000)⟩, ⟨areaIndex (2,3,4),true,(128321/1000000)⟩, ⟨areaIndex (3,7,8),true,(235047/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 33,[318, 11, 313],⟨areaIndex (3,5,7),true,(421047/1000000)⟩⟩, .regular ⟨.polynomial 35,[317, 7, 314],⟨areaIndex (4,5,7),true,(348417/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[12],⟨areaIndex (2,4,5),false,(871679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,7, true⟩,[298, 321, 175, 343, 344, 2],⟨areaIndex (3,7,8),true,(47011/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[236, 0, 329, 9, 333, 4, 318],⟨areaIndex (5,6,7),true,(32583/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,5, false⟩,[2, 3, 9, 336, 310, 306],⟨areaIndex (0,5,7),false,(85687/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[25, 12, 331, 337, 299, 328, 296],⟨areaIndex (3,5,7),false,(160279/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,3, true⟩,[0, 320, 3, 325, 310, 10],⟨areaIndex (0,3,8),false,(602163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[297, 319, 16, 326, 18, 5, 20],⟨areaIndex (2,4,8),false,(623621/1000000)⟩⟩, .regular ⟨.polynomial 56,[24, 153, 4],⟨areaIndex (0,5,7),true,(87383/200000)⟩⟩,
   .regular ⟨.polynomial 42,[328, 6, 323],⟨areaIndex (3,5,7),true,(84211/200000)⟩⟩, .regular ⟨.polynomial 51,[47, 357, 13, 363, 311],⟨areaIndex (0,3,8),true,(385727/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(385727/1000000)⟩, ⟨areaIndex (3,5,7),true,(84211/200000)⟩, ⟨areaIndex (0,5,7),true,(87383/200000)⟩,
   ⟨areaIndex (2,4,8),false,(623621/1000000)⟩, ⟨areaIndex (0,3,8),false,(602163/1000000)⟩, ⟨areaIndex (3,5,7),false,(160279/250000)⟩,
   ⟨areaIndex (0,5,7),false,(85687/125000)⟩, ⟨areaIndex (5,6,7),true,(32583/250000)⟩, ⟨areaIndex (3,7,8),true,(47011/200000)⟩,
   ⟨areaIndex (2,4,5),false,(871679/1000000)⟩, ⟨areaIndex (4,5,7),true,(348417/1000000)⟩, ⟨areaIndex (3,5,7),true,(421047/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 43,[353, 330, 352, 1, 307],⟨areaIndex (3,7,8),true,(235059/1000000)⟩⟩, .regular ⟨.polynomial 12,[1, 324, 359, 331, 312],⟨areaIndex (3,8,9),true,(42037/125000)⟩⟩,
   .regular ⟨.polynomial 16,[345, 354, 339, 32, 15, 355, 310],⟨areaIndex (4,7,8),true,(81209/500000)⟩⟩, .regular ⟨.polynomial 25,[7, 361, 1],⟨areaIndex (0,3,9),true,(428133/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[334, 3, 329],⟨areaIndex (3,5,7),true,(421059/1000000)⟩⟩, .regular ⟨.polynomial 34,[335, 3, 328],⟨areaIndex (3,5,9),true,(65287/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 6,3,9, true⟩,[12, 13, 162, 33, 2, 0, 41],⟨areaIndex (3,6,9),true,(253993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,7, true⟩,[314, 337, 191, 359, 360, 2],⟨areaIndex (3,7,8),true,(235061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[11, 5, 345, 351, 313, 342, 310],⟨areaIndex (3,5,7),false,(320557/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,3, true⟩,[0, 334, 1, 339, 324, 24],⟨areaIndex (0,3,8),false,(301081/500000)⟩⟩,
   .regular ⟨.polynomial 42,[340, 2, 335],⟨areaIndex (3,5,7),true,(421061/1000000)⟩⟩, .regular ⟨.polynomial 43,[364, 341, 363, 0, 318],⟨areaIndex (3,7,8),true,(117531/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(117531/500000)⟩, ⟨areaIndex (3,5,7),true,(421061/1000000)⟩, ⟨areaIndex (0,3,8),false,(301081/500000)⟩,
   ⟨areaIndex (3,5,7),false,(320557/500000)⟩, ⟨areaIndex (3,7,8),true,(235061/1000000)⟩, ⟨areaIndex (3,6,9),true,(253993/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(65287/125000)⟩, ⟨areaIndex (3,5,7),true,(421059/1000000)⟩, ⟨areaIndex (0,3,9),true,(428133/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(81209/500000)⟩, ⟨areaIndex (3,8,9),true,(42037/125000)⟩, ⟨areaIndex (3,7,8),true,(235059/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 25,[2, 370, 10],⟨areaIndex (0,3,9),true,(214067/500000)⟩⟩, .regular ⟨.polynomial 33,[343, 1, 338],⟨areaIndex (3,5,7),true,(210531/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,3,7, true⟩,[321, 344, 198, 366, 367, 0],⟨areaIndex (3,7,8),true,(235063/1000000)⟩⟩, .regular ⟨.polynomial 42,[345, 0, 340],⟨areaIndex (3,5,7),true,(421063/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[64, 374, 3, 380, 328],⟨areaIndex (0,3,8),true,(6027/15625)⟩⟩, .regular ⟨.polynomial 12,[0, 340, 375, 347, 328],⟨areaIndex (3,8,9),true,(336297/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[58, 66, 0, 384, 11, 382, 330],⟨areaIndex (3,6,8),true,(173779/1000000)⟩⟩, .regular ⟨.polynomial 32,[349, 0, 345],⟨areaIndex (3,5,6),true,(359779/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[350, 2, 343],⟨areaIndex (3,5,9),true,(522297/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(522297/1000000)⟩, ⟨areaIndex (3,5,6),true,(359779/1000000)⟩, ⟨areaIndex (3,6,8),true,(173779/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(336297/1000000)⟩, ⟨areaIndex (0,3,8),true,(6027/15625)⟩, ⟨areaIndex (3,5,7),true,(421063/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(235063/1000000)⟩, ⟨areaIndex (3,5,7),true,(210531/500000)⟩, ⟨areaIndex (0,3,9),true,(214067/500000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(80613/200000)⟩,
   ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(6219/31250)⟩, ⟨areaIndex (0,5,7),true,(87383/200000)⟩,
   ⟨areaIndex (0,5,8),true,(22437/125000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,6),true,(359779/1000000)⟩, ⟨areaIndex (3,5,7),true,(421063/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(522297/1000000)⟩]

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
  have hsub : exported.all (state26.contains) = true := by decide +kernel
  intro e he
  exact hb27 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllmpmpStage1
