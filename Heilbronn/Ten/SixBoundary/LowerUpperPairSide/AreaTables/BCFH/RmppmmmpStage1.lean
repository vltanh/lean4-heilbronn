module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmppmmmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppmmmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((123009/1000000),(263547/500000)), ((106037/1000000),(160061/500000)), ((600843/1000000),(862059/1000000)), ((606293/1000000),(797207/1000000)), ((600843/1000000),(862059/1000000)), ((606293/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((464883/1000000),(17663/25000)), ((216009/1000000),(21573/50000)), ((11133/40000),(162497/250000)), ((699293/1000000),(892121/1000000)), ((19477/25000),(1)), ((123009/1000000),(109501/250000))]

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
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (1,7,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(393707/1000000)⟩, ⟨areaIndex (2,5,9),false,(165582159343/250000000000)⟩, ⟨areaIndex (2,5,8),false,(5003779487/7812500000)⟩,
   ⟨areaIndex (2,4,9),false,(399157/1000000)⟩, ⟨areaIndex (2,4,5),false,(862059/1000000)⟩, ⟨areaIndex (2,3,5),false,(878153245501/1000000000000)⟩,
   ⟨areaIndex (1,4,5),false,(862059/1000000)⟩, ⟨areaIndex (1,3,9),false,(301354033337/500000000000)⟩, ⟨areaIndex (1,3,4),false,(296982792921/500000000000)⟩,
   ⟨areaIndex (1,2,8),false,(337231551331/500000000000)⟩, ⟨areaIndex (1,2,5),false,(378011/500000)⟩, ⟨areaIndex (1,2,4),false,(378011/500000)⟩,
   ⟨areaIndex (1,2,3),false,(301353015277/500000000000)⟩, ⟨areaIndex (0,4,9),false,(876991/1000000)⟩, ⟨areaIndex (0,4,5),false,(756017984469/1000000000000)⟩,
   ⟨areaIndex (0,3,9),false,(337099/500000)⟩, ⟨areaIndex (0,3,5),false,(876991/1000000)⟩, ⟨areaIndex (0,2,5),false,(756017984469/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(862059/1000000)⟩, ⟨areaIndex (0,2,3),false,(759947342667/1000000000000)⟩, ⟨areaIndex (0,1,7),false,(181130855211/500000000000)⟩,
   ⟨areaIndex (0,1,4),false,(302886870539/500000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(56259584629/250000000000)⟩, ⟨areaIndex (2,3,5),true,(606293/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(137941/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(156916814071/1000000000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(203017207079/500000000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606293/1000000)⟩, ⟨areaIndex (1,3,4),true,(247842030041/1000000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(240052657333/1000000000000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(600843/1000000)⟩, ⟨areaIndex (0,2,3),true,(103346702103/250000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(83451295627/500000000000)⟩,
   ⟨areaIndex (0,1,3),true,(43563746377/250000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (393707/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (165582159343/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (5003779487/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (399157/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (862059/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (878153245501/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (862059/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (301354033337/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (296982792921/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (337231551331/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (378011/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (378011/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (301353015277/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (876991/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (756017984469/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (337099/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (876991/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (756017984469/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (862059/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (759947342667/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (181130855211/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (302886870539/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (56259584629/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (606293/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (137941/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (156916814071/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (203017207079/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606293/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (247842030041/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (240052657333/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (600843/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (103346702103/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (83451295627/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (43563746377/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 3 0 2 4 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 3 2 5 7 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 7 2 3 4 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 2 4 0 1 3 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,3,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,4,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,2,3,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,4,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,5,7,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (4,5,7,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def terms22 : SignedPoly := [((1),[(4,5,7),(3,4,5)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(3,5,7)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms23 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation28 : Relation := .fan (1,2,3) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (1,3,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 2 5 1 3 4 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 7 9 2 3 4 5

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (1,2,4,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (1,3,5,7)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨2,0,5,7,8⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 2 5 1 3 7 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 0 8 2 3 4 5

def clause42 : Clause := [(relation42.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[14, 51, 24],⟨areaIndex (0,5,8),false,(285009/500000)⟩⟩, .regular ⟨.polynomial 1,[1, 27, 25],⟨areaIndex (3,4,8),false,(207707/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[2, 30, 28],⟨areaIndex (4,5,8),false,(207707/1000000)⟩⟩, .regular ⟨.polynomial 2,[64, 55, 61, 58, 24],⟨areaIndex (0,2,5),true,(5403/40000)⟩⟩,
   .regular ⟨.polynomial 3,[42, 35, 41, 37, 6],⟨areaIndex (2,3,7),true,(120711/1000000)⟩⟩, .regular ⟨.polynomial 4,[40, 36, 39, 38, 7],⟨areaIndex (2,4,7),true,(57137/500000)⟩⟩,
   .regular ⟨.polynomial 5,[53, 32, 52, 34, 6],⟨areaIndex (1,3,8),true,(1261/6250)⟩⟩, .regular ⟨.polynomial 6,[53, 34, 51, 36, 15],⟨areaIndex (3,5,9),true,(225983/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[63, 32, 59, 43, 22],⟨areaIndex (2,4,8),true,(79641/500000)⟩⟩, .regular ⟨.polynomial 8,[5, 38, 61, 47, 13],⟨areaIndex (0,3,5),true,(239939/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[0, 34, 62, 36, 10],⟨areaIndex (0,5,8),true,(122581/1000000)⟩⟩, .regular ⟨.polynomial 10,[57, 35, 54, 37, 11],⟨areaIndex (1,5,8),true,(29891/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(29891/125000)⟩, ⟨areaIndex (0,5,8),true,(122581/1000000)⟩, ⟨areaIndex (0,3,5),true,(239939/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(79641/500000)⟩, ⟨areaIndex (3,5,9),true,(225983/1000000)⟩, ⟨areaIndex (1,3,8),true,(1261/6250)⟩,
   ⟨areaIndex (2,4,7),true,(57137/500000)⟩, ⟨areaIndex (2,3,7),true,(120711/1000000)⟩, ⟨areaIndex (0,2,5),true,(5403/40000)⟩,
   ⟨areaIndex (4,5,8),false,(207707/1000000)⟩, ⟨areaIndex (3,4,8),false,(207707/1000000)⟩, ⟨areaIndex (0,5,8),false,(285009/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[50, 36, 47, 38, 12],⟨areaIndex (2,5,8),true,(6143/20000)⟩⟩, .regular ⟨.polynomial 12,[68, 58, 7, 73, 67, 60, 25],⟨areaIndex (0,4,7),true,(81997/500000)⟩⟩,
   .regular ⟨.polynomial 13,[47, 7, 45, 60, 1, 59, 26],⟨areaIndex (5,7,8),true,(2151/12500)⟩⟩, .regular ⟨.polynomial 14,[54, 56, 44, 64, 50, 60, 20],⟨areaIndex (1,4,7),true,(127693/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[76, 10, 61, 71, 73, 55, 27],⟨areaIndex (0,3,7),true,(58609/500000)⟩⟩, .regular ⟨.polynomial 16,[0, 67, 42],⟨areaIndex (0,3,9),true,(151609/500000)⟩⟩,
   .regular ⟨.polynomial 17,[69, 7, 42],⟨areaIndex (0,4,5),true,(308581/1000000)⟩⟩, .regular ⟨.polynomial 18,[68, 64, 14],⟨areaIndex (1,2,3),true,(306711/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[24, 11, 44],⟨areaIndex (2,5,8),false,(609777/1000000)⟩⟩, .regular ⟨.polynomial 20,[54, 52, 6],⟨areaIndex (2,5,8),true,(1119/3125)⟩⟩,
   .regular ⟨.polynomial 21,[46, 45, 7],⟨areaIndex (4,5,7),true,(1119/3125)⟩⟩, .support 22 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [0, 23] ⟨areaIndex (3,5,7),true,(220271/1000000)⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(220271/1000000)⟩, ⟨areaIndex (4,5,7),true,(1119/3125)⟩, ⟨areaIndex (2,5,8),true,(1119/3125)⟩,
   ⟨areaIndex (2,5,8),false,(609777/1000000)⟩, ⟨areaIndex (1,2,3),true,(306711/1000000)⟩, ⟨areaIndex (0,4,5),true,(308581/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(151609/500000)⟩, ⟨areaIndex (0,3,7),true,(58609/500000)⟩, ⟨areaIndex (1,4,7),true,(127693/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(2151/12500)⟩, ⟨areaIndex (0,4,7),true,(81997/500000)⟩, ⟨areaIndex (2,5,8),true,(6143/20000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[4],⟨areaIndex (1,2,5),true,(306711/1000000)⟩⟩, .regular ⟨.polynomial 24,[6],⟨areaIndex (0,2,5),true,(308581/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[55],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 26,[62],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[46, 22, 14, 82, 10, 64, 55],⟨areaIndex (3,7,9),true,(60433/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[44, 0, 79, 12, 90, 9, 77],⟨areaIndex (1,2,7),true,(122479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[44, 54, 19, 81, 48, 47],⟨areaIndex (0,2,8),false,(742971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[45, 55, 20, 82, 91, 78, 77],⟨areaIndex (1,3,8),true,(59833/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[46, 56, 21, 83, 89, 16, 73],⟨areaIndex (1,7,8),true,(106487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[47, 57, 22, 84, 89, 72, 71],⟨areaIndex (2,3,8),true,(229437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[48, 58, 23, 85, 16, 61, 26],⟨areaIndex (3,8,9),true,(67609/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[47, 30, 80, 5, 94, 90, 88],⟨areaIndex (0,4,7),true,(124363/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(124363/500000)⟩, ⟨areaIndex (3,8,9),true,(67609/500000)⟩, ⟨areaIndex (2,3,8),true,(229437/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(106487/1000000)⟩, ⟨areaIndex (1,3,8),true,(59833/250000)⟩, ⟨areaIndex (0,2,8),false,(742971/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(122479/1000000)⟩, ⟨areaIndex (3,7,9),true,(60433/500000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(308581/1000000)⟩, ⟨areaIndex (1,2,5),true,(306711/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[48, 31, 81, 6, 78, 27, 64],⟨areaIndex (4,7,8),true,(103227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[46, 68, 4, 7, 81, 73, 2],⟨areaIndex (3,7,9),true,(126313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,1,2, true⟩,[44, 62, 26, 80, 49, 48],⟨areaIndex (1,2,8),false,(337231/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 15, 72, 34, 100, 99, 97],⟨areaIndex (0,1,7),true,(2587/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[44, 64, 18, 31, 14, 21],⟨areaIndex (0,5,8),true,(161467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[20, 26, 72, 74, 79, 7],⟨areaIndex (2,3,7),true,(127461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[21, 27, 73, 75, 77, 33],⟨areaIndex (2,4,7),true,(65069/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[22, 28, 74, 76, 82, 72, 71],⟨areaIndex (3,4,7),true,(2681/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[23, 29, 75, 77, 17, 70],⟨areaIndex (3,5,7),false,(48689/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[45, 69, 71, 73, 105, 104, 103],⟨areaIndex (0,1,8),true,(2593/20000)⟩⟩,
   .regular ⟨.polynomial 27,[77, 9],⟨areaIndex (2,4,5),true,(703077/1000000)⟩⟩, .regular ⟨.polynomial 0,[98, 6, 71],⟨areaIndex (0,4,5),true,(347467/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(347467/1000000)⟩, ⟨areaIndex (2,4,5),true,(703077/1000000)⟩, ⟨areaIndex (0,1,8),true,(2593/20000)⟩,
   ⟨areaIndex (3,5,7),false,(48689/100000)⟩, ⟨areaIndex (3,4,7),true,(2681/20000)⟩, ⟨areaIndex (2,4,7),true,(65069/500000)⟩,
   ⟨areaIndex (2,3,7),true,(127461/1000000)⟩, ⟨areaIndex (0,5,8),true,(161467/1000000)⟩, ⟨areaIndex (0,1,7),true,(2587/25000)⟩,
   ⟨areaIndex (1,2,8),false,(337231/500000)⟩, ⟨areaIndex (3,7,9),true,(126313/1000000)⟩, ⟨areaIndex (4,7,8),true,(103227/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 28,[18, 93, 6],⟨areaIndex (1,2,3),true,(17147/50000)⟩⟩, .regular ⟨.polynomial 29,[94, 89, 11],⟨areaIndex (1,3,9),true,(312313/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[105, 83, 24, 7, 54],⟨areaIndex (0,2,7),true,(111403/1000000)⟩⟩, .regular ⟨.polynomial 4,[4, 82, 42, 84, 30],⟨areaIndex (2,4,7),true,(65761/500000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 81, 98, 91, 25],⟨areaIndex (1,3,4),true,(2487/10000)⟩⟩, .regular ⟨.polynomial 32,[91, 80, 89, 82, 25],⟨areaIndex (3,5,9),true,(269059/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[109, 83, 6, 93, 58],⟨areaIndex (0,3,4),true,(125029/500000)⟩⟩, .regular ⟨.polynomial 7,[110, 79, 106, 8, 69],⟨areaIndex (2,4,8),true,(160399/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[30, 80, 8, 34, 60],⟨areaIndex (0,5,8),true,(8881/50000)⟩⟩, .regular ⟨.polynomial 13,[90, 25, 88, 103, 35, 102, 69],⟨areaIndex (5,7,8),true,(23217/125000)⟩⟩,
   .regular ⟨.polynomial 15,[118, 6, 103, 113, 18, 97, 69],⟨areaIndex (0,3,7),true,(61553/500000)⟩⟩, .regular ⟨.polynomial 35,[6, 92, 15, 34, 104, 12, 32],⟨areaIndex (1,4,7),true,(179791/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(179791/1000000)⟩, ⟨areaIndex (0,3,7),true,(61553/500000)⟩, ⟨areaIndex (5,7,8),true,(23217/125000)⟩,
   ⟨areaIndex (0,5,8),true,(8881/50000)⟩, ⟨areaIndex (2,4,8),true,(160399/1000000)⟩, ⟨areaIndex (0,3,4),true,(125029/500000)⟩,
   ⟨areaIndex (3,5,9),true,(269059/1000000)⟩, ⟨areaIndex (1,3,4),true,(2487/10000)⟩, ⟨areaIndex (2,4,7),true,(65761/500000)⟩,
   ⟨areaIndex (0,2,7),true,(111403/1000000)⟩, ⟨areaIndex (1,3,9),true,(312313/1000000)⟩, ⟨areaIndex (1,2,3),true,(17147/50000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[99, 82, 89, 90, 13, 22, 33],⟨areaIndex (4,7,9),true,(176953/1000000)⟩⟩, .regular ⟨.polynomial 16,[2, 111, 23],⟨areaIndex (0,3,9),true,(342419/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[113, 5, 86],⟨areaIndex (0,4,5),true,(18181/50000)⟩⟩, .regular ⟨.polynomial 37,[33, 3, 11],⟨areaIndex (1,2,4),true,(6778/15625)⟩⟩,
   .regular ⟨.polynomial 38,[110, 109, 19],⟨areaIndex (1,5,7),true,(212403/1000000)⟩⟩, .regular ⟨.polynomial 20,[98, 96, 7],⟨areaIndex (2,5,8),true,(46467/125000)⟩⟩,
   .regular ⟨.polynomial 21,[90, 29, 8],⟨areaIndex (4,5,7),true,(381963/1000000)⟩⟩, .support 22 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [0, 67] ⟨areaIndex (3,5,7),true,(117481/500000)⟩,
   .regular ⟨.polynomial 23,[19],⟨areaIndex (1,2,5),true,(17147/50000)⟩⟩, .regular ⟨.polynomial 24,[6],⟨areaIndex (0,2,5),true,(18181/50000)⟩⟩,
   .regular ⟨.polynomial 26,[23],⟨areaIndex (2,3,4),false,(296923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[90, 29, 12, 20, 122, 15, 99],⟨areaIndex (4,7,8),true,(51959/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(51959/500000)⟩, ⟨areaIndex (2,3,4),false,(296923/1000000)⟩, ⟨areaIndex (0,2,5),true,(18181/50000)⟩,
   ⟨areaIndex (1,2,5),true,(17147/50000)⟩, ⟨areaIndex (3,5,7),true,(117481/500000)⟩, ⟨areaIndex (4,5,7),true,(381963/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(46467/125000)⟩, ⟨areaIndex (1,5,7),true,(212403/1000000)⟩, ⟨areaIndex (1,2,4),true,(6778/15625)⟩,
   ⟨areaIndex (0,4,5),true,(18181/50000)⟩, ⟨areaIndex (0,3,9),true,(342419/1000000)⟩, ⟨areaIndex (4,7,9),true,(176953/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[86, 96, 15, 123, 132, 19, 118],⟨areaIndex (1,3,8),true,(244891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[87, 97, 16, 124, 33, 13, 8],⟨areaIndex (1,7,8),true,(134807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[88, 98, 17, 125, 4, 78],⟨areaIndex (2,5,8),false,(605241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[89, 99, 18, 126, 16, 31, 7],⟨areaIndex (3,7,8),true,(34859/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[90, 100, 19, 127, 14, 103, 22],⟨areaIndex (3,8,9),true,(145339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[90, 16, 127, 41, 138, 13, 125],⟨areaIndex (1,2,7),true,(129139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[90, 36, 123, 0, 137, 133, 23],⟨areaIndex (0,4,7),true,(125839/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[40, 110, 5, 1, 29, 115, 2],⟨areaIndex (3,7,9),true,(133261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[84, 104, 14, 24, 10, 17],⟨areaIndex (0,5,8),true,(196027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[6, 23, 112, 114, 119, 47],⟨areaIndex (2,3,7),true,(4013/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[7, 24, 113, 115, 121, 111, 110],⟨areaIndex (3,4,7),true,(135371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[83, 107, 109, 111, 139, 138, 13],⟨areaIndex (0,2,8),true,(431411/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(431411/1000000)⟩, ⟨areaIndex (3,4,7),true,(135371/1000000)⟩, ⟨areaIndex (2,3,7),true,(4013/31250)⟩,
   ⟨areaIndex (0,5,8),true,(196027/1000000)⟩, ⟨areaIndex (3,7,9),true,(133261/1000000)⟩, ⟨areaIndex (0,4,7),true,(125839/500000)⟩,
   ⟨areaIndex (1,2,7),true,(129139/1000000)⟩, ⟨areaIndex (3,8,9),true,(145339/1000000)⟩, ⟨areaIndex (3,7,8),true,(34859/250000)⟩,
   ⟨areaIndex (2,5,8),false,(605241/1000000)⟩, ⟨areaIndex (1,7,8),true,(134807/1000000)⟩, ⟨areaIndex (1,3,8),true,(244891/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 27,[115, 12],⟨areaIndex (2,4,5),true,(87971/125000)⟩⟩, .regular ⟨.polynomial 0,[136, 4, 109],⟨areaIndex (0,4,5),true,(382027/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 131, 4],⟨areaIndex (1,2,3),true,(70111/200000)⟩⟩, .regular ⟨.polynomial 29,[132, 127, 7],⟨areaIndex (1,3,9),true,(319261/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[18, 119, 4, 121, 13],⟨areaIndex (0,2,7),true,(61081/500000)⟩⟩, .regular ⟨.polynomial 4,[4, 120, 33, 122, 14],⟨areaIndex (2,4,7),true,(26557/200000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 119, 136, 129, 63],⟨areaIndex (1,3,4),true,(251647/1000000)⟩⟩, .regular ⟨.polynomial 32,[129, 118, 127, 120, 20],⟨areaIndex (3,5,9),true,(69321/250000)⟩⟩,
   .regular ⟨.polynomial 33,[147, 121, 6, 131, 96],⟨areaIndex (0,3,4),true,(63897/250000)⟩⟩, .regular ⟨.polynomial 7,[148, 117, 144, 8, 107],⟨areaIndex (2,4,8),true,(40121/250000)⟩⟩,
   .regular ⟨.polynomial 34,[24, 118, 8, 28, 98],⟨areaIndex (0,5,8),true,(50991/250000)⟩⟩, .regular ⟨.polynomial 13,[128, 22, 126, 141, 29, 140, 107],⟨areaIndex (5,7,8),true,(188701/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(188701/1000000)⟩, ⟨areaIndex (0,5,8),true,(50991/250000)⟩, ⟨areaIndex (2,4,8),true,(40121/250000)⟩,
   ⟨areaIndex (0,3,4),true,(63897/250000)⟩, ⟨areaIndex (3,5,9),true,(69321/250000)⟩, ⟨areaIndex (1,3,4),true,(251647/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(26557/200000)⟩, ⟨areaIndex (0,2,7),true,(61081/500000)⟩, ⟨areaIndex (1,3,9),true,(319261/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(70111/200000)⟩, ⟨areaIndex (0,4,5),true,(382027/1000000)⟩, ⟨areaIndex (2,4,5),true,(87971/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 15,[156, 6, 141, 151, 56, 135, 107],⟨areaIndex (0,3,7),true,(123397/1000000)⟩⟩, .regular ⟨.polynomial 35,[6, 130, 14, 28, 142, 12, 70],⟨areaIndex (1,4,7),true,(1501/8000)⟩⟩,
   .regular ⟨.polynomial 40,[143, 32, 22, 29, 25, 131, 71],⟨areaIndex (1,7,8),true,(145859/1000000)⟩⟩, .regular ⟨.polynomial 36,[138, 121, 128, 129, 14, 19, 72],⟨areaIndex (4,7,9),true,(11491/62500)⟩⟩,
   .regular ⟨.polynomial 16,[3, 150, 20],⟨areaIndex (0,3,9),true,(174829/500000)⟩⟩, .regular ⟨.polynomial 17,[152, 6, 125],⟨areaIndex (0,4,5),true,(97491/250000)⟩⟩,
   .regular ⟨.polynomial 37,[24, 4, 12],⟨areaIndex (1,2,4),true,(449549/1000000)⟩⟩, .regular ⟨.polynomial 20,[136, 134, 7],⟨areaIndex (2,5,8),true,(374701/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[128, 32, 8],⟨areaIndex (4,5,7),true,(385619/1000000)⟩⟩, .support 22 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [0, 105] ⟨areaIndex (3,5,7),true,(237211/1000000)⟩,
   .regular ⟨.polynomial 23,[19],⟨areaIndex (1,2,5),true,(70111/200000)⟩⟩, .regular ⟨.polynomial 24,[5],⟨areaIndex (0,2,5),true,(97491/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(97491/250000)⟩, ⟨areaIndex (1,2,5),true,(70111/200000)⟩, ⟨areaIndex (3,5,7),true,(237211/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(385619/1000000)⟩, ⟨areaIndex (2,5,8),true,(374701/1000000)⟩, ⟨areaIndex (1,2,4),true,(449549/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(97491/250000)⟩, ⟨areaIndex (0,3,9),true,(174829/500000)⟩, ⟨areaIndex (4,7,9),true,(11491/62500)⟩,
   ⟨areaIndex (1,7,8),true,(145859/1000000)⟩, ⟨areaIndex (1,4,7),true,(1501/8000)⟩, ⟨areaIndex (0,3,7),true,(123397/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 26,[23],⟨areaIndex (2,3,4),false,(37029/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[128, 27, 12, 20, 160, 15, 137],⟨areaIndex (4,7,8),true,(103957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[124, 134, 15, 161, 170, 19, 156],⟨areaIndex (1,3,8),true,(6207/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[125, 135, 16, 162, 3, 115],⟨areaIndex (2,5,8),false,(301/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[126, 136, 17, 163, 15, 29, 6],⟨areaIndex (3,7,8),true,(35157/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[127, 137, 18, 164, 12, 140, 21],⟨areaIndex (3,8,9),true,(147241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[127, 14, 164, 35, 175, 11, 162],⟨areaIndex (1,2,7),true,(13081/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[127, 33, 160, 0, 174, 170, 22],⟨areaIndex (0,4,7),true,(253109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[77, 147, 17, 1, 28, 152, 2],⟨areaIndex (3,7,9),true,(67359/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[121, 141, 13, 23, 9, 15],⟨areaIndex (0,5,8),true,(21157/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[6, 22, 149, 151, 156, 84],⟨areaIndex (2,3,7),true,(129107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[7, 23, 150, 152, 158, 148, 147],⟨areaIndex (3,4,7),true,(135821/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(135821/1000000)⟩, ⟨areaIndex (2,3,7),true,(129107/1000000)⟩, ⟨areaIndex (0,5,8),true,(21157/100000)⟩,
   ⟨areaIndex (3,7,9),true,(67359/500000)⟩, ⟨areaIndex (0,4,7),true,(253109/1000000)⟩, ⟨areaIndex (1,2,7),true,(13081/100000)⟩,
   ⟨areaIndex (3,8,9),true,(147241/1000000)⟩, ⟨areaIndex (3,7,8),true,(35157/250000)⟩, ⟨areaIndex (2,5,8),false,(301/500)⟩,
   ⟨areaIndex (1,3,8),true,(6207/25000)⟩, ⟨areaIndex (4,7,8),true,(103957/1000000)⟩, ⟨areaIndex (2,3,4),false,(37029/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[120, 144, 146, 148, 176, 175, 12],⟨areaIndex (0,2,8),true,(445309/1000000)⟩⟩, .regular ⟨.polynomial 27,[152, 11],⟨areaIndex (2,4,5),true,(703807/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[173, 4, 146],⟨areaIndex (0,4,5),true,(39757/100000)⟩⟩, .regular ⟨.polynomial 28,[8, 168, 4],⟨areaIndex (1,2,3),true,(352917/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[169, 164, 7],⟨areaIndex (1,3,9),true,(160359/500000)⟩⟩, .regular ⟨.polynomial 39,[17, 156, 4, 158, 13],⟨areaIndex (0,2,7),true,(129037/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[165, 158, 162, 4, 99],⟨areaIndex (2,4,9),true,(901/6250)⟩⟩, .regular ⟨.polynomial 4,[5, 158, 33, 160, 15],⟨areaIndex (2,4,7),true,(1669/12500)⟩⟩,
   .regular ⟨.polynomial 31,[4, 157, 174, 167, 101],⟨areaIndex (1,3,4),true,(252561/1000000)⟩⟩, .regular ⟨.polynomial 32,[167, 156, 165, 158, 20],⟨areaIndex (3,5,9),true,(277931/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[185, 159, 7, 169, 134],⟨areaIndex (0,3,4),true,(10323/40000)⟩⟩, .regular ⟨.polynomial 7,[186, 155, 182, 9, 145],⟨areaIndex (2,4,8),true,(20061/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(20061/125000)⟩, ⟨areaIndex (0,3,4),true,(10323/40000)⟩, ⟨areaIndex (3,5,9),true,(277931/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(252561/1000000)⟩, ⟨areaIndex (2,4,7),true,(1669/12500)⟩, ⟨areaIndex (2,4,9),true,(901/6250)⟩,
   ⟨areaIndex (0,2,7),true,(129037/1000000)⟩, ⟨areaIndex (1,3,9),true,(160359/500000)⟩, ⟨areaIndex (1,2,3),true,(352917/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(39757/100000)⟩, ⟨areaIndex (2,4,5),true,(703807/1000000)⟩, ⟨areaIndex (0,2,8),true,(445309/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 34,[24, 156, 9, 28, 136],⟨areaIndex (0,5,8),true,(53719/250000)⟩⟩, .regular ⟨.polynomial 13,[166, 22, 164, 179, 29, 178, 145],⟨areaIndex (5,7,8),true,(189681/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[194, 6, 179, 189, 94, 173, 145],⟨areaIndex (0,3,7),true,(61783/500000)⟩⟩, .regular ⟨.polynomial 35,[6, 168, 15, 28, 180, 13, 108],⟨areaIndex (1,4,7),true,(47349/250000)⟩⟩,
   .regular ⟨.polynomial 40,[181, 32, 23, 29, 25, 169, 109],⟨areaIndex (1,7,8),true,(148731/1000000)⟩⟩, .regular ⟨.polynomial 36,[176, 159, 166, 167, 15, 20, 110],⟨areaIndex (4,7,9),true,(37057/200000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 188, 21],⟨areaIndex (0,3,9),true,(87821/250000)⟩⟩, .regular ⟨.polynomial 17,[190, 6, 163],⟨areaIndex (0,4,5),true,(100219/250000)⟩⟩,
   .regular ⟨.polynomial 37,[25, 4, 12],⟨areaIndex (1,2,4),true,(226863/500000)⟩⟩, .regular ⟨.polynomial 20,[174, 172, 7],⟨areaIndex (2,5,8),true,(375681/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[166, 32, 8],⟨areaIndex (4,5,7),true,(193319/500000)⟩⟩, .support 22 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [0, 143] ⟨areaIndex (3,5,7),true,(118919/500000)⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(118919/500000)⟩, ⟨areaIndex (4,5,7),true,(193319/500000)⟩, ⟨areaIndex (2,5,8),true,(375681/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(226863/500000)⟩, ⟨areaIndex (0,4,5),true,(100219/250000)⟩, ⟨areaIndex (0,3,9),true,(87821/250000)⟩,
   ⟨areaIndex (4,7,9),true,(37057/200000)⟩, ⟨areaIndex (1,7,8),true,(148731/1000000)⟩, ⟨areaIndex (1,4,7),true,(47349/250000)⟩,
   ⟨areaIndex (0,3,7),true,(61783/500000)⟩, ⟨areaIndex (5,7,8),true,(189681/1000000)⟩, ⟨areaIndex (0,5,8),true,(53719/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 23,[20],⟨areaIndex (1,2,5),true,(352917/1000000)⟩⟩, .regular ⟨.polynomial 24,[5],⟨areaIndex (0,2,5),true,(100219/250000)⟩⟩,
   .regular ⟨.polynomial 26,[24],⟨areaIndex (2,3,4),false,(296193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[166, 28, 12, 21, 198, 15, 175],⟨areaIndex (4,7,8),true,(103973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[162, 172, 15, 199, 208, 19, 194],⟨areaIndex (1,3,8),true,(249657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[163, 173, 16, 200, 3, 153],⟨areaIndex (2,5,8),false,(300329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[164, 174, 17, 201, 15, 30, 6],⟨areaIndex (3,7,8),true,(70553/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[165, 175, 18, 202, 12, 178, 21],⟨areaIndex (3,8,9),true,(147521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[165, 14, 202, 36, 213, 11, 200],⟨areaIndex (1,2,7),true,(32813/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[165, 34, 198, 0, 212, 208, 22],⟨areaIndex (0,4,7),true,(63429/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[115, 185, 17, 1, 29, 190, 2],⟨areaIndex (3,7,9),true,(135009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[159, 179, 13, 23, 9, 15],⟨areaIndex (0,5,8),true,(108973/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(108973/500000)⟩, ⟨areaIndex (3,7,9),true,(135009/1000000)⟩, ⟨areaIndex (0,4,7),true,(63429/250000)⟩,
   ⟨areaIndex (1,2,7),true,(32813/250000)⟩, ⟨areaIndex (3,8,9),true,(147521/1000000)⟩, ⟨areaIndex (3,7,8),true,(70553/500000)⟩,
   ⟨areaIndex (2,5,8),false,(300329/500000)⟩, ⟨areaIndex (1,3,8),true,(249657/1000000)⟩, ⟨areaIndex (4,7,8),true,(103973/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(296193/1000000)⟩, ⟨areaIndex (0,2,5),true,(100219/250000)⟩, ⟨areaIndex (1,2,5),true,(352917/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[6, 22, 187, 189, 194, 122],⟨areaIndex (2,3,7),true,(32349/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[7, 23, 188, 190, 196, 186, 185],⟨areaIndex (3,4,7),true,(13599/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[158, 182, 184, 186, 214, 213, 12],⟨areaIndex (0,2,8),true,(225533/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[159, 183, 185, 187, 195, 32, 191],⟨areaIndex (2,8,9),true,(149021/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[191, 12],⟨areaIndex (2,4,5),true,(703823/1000000)⟩⟩, .regular ⟨.polynomial 0,[212, 5, 185],⟨areaIndex (0,4,5),true,(201973/500000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 207, 5],⟨areaIndex (1,2,3),true,(22103/62500)⟩⟩, .regular ⟨.polynomial 29,[208, 203, 8],⟨areaIndex (1,3,9),true,(321009/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[18, 195, 5, 197, 14],⟨areaIndex (0,2,7),true,(65953/500000)⟩⟩, .regular ⟨.polynomial 4,[4, 196, 33, 198, 15],⟨areaIndex (2,4,7),true,(133821/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 195, 212, 205, 139],⟨areaIndex (1,3,4),true,(252843/1000000)⟩⟩, .regular ⟨.polynomial 32,[205, 194, 203, 196, 20],⟨areaIndex (3,5,9),true,(17373/62500)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(17373/62500)⟩, ⟨areaIndex (1,3,4),true,(252843/1000000)⟩, ⟨areaIndex (2,4,7),true,(133821/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(65953/500000)⟩, ⟨areaIndex (1,3,9),true,(321009/1000000)⟩, ⟨areaIndex (1,2,3),true,(22103/62500)⟩,
   ⟨areaIndex (0,4,5),true,(201973/500000)⟩, ⟨areaIndex (2,4,5),true,(703823/1000000)⟩, ⟨areaIndex (2,8,9),true,(149021/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(225533/500000)⟩, ⟨areaIndex (3,4,7),true,(13599/100000)⟩, ⟨areaIndex (2,3,7),true,(32349/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 33,[223, 197, 6, 207, 172],⟨areaIndex (0,3,4),true,(51819/200000)⟩⟩, .regular ⟨.polynomial 7,[224, 193, 220, 8, 183],⟨areaIndex (2,4,8),true,(16049/100000)⟩⟩,
   .regular ⟨.polynomial 34,[24, 194, 8, 28, 174],⟨areaIndex (0,5,8),true,(54821/250000)⟩⟩, .regular ⟨.polynomial 42,[210, 0, 200, 12, 209, 222, 175],⟨areaIndex (0,3,8),true,(3081/12500)⟩⟩,
   .regular ⟨.polynomial 13,[205, 23, 203, 218, 30, 217, 184],⟨areaIndex (5,7,8),true,(38009/200000)⟩⟩, .regular ⟨.polynomial 15,[233, 7, 218, 228, 133, 212, 184],⟨areaIndex (0,3,7),true,(24727/200000)⟩⟩,
   .regular ⟨.polynomial 35,[7, 207, 16, 29, 219, 13, 147],⟨areaIndex (1,4,7),true,(94981/500000)⟩⟩, .regular ⟨.polynomial 40,[220, 33, 24, 30, 26, 208, 148],⟨areaIndex (1,7,8),true,(149729/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[215, 198, 205, 206, 15, 21, 149],⟨areaIndex (4,7,9),true,(46393/250000)⟩⟩, .regular ⟨.polynomial 16,[3, 227, 22],⟨areaIndex (0,3,9),true,(87911/250000)⟩⟩,
   .regular ⟨.polynomial 17,[229, 7, 202],⟨areaIndex (0,4,5),true,(101321/250000)⟩⟩, .regular ⟨.polynomial 37,[26, 4, 13],⟨areaIndex (1,2,4),true,(91007/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(91007/200000)⟩, ⟨areaIndex (0,4,5),true,(101321/250000)⟩, ⟨areaIndex (0,3,9),true,(87911/250000)⟩,
   ⟨areaIndex (4,7,9),true,(46393/250000)⟩, ⟨areaIndex (1,7,8),true,(149729/1000000)⟩, ⟨areaIndex (1,4,7),true,(94981/500000)⟩,
   ⟨areaIndex (0,3,7),true,(24727/200000)⟩, ⟨areaIndex (5,7,8),true,(38009/200000)⟩, ⟨areaIndex (0,3,8),true,(3081/12500)⟩,
   ⟨areaIndex (0,5,8),true,(54821/250000)⟩, ⟨areaIndex (2,4,8),true,(16049/100000)⟩, ⟨areaIndex (0,3,4),true,(51819/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 20,[213, 211, 7],⟨areaIndex (2,5,8),true,(75209/200000)⟩⟩, .regular ⟨.polynomial 23,[18],⟨areaIndex (1,2,5),true,(22103/62500)⟩⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (0,2,5),true,(101321/250000)⟩⟩, .regular ⟨.polynomial 26,[22],⟨areaIndex (2,3,4),false,(296177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[203, 27, 10, 19, 235, 14, 212],⟨areaIndex (4,7,8),true,(103979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[199, 209, 14, 236, 245, 18, 231],⟨areaIndex (1,3,8),true,(50039/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[200, 210, 15, 237, 3, 190],⟨areaIndex (2,5,8),false,(120023/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[201, 211, 16, 238, 9, 214, 19],⟨areaIndex (3,8,9),true,(14757/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[201, 11, 238, 34, 249, 8, 236],⟨areaIndex (1,2,7),true,(131391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[201, 32, 234, 0, 248, 244, 20],⟨areaIndex (0,4,7),true,(253959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[202, 33, 235, 1, 144, 31, 18],⟨areaIndex (0,7,8),true,(102357/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[152, 222, 15, 2, 27, 227, 3],⟨areaIndex (3,7,9),true,(13507/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(13507/100000)⟩, ⟨areaIndex (0,7,8),true,(102357/500000)⟩, ⟨areaIndex (0,4,7),true,(253959/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(131391/1000000)⟩, ⟨areaIndex (3,8,9),true,(14757/100000)⟩, ⟨areaIndex (2,5,8),false,(120023/200000)⟩,
   ⟨areaIndex (1,3,8),true,(50039/200000)⟩, ⟨areaIndex (4,7,8),true,(103979/1000000)⟩, ⟨areaIndex (2,3,4),false,(296177/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(101321/250000)⟩, ⟨areaIndex (1,2,5),true,(22103/62500)⟩, ⟨areaIndex (2,5,8),true,(75209/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[196, 216, 11, 22, 9, 13],⟨areaIndex (0,5,8),true,(110257/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[6, 20, 224, 226, 231, 159],⟨areaIndex (2,3,7),true,(129513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[7, 21, 225, 227, 233, 223, 222],⟨areaIndex (3,4,7),true,(17007/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[195, 219, 221, 223, 251, 250, 12],⟨areaIndex (0,2,8),true,(28337/62500)⟩⟩,
   .regular ⟨.polynomial 27,[227, 11],⟨areaIndex (2,4,5),true,(703829/1000000)⟩⟩, .regular ⟨.polynomial 0,[248, 4, 221],⟨areaIndex (0,4,5),true,(203257/500000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 243, 4],⟨areaIndex (1,2,3),true,(22119/62500)⟩⟩, .regular ⟨.polynomial 39,[16, 230, 3, 232, 12],⟨areaIndex (0,2,7),true,(133069/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[239, 232, 236, 3, 173],⟨areaIndex (2,4,9),true,(144163/1000000)⟩⟩, .regular ⟨.polynomial 4,[4, 232, 31, 234, 14],⟨areaIndex (2,4,7),true,(133943/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 231, 248, 241, 175],⟨areaIndex (1,3,4),true,(126471/500000)⟩⟩, .regular ⟨.polynomial 32,[241, 230, 239, 232, 19],⟨areaIndex (3,5,9),true,(277983/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(277983/1000000)⟩, ⟨areaIndex (1,3,4),true,(126471/500000)⟩, ⟨areaIndex (2,4,7),true,(133943/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(144163/1000000)⟩, ⟨areaIndex (0,2,7),true,(133069/1000000)⟩, ⟨areaIndex (1,2,3),true,(22119/62500)⟩,
   ⟨areaIndex (0,4,5),true,(203257/500000)⟩, ⟨areaIndex (2,4,5),true,(703829/1000000)⟩, ⟨areaIndex (0,2,8),true,(28337/62500)⟩,
   ⟨areaIndex (3,4,7),true,(17007/125000)⟩, ⟨areaIndex (2,3,7),true,(129513/1000000)⟩, ⟨areaIndex (0,5,8),true,(110257/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 33,[259, 233, 6, 243, 208],⟨areaIndex (0,3,4),true,(129753/500000)⟩⟩, .regular ⟨.polynomial 7,[260, 229, 256, 8, 219],⟨areaIndex (2,4,8),true,(160491/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[23, 230, 8, 25, 210],⟨areaIndex (0,5,8),true,(4421/20000)⟩⟩, .regular ⟨.polynomial 42,[246, 0, 236, 11, 245, 258, 211],⟨areaIndex (0,3,8),true,(61879/250000)⟩⟩,
   .regular ⟨.polynomial 13,[241, 22, 239, 254, 27, 253, 220],⟨areaIndex (5,7,8),true,(23773/125000)⟩⟩, .regular ⟨.polynomial 15,[269, 7, 254, 264, 169, 248, 220],⟨areaIndex (0,3,7),true,(7729/62500)⟩⟩,
   .regular ⟨.polynomial 35,[7, 243, 15, 28, 255, 13, 183],⟨areaIndex (1,4,7),true,(95073/500000)⟩⟩, .regular ⟨.polynomial 36,[250, 233, 240, 241, 14, 19, 184],⟨areaIndex (4,7,9),true,(185633/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 262, 20],⟨areaIndex (0,3,9),true,(175867/500000)⟩⟩, .regular ⟨.polynomial 17,[264, 6, 237],⟨areaIndex (0,4,5),true,(8141/20000)⟩⟩,
   .regular ⟨.polynomial 37,[25, 3, 12],⟨areaIndex (1,2,4),true,(11387/25000)⟩⟩, .regular ⟨.polynomial 20,[248, 246, 6],⟨areaIndex (2,5,8),true,(47023/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(47023/125000)⟩, ⟨areaIndex (1,2,4),true,(11387/25000)⟩, ⟨areaIndex (0,4,5),true,(8141/20000)⟩,
   ⟨areaIndex (0,3,9),true,(175867/500000)⟩, ⟨areaIndex (4,7,9),true,(185633/1000000)⟩, ⟨areaIndex (1,4,7),true,(95073/500000)⟩,
   ⟨areaIndex (0,3,7),true,(7729/62500)⟩, ⟨areaIndex (5,7,8),true,(23773/125000)⟩, ⟨areaIndex (0,3,8),true,(61879/250000)⟩,
   ⟨areaIndex (0,5,8),true,(4421/20000)⟩, ⟨areaIndex (2,4,8),true,(160491/1000000)⟩, ⟨areaIndex (0,3,4),true,(129753/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 23,[17],⟨areaIndex (1,2,5),true,(22119/62500)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (0,2,5),true,(8141/20000)⟩⟩,
   .regular ⟨.polynomial 26,[21],⟨areaIndex (2,3,4),false,(296171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[238, 25, 9, 19, 270, 13, 247],⟨areaIndex (4,7,8),true,(51991/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[189, 251, 29, 20, 7, 256, 32],⟨areaIndex (3,7,9),true,(3379/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[235, 245, 14, 272, 281, 18, 267],⟨areaIndex (1,3,8),true,(31301/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[236, 246, 15, 273, 4, 226],⟨areaIndex (2,5,8),false,(299949/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[237, 247, 16, 274, 10, 250, 19],⟨areaIndex (3,8,9),true,(73791/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[237, 12, 274, 34, 285, 9, 272],⟨areaIndex (1,2,7),true,(65719/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[237, 31, 270, 0, 284, 280, 20],⟨areaIndex (0,4,7),true,(31757/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[238, 32, 271, 1, 180, 30, 18],⟨areaIndex (0,7,8),true,(51327/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[231, 251, 11, 21, 9, 13],⟨areaIndex (0,5,8),true,(11077/50000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(11077/50000)⟩, ⟨areaIndex (0,7,8),true,(51327/250000)⟩, ⟨areaIndex (0,4,7),true,(31757/125000)⟩,
   ⟨areaIndex (1,2,7),true,(65719/500000)⟩, ⟨areaIndex (3,8,9),true,(73791/500000)⟩, ⟨areaIndex (2,5,8),false,(299949/500000)⟩,
   ⟨areaIndex (1,3,8),true,(31301/125000)⟩, ⟨areaIndex (3,7,9),true,(3379/25000)⟩, ⟨areaIndex (4,7,8),true,(51991/500000)⟩,
   ⟨areaIndex (2,3,4),false,(296171/1000000)⟩, ⟨areaIndex (0,2,5),true,(8141/20000)⟩, ⟨areaIndex (1,2,5),true,(22119/62500)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[5, 19, 259, 261, 266, 194],⟨areaIndex (2,3,7),true,(3239/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 20, 260, 262, 32, 23],⟨areaIndex (2,4,7),true,(16749/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[7, 21, 261, 263, 269, 259, 258],⟨areaIndex (3,4,7),true,(68041/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[231, 255, 257, 259, 287, 286, 13],⟨areaIndex (0,2,8),true,(454323/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[263, 12],⟨areaIndex (2,4,5),true,(87979/125000)⟩⟩, .regular ⟨.polynomial 0,[284, 5, 257],⟨areaIndex (0,4,5),true,(20377/50000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 279, 5],⟨areaIndex (1,2,3),true,(176999/500000)⟩⟩, .regular ⟨.polynomial 39,[17, 266, 3, 268, 12],⟨areaIndex (0,2,7),true,(26707/200000)⟩⟩,
   .regular ⟨.polynomial 31,[1, 265, 282, 275, 209],⟨areaIndex (1,3,4),true,(252979/1000000)⟩⟩, .regular ⟨.polynomial 32,[275, 264, 273, 266, 18],⟨areaIndex (3,5,9),true,(69497/250000)⟩⟩,
   .regular ⟨.polynomial 33,[293, 267, 4, 277, 242],⟨areaIndex (0,3,4),true,(25967/100000)⟩⟩, .regular ⟨.polynomial 34,[21, 263, 5, 23, 243],⟨areaIndex (0,5,8),true,(110877/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(110877/500000)⟩, ⟨areaIndex (0,3,4),true,(25967/100000)⟩, ⟨areaIndex (3,5,9),true,(69497/250000)⟩,
   ⟨areaIndex (1,3,4),true,(252979/1000000)⟩, ⟨areaIndex (0,2,7),true,(26707/200000)⟩, ⟨areaIndex (1,2,3),true,(176999/500000)⟩,
   ⟨areaIndex (0,4,5),true,(20377/50000)⟩, ⟨areaIndex (2,4,5),true,(87979/125000)⟩, ⟨areaIndex (0,2,8),true,(454323/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(68041/500000)⟩, ⟨areaIndex (2,4,7),true,(16749/125000)⟩, ⟨areaIndex (2,3,7),true,(3239/25000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 42,[279, 0, 269, 8, 278, 291, 244],⟨areaIndex (0,3,8),true,(24793/100000)⟩⟩, .regular ⟨.polynomial 13,[274, 19, 272, 287, 25, 286, 253],⟨areaIndex (5,7,8),true,(190239/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[302, 12, 287, 297, 202, 281, 253],⟨areaIndex (0,3,7),true,(4947/40000)⟩⟩, .regular ⟨.polynomial 35,[6, 276, 12, 26, 288, 10, 216],⟨areaIndex (1,4,7),true,(47553/250000)⟩⟩,
   .regular ⟨.polynomial 36,[283, 266, 273, 274, 11, 23, 217],⟨areaIndex (4,7,9),true,(185721/1000000)⟩⟩, .regular ⟨.polynomial 16,[2, 295, 24],⟨areaIndex (0,3,9),true,(70367/200000)⟩⟩,
   .regular ⟨.polynomial 17,[297, 6, 270],⟨areaIndex (0,4,5),true,(203877/500000)⟩⟩, .regular ⟨.polynomial 37,[22, 3, 17],⟨areaIndex (1,2,4),true,(227821/500000)⟩⟩,
   .regular ⟨.polynomial 20,[281, 279, 6],⟨areaIndex (2,5,8),true,(376239/1000000)⟩⟩, .regular ⟨.polynomial 23,[14],⟨areaIndex (1,2,5),true,(176999/500000)⟩⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (0,2,5),true,(203877/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[270, 22, 8, 15, 302, 45, 279],⟨areaIndex (4,7,8),true,(103983/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(103983/1000000)⟩, ⟨areaIndex (0,2,5),true,(203877/500000)⟩, ⟨areaIndex (1,2,5),true,(176999/500000)⟩,
   ⟨areaIndex (2,5,8),true,(376239/1000000)⟩, ⟨areaIndex (1,2,4),true,(227821/500000)⟩, ⟨areaIndex (0,4,5),true,(203877/500000)⟩,
   ⟨areaIndex (0,3,9),true,(70367/200000)⟩, ⟨areaIndex (4,7,9),true,(185721/1000000)⟩, ⟨areaIndex (1,4,7),true,(47553/250000)⟩,
   ⟨areaIndex (0,3,7),true,(4947/40000)⟩, ⟨areaIndex (5,7,8),true,(190239/1000000)⟩, ⟨areaIndex (0,3,8),true,(24793/100000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[221, 283, 25, 16, 6, 288, 28],⟨areaIndex (3,7,9),true,(135209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[267, 277, 13, 304, 313, 16, 299],⟨areaIndex (1,3,8),true,(62623/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[268, 278, 14, 305, 3, 258],⟨areaIndex (2,5,8),false,(149953/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[269, 279, 15, 306, 9, 282, 17],⟨areaIndex (3,8,9),true,(29519/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[269, 11, 306, 30, 317, 8, 304],⟨areaIndex (1,2,7),true,(2054/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[269, 28, 302, 0, 316, 312, 18],⟨areaIndex (0,4,7),true,(127047/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[270, 29, 303, 1, 212, 26, 17],⟨areaIndex (0,7,8),true,(102773/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[263, 283, 10, 53, 8, 12],⟨areaIndex (0,5,8),true,(4439/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[5, 18, 291, 293, 298, 226],⟨areaIndex (2,3,7),true,(64789/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 19, 292, 294, 28, 55],⟨areaIndex (2,4,7),true,(33503/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[7, 20, 293, 295, 301, 291, 290],⟨areaIndex (3,4,7),true,(34023/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[263, 287, 289, 291, 319, 318, 12],⟨areaIndex (0,2,8),true,(90939/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(90939/200000)⟩, ⟨areaIndex (3,4,7),true,(34023/250000)⟩, ⟨areaIndex (2,4,7),true,(33503/250000)⟩,
   ⟨areaIndex (2,3,7),true,(64789/500000)⟩, ⟨areaIndex (0,5,8),true,(4439/20000)⟩, ⟨areaIndex (0,7,8),true,(102773/500000)⟩,
   ⟨areaIndex (0,4,7),true,(127047/500000)⟩, ⟨areaIndex (1,2,7),true,(2054/15625)⟩, ⟨areaIndex (3,8,9),true,(29519/200000)⟩,
   ⟨areaIndex (2,5,8),false,(149953/250000)⟩, ⟨areaIndex (1,3,8),true,(62623/250000)⟩, ⟨areaIndex (3,7,9),true,(135209/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 27,[295, 12],⟨areaIndex (2,4,5),true,(703833/1000000)⟩⟩, .regular ⟨.polynomial 0,[316, 5, 289],⟨areaIndex (0,4,5),true,(8159/20000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 311, 5],⟨areaIndex (1,2,3),true,(177017/500000)⟩⟩, .regular ⟨.polynomial 39,[16, 298, 3, 300, 12],⟨areaIndex (0,2,7),true,(133721/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[1, 297, 314, 307, 241],⟨areaIndex (1,3,4),true,(252993/1000000)⟩⟩, .regular ⟨.polynomial 33,[324, 298, 3, 308, 273],⟨areaIndex (0,3,4),true,(32467/125000)⟩⟩,
   .regular ⟨.polynomial 7,[325, 294, 321, 5, 284],⟨areaIndex (2,4,8),true,(40123/250000)⟩⟩, .regular ⟨.polynomial 34,[20, 295, 5, 22, 275],⟨areaIndex (0,5,8),true,(44407/200000)⟩⟩,
   .regular ⟨.polynomial 13,[305, 18, 303, 318, 23, 317, 284],⟨areaIndex (5,7,8),true,(9513/50000)⟩⟩, .regular ⟨.polynomial 15,[333, 11, 318, 328, 233, 312, 284],⟨areaIndex (0,3,7),true,(123679/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 307, 11, 24, 319, 9, 247],⟨areaIndex (1,4,7),true,(190237/1000000)⟩⟩, .regular ⟨.polynomial 36,[314, 297, 304, 305, 10, 22, 248],⟨areaIndex (4,7,9),true,(185769/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(185769/1000000)⟩, ⟨areaIndex (1,4,7),true,(190237/1000000)⟩, ⟨areaIndex (0,3,7),true,(123679/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(9513/50000)⟩, ⟨areaIndex (0,5,8),true,(44407/200000)⟩, ⟨areaIndex (2,4,8),true,(40123/250000)⟩,
   ⟨areaIndex (0,3,4),true,(32467/125000)⟩, ⟨areaIndex (1,3,4),true,(252993/1000000)⟩, ⟨areaIndex (0,2,7),true,(133721/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(177017/500000)⟩, ⟨areaIndex (0,4,5),true,(8159/20000)⟩, ⟨areaIndex (2,4,5),true,(703833/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 16,[2, 326, 23],⟨areaIndex (0,3,9),true,(21993/62500)⟩⟩, .regular ⟨.polynomial 17,[328, 5, 301],⟨areaIndex (0,4,5),true,(81607/200000)⟩⟩,
   .regular ⟨.polynomial 37,[21, 3, 16],⟨areaIndex (1,2,4),true,(91141/200000)⟩⟩, .regular ⟨.polynomial 20,[312, 310, 6],⟨areaIndex (2,5,8),true,(18813/50000)⟩⟩,
   .regular ⟨.polynomial 23,[13],⟨areaIndex (1,2,5),true,(177017/500000)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (0,2,5),true,(81607/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[301, 21, 8, 14, 333, 11, 310],⟨areaIndex (4,7,8),true,(6499/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[252, 314, 24, 15, 6, 319, 27],⟨areaIndex (3,7,9),true,(135231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[298, 308, 12, 335, 344, 15, 330],⟨areaIndex (1,3,8),true,(10021/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[299, 309, 13, 336, 3, 289],⟨areaIndex (2,5,8),false,(599777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[299, 10, 336, 28, 347, 7, 334],⟨areaIndex (1,2,7),true,(65731/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[299, 26, 332, 0, 346, 342, 17],⟨areaIndex (0,4,7),true,(25411/100000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(25411/100000)⟩, ⟨areaIndex (1,2,7),true,(65731/500000)⟩, ⟨areaIndex (2,5,8),false,(599777/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(10021/40000)⟩, ⟨areaIndex (3,7,9),true,(135231/1000000)⟩, ⟨areaIndex (4,7,8),true,(6499/62500)⟩,
   ⟨areaIndex (0,2,5),true,(81607/200000)⟩, ⟨areaIndex (1,2,5),true,(177017/500000)⟩, ⟨areaIndex (2,5,8),true,(18813/50000)⟩,
   ⟨areaIndex (1,2,4),true,(91141/200000)⟩, ⟨areaIndex (0,4,5),true,(81607/200000)⟩, ⟨areaIndex (0,3,9),true,(21993/62500)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[292, 312, 8, 17, 6, 10],⟨areaIndex (0,5,8),true,(6941/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[3, 16, 320, 322, 327, 255],⟨areaIndex (2,3,7),true,(64793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[4, 17, 321, 323, 25, 19],⟨areaIndex (2,4,7),true,(6701/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[5, 18, 322, 324, 330, 320, 319],⟨areaIndex (3,4,7),true,(4253/31250)⟩⟩,
   .regular ⟨.polynomial 27,[323, 9],⟨areaIndex (2,4,5),true,(351917/500000)⟩⟩, .regular ⟨.polynomial 0,[344, 4, 317],⟨areaIndex (0,4,5),true,(25507/62500)⟩⟩,
   .regular ⟨.polynomial 28,[7, 339, 4],⟨areaIndex (1,2,3),true,(5532/15625)⟩⟩, .regular ⟨.polynomial 31,[0, 324, 341, 334, 268],⟨areaIndex (1,3,4),true,(126499/500000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 320, 2, 16, 300],⟨areaIndex (0,5,8),true,(111073/500000)⟩⟩, .regular ⟨.polynomial 13,[330, 12, 328, 343, 17, 342, 309],⟨areaIndex (5,7,8),true,(47567/250000)⟩⟩,
   .regular ⟨.polynomial 35,[2, 331, 6, 17, 343, 5, 271],⟨areaIndex (1,4,7),true,(95123/500000)⟩⟩, .regular ⟨.polynomial 36,[338, 321, 328, 329, 6, 15, 272],⟨areaIndex (4,7,9),true,(185791/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(185791/1000000)⟩, ⟨areaIndex (1,4,7),true,(95123/500000)⟩, ⟨areaIndex (5,7,8),true,(47567/250000)⟩,
   ⟨areaIndex (0,5,8),true,(111073/500000)⟩, ⟨areaIndex (1,3,4),true,(126499/500000)⟩, ⟨areaIndex (1,2,3),true,(5532/15625)⟩,
   ⟨areaIndex (0,4,5),true,(25507/62500)⟩, ⟨areaIndex (2,4,5),true,(351917/500000)⟩, ⟨areaIndex (3,4,7),true,(4253/31250)⟩,
   ⟨areaIndex (2,4,7),true,(6701/50000)⟩, ⟨areaIndex (2,3,7),true,(64793/500000)⟩, ⟨areaIndex (0,5,8),true,(6941/31250)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 17,[351, 3, 324],⟨areaIndex (0,4,5),true,(204073/500000)⟩⟩, .regular ⟨.polynomial 37,[14, 2, 10],⟨areaIndex (1,2,4),true,(28483/62500)⟩⟩,
   .regular ⟨.polynomial 20,[335, 333, 4],⟨areaIndex (2,5,8),true,(94067/250000)⟩⟩, .regular ⟨.polynomial 23,[8],⟨areaIndex (1,2,5),true,(5532/15625)⟩⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (0,2,5),true,(204073/500000)⟩⟩, .regular ⟨.polynomial 26,[12],⟨areaIndex (2,3,4),false,(148083/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[320, 330, 9, 357, 366, 10, 352],⟨areaIndex (1,3,8),true,(125269/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[321, 331, 10, 358, 2, 311],⟨areaIndex (2,5,8),false,(599763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[321, 8, 358, 20, 369, 6, 356],⟨areaIndex (1,2,7),true,(26293/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[313, 333, 6, 38, 4, 8],⟨areaIndex (0,5,8),true,(222177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[2, 12, 341, 343, 348, 276],⟨areaIndex (2,3,7),true,(129589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[3, 13, 342, 344, 18, 40],⟨areaIndex (2,4,7),true,(134023/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(134023/1000000)⟩, ⟨areaIndex (2,3,7),true,(129589/1000000)⟩, ⟨areaIndex (0,5,8),true,(222177/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(26293/200000)⟩, ⟨areaIndex (2,5,8),false,(599763/1000000)⟩, ⟨areaIndex (1,3,8),true,(125269/500000)⟩,
   ⟨areaIndex (2,3,4),false,(148083/500000)⟩, ⟨areaIndex (0,2,5),true,(204073/500000)⟩, ⟨areaIndex (1,2,5),true,(5532/15625)⟩,
   ⟨areaIndex (2,5,8),true,(94067/250000)⟩, ⟨areaIndex (1,2,4),true,(28483/62500)⟩, ⟨areaIndex (0,4,5),true,(204073/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[4, 14, 343, 345, 351, 341, 340],⟨areaIndex (3,4,7),true,(68049/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[313, 337, 339, 341, 369, 368, 8],⟨areaIndex (0,2,8),true,(227451/500000)⟩⟩,
   .regular ⟨.polynomial 0,[365, 4, 338],⟨areaIndex (0,4,5),true,(408177/1000000)⟩⟩, .regular ⟨.polynomial 28,[6, 360, 4],⟨areaIndex (1,2,3),true,(177027/500000)⟩⟩,
   .regular ⟨.polynomial 31,[0, 345, 362, 355, 289],⟨areaIndex (1,3,4),true,(253001/1000000)⟩⟩, .regular ⟨.polynomial 8,[12, 346, 2, 355, 321],⟨areaIndex (0,3,5),true,(13099/31250)⟩⟩,
   .regular ⟨.polynomial 34,[13, 342, 3, 15, 322],⟨areaIndex (0,5,8),true,(22219/100000)⟩⟩, .regular ⟨.polynomial 42,[358, 0, 348, 5, 357, 370, 323],⟨areaIndex (0,3,8),true,(248187/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[353, 13, 351, 366, 17, 365, 332],⟨areaIndex (5,7,8),true,(2973/15625)⟩⟩, .regular ⟨.polynomial 35,[4, 354, 8, 17, 366, 28, 294],⟨areaIndex (1,4,7),true,(761/4000)⟩⟩,
   .regular ⟨.polynomial 17,[373, 3, 346],⟨areaIndex (0,4,5),true,(40819/100000)⟩⟩, .regular ⟨.polynomial 20,[356, 354, 2],⟨areaIndex (2,5,8),true,(23517/62500)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(23517/62500)⟩, ⟨areaIndex (0,4,5),true,(40819/100000)⟩, ⟨areaIndex (1,4,7),true,(761/4000)⟩,
   ⟨areaIndex (5,7,8),true,(2973/15625)⟩, ⟨areaIndex (0,3,8),true,(248187/1000000)⟩, ⟨areaIndex (0,5,8),true,(22219/100000)⟩,
   ⟨areaIndex (0,3,5),true,(13099/31250)⟩, ⟨areaIndex (1,3,4),true,(253001/1000000)⟩, ⟨areaIndex (1,2,3),true,(177027/500000)⟩,
   ⟨areaIndex (0,4,5),true,(408177/1000000)⟩, ⟨areaIndex (0,2,8),true,(227451/500000)⟩, ⟨areaIndex (3,4,7),true,(68049/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 21,[348, 41, 3],⟨areaIndex (4,5,7),true,(48407/125000)⟩⟩, .regular ⟨.polynomial 23,[9],⟨areaIndex (1,2,5),true,(177027/500000)⟩⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (0,2,5),true,(40819/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[341, 351, 8, 378, 387, 10, 373],⟨areaIndex (1,3,8),true,(15659/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[342, 352, 9, 379, 1, 332],⟨areaIndex (2,5,8),false,(299879/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, true⟩,[333, 4, 362, 17, 23, 302],⟨areaIndex (2,3,7),false,(4391/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[334, 5, 363, 18, 334],⟨areaIndex (2,4,7),false,(381803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[335, 6, 364, 19, 25, 331],⟨areaIndex (3,4,7),false,(38427/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[336, 356, 8, 61, 5, 9],⟨areaIndex (0,5,8),true,(222203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[337, 357, 9, 62, 337],⟨areaIndex (2,4,8),false,(392787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[338, 358, 10, 63, 337, 335],⟨areaIndex (2,8,9),false,(476007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,8, false⟩,[6, 14, 366, 368, 304, 2],⟨areaIndex (0,7,8),false,(239051/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,7,8),false,(239051/500000)⟩, ⟨areaIndex (2,8,9),false,(476007/1000000)⟩, ⟨areaIndex (2,4,8),false,(392787/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(222203/1000000)⟩, ⟨areaIndex (3,4,7),false,(38427/125000)⟩, ⟨areaIndex (2,4,7),false,(381803/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(4391/12500)⟩, ⟨areaIndex (2,5,8),false,(299879/500000)⟩, ⟨areaIndex (1,3,8),true,(15659/62500)⟩,
   ⟨areaIndex (0,2,5),true,(40819/100000)⟩, ⟨areaIndex (1,2,5),true,(177027/500000)⟩, ⟨areaIndex (4,5,7),true,(48407/125000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[7, 15, 367, 369, 374, 302],⟨areaIndex (2,3,7),true,(12959/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[8, 16, 368, 370, 376, 366, 365],⟨areaIndex (3,4,7),true,(136099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[9, 17, 369, 371, 342, 335],⟨areaIndex (4,5,7),false,(626921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,5,8, false⟩,[10, 18, 370, 372, 10],⟨areaIndex (5,7,8),false,(206879/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[340, 364, 366, 368, 396, 395, 13],⟨areaIndex (0,2,8),true,(18197/40000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(18197/40000)⟩, ⟨areaIndex (5,7,8),false,(206879/500000)⟩, ⟨areaIndex (4,5,7),false,(626921/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(136099/1000000)⟩, ⟨areaIndex (2,3,7),true,(12959/100000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(83451295627/500000000000)⟩, ⟨areaIndex (0,1,4),false,(302886870539/500000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(2587/25000)⟩, ⟨areaIndex (0,1,7),false,(181130855211/500000000000)⟩,
   ⟨areaIndex (0,2,4),true,(600843/1000000)⟩, ⟨areaIndex (0,2,4),false,(862059/1000000)⟩, ⟨areaIndex (0,2,5),false,(756017984469/1000000000000)⟩,
   ⟨areaIndex (0,2,8),true,(18197/40000)⟩, ⟨areaIndex (0,2,8),false,(742971/1000000)⟩, ⟨areaIndex (0,3,5),true,(13099/31250)⟩,
   ⟨areaIndex (0,3,5),false,(876991/1000000)⟩, ⟨areaIndex (0,3,8),true,(248187/1000000)⟩, ⟨areaIndex (0,4,5),true,(40819/100000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),false,(285009/500000)⟩, ⟨areaIndex (0,7,8),false,(239051/500000)⟩,
   ⟨areaIndex (1,2,3),true,(177027/500000)⟩, ⟨areaIndex (1,2,3),false,(301353015277/500000000000)⟩, ⟨areaIndex (1,2,5),true,(177027/500000)⟩,
   ⟨areaIndex (1,2,5),false,(378011/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(253001/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(606293/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(15659/62500)⟩,
   ⟨areaIndex (1,3,9),false,(301354033337/500000000000)⟩, ⟨areaIndex (1,4,7),true,(761/4000)⟩, ⟨areaIndex (2,3,4),true,(137941/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(148083/500000)⟩, ⟨areaIndex (2,3,5),true,(606293/1000000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (2,3,7),true,(12959/100000)⟩, ⟨areaIndex (2,3,7),false,(4391/12500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(351917/500000)⟩, ⟨areaIndex (2,4,5),false,(862059/1000000)⟩, ⟨areaIndex (2,4,7),false,(381803/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(40123/250000)⟩, ⟨areaIndex (2,4,8),false,(392787/1000000)⟩, ⟨areaIndex (2,4,9),true,(144163/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(23517/62500)⟩, ⟨areaIndex (2,5,8),false,(299879/500000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,9),false,(165582159343/250000000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(149021/1000000)⟩, ⟨areaIndex (2,8,9),false,(476007/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(136099/1000000)⟩, ⟨areaIndex (3,4,7),false,(38427/125000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),false,(207707/1000000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),false,(626921/1000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(6499/62500)⟩, ⟨areaIndex (5,7,8),true,(2973/15625)⟩, ⟨areaIndex (5,7,8),false,(206879/500000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state28.contains) = true := by decide +kernel
  intro e he
  exact hb29 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppmmmpStage1
