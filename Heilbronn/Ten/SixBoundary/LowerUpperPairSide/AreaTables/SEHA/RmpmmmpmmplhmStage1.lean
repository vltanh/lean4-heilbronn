module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmpLHm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmplhmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((95517/250000),(588427/1000000)), ((150501/1000000),(352913/1000000)), ((169577/250000),(11009/12500)), ((638027/1000000),(907/1000)), ((40017/250000),(78551/200000)), ((417549/500000),(1)), ((13853/62500),(32827/62500)), ((31839/250000),(66949/200000)), ((373161/500000),(34559/40000)), ((331919/1000000),(163073/250000)), ((248653/1000000),(12559/25000)), ((33663/62500),(48049/62500)), ((834137/1000000),(1)), ((31839/250000),(222727/500000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) true, Bracket.fact (0,2,6) false, Bracket.fact (1,3,6) true,
   Bracket.fact (0,4,6) false, Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (0,3,6) false,
   Bracket.fact (0,6,7) true, Bracket.fact (0,6,8) true, Bracket.fact (1,5,6) false,
   Bracket.fact (2,4,6) true, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (3,5,6) true, Bracket.fact (3,6,8) false, Bracket.fact (4,6,7) true,
   Bracket.fact (4,6,9) true, Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true,
   Bracket.fact (5,6,9) true, Bracket.fact (6,7,8) true, Bracket.fact (6,7,9) false,
   Bracket.fact (6,8,9) false, Bracket.fact (0,6,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (5,7,9) false, Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(146445795117/250000000000)⟩, ⟨areaIndex (3,5,9),false,(795069259/1000000000)⟩, ⟨areaIndex (3,4,9),false,(83784150401/125000000000)⟩,
   ⟨areaIndex (2,5,9),false,(77980876479/125000000000)⟩, ⟨areaIndex (2,4,5),false,(47322140443/100000000000)⟩, ⟨areaIndex (2,3,9),false,(15675327353/62500000000)⟩,
   ⟨areaIndex (2,3,5),false,(234229339/250000000)⟩, ⟨areaIndex (2,3,4),false,(1237087/1562500)⟩, ⟨areaIndex (1,5,9),false,(458270136227/500000000000)⟩,
   ⟨areaIndex (1,4,9),false,(212070146287/250000000000)⟩, ⟨areaIndex (1,4,7),false,(710298530927/1000000000000)⟩, ⟨areaIndex (1,3,5),false,(986003407/1000000000)⟩,
   ⟨areaIndex (1,3,4),false,(843394995691/1000000000000)⟩, ⟨areaIndex (1,2,5),false,(730219/1000000)⟩, ⟨areaIndex (1,2,4),false,(730219/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(662308633/1000000000)⟩, ⟨areaIndex (0,5,9),false,(154483/250000)⟩, ⟨areaIndex (0,5,7),false,(5338777997/10000000000)⟩,
   ⟨areaIndex (0,3,9),false,(194911/250000)⟩, ⟨areaIndex (0,3,5),false,(154483/250000)⟩, ⟨areaIndex (0,3,4),false,(144240288697/250000000000)⟩,
   ⟨areaIndex (0,2,3),false,(10862507657/12500000000)⟩, ⟨areaIndex (0,1,7),false,(53092500607/100000000000)⟩, ⟨areaIndex (0,1,3),false,(700855553149/1000000000000)⟩,
   ⟨areaIndex (0,1,2),false,(429680575513/1000000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(71381364833/250000000000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(86122969011/200000000000)⟩, ⟨areaIndex (1,6,9),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,7),true,(347/500)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(79245191283/500000000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,6),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(765549082177/1000000000000)⟩,
   ⟨areaIndex (1,3,4),true,(305475153/500000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(2190754377/12500000000)⟩,
   ⟨areaIndex (1,2,7),true,(21600956601/200000000000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(57290372277/200000000000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(2333509947/6250000000)⟩, ⟨areaIndex (0,2,3),true,(138921759343/250000000000)⟩, ⟨areaIndex (0,1,8),true,(7410111309/62500000000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(420590085459/1000000000000)⟩,
   ⟨areaIndex (0,1,2),true,(279/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,8,9) true false
      [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12])] (146445795117/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (795069259/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (83784150401/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (77980876479/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (47322140443/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (15675327353/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (234229339/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (1237087/1562500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (458270136227/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (212070146287/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,7) false false
      [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1])] (710298530927/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (986003407/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (843394995691/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (730219/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (730219/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (662308633/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (154483/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (5338777997/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (194911/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (154483/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (144240288697/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (10862507657/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (53092500607/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (700855553149/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (429680575513/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (71381364833/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (86122969011/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (79245191283/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (765549082177/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (305475153/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,8) true true
      [((-1),[2, 11]), ((1),[1, 11])] (2190754377/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,7) true true
      [((-1),[2, 9]), ((1),[1, 9])] (21600956601/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (57290372277/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (2333509947/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (138921759343/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (7410111309/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (420590085459/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,3,5,6⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,3,5,6,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,1,2,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,1,3,4,7⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨7,1,3,5,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨7,1,4,5,9⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 3 1 2 4 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 3 1 5 8 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 3 2 5 7 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 0 3 2 5 8 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 0 6 1 2 5 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 0 6 1 2 5 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 0 8 1 3 5 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 1 5 0 2 3 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 1 5 0 3 8 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 2 3 1 5 7 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 2 6 0 1 5 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 2 6 1 5 7 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 3 4 1 5 8 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 5 7 0 1 3 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 5 8 1 3 4 9

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 7 9 0 2 3 4

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 7 9 2 3 4 5

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (0,1,6,7)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (0,1,6,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (0,3,4,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,3,5,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,3,7,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,5,7,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (1,2,3,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (1,2,4,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (1,3,7,9)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (2,3,6,7)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (2,5,7,8)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (2,5,8,9)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (3,4,7,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (3,5,7,9)

def clause46 : Clause := [(relation46.index facts false).getD []]

def terms47 : SignedPoly := [((1),[(0,1,2),(1,2,8)]), ((-1023/1000),[(0,1,2)]), ((1023/1000),[(0,1,8)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 8) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms48 : SignedPoly := [((1),[(3,4,9),(3,8,9)]), ((-1023/1000),[(3,4,9)]), ((1023/1000),[(3,4,8)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 5) (d := 8) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms49 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms50 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation52 : Relation := .fan (0,3,4) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (0,3,5) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (0,5,7) 8

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .fan (1,4,7) 8

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (2,3,6) 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (2,5,9) 8

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .fan (3,8,9) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨5,1,2,7,8⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 0 8 1 2 3 5

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 0 8 1 3 5 9

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 4 8 0 1 3 5

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 8 9 2 3 4 5

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .affine (0,4,8,9)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (0,5,8,9)

def clause65 : Clause := [(relation65.index facts true).getD []]

def terms66 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause66 : Clause := [(terms66.index facts).getD []]

theorem clause66_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause66).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms66 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms66,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms67 : SignedPoly := [((-1),[(2,5,9),(2,4,5)]), ((20164/15625),[(2,5,9)]), ((-20164/15625),[(2,4,9)])]

def clause67 : Clause := [(terms67.index facts).getD []]

theorem clause67_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause67).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms67 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 9)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms67,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation68 : Relation := .fan (0,4,7) 8

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .fan (2,5,7) 8

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨4,1,2,7,9⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 0 6 1 2 3 5

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 2 3 0 4 7 9

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 4 8 0 1 5 7

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 5 9 1 2 7 8

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (0,1,3,6)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (2,3,4,7)

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .affine (2,3,5,9)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (2,3,7,8)

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .fan (0,3,9) 7

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .fan (2,3,4) 7

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .fan (3,4,9) 7

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .six 2 8 0 1 3 5

def clause82 : Clause := [(relation82.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   clause47_holds S hs,
   clause48_holds S hs,
   clause49_holds S hs,
   clause50_holds S hs,
   clause51_holds S hs,
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   clause66_holds S hs,
   clause67_holds S hs,
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[63, 57, 45],⟨areaIndex (1,2,3),true,(73501/250000)⟩⟩, .regular ⟨.polynomial 0,[16, 58, 46],⟨areaIndex (1,2,7),false,(476309/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[64, 56, 43],⟨areaIndex (1,2,4),true,(18063/50000)⟩⟩, .regular ⟨.polynomial 1,[17, 57, 44],⟨areaIndex (1,2,8),false,(544219/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 49, 44],⟨areaIndex (3,5,7),false,(282459/500000)⟩⟩, .regular ⟨.polynomial 3,[86, 77, 84, 81, 28],⟨areaIndex (0,2,5),true,(92401/500000)⟩⟩,
   .regular ⟨.polynomial 4,[87, 58, 85, 69, 28],⟨areaIndex (1,2,5),true,(191807/500000)⟩⟩, .regular ⟨.polynomial 5,[67, 59, 64, 62, 18],⟨areaIndex (1,4,7),true,(444967/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 54, 82, 55, 29],⟨areaIndex (2,5,6),true,(133603/1000000)⟩⟩, .regular ⟨.polynomial 7,[55, 49, 54, 0, 15],⟨areaIndex (2,6,7),true,(96343/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[90, 55, 86, 67, 25],⟨areaIndex (0,3,7),true,(68543/500000)⟩⟩, .regular ⟨.polynomial 9,[71, 56, 68, 59, 26],⟨areaIndex (3,4,7),true,(73127/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(73127/500000)⟩, ⟨areaIndex (0,3,7),true,(68543/500000)⟩, ⟨areaIndex (2,6,7),true,(96343/1000000)⟩,
   ⟨areaIndex (2,5,6),true,(133603/1000000)⟩, ⟨areaIndex (1,4,7),true,(444967/1000000)⟩, ⟨areaIndex (1,2,5),true,(191807/500000)⟩,
   ⟨areaIndex (0,2,5),true,(92401/500000)⟩, ⟨areaIndex (3,5,7),false,(282459/500000)⟩, ⟨areaIndex (1,2,8),false,(544219/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(18063/50000)⟩, ⟨areaIndex (1,2,7),false,(476309/1000000)⟩, ⟨areaIndex (1,2,3),true,(73501/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[71, 57, 69, 59, 27],⟨areaIndex (3,5,7),true,(102473/500000)⟩⟩, .regular ⟨.polynomial 11,[6, 38, 64, 52, 16],⟨areaIndex (1,5,8),true,(32129/200000)⟩⟩,
   .regular ⟨.polynomial 12,[69, 1, 66, 49, 25],⟨areaIndex (4,5,7),true,(98401/1000000)⟩⟩, .regular ⟨.polynomial 13,[72, 55, 67, 60, 10],⟨areaIndex (1,2,7),true,(8009/50000)⟩⟩,
   .regular ⟨.polynomial 14,[73, 42, 68, 47, 11],⟨areaIndex (1,7,9),true,(3239/25000)⟩⟩, .regular ⟨.polynomial 15,[69, 45, 0, 2, 27],⟨areaIndex (5,7,9),true,(54407/500000)⟩⟩,
   .regular ⟨.polynomial 16,[15, 89, 59, 98, 72, 94, 38],⟨areaIndex (1,2,8),true,(53899/250000)⟩⟩, .regular ⟨.polynomial 17,[5, 89, 44, 99, 70, 90, 38],⟨areaIndex (1,8,9),true,(6007/25000)⟩⟩,
   .regular ⟨.polynomial 18,[60, 91, 47, 96, 59, 9, 39],⟨areaIndex (2,7,8),true,(146253/1000000)⟩⟩, .regular ⟨.polynomial 19,[60, 91, 46, 97, 59, 92, 40],⟨areaIndex (2,8,9),true,(41903/250000)⟩⟩,
   .regular ⟨.polynomial 20,[62, 100, 74, 96, 6, 89, 35],⟨areaIndex (0,6,7),true,(451/3125)⟩⟩, .regular ⟨.polynomial 21,[61, 101, 74, 97, 84, 90, 36],⟨areaIndex (0,6,9),true,(33941/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(33941/250000)⟩, ⟨areaIndex (0,6,7),true,(451/3125)⟩, ⟨areaIndex (2,8,9),true,(41903/250000)⟩,
   ⟨areaIndex (2,7,8),true,(146253/1000000)⟩, ⟨areaIndex (1,8,9),true,(6007/25000)⟩, ⟨areaIndex (1,2,8),true,(53899/250000)⟩,
   ⟨areaIndex (5,7,9),true,(54407/500000)⟩, ⟨areaIndex (1,7,9),true,(3239/25000)⟩, ⟨areaIndex (1,2,7),true,(8009/50000)⟩,
   ⟨areaIndex (4,5,7),true,(98401/1000000)⟩, ⟨areaIndex (1,5,8),true,(32129/200000)⟩, ⟨areaIndex (3,5,7),true,(102473/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[11, 101, 76, 95, 81, 89, 35],⟨areaIndex (0,7,8),true,(98873/1000000)⟩⟩, .regular ⟨.polynomial 23,[101, 11, 69, 104, 96, 18, 36],⟨areaIndex (0,2,8),true,(9603/62500)⟩⟩,
   .regular ⟨.polynomial 24,[97, 77, 56, 105, 96, 12, 37],⟨areaIndex (0,8,9),true,(137229/1000000)⟩⟩, .regular ⟨.polynomial 25,[79, 70, 9, 26, 78, 72, 33],⟨areaIndex (1,7,9),true,(2149/12500)⟩⟩,
   .regular ⟨.polynomial 26,[107, 18, 80, 102, 94, 92, 50],⟨areaIndex (2,5,6),true,(11707/62500)⟩⟩, .regular ⟨.polynomial 27,[81, 66, 11, 93, 1, 0, 37],⟨areaIndex (2,6,7),true,(23319/200000)⟩⟩,
   .regular ⟨.polynomial 28,[16, 64, 55, 90, 10, 65, 38],⟨areaIndex (3,4,8),true,(67637/500000)⟩⟩, .regular ⟨.polynomial 29,[111, 58, 102, 83, 108, 18, 48],⟨areaIndex (1,3,8),true,(29959/125000)⟩⟩,
   .regular ⟨.polynomial 30,[92, 57, 66, 18, 88, 61, 41],⟨areaIndex (3,5,8),true,(37601/250000)⟩⟩, .regular ⟨.polynomial 31,[109, 61, 106, 69, 108, 64, 40],⟨areaIndex (0,7,9),true,(17847/125000)⟩⟩,
   .regular ⟨.polynomial 32,[69, 70, 76, 65, 81, 62, 41],⟨areaIndex (5,7,9),true,(3913/31250)⟩⟩, .regular ⟨.polynomial 33,[113, 12, 85],⟨areaIndex (0,1,7),true,(4129/12500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(4129/12500)⟩, ⟨areaIndex (5,7,9),true,(3913/31250)⟩, ⟨areaIndex (0,7,9),true,(17847/125000)⟩,
   ⟨areaIndex (3,5,8),true,(37601/250000)⟩, ⟨areaIndex (1,3,8),true,(29959/125000)⟩, ⟨areaIndex (3,4,8),true,(67637/500000)⟩,
   ⟨areaIndex (2,6,7),true,(23319/200000)⟩, ⟨areaIndex (2,5,6),true,(11707/62500)⟩, ⟨areaIndex (1,7,9),true,(2149/12500)⟩,
   ⟨areaIndex (0,8,9),true,(137229/1000000)⟩, ⟨areaIndex (0,2,8),true,(9603/62500)⟩, ⟨areaIndex (0,7,8),true,(98873/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[114, 12, 85],⟨areaIndex (0,1,9),true,(80441/250000)⟩⟩, .regular ⟨.polynomial 35,[108, 105, 6],⟨areaIndex (0,3,4),true,(160637/500000)⟩⟩,
   .regular ⟨.polynomial 36,[109, 103, 5],⟨areaIndex (0,3,5),true,(84101/250000)⟩⟩, .regular ⟨.polynomial 37,[28, 5, 70],⟨areaIndex (0,3,9),true,(186431/500000)⟩⟩,
   .regular ⟨.polynomial 38,[105, 15, 67],⟨areaIndex (0,5,7),true,(284873/1000000)⟩⟩, .regular ⟨.polynomial 39,[25, 98, 86],⟨areaIndex (1,2,3),true,(17309/50000)⟩⟩,
   .regular ⟨.polynomial 40,[23, 96, 83],⟨areaIndex (1,2,4),true,(100399/250000)⟩⟩, .regular ⟨.polynomial 41,[100, 15, 74],⟨areaIndex (1,3,9),true,(2237/6250)⟩⟩,
   .regular ⟨.polynomial 42,[89, 14, 77],⟨areaIndex (2,3,6),true,(60519/200000)⟩⟩, .regular ⟨.polynomial 43,[84, 24, 72],⟨areaIndex (2,5,7),true,(332253/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[85, 24, 71],⟨areaIndex (2,5,9),true,(88403/250000)⟩⟩, .regular ⟨.polynomial 45,[35, 78, 75],⟨areaIndex (3,4,9),true,(166127/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(166127/500000)⟩, ⟨areaIndex (2,5,9),true,(88403/250000)⟩, ⟨areaIndex (2,5,7),true,(332253/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(60519/200000)⟩, ⟨areaIndex (1,3,9),true,(2237/6250)⟩, ⟨areaIndex (1,2,4),true,(100399/250000)⟩,
   ⟨areaIndex (1,2,3),true,(17309/50000)⟩, ⟨areaIndex (0,5,7),true,(284873/1000000)⟩, ⟨areaIndex (0,3,9),true,(186431/500000)⟩,
   ⟨areaIndex (0,3,5),true,(84101/250000)⟩, ⟨areaIndex (0,3,4),true,(160637/500000)⟩, ⟨areaIndex (0,1,9),true,(80441/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 46,[35, 79, 13],⟨areaIndex (3,5,9),true,(211581/500000)⟩⟩, .support 47 ⟨areaIndex (0,1,2), areaIndex (1,2,8), areaIndex (0,1,8), (1023/1000)⟩ [130, 45] ⟨areaIndex (0,1,8),true,(8161/62500)⟩,
   .support 48 ⟨areaIndex (3,4,9), areaIndex (3,8,9), areaIndex (3,4,8), (1023/1000)⟩ [2, 50] ⟨areaIndex (3,4,8),true,(142001/1000000)⟩, .regular ⟨.polynomial 49,[86],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 50,[94],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[77, 117, 127, 131, 12, 105, 7],⟨areaIndex (5,6,7),true,(383679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[74, 3, 122, 125, 135, 12, 11],⟨areaIndex (1,2,8),true,(309589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[74, 22, 120, 126, 19, 112, 107],⟨areaIndex (1,7,8),true,(48243/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[75, 23, 121, 127, 19, 12, 107],⟨areaIndex (1,8,9),true,(383227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[75, 88, 23, 46, 138, 15, 118],⟨areaIndex (1,2,7),true,(161551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[74, 83, 31, 123, 20, 93, 10],⟨areaIndex (3,4,8),true,(163363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[74, 104, 116, 1, 9, 33, 130],⟨areaIndex (0,7,8),true,(13349/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(13349/125000)⟩, ⟨areaIndex (3,4,8),true,(163363/1000000)⟩, ⟨areaIndex (1,2,7),true,(161551/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(383227/1000000)⟩, ⟨areaIndex (1,7,8),true,(48243/200000)⟩, ⟨areaIndex (1,2,8),true,(309589/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(383679/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (3,4,8),true,(142001/1000000)⟩, ⟨areaIndex (0,1,8),true,(8161/62500)⟩, ⟨areaIndex (3,5,9),true,(211581/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[75, 105, 117, 2, 73, 71],⟨areaIndex (1,5,7),false,(162327/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[76, 106, 118, 3, 54, 9],⟨areaIndex (2,5,7),false,(37401/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[77, 107, 119, 4, 117, 104, 97],⟨areaIndex (4,5,7),true,(128313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[77, 104, 117, 8, 35, 99, 91],⟨areaIndex (7,8,9),true,(103051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[76, 5, 118, 32, 143, 25, 133],⟨areaIndex (0,5,8),true,(119839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[4, 11, 115, 118, 116, 37],⟨areaIndex (1,6,9),true,(4961/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[5, 12, 116, 119, 127, 19, 102],⟨areaIndex (2,6,9),true,(122861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[6, 94, 11, 53, 128, 20, 103],⟨areaIndex (2,8,9),true,(42613/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[76, 93, 11, 54, 128, 103, 20],⟨areaIndex (3,4,8),true,(18749/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[77, 94, 12, 55, 61, 6, 97],⟨areaIndex (4,7,8),true,(71739/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,1, false⟩,[8, 97, 49, 109, 151, 149, 34],⟨areaIndex (0,1,8),true,(39697/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[74, 96, 3, 110, 118, 22],⟨areaIndex (3,5,8),true,(8327/50000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(8327/50000)⟩, ⟨areaIndex (0,1,8),true,(39697/250000)⟩, ⟨areaIndex (4,7,8),true,(71739/500000)⟩,
   ⟨areaIndex (3,4,8),true,(18749/100000)⟩, ⟨areaIndex (2,8,9),true,(42613/250000)⟩, ⟨areaIndex (2,6,9),true,(122861/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(4961/50000)⟩, ⟨areaIndex (0,5,8),true,(119839/1000000)⟩, ⟨areaIndex (7,8,9),true,(103051/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(128313/1000000)⟩, ⟨areaIndex (2,5,7),false,(37401/62500)⟩, ⟨areaIndex (1,5,7),false,(162327/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[74, 100, 103, 60, 119, 114, 25],⟨areaIndex (2,5,7),true,(352861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[75, 101, 104, 61, 1, 102, 98],⟨areaIndex (5,7,8),true,(103203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[75, 39, 105, 61, 29, 45, 7],⟨areaIndex (2,6,7),true,(79353/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[75, 11, 106, 107, 33, 20, 136],⟨areaIndex (1,2,7),true,(6877/40000)⟩⟩,
   .regular ⟨.polynomial 51,[108, 2],⟨areaIndex (2,3,5),true,(703053/1000000)⟩⟩, .regular ⟨.polynomial 52,[148, 145, 8],⟨areaIndex (0,3,4),true,(37349/100000)⟩⟩,
   .regular ⟨.polynomial 53,[149, 13, 6],⟨areaIndex (0,3,5),true,(379379/1000000)⟩⟩, .regular ⟨.polynomial 54,[14, 19, 5],⟨areaIndex (0,5,7),true,(164917/500000)⟩⟩,
   .regular ⟨.polynomial 0,[4, 137, 125],⟨areaIndex (1,2,3),true,(14317/40000)⟩⟩, .regular ⟨.polynomial 1,[26, 135, 122],⟨areaIndex (1,2,4),true,(495589/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[136, 26, 12],⟨areaIndex (1,4,7),true,(477693/1000000)⟩⟩, .regular ⟨.polynomial 2,[31, 128, 10],⟨areaIndex (3,5,7),false,(461139/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(461139/1000000)⟩, ⟨areaIndex (1,4,7),true,(477693/1000000)⟩, ⟨areaIndex (1,2,4),true,(495589/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(14317/40000)⟩, ⟨areaIndex (0,5,7),true,(164917/500000)⟩, ⟨areaIndex (0,3,5),true,(379379/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(37349/100000)⟩, ⟨areaIndex (2,3,5),true,(703053/1000000)⟩, ⟨areaIndex (1,2,7),true,(6877/40000)⟩,
   ⟨areaIndex (2,6,7),true,(79353/500000)⟩, ⟨areaIndex (5,7,8),true,(103203/1000000)⟩, ⟨areaIndex (2,5,7),true,(352861/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 56,[129, 9, 117],⟨areaIndex (2,3,6),true,(172353/500000)⟩⟩, .regular ⟨.polynomial 57,[124, 17, 110],⟨areaIndex (2,5,9),true,(89113/250000)⟩⟩,
   .regular ⟨.polynomial 58,[118, 117, 22],⟨areaIndex (3,8,9),true,(289051/1000000)⟩⟩, .regular ⟨.polynomial 4,[168, 139, 166, 11, 109],⟨areaIndex (1,2,5),true,(39481/100000)⟩⟩,
   .regular ⟨.polynomial 10,[147, 133, 145, 11, 103],⟨areaIndex (3,5,7),true,(103109/500000)⟩⟩, .regular ⟨.polynomial 59,[1, 15, 141, 128, 27],⟨areaIndex (1,5,8),true,(175943/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[147, 17, 142, 135, 6],⟨areaIndex (1,2,7),true,(1689/8000)⟩⟩, .regular ⟨.polynomial 18,[18, 162, 17, 167, 130, 80, 110],⟨areaIndex (2,7,8),true,(33309/200000)⟩⟩,
   .regular ⟨.polynomial 19,[131, 52, 117, 168, 6, 163, 111],⟨areaIndex (2,8,9),true,(38679/200000)⟩⟩, .regular ⟨.polynomial 20,[20, 171, 145, 167, 2, 160, 106],⟨areaIndex (0,6,7),true,(32043/200000)⟩⟩,
   .regular ⟨.polynomial 21,[8, 172, 145, 168, 155, 161, 107],⟨areaIndex (0,6,9),true,(36407/250000)⟩⟩, .regular ⟨.polynomial 60,[14, 30, 18, 24, 7, 166, 106],⟨areaIndex (0,2,8),true,(193961/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(193961/1000000)⟩, ⟨areaIndex (0,6,9),true,(36407/250000)⟩, ⟨areaIndex (0,6,7),true,(32043/200000)⟩,
   ⟨areaIndex (2,8,9),true,(38679/200000)⟩, ⟨areaIndex (2,7,8),true,(33309/200000)⟩, ⟨areaIndex (1,2,7),true,(1689/8000)⟩,
   ⟨areaIndex (1,5,8),true,(175943/1000000)⟩, ⟨areaIndex (3,5,7),true,(103109/500000)⟩, ⟨areaIndex (1,2,5),true,(39481/100000)⟩,
   ⟨areaIndex (3,8,9),true,(289051/1000000)⟩, ⟨areaIndex (2,5,9),true,(89113/250000)⟩, ⟨areaIndex (2,3,6),true,(172353/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 22,[7, 25, 148, 167, 153, 31, 107],⟨areaIndex (0,7,8),true,(109971/1000000)⟩⟩, .regular ⟨.polynomial 61,[48, 26, 148, 168, 53, 32, 108],⟨areaIndex (0,8,9),true,(88553/500000)⟩⟩,
   .regular ⟨.polynomial 25,[150, 141, 63, 17, 149, 143, 46],⟨areaIndex (1,7,9),true,(191733/1000000)⟩⟩, .regular ⟨.polynomial 26,[178, 24, 151, 173, 19, 163, 121],⟨areaIndex (2,5,6),true,(10357/50000)⟩⟩,
   .regular ⟨.polynomial 62,[180, 129, 21, 154, 179, 31, 111],⟨areaIndex (0,4,8),true,(93137/1000000)⟩⟩, .regular ⟨.polynomial 30,[161, 126, 53, 11, 57, 130, 110],⟨areaIndex (3,5,8),true,(175133/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[178, 130, 24, 138, 177, 133, 49],⟨areaIndex (0,7,9),true,(168011/1000000)⟩⟩, .regular ⟨.polynomial 32,[138, 139, 145, 134, 26, 131, 50],⟨areaIndex (5,7,9),true,(34667/250000)⟩⟩,
   .regular ⟨.polynomial 63,[152, 129, 139, 11, 146, 17, 52],⟨areaIndex (4,8,9),true,(152897/1000000)⟩⟩, .regular ⟨.polynomial 33,[183, 11, 155],⟨areaIndex (0,1,7),true,(69243/200000)⟩⟩,
   .regular ⟨.polynomial 34,[184, 11, 40],⟨areaIndex (0,1,9),true,(42231/125000)⟩⟩, .regular ⟨.polynomial 37,[96, 4, 138],⟨areaIndex (0,3,9),true,(398097/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(398097/1000000)⟩, ⟨areaIndex (0,1,9),true,(42231/125000)⟩, ⟨areaIndex (0,1,7),true,(69243/200000)⟩,
   ⟨areaIndex (4,8,9),true,(152897/1000000)⟩, ⟨areaIndex (5,7,9),true,(34667/250000)⟩, ⟨areaIndex (0,7,9),true,(168011/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(175133/1000000)⟩, ⟨areaIndex (0,4,8),true,(93137/1000000)⟩, ⟨areaIndex (2,5,6),true,(10357/50000)⟩,
   ⟨areaIndex (1,7,9),true,(191733/1000000)⟩, ⟨areaIndex (0,8,9),true,(88553/500000)⟩, ⟨areaIndex (0,7,8),true,(109971/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 64,[7, 10, 3],⟨areaIndex (0,4,9),true,(21157/50000)⟩⟩, .regular ⟨.polynomial 38,[44, 12, 35],⟨areaIndex (0,5,7),true,(333013/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[45, 12, 135],⟨areaIndex (0,5,9),true,(77989/200000)⟩⟩, .regular ⟨.polynomial 39,[20, 168, 156],⟨areaIndex (1,2,3),true,(3177/8000)⟩⟩,
   .regular ⟨.polynomial 41,[169, 13, 143],⟨areaIndex (1,3,9),true,(377733/1000000)⟩⟩, .regular ⟨.polynomial 43,[152, 21, 39],⟨areaIndex (2,5,7),true,(90687/250000)⟩⟩,
   .regular ⟨.polynomial 44,[153, 21, 139],⟨areaIndex (2,5,9),true,(75879/200000)⟩⟩, .regular ⟨.polynomial 46,[26, 146, 11],⟨areaIndex (3,5,9),true,(218943/500000)⟩⟩,
   .regular ⟨.polynomial 66,[4],⟨areaIndex (1,2,5),true,(3177/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[141, 181, 191, 195, 7, 169, 3],⟨areaIndex (5,6,7),true,(20879/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[138, 49, 17, 189, 199, 6, 36],⟨areaIndex (1,2,8),true,(16649/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[138, 17, 54, 190, 13, 176, 171],⟨areaIndex (1,7,8),true,(255217/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(255217/1000000)⟩, ⟨areaIndex (1,2,8),true,(16649/50000)⟩, ⟨areaIndex (5,6,7),true,(20879/50000)⟩,
   ⟨areaIndex (1,2,5),true,(3177/8000)⟩, ⟨areaIndex (3,5,9),true,(218943/500000)⟩, ⟨areaIndex (2,5,9),true,(75879/200000)⟩,
   ⟨areaIndex (2,5,7),true,(90687/250000)⟩, ⟨areaIndex (1,3,9),true,(377733/1000000)⟩, ⟨areaIndex (1,2,3),true,(3177/8000)⟩,
   ⟨areaIndex (0,5,9),true,(77989/200000)⟩, ⟨areaIndex (0,5,7),true,(333013/1000000)⟩, ⟨areaIndex (0,4,9),true,(21157/50000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[139, 18, 55, 191, 13, 7, 171],⟨areaIndex (1,8,9),true,(24949/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[136, 166, 178, 30, 50, 25, 192],⟨areaIndex (0,7,8),true,(58207/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[137, 167, 179, 31, 5, 70],⟨areaIndex (2,5,7),false,(596519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[137, 164, 177, 4, 24, 159, 151],⟨areaIndex (7,8,9),true,(52787/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[133, 19, 3, 178, 203, 193, 13],⟨areaIndex (0,5,8),true,(25111/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[64, 7, 175, 178, 176, 26],⟨areaIndex (1,6,9),true,(10149/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[65, 8, 176, 179, 187, 11, 162],⟨areaIndex (2,6,9),true,(15727/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[135, 152, 6, 37, 187, 162, 79],⟨areaIndex (3,4,8),true,(191483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[136, 153, 7, 38, 45, 65, 156],⟨areaIndex (4,7,8),true,(73707/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[77, 40, 15, 174, 77],⟨areaIndex (3,5,7),false,(112813/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,1, false⟩,[7, 56, 38, 169, 211, 209, 24],⟨areaIndex (0,1,8),true,(10291/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[133, 159, 162, 119, 29, 160, 156],⟨areaIndex (5,7,8),true,(20879/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(20879/200000)⟩, ⟨areaIndex (0,1,8),true,(10291/62500)⟩, ⟨areaIndex (3,5,7),false,(112813/250000)⟩,
   ⟨areaIndex (4,7,8),true,(73707/500000)⟩, ⟨areaIndex (3,4,8),true,(191483/1000000)⟩, ⟨areaIndex (2,6,9),true,(15727/125000)⟩,
   ⟨areaIndex (1,6,9),true,(10149/100000)⟩, ⟨areaIndex (0,5,8),true,(25111/200000)⟩, ⟨areaIndex (7,8,9),true,(52787/500000)⟩,
   ⟨areaIndex (2,5,7),false,(596519/1000000)⟩, ⟨areaIndex (0,7,8),true,(58207/500000)⟩, ⟨areaIndex (1,8,9),true,(24949/62500)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[133, 28, 163, 43, 47, 32, 5],⟨areaIndex (2,6,7),true,(34701/200000)⟩⟩, .support 67 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [18, 137] ⟨areaIndex (2,4,9),true,(240271/1000000)⟩,
   .regular ⟨.polynomial 51,[166, 2],⟨areaIndex (2,3,5),true,(140849/200000)⟩⟩, .regular ⟨.polynomial 68,[34, 13, 6],⟨areaIndex (0,4,7),true,(71393/200000)⟩⟩,
   .regular ⟨.polynomial 54,[11, 14, 4],⟨areaIndex (0,5,7),true,(86591/250000)⟩⟩, .regular ⟨.polynomial 1,[18, 191, 178],⟨areaIndex (1,2,4),true,(25949/50000)⟩⟩,
   .regular ⟨.polynomial 55,[192, 18, 9],⟨areaIndex (1,4,7),true,(495631/1000000)⟩⟩, .regular ⟨.polynomial 56,[184, 6, 172],⟨areaIndex (2,3,6),true,(71901/200000)⟩⟩,
   .regular ⟨.polynomial 69,[179, 48, 8],⟨areaIndex (2,5,7),true,(18197/50000)⟩⟩, .regular ⟨.polynomial 58,[173, 172, 17],⟨areaIndex (3,8,9),true,(145787/500000)⟩⟩,
   .regular ⟨.polynomial 4,[223, 194, 221, 51, 164],⟨areaIndex (1,2,5),true,(401677/1000000)⟩⟩, .regular ⟨.polynomial 70,[5, 171, 4, 9, 152],⟨areaIndex (2,4,7),true,(98641/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(98641/500000)⟩, ⟨areaIndex (1,2,5),true,(401677/1000000)⟩, ⟨areaIndex (3,8,9),true,(145787/500000)⟩,
   ⟨areaIndex (2,5,7),true,(18197/50000)⟩, ⟨areaIndex (2,3,6),true,(71901/200000)⟩, ⟨areaIndex (1,4,7),true,(495631/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(25949/50000)⟩, ⟨areaIndex (0,5,7),true,(86591/250000)⟩, ⟨areaIndex (0,4,7),true,(71393/200000)⟩,
   ⟨areaIndex (2,3,5),true,(140849/200000)⟩, ⟨areaIndex (2,4,9),true,(240271/1000000)⟩, ⟨areaIndex (2,6,7),true,(34701/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 59,[1, 12, 196, 183, 21],⟨areaIndex (1,5,8),true,(89247/500000)⟩⟩, .regular ⟨.polynomial 13,[202, 4, 197, 190, 15],⟨areaIndex (1,2,7),true,(109017/500000)⟩⟩,
   .regular ⟨.polynomial 13,[203, 5, 198, 191, 144],⟨areaIndex (3,5,7),true,(51641/250000)⟩⟩, .regular ⟨.polynomial 19,[186, 39, 172, 223, 32, 218, 166],⟨areaIndex (2,8,9),true,(100323/500000)⟩⟩,
   .regular ⟨.polynomial 71,[36, 215, 13, 226, 207, 222, 161],⟨areaIndex (0,3,6),true,(237769/1000000)⟩⟩, .regular ⟨.polynomial 20,[8, 227, 201, 223, 3, 216, 162],⟨areaIndex (0,6,7),true,(81253/500000)⟩⟩,
   .regular ⟨.polynomial 21,[35, 228, 201, 224, 211, 217, 163],⟨areaIndex (0,6,9),true,(2971/20000)⟩⟩, .regular ⟨.polynomial 60,[39, 26, 16, 20, 8, 222, 162],⟨areaIndex (0,2,8),true,(206059/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[36, 21, 203, 223, 39, 27, 163],⟨areaIndex (0,8,9),true,(186681/1000000)⟩⟩, .regular ⟨.polynomial 72,[17, 196, 181, 229, 44, 198, 100],⟨areaIndex (0,7,9),true,(1723/10000)⟩⟩,
   .regular ⟨.polynomial 25,[206, 197, 50, 42, 205, 199, 102],⟨areaIndex (1,7,9),true,(101517/500000)⟩⟩, .regular ⟨.polynomial 26,[234, 22, 207, 229, 18, 219, 177],⟨areaIndex (2,5,6),true,(53157/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,6),true,(53157/250000)⟩, ⟨areaIndex (1,7,9),true,(101517/500000)⟩, ⟨areaIndex (0,7,9),true,(1723/10000)⟩,
   ⟨areaIndex (0,8,9),true,(186681/1000000)⟩, ⟨areaIndex (0,2,8),true,(206059/1000000)⟩, ⟨areaIndex (0,6,9),true,(2971/20000)⟩,
   ⟨areaIndex (0,6,7),true,(81253/500000)⟩, ⟨areaIndex (0,3,6),true,(237769/1000000)⟩, ⟨areaIndex (2,8,9),true,(100323/500000)⟩,
   ⟨areaIndex (3,5,7),true,(51641/250000)⟩, ⟨areaIndex (1,2,7),true,(109017/500000)⟩, ⟨areaIndex (1,5,8),true,(89247/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 73,[235, 27, 19, 210, 50, 185, 95],⟨areaIndex (0,4,8),true,(96249/1000000)⟩⟩, .regular ⟨.polynomial 30,[217, 182, 109, 12, 44, 186, 166],⟨areaIndex (3,5,8),true,(35661/200000)⟩⟩,
   .regular ⟨.polynomial 74,[12, 183, 38, 43, 39, 54, 166],⟨areaIndex (2,7,8),true,(89073/500000)⟩⟩, .regular ⟨.polynomial 32,[194, 195, 201, 190, 24, 187, 106],⟨areaIndex (5,7,9),true,(69411/500000)⟩⟩,
   .regular ⟨.polynomial 63,[208, 185, 195, 12, 202, 18, 108],⟨areaIndex (4,8,9),true,(154417/1000000)⟩⟩, .regular ⟨.polynomial 75,[239, 12, 219],⟨areaIndex (0,1,3),true,(423769/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[240, 12, 212],⟨areaIndex (0,1,7),true,(174253/500000)⟩⟩, .regular ⟨.polynomial 34,[241, 12, 37],⟨areaIndex (0,1,9),true,(1072/3125)⟩⟩,
   .regular ⟨.polynomial 64,[7, 11, 3],⟨areaIndex (0,4,9),true,(437347/1000000)⟩⟩, .regular ⟨.polynomial 65,[40, 12, 190],⟨areaIndex (0,5,9),true,(101309/250000)⟩⟩,
   .regular ⟨.polynomial 39,[20, 223, 211],⟨areaIndex (1,2,3),true,(202017/500000)⟩⟩, .regular ⟨.polynomial 41,[224, 12, 198],⟨areaIndex (1,3,9),true,(194517/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(194517/500000)⟩, ⟨areaIndex (1,2,3),true,(202017/500000)⟩, ⟨areaIndex (0,5,9),true,(101309/250000)⟩,
   ⟨areaIndex (0,4,9),true,(437347/1000000)⟩, ⟨areaIndex (0,1,9),true,(1072/3125)⟩, ⟨areaIndex (0,1,7),true,(174253/500000)⟩,
   ⟨areaIndex (0,1,3),true,(423769/1000000)⟩, ⟨areaIndex (4,8,9),true,(154417/1000000)⟩, ⟨areaIndex (5,7,9),true,(69411/500000)⟩,
   ⟨areaIndex (2,7,8),true,(89073/500000)⟩, ⟨areaIndex (3,5,8),true,(35661/200000)⟩, ⟨areaIndex (0,4,8),true,(96249/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 76,[213, 24, 156],⟨areaIndex (2,3,4),true,(54567/125000)⟩⟩, .regular ⟨.polynomial 77,[117, 174, 54],⟨areaIndex (3,5,9),false,(778411/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[215, 11, 202],⟨areaIndex (2,3,8),true,(182073/500000)⟩⟩, .regular ⟨.polynomial 43,[210, 12, 39],⟨areaIndex (2,5,7),true,(375541/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[211, 24, 197],⟨areaIndex (2,5,9),true,(193323/500000)⟩⟩, .regular ⟨.polynomial 46,[26, 204, 13],⟨areaIndex (3,5,9),true,(219193/500000)⟩⟩,
   .regular ⟨.polynomial 66,[7],⟨areaIndex (1,2,5),true,(202017/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[199, 239, 249, 253, 38, 227, 3],⟨areaIndex (5,6,7),true,(427921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[196, 48, 19, 247, 257, 9, 38],⟨areaIndex (1,2,8),true,(16927/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[196, 19, 52, 248, 14, 234, 229],⟨areaIndex (1,7,8),true,(128589/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[197, 20, 53, 249, 14, 10, 229],⟨areaIndex (1,8,9),true,(81041/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,3, true⟩,[194, 224, 236, 33, 17, 255],⟨areaIndex (0,3,7),true,(137533/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(137533/1000000)⟩, ⟨areaIndex (1,8,9),true,(81041/200000)⟩, ⟨areaIndex (1,7,8),true,(128589/500000)⟩,
   ⟨areaIndex (1,2,8),true,(16927/50000)⟩, ⟨areaIndex (5,6,7),true,(427921/1000000)⟩, ⟨areaIndex (1,2,5),true,(202017/500000)⟩,
   ⟨areaIndex (3,5,9),true,(219193/500000)⟩, ⟨areaIndex (2,5,9),true,(193323/500000)⟩, ⟨areaIndex (2,5,7),true,(375541/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(182073/500000)⟩, ⟨areaIndex (3,5,9),false,(778411/1000000)⟩, ⟨areaIndex (2,3,4),true,(54567/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[195, 225, 237, 34, 49, 28, 251],⟨areaIndex (0,7,8),true,(118937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[196, 226, 238, 35, 6, 129],⟨areaIndex (2,5,7),false,(595549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[197, 227, 239, 36, 242, 13],⟨areaIndex (3,4,7),true,(29417/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[197, 224, 237, 6, 28, 219, 211],⟨areaIndex (7,8,9),true,(107013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[193, 23, 5, 238, 263, 253, 18],⟨areaIndex (0,5,8),true,(127231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[124, 9, 235, 238, 236, 30],⟨areaIndex (1,6,9),true,(20557/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[125, 10, 236, 239, 247, 13, 222],⟨areaIndex (2,6,9),true,(63323/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[195, 212, 8, 42, 247, 222, 139],⟨areaIndex (3,4,8),true,(192149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[196, 213, 9, 43, 49, 125, 216],⟨areaIndex (4,7,8),true,(74733/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[137, 42, 17, 234, 137],⟨areaIndex (3,5,7),false,(438459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,1, false⟩,[8, 58, 31, 229, 271, 269, 27],⟨areaIndex (0,1,8),true,(165503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[193, 219, 222, 8, 33, 220, 216],⟨areaIndex (5,7,8),true,(26209/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(26209/250000)⟩, ⟨areaIndex (0,1,8),true,(165503/1000000)⟩, ⟨areaIndex (3,5,7),false,(438459/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(74733/500000)⟩, ⟨areaIndex (3,4,8),true,(192149/1000000)⟩, ⟨areaIndex (2,6,9),true,(63323/500000)⟩,
   ⟨areaIndex (1,6,9),true,(20557/200000)⟩, ⟨areaIndex (0,5,8),true,(127231/1000000)⟩, ⟨areaIndex (7,8,9),true,(107013/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(29417/200000)⟩, ⟨areaIndex (2,5,7),false,(595549/1000000)⟩, ⟨areaIndex (0,7,8),true,(118937/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[22, 32, 223, 45, 52, 36, 5],⟨areaIndex (2,6,7),true,(89223/500000)⟩⟩, .support 67 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [20, 197] ⟨areaIndex (2,4,9),true,(244863/1000000)⟩,
   .regular ⟨.polynomial 51,[226, 2],⟨areaIndex (2,3,5),true,(352343/500000)⟩⟩, .regular ⟨.polynomial 53,[266, 10, 37],⟨areaIndex (0,3,5),true,(49817/125000)⟩⟩,
   .regular ⟨.polynomial 79,[16, 42, 227],⟨areaIndex (0,3,9),true,(402833/1000000)⟩⟩, .regular ⟨.polynomial 68,[40, 16, 8],⟨areaIndex (0,4,7),true,(91163/250000)⟩⟩,
   .regular ⟨.polynomial 54,[13, 17, 6],⟨areaIndex (0,5,7),true,(87751/250000)⟩⟩, .regular ⟨.polynomial 1,[22, 253, 240],⟨areaIndex (1,2,4),true,(26227/50000)⟩⟩,
   .regular ⟨.polynomial 55,[254, 22, 11],⟨areaIndex (1,4,7),true,(124911/250000)⟩⟩, .regular ⟨.polynomial 80,[246, 57, 18],⟨areaIndex (2,3,4),true,(437367/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[247, 9, 235],⟨areaIndex (2,3,6),true,(182223/500000)⟩⟩, .regular ⟨.polynomial 69,[242, 44, 11],⟨areaIndex (2,5,7),true,(187991/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(187991/500000)⟩, ⟨areaIndex (2,3,6),true,(182223/500000)⟩, ⟨areaIndex (2,3,4),true,(437367/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(124911/250000)⟩, ⟨areaIndex (1,2,4),true,(26227/50000)⟩, ⟨areaIndex (0,5,7),true,(87751/250000)⟩,
   ⟨areaIndex (0,4,7),true,(91163/250000)⟩, ⟨areaIndex (0,3,9),true,(402833/1000000)⟩, ⟨areaIndex (0,3,5),true,(49817/125000)⟩,
   ⟨areaIndex (2,3,5),true,(352343/500000)⟩, ⟨areaIndex (2,4,9),true,(244863/1000000)⟩, ⟨areaIndex (2,6,7),true,(89223/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 81,[21, 235, 232],⟨areaIndex (3,4,9),true,(66617/200000)⟩⟩, .regular ⟨.polynomial 58,[237, 236, 21],⟨areaIndex (3,8,9),true,(293013/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[266, 251, 263, 4, 221],⟨areaIndex (3,4,7),true,(73601/500000)⟩⟩, .regular ⟨.polynomial 70,[7, 235, 6, 13, 216],⟨areaIndex (2,4,7),true,(201733/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[33, 16, 260, 247, 26],⟨areaIndex (1,5,8),true,(179497/1000000)⟩⟩, .regular ⟨.polynomial 13,[266, 5, 261, 254, 19],⟨areaIndex (1,2,7),true,(4539/20000)⟩⟩,
   .regular ⟨.polynomial 13,[267, 6, 262, 255, 208],⟨areaIndex (3,5,7),true,(41783/200000)⟩⟩, .regular ⟨.polynomial 19,[250, 14, 236, 287, 38, 282, 230],⟨areaIndex (2,8,9),true,(4049/20000)⟩⟩,
   .regular ⟨.polynomial 71,[45, 279, 17, 290, 271, 286, 225],⟨areaIndex (0,3,6),true,(47741/200000)⟩⟩, .regular ⟨.polynomial 20,[9, 291, 265, 287, 3, 280, 226],⟨areaIndex (0,6,7),true,(20647/125000)⟩⟩,
   .regular ⟨.polynomial 21,[41, 292, 265, 288, 275, 281, 227],⟨areaIndex (0,6,9),true,(74737/500000)⟩⟩, .regular ⟨.polynomial 61,[41, 24, 266, 286, 47, 30, 226],⟨areaIndex (0,8,9),true,(94621/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(94621/500000)⟩, ⟨areaIndex (0,6,9),true,(74737/500000)⟩, ⟨areaIndex (0,6,7),true,(20647/125000)⟩,
   ⟨areaIndex (0,3,6),true,(47741/200000)⟩, ⟨areaIndex (2,8,9),true,(4049/20000)⟩, ⟨areaIndex (3,5,7),true,(41783/200000)⟩,
   ⟨areaIndex (1,2,7),true,(4539/20000)⟩, ⟨areaIndex (1,5,8),true,(179497/1000000)⟩, ⟨areaIndex (2,4,7),true,(201733/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(73601/500000)⟩, ⟨areaIndex (3,8,9),true,(293013/1000000)⟩, ⟨areaIndex (3,4,9),true,(66617/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 72,[18, 259, 244, 292, 51, 261, 163],⟨areaIndex (0,7,9),true,(43781/250000)⟩⟩, .regular ⟨.polynomial 25,[269, 260, 57, 50, 268, 262, 165],⟨areaIndex (1,7,9),true,(204159/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[297, 25, 270, 292, 19, 282, 240],⟨areaIndex (2,5,6),true,(107153/500000)⟩⟩, .regular ⟨.polynomial 82,[57, 258, 23, 42, 298, 48, 230],⟨areaIndex (0,2,8),true,(211151/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[299, 31, 21, 274, 57, 249, 159],⟨areaIndex (0,4,8),true,(48639/500000)⟩⟩, .regular ⟨.polynomial 30,[281, 246, 16, 12, 53, 250, 230],⟨areaIndex (3,5,8),true,(11257/62500)⟩⟩,
   .regular ⟨.polynomial 74,[12, 247, 44, 49, 45, 62, 230],⟨areaIndex (2,7,8),true,(45699/250000)⟩⟩, .regular ⟨.polynomial 32,[258, 259, 265, 254, 28, 251, 170],⟨areaIndex (5,7,9),true,(138879/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[22, 249, 259, 12, 266, 18, 172],⟨areaIndex (4,8,9),true,(155737/1000000)⟩⟩, .regular ⟨.polynomial 75,[303, 12, 283],⟨areaIndex (0,1,3),true,(84941/200000)⟩⟩,
   .regular ⟨.polynomial 33,[304, 12, 276],⟨areaIndex (0,1,7),true,(43897/125000)⟩⟩, .regular ⟨.polynomial 34,[305, 12, 41],⟨areaIndex (0,1,9),true,(345259/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(345259/1000000)⟩, ⟨areaIndex (0,1,7),true,(43897/125000)⟩, ⟨areaIndex (0,1,3),true,(84941/200000)⟩,
   ⟨areaIndex (4,8,9),true,(155737/1000000)⟩, ⟨areaIndex (5,7,9),true,(138879/1000000)⟩, ⟨areaIndex (2,7,8),true,(45699/250000)⟩,
   ⟨areaIndex (3,5,8),true,(11257/62500)⟩, ⟨areaIndex (0,4,8),true,(48639/500000)⟩, ⟨areaIndex (0,2,8),true,(211151/1000000)⟩,
   ⟨areaIndex (2,5,6),true,(107153/500000)⟩, ⟨areaIndex (1,7,9),true,(204159/1000000)⟩, ⟨areaIndex (0,7,9),true,(43781/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 64,[7, 12, 3],⟨areaIndex (0,4,9),true,(442257/1000000)⟩⟩, .regular ⟨.polynomial 65,[44, 13, 254],⟨areaIndex (0,5,9),true,(409473/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[20, 287, 275],⟨areaIndex (1,2,3),true,(8259/20000)⟩⟩, .regular ⟨.polynomial 41,[288, 13, 262],⟨areaIndex (1,3,9),true,(390159/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[277, 24, 25],⟨areaIndex (2,3,4),true,(88387/200000)⟩⟩, .regular ⟨.polynomial 77,[181, 238, 60],⟨areaIndex (3,5,9),false,(19279/25000)⟩⟩,
   .regular ⟨.polynomial 78,[279, 11, 266],⟨areaIndex (2,3,8),true,(92199/250000)⟩⟩, .regular ⟨.polynomial 43,[274, 12, 43],⟨areaIndex (2,5,7),true,(47579/125000)⟩⟩,
   .regular ⟨.polynomial 44,[275, 24, 261],⟨areaIndex (2,5,9),true,(7769/20000)⟩⟩, .regular ⟨.polynomial 45,[30, 268, 265],⟨areaIndex (3,4,9),true,(166601/500000)⟩⟩,
   .regular ⟨.polynomial 46,[27, 269, 14],⟨areaIndex (3,5,9),true,(220397/500000)⟩⟩, .regular ⟨.polynomial 66,[8],⟨areaIndex (1,2,5),true,(8259/20000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(8259/20000)⟩, ⟨areaIndex (3,5,9),true,(220397/500000)⟩, ⟨areaIndex (3,4,9),true,(166601/500000)⟩,
   ⟨areaIndex (2,5,9),true,(7769/20000)⟩, ⟨areaIndex (2,5,7),true,(47579/125000)⟩, ⟨areaIndex (2,3,8),true,(92199/250000)⟩,
   ⟨areaIndex (3,5,9),false,(19279/25000)⟩, ⟨areaIndex (2,3,4),true,(88387/200000)⟩, ⟨areaIndex (1,3,9),true,(390159/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(8259/20000)⟩, ⟨areaIndex (0,5,9),true,(409473/1000000)⟩, ⟨areaIndex (0,4,9),true,(442257/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[264, 304, 314, 318, 41, 292, 4],⟨areaIndex (5,6,7),true,(215827/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[261, 53, 20, 312, 322, 10, 41],⟨areaIndex (1,2,8),true,(170581/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[261, 20, 57, 313, 15, 299, 294],⟨areaIndex (1,7,8),true,(258703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[262, 21, 58, 314, 15, 11, 294],⟨areaIndex (1,8,9),true,(40699/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,3, true⟩,[259, 289, 301, 34, 18, 320],⟨areaIndex (0,3,7),true,(2151/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[260, 290, 302, 35, 54, 25, 316],⟨areaIndex (0,7,8),true,(119771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[261, 291, 303, 36, 6, 194],⟨areaIndex (2,5,7),false,(594297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[262, 292, 304, 37, 307, 14],⟨areaIndex (3,4,7),true,(147843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[262, 289, 302, 6, 30, 284, 276],⟨areaIndex (7,8,9),true,(107157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[258, 24, 5, 303, 328, 318, 19],⟨areaIndex (0,5,8),true,(7981/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[189, 9, 300, 303, 301, 32],⟨areaIndex (1,6,9),true,(51457/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[190, 10, 301, 304, 312, 14, 287],⟨areaIndex (2,6,9),true,(126853/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,6,9),true,(126853/1000000)⟩, ⟨areaIndex (1,6,9),true,(51457/500000)⟩, ⟨areaIndex (0,5,8),true,(7981/62500)⟩,
   ⟨areaIndex (7,8,9),true,(107157/1000000)⟩, ⟨areaIndex (3,4,7),true,(147843/1000000)⟩, ⟨areaIndex (2,5,7),false,(594297/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(119771/1000000)⟩, ⟨areaIndex (0,3,7),true,(2151/15625)⟩, ⟨areaIndex (1,8,9),true,(40699/100000)⟩,
   ⟨areaIndex (1,7,8),true,(258703/1000000)⟩, ⟨areaIndex (1,2,8),true,(170581/500000)⟩, ⟨areaIndex (5,6,7),true,(215827/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[260, 277, 8, 43, 312, 287, 14],⟨areaIndex (3,4,8),true,(192597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[261, 278, 9, 44, 52, 190, 281],⟨areaIndex (4,7,8),true,(74971/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[202, 43, 18, 299, 202],⟨areaIndex (3,5,7),false,(54171/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,1, false⟩,[8, 63, 32, 294, 336, 334, 28],⟨areaIndex (0,1,8),true,(41553/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[258, 284, 287, 8, 34, 285, 281],⟨areaIndex (5,7,8),true,(52543/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[23, 33, 288, 46, 54, 38, 5],⟨areaIndex (2,6,7),true,(180187/1000000)⟩⟩,
   .support 67 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [21, 262] ⟨areaIndex (2,4,9),true,(123003/500000)⟩, .regular ⟨.polynomial 51,[291, 2],⟨areaIndex (2,3,5),true,(88117/125000)⟩⟩,
   .regular ⟨.polynomial 53,[331, 10, 38],⟨areaIndex (0,3,5),true,(50101/125000)⟩⟩, .regular ⟨.polynomial 79,[16, 44, 292],⟨areaIndex (0,3,9),true,(101447/250000)⟩⟩,
   .regular ⟨.polynomial 68,[41, 16, 8],⟨areaIndex (0,4,7),true,(366991/1000000)⟩⟩, .regular ⟨.polynomial 54,[13, 17, 6],⟨areaIndex (0,5,7),true,(352553/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(352553/1000000)⟩, ⟨areaIndex (0,4,7),true,(366991/1000000)⟩, ⟨areaIndex (0,3,9),true,(101447/250000)⟩,
   ⟨areaIndex (0,3,5),true,(50101/125000)⟩, ⟨areaIndex (2,3,5),true,(88117/125000)⟩, ⟨areaIndex (2,4,9),true,(123003/500000)⟩,
   ⟨areaIndex (2,6,7),true,(180187/1000000)⟩, ⟨areaIndex (5,7,8),true,(52543/500000)⟩, ⟨areaIndex (0,1,8),true,(41553/250000)⟩,
   ⟨areaIndex (3,5,7),false,(54171/125000)⟩, ⟨areaIndex (4,7,8),true,(74971/500000)⟩, ⟨areaIndex (3,4,8),true,(192597/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 1,[22, 318, 305],⟨areaIndex (1,2,4),true,(263581/500000)⟩⟩, .regular ⟨.polynomial 55,[319, 22, 11],⟨areaIndex (1,4,7),true,(100329/200000)⟩⟩,
   .regular ⟨.polynomial 80,[311, 58, 18],⟨areaIndex (2,3,4),true,(27661/62500)⟩⟩, .regular ⟨.polynomial 56,[312, 9, 300],⟨areaIndex (2,3,6),true,(366187/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[307, 45, 11],⟨areaIndex (2,5,7),true,(190441/500000)⟩⟩, .regular ⟨.polynomial 81,[21, 300, 297],⟨areaIndex (3,4,9),true,(333843/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[302, 301, 21],⟨areaIndex (3,8,9),true,(293157/1000000)⟩⟩, .regular ⟨.polynomial 9,[331, 316, 328, 4, 286],⟨areaIndex (3,4,7),true,(147933/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[7, 300, 6, 13, 281],⟨areaIndex (2,4,7),true,(101637/500000)⟩⟩, .regular ⟨.polynomial 59,[33, 16, 325, 312, 26],⟨areaIndex (1,5,8),true,(181621/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[331, 5, 326, 319, 19],⟨areaIndex (1,2,7),true,(230667/1000000)⟩⟩, .regular ⟨.polynomial 13,[332, 6, 327, 320, 273],⟨areaIndex (3,5,7),true,(13117/62500)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(13117/62500)⟩, ⟨areaIndex (1,2,7),true,(230667/1000000)⟩, ⟨areaIndex (1,5,8),true,(181621/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(101637/500000)⟩, ⟨areaIndex (3,4,7),true,(147933/1000000)⟩, ⟨areaIndex (3,8,9),true,(293157/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(333843/1000000)⟩, ⟨areaIndex (2,5,7),true,(190441/500000)⟩, ⟨areaIndex (2,3,6),true,(366187/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(27661/62500)⟩, ⟨areaIndex (1,4,7),true,(100329/200000)⟩, ⟨areaIndex (1,2,4),true,(263581/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 19,[315, 14, 301, 352, 39, 347, 295],⟨areaIndex (2,8,9),true,(101583/500000)⟩⟩, .regular ⟨.polynomial 71,[46, 344, 17, 355, 336, 351, 290],⟨areaIndex (0,3,6),true,(3748/15625)⟩⟩,
   .regular ⟨.polynomial 20,[9, 356, 330, 352, 3, 345, 291],⟨areaIndex (0,6,7),true,(166273/1000000)⟩⟩, .regular ⟨.polynomial 21,[42, 357, 330, 353, 340, 346, 292],⟨areaIndex (0,6,9),true,(18713/125000)⟩⟩,
   .regular ⟨.polynomial 61,[41, 24, 331, 351, 48, 30, 291],⟨areaIndex (0,8,9),true,(47573/250000)⟩⟩, .regular ⟨.polynomial 72,[18, 324, 309, 357, 52, 326, 228],⟨areaIndex (0,7,9),true,(176059/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[334, 325, 58, 51, 333, 327, 230],⟨areaIndex (1,7,9),true,(4111/20000)⟩⟩, .regular ⟨.polynomial 26,[362, 25, 335, 357, 19, 347, 305],⟨areaIndex (2,5,6),true,(214883/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[58, 323, 23, 42, 363, 49, 295],⟨areaIndex (0,2,8),true,(53381/250000)⟩⟩, .regular ⟨.polynomial 73,[364, 31, 21, 339, 58, 314, 224],⟨areaIndex (0,4,8),true,(12227/125000)⟩⟩,
   .regular ⟨.polynomial 30,[346, 311, 16, 12, 54, 315, 295],⟨areaIndex (3,5,8),true,(11327/62500)⟩⟩, .regular ⟨.polynomial 74,[12, 312, 44, 50, 45, 63, 295],⟨areaIndex (2,7,8),true,(23093/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(23093/125000)⟩, ⟨areaIndex (3,5,8),true,(11327/62500)⟩, ⟨areaIndex (0,4,8),true,(12227/125000)⟩,
   ⟨areaIndex (0,2,8),true,(53381/250000)⟩, ⟨areaIndex (2,5,6),true,(214883/1000000)⟩, ⟨areaIndex (1,7,9),true,(4111/20000)⟩,
   ⟨areaIndex (0,7,9),true,(176059/1000000)⟩, ⟨areaIndex (0,8,9),true,(47573/250000)⟩, ⟨areaIndex (0,6,9),true,(18713/125000)⟩,
   ⟨areaIndex (0,6,7),true,(166273/1000000)⟩, ⟨areaIndex (0,3,6),true,(3748/15625)⟩, ⟨areaIndex (2,8,9),true,(101583/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 32,[323, 324, 330, 319, 28, 316, 235],⟨areaIndex (5,7,9),true,(138911/1000000)⟩⟩, .regular ⟨.polynomial 63,[22, 314, 324, 12, 331, 18, 237],⟨areaIndex (4,8,9),true,(39097/250000)⟩⟩,
   .regular ⟨.polynomial 75,[368, 12, 348],⟨areaIndex (0,1,3),true,(26617/62500)⟩⟩, .regular ⟨.polynomial 33,[369, 12, 341],⟨areaIndex (0,1,7),true,(352273/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[370, 12, 41],⟨areaIndex (0,1,9),true,(172809/500000)⟩⟩, .regular ⟨.polynomial 64,[7, 12, 3],⟨areaIndex (0,4,9),true,(27781/62500)⟩⟩,
   .regular ⟨.polynomial 65,[44, 13, 319],⟨areaIndex (0,5,9),true,(102747/250000)⟩⟩, .regular ⟨.polynomial 39,[20, 352, 340],⟨areaIndex (1,2,3),true,(416667/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[353, 13, 327],⟨areaIndex (1,3,9),true,(7831/20000)⟩⟩, .regular ⟨.polynomial 76,[342, 24, 25],⟨areaIndex (2,3,4),true,(444207/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[246, 303, 61],⟨areaIndex (3,5,9),false,(192339/250000)⟩⟩, .regular ⟨.polynomial 78,[344, 11, 331],⟨areaIndex (2,3,8),true,(46343/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(46343/125000)⟩, ⟨areaIndex (3,5,9),false,(192339/250000)⟩, ⟨areaIndex (2,3,4),true,(444207/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(7831/20000)⟩, ⟨areaIndex (1,2,3),true,(416667/1000000)⟩, ⟨areaIndex (0,5,9),true,(102747/250000)⟩,
   ⟨areaIndex (0,4,9),true,(27781/62500)⟩, ⟨areaIndex (0,1,9),true,(172809/500000)⟩, ⟨areaIndex (0,1,7),true,(352273/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(26617/62500)⟩, ⟨areaIndex (4,8,9),true,(39097/250000)⟩, ⟨areaIndex (5,7,9),true,(138911/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 43,[339, 12, 43],⟨areaIndex (2,5,7),true,(38283/100000)⟩⟩, .regular ⟨.polynomial 44,[340, 24, 326],⟨areaIndex (2,5,9),true,(194583/500000)⟩⟩,
   .regular ⟨.polynomial 45,[30, 333, 330],⟨areaIndex (3,4,9),true,(333933/1000000)⟩⟩, .regular ⟨.polynomial 46,[27, 334, 14],⟨areaIndex (3,5,9),true,(441783/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[8],⟨areaIndex (1,2,5),true,(416667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[329, 369, 379, 383, 41, 357, 4],⟨areaIndex (5,6,7),true,(27063/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[326, 53, 20, 377, 387, 10, 41],⟨areaIndex (1,2,8),true,(17117/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[326, 20, 57, 378, 15, 364, 359],⟨areaIndex (1,7,8),true,(259493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[327, 21, 58, 379, 15, 11, 359],⟨areaIndex (1,8,9),true,(203771/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,3, true⟩,[324, 354, 366, 34, 18, 385],⟨areaIndex (0,3,7),true,(34457/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[325, 355, 367, 35, 54, 25, 381],⟨areaIndex (0,7,8),true,(30051/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[326, 356, 368, 36, 6, 259],⟨areaIndex (2,5,7),false,(23751/40000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(23751/40000)⟩, ⟨areaIndex (0,7,8),true,(30051/250000)⟩, ⟨areaIndex (0,3,7),true,(34457/250000)⟩,
   ⟨areaIndex (1,8,9),true,(203771/500000)⟩, ⟨areaIndex (1,7,8),true,(259493/1000000)⟩, ⟨areaIndex (1,2,8),true,(17117/50000)⟩,
   ⟨areaIndex (5,6,7),true,(27063/62500)⟩, ⟨areaIndex (1,2,5),true,(416667/1000000)⟩, ⟨areaIndex (3,5,9),true,(441783/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(333933/1000000)⟩, ⟨areaIndex (2,5,9),true,(194583/500000)⟩, ⟨areaIndex (2,5,7),true,(38283/100000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[327, 357, 369, 37, 372, 14],⟨areaIndex (3,4,7),true,(74081/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[327, 354, 367, 6, 30, 349, 341],⟨areaIndex (7,8,9),true,(53667/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[323, 24, 5, 368, 393, 383, 19],⟨areaIndex (0,5,8),true,(63931/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[254, 9, 365, 368, 366, 32],⟨areaIndex (1,6,9),true,(103073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[255, 10, 366, 369, 377, 14, 352],⟨areaIndex (2,6,9),true,(25387/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[325, 342, 8, 43, 377, 352, 14],⟨areaIndex (3,4,8),true,(96649/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[326, 343, 9, 44, 52, 255, 346],⟨areaIndex (4,7,8),true,(75083/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[267, 43, 18, 364, 267],⟨areaIndex (3,5,7),false,(43117/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,1, false⟩,[8, 63, 32, 359, 401, 399, 28],⟨areaIndex (0,1,8),true,(83263/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[323, 349, 352, 8, 34, 350, 346],⟨areaIndex (5,7,8),true,(52621/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[23, 33, 353, 46, 54, 38, 5],⟨areaIndex (2,6,7),true,(45191/250000)⟩⟩, .support 67 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [21, 327] ⟨areaIndex (2,4,9),true,(246459/1000000)⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(246459/1000000)⟩, ⟨areaIndex (2,6,7),true,(45191/250000)⟩, ⟨areaIndex (5,7,8),true,(52621/500000)⟩,
   ⟨areaIndex (0,1,8),true,(83263/500000)⟩, ⟨areaIndex (3,5,7),false,(43117/100000)⟩, ⟨areaIndex (4,7,8),true,(75083/500000)⟩,
   ⟨areaIndex (3,4,8),true,(96649/500000)⟩, ⟨areaIndex (2,6,9),true,(25387/200000)⟩, ⟨areaIndex (1,6,9),true,(103073/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(63931/500000)⟩, ⟨areaIndex (7,8,9),true,(53667/500000)⟩, ⟨areaIndex (3,4,7),true,(74081/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 51,[356, 2],⟨areaIndex (2,3,5),true,(176273/250000)⟩⟩, .regular ⟨.polynomial 53,[396, 10, 38],⟨areaIndex (0,3,5),true,(201047/500000)⟩⟩,
   .regular ⟨.polynomial 79,[16, 44, 357],⟨areaIndex (0,3,9),true,(406887/1000000)⟩⟩, .regular ⟨.polynomial 68,[41, 16, 8],⟨areaIndex (0,4,7),true,(184093/500000)⟩⟩,
   .regular ⟨.polynomial 54,[13, 17, 6],⟨areaIndex (0,5,7),true,(88327/250000)⟩⟩, .regular ⟨.polynomial 1,[22, 383, 370],⟨areaIndex (1,2,4),true,(26417/50000)⟩⟩,
   .regular ⟨.polynomial 55,[384, 22, 11],⟨areaIndex (1,4,7),true,(502659/1000000)⟩⟩, .regular ⟨.polynomial 80,[376, 58, 18],⟨areaIndex (2,3,4),true,(111109/250000)⟩⟩,
   .regular ⟨.polynomial 56,[377, 9, 365],⟨areaIndex (2,3,6),true,(91691/250000)⟩⟩, .regular ⟨.polynomial 69,[372, 45, 11],⟨areaIndex (2,5,7),true,(191493/500000)⟩⟩,
   .regular ⟨.polynomial 81,[21, 365, 362],⟨areaIndex (3,4,9),true,(167081/500000)⟩⟩, .regular ⟨.polynomial 58,[367, 366, 21],⟨areaIndex (3,8,9),true,(146667/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(146667/500000)⟩, ⟨areaIndex (3,4,9),true,(167081/500000)⟩, ⟨areaIndex (2,5,7),true,(191493/500000)⟩,
   ⟨areaIndex (2,3,6),true,(91691/250000)⟩, ⟨areaIndex (2,3,4),true,(111109/250000)⟩, ⟨areaIndex (1,4,7),true,(502659/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(26417/50000)⟩, ⟨areaIndex (0,5,7),true,(88327/250000)⟩, ⟨areaIndex (0,4,7),true,(184093/500000)⟩,
   ⟨areaIndex (0,3,9),true,(406887/1000000)⟩, ⟨areaIndex (0,3,5),true,(201047/500000)⟩, ⟨areaIndex (2,3,5),true,(176273/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 9,[396, 381, 393, 4, 351],⟨areaIndex (3,4,7),true,(29639/200000)⟩⟩, .regular ⟨.polynomial 70,[7, 365, 6, 13, 346],⟨areaIndex (2,4,7),true,(101983/500000)⟩⟩,
   .regular ⟨.polynomial 59,[33, 16, 390, 377, 26],⟨areaIndex (1,5,8),true,(45637/250000)⟩⟩, .regular ⟨.polynomial 13,[396, 5, 391, 384, 19],⟨areaIndex (1,2,7),true,(232297/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[397, 6, 392, 385, 338],⟨areaIndex (3,5,7),true,(210283/1000000)⟩⟩, .regular ⟨.polynomial 19,[380, 14, 366, 417, 39, 412, 360],⟨areaIndex (2,8,9),true,(203439/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[46, 409, 17, 420, 401, 416, 355],⟨areaIndex (0,3,6),true,(48073/200000)⟩⟩, .regular ⟨.polynomial 20,[9, 421, 395, 417, 3, 410, 356],⟨areaIndex (0,6,7),true,(166749/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[42, 422, 395, 418, 405, 411, 357],⟨areaIndex (0,6,9),true,(29959/200000)⟩⟩, .regular ⟨.polynomial 61,[41, 24, 396, 416, 48, 30, 356],⟨areaIndex (0,8,9),true,(38169/200000)⟩⟩,
   .regular ⟨.polynomial 72,[18, 389, 374, 422, 52, 391, 293],⟨areaIndex (0,7,9),true,(88251/500000)⟩⟩, .regular ⟨.polynomial 25,[399, 390, 58, 51, 398, 392, 295],⟨areaIndex (1,7,9),true,(103067/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(103067/500000)⟩, ⟨areaIndex (0,7,9),true,(88251/500000)⟩, ⟨areaIndex (0,8,9),true,(38169/200000)⟩,
   ⟨areaIndex (0,6,9),true,(29959/200000)⟩, ⟨areaIndex (0,6,7),true,(166749/1000000)⟩, ⟨areaIndex (0,3,6),true,(48073/200000)⟩,
   ⟨areaIndex (2,8,9),true,(203439/1000000)⟩, ⟨areaIndex (3,5,7),true,(210283/1000000)⟩, ⟨areaIndex (1,2,7),true,(232297/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(45637/250000)⟩, ⟨areaIndex (2,4,7),true,(101983/500000)⟩, ⟨areaIndex (3,4,7),true,(29639/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 26,[427, 25, 400, 422, 19, 412, 370],⟨areaIndex (2,5,6),true,(53779/250000)⟩⟩, .regular ⟨.polynomial 82,[58, 388, 23, 42, 428, 49, 360],⟨areaIndex (0,2,8),true,(214743/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[429, 31, 21, 404, 58, 379, 289],⟨areaIndex (0,4,8),true,(49027/500000)⟩⟩, .regular ⟨.polynomial 30,[411, 376, 16, 12, 54, 380, 360],⟨areaIndex (3,5,8),true,(90909/500000)⟩⟩,
   .regular ⟨.polynomial 74,[12, 377, 44, 50, 45, 63, 360],⟨areaIndex (2,7,8),true,(185637/1000000)⟩⟩, .regular ⟨.polynomial 32,[388, 389, 395, 384, 28, 381, 300],⟨areaIndex (5,7,9),true,(138931/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[22, 379, 389, 12, 396, 18, 302],⟨areaIndex (4,8,9),true,(78331/500000)⟩⟩, .regular ⟨.polynomial 75,[433, 12, 413],⟨areaIndex (0,1,3),true,(85273/200000)⟩⟩,
   .regular ⟨.polynomial 33,[434, 12, 406],⟨areaIndex (0,1,7),true,(352749/1000000)⟩⟩, .regular ⟨.polynomial 34,[435, 12, 41],⟨areaIndex (0,1,9),true,(86467/250000)⟩⟩,
   .regular ⟨.polynomial 64,[7, 12, 3],⟨areaIndex (0,4,9),true,(445561/1000000)⟩⟩, .regular ⟨.polynomial 65,[44, 13, 384],⟨areaIndex (0,5,9),true,(411707/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(411707/1000000)⟩, ⟨areaIndex (0,4,9),true,(445561/1000000)⟩, ⟨areaIndex (0,1,9),true,(86467/250000)⟩,
   ⟨areaIndex (0,1,7),true,(352749/1000000)⟩, ⟨areaIndex (0,1,3),true,(85273/200000)⟩, ⟨areaIndex (4,8,9),true,(78331/500000)⟩,
   ⟨areaIndex (5,7,9),true,(138931/1000000)⟩, ⟨areaIndex (2,7,8),true,(185637/1000000)⟩, ⟨areaIndex (3,5,8),true,(90909/500000)⟩,
   ⟨areaIndex (0,4,8),true,(49027/500000)⟩, ⟨areaIndex (0,2,8),true,(214743/1000000)⟩, ⟨areaIndex (2,5,6),true,(53779/250000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 39,[20, 417, 405],⟨areaIndex (1,2,3),true,(418297/1000000)⟩⟩, .regular ⟨.polynomial 41,[418, 13, 392],⟨areaIndex (1,3,9),true,(196067/500000)⟩⟩,
   .regular ⟨.polynomial 76,[407, 24, 25],⟨areaIndex (2,3,4),true,(445161/1000000)⟩⟩, .regular ⟨.polynomial 77,[311, 368, 61],⟨areaIndex (3,5,9),false,(2402/3125)⟩⟩,
   .regular ⟨.polynomial 78,[409, 11, 396],⟨areaIndex (2,3,8),true,(371637/1000000)⟩⟩, .regular ⟨.polynomial 43,[404, 12, 43],⟨areaIndex (2,5,7),true,(383879/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[405, 24, 391],⟨areaIndex (2,5,9),true,(389439/1000000)⟩⟩, .regular ⟨.polynomial 45,[30, 398, 395],⟨areaIndex (3,4,9),true,(66839/200000)⟩⟩,
   .regular ⟨.polynomial 46,[27, 399, 14],⟨areaIndex (3,5,9),true,(221107/500000)⟩⟩, .regular ⟨.polynomial 66,[8],⟨areaIndex (1,2,5),true,(418297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[394, 434, 444, 448, 41, 422, 4],⟨areaIndex (5,6,7),true,(6776/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[391, 53, 20, 442, 452, 10, 41],⟨areaIndex (1,2,8),true,(21429/62500)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(21429/62500)⟩, ⟨areaIndex (5,6,7),true,(6776/15625)⟩, ⟨areaIndex (1,2,5),true,(418297/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(221107/500000)⟩, ⟨areaIndex (3,4,9),true,(66839/200000)⟩, ⟨areaIndex (2,5,9),true,(389439/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(383879/1000000)⟩, ⟨areaIndex (2,3,8),true,(371637/1000000)⟩, ⟨areaIndex (3,5,9),false,(2402/3125)⟩,
   ⟨areaIndex (2,3,4),true,(445161/1000000)⟩, ⟨areaIndex (1,3,9),true,(196067/500000)⟩, ⟨areaIndex (1,2,3),true,(418297/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[391, 20, 57, 443, 15, 429, 424],⟨areaIndex (1,7,8),true,(259879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[392, 21, 58, 444, 15, 11, 424],⟨areaIndex (1,8,9),true,(81567/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,3, true⟩,[389, 419, 431, 34, 18, 450],⟨areaIndex (0,3,7),true,(137897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[390, 420, 432, 35, 54, 25, 446],⟨areaIndex (0,7,8),true,(120419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[391, 421, 433, 36, 6, 324],⟨areaIndex (2,5,7),false,(296773/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[392, 422, 434, 37, 437, 14],⟨areaIndex (3,4,7),true,(18537/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[392, 419, 432, 6, 30, 414, 406],⟨areaIndex (7,8,9),true,(6713/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[388, 24, 5, 433, 458, 448, 19],⟨areaIndex (0,5,8),true,(6397/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[319, 9, 430, 433, 431, 32],⟨areaIndex (1,6,9),true,(5157/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[320, 10, 431, 434, 442, 14, 417],⟨areaIndex (2,6,9),true,(126967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[390, 407, 8, 43, 442, 417, 14],⟨areaIndex (3,4,8),true,(96797/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[391, 408, 9, 44, 52, 320, 411],⟨areaIndex (4,7,8),true,(3757/25000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(3757/25000)⟩, ⟨areaIndex (3,4,8),true,(96797/500000)⟩, ⟨areaIndex (2,6,9),true,(126967/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(5157/50000)⟩, ⟨areaIndex (0,5,8),true,(6397/50000)⟩, ⟨areaIndex (7,8,9),true,(6713/62500)⟩,
   ⟨areaIndex (3,4,7),true,(18537/125000)⟩, ⟨areaIndex (2,5,7),false,(296773/500000)⟩, ⟨areaIndex (0,7,8),true,(120419/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(137897/1000000)⟩, ⟨areaIndex (1,8,9),true,(81567/200000)⟩, ⟨areaIndex (1,7,8),true,(259879/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[332, 43, 18, 429, 332],⟨areaIndex (3,5,7),false,(430121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,1, false⟩,[8, 63, 32, 424, 466, 464, 28],⟨areaIndex (0,1,8),true,(83339/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[388, 414, 417, 8, 34, 415, 411],⟨areaIndex (5,7,8),true,(105323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[23, 33, 418, 46, 54, 38, 5],⟨areaIndex (2,6,7),true,(7239/40000)⟩⟩,
   .support 67 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [21, 392] ⟨areaIndex (2,4,9),true,(30829/125000)⟩, .regular ⟨.polynomial 51,[421, 2],⟨areaIndex (2,3,5),true,(705173/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[461, 10, 38],⟨areaIndex (0,3,5),true,(201379/500000)⟩⟩, .regular ⟨.polynomial 79,[16, 44, 422],⟨areaIndex (0,3,9),true,(407399/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[41, 16, 8],⟨areaIndex (0,4,7),true,(368753/1000000)⟩⟩, .regular ⟨.polynomial 54,[13, 17, 6],⟨areaIndex (0,5,7),true,(176841/500000)⟩⟩,
   .regular ⟨.polynomial 1,[22, 448, 435],⟨areaIndex (1,2,4),true,(16527/31250)⟩⟩, .regular ⟨.polynomial 55,[449, 22, 11],⟨areaIndex (1,4,7),true,(503159/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(503159/1000000)⟩, ⟨areaIndex (1,2,4),true,(16527/31250)⟩, ⟨areaIndex (0,5,7),true,(176841/500000)⟩,
   ⟨areaIndex (0,4,7),true,(368753/1000000)⟩, ⟨areaIndex (0,3,9),true,(407399/1000000)⟩, ⟨areaIndex (0,3,5),true,(201379/500000)⟩,
   ⟨areaIndex (2,3,5),true,(705173/1000000)⟩, ⟨areaIndex (2,4,9),true,(30829/125000)⟩, ⟨areaIndex (2,6,7),true,(7239/40000)⟩,
   ⟨areaIndex (5,7,8),true,(105323/1000000)⟩, ⟨areaIndex (0,1,8),true,(83339/500000)⟩, ⟨areaIndex (3,5,7),false,(430121/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 80,[441, 58, 18],⟨areaIndex (2,3,4),true,(222631/500000)⟩⟩, .regular ⟨.polynomial 56,[442, 9, 430],⟨areaIndex (2,3,6),true,(14679/40000)⟩⟩,
   .regular ⟨.polynomial 69,[437, 45, 11],⟨areaIndex (2,5,7),true,(9599/25000)⟩⟩, .regular ⟨.polynomial 81,[21, 430, 427],⟨areaIndex (3,4,9),true,(41787/125000)⟩⟩,
   .regular ⟨.polynomial 58,[432, 431, 21],⟨areaIndex (3,8,9),true,(9169/31250)⟩⟩, .regular ⟨.polynomial 9,[461, 446, 458, 4, 416],⟨areaIndex (3,4,7),true,(148311/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[7, 430, 6, 13, 411],⟨areaIndex (2,4,7),true,(204271/1000000)⟩⟩, .regular ⟨.polynomial 59,[33, 16, 455, 442, 26],⟨areaIndex (1,5,8),true,(36593/200000)⟩⟩,
   .regular ⟨.polynomial 13,[461, 5, 456, 449, 19],⟨areaIndex (1,2,7),true,(116537/500000)⟩⟩, .regular ⟨.polynomial 13,[462, 6, 457, 450, 403],⟨areaIndex (3,5,7),true,(210473/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[445, 14, 431, 482, 39, 477, 425],⟨areaIndex (2,8,9),true,(203557/1000000)⟩⟩, .regular ⟨.polynomial 71,[46, 474, 17, 485, 466, 481, 420],⟨areaIndex (0,3,6),true,(240583/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(240583/1000000)⟩, ⟨areaIndex (2,8,9),true,(203557/1000000)⟩, ⟨areaIndex (3,5,7),true,(210473/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(116537/500000)⟩, ⟨areaIndex (1,5,8),true,(36593/200000)⟩, ⟨areaIndex (2,4,7),true,(204271/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(148311/1000000)⟩, ⟨areaIndex (3,8,9),true,(9169/31250)⟩, ⟨areaIndex (3,4,9),true,(41787/125000)⟩,
   ⟨areaIndex (2,5,7),true,(9599/25000)⟩, ⟨areaIndex (2,3,6),true,(14679/40000)⟩, ⟨areaIndex (2,3,4),true,(222631/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 20,[9, 486, 460, 482, 3, 475, 421],⟨areaIndex (0,6,7),true,(41743/250000)⟩⟩, .regular ⟨.polynomial 21,[42, 487, 460, 483, 470, 476, 422],⟨areaIndex (0,6,9),true,(14983/100000)⟩⟩,
   .regular ⟨.polynomial 61,[41, 24, 461, 481, 48, 30, 421],⟨areaIndex (0,8,9),true,(191093/1000000)⟩⟩, .regular ⟨.polynomial 72,[18, 454, 439, 487, 52, 456, 358],⟨areaIndex (0,7,9),true,(176713/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[464, 455, 58, 51, 463, 457, 360],⟨areaIndex (1,7,9),true,(25799/125000)⟩⟩, .regular ⟨.polynomial 26,[492, 25, 465, 487, 19, 477, 435],⟨areaIndex (2,5,6),true,(107609/500000)⟩⟩,
   .regular ⟨.polynomial 82,[58, 453, 23, 42, 493, 49, 425],⟨areaIndex (0,2,8),true,(215319/1000000)⟩⟩, .regular ⟨.polynomial 73,[494, 31, 21, 469, 58, 444, 354],⟨areaIndex (0,4,8),true,(24541/250000)⟩⟩,
   .regular ⟨.polynomial 30,[476, 441, 16, 12, 54, 445, 425],⟨areaIndex (3,5,8),true,(7283/40000)⟩⟩, .regular ⟨.polynomial 74,[12, 442, 44, 50, 45, 63, 425],⟨areaIndex (2,7,8),true,(46511/250000)⟩⟩,
   .regular ⟨.polynomial 32,[453, 454, 460, 449, 28, 446, 365],⟨areaIndex (5,7,9),true,(138941/1000000)⟩⟩, .regular ⟨.polynomial 63,[22, 444, 454, 12, 461, 18, 367],⟨areaIndex (4,8,9),true,(156781/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(156781/1000000)⟩, ⟨areaIndex (5,7,9),true,(138941/1000000)⟩, ⟨areaIndex (2,7,8),true,(46511/250000)⟩,
   ⟨areaIndex (3,5,8),true,(7283/40000)⟩, ⟨areaIndex (0,4,8),true,(24541/250000)⟩, ⟨areaIndex (0,2,8),true,(215319/1000000)⟩,
   ⟨areaIndex (2,5,6),true,(107609/500000)⟩, ⟨areaIndex (1,7,9),true,(25799/125000)⟩, ⟨areaIndex (0,7,9),true,(176713/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(191093/1000000)⟩, ⟨areaIndex (0,6,9),true,(14983/100000)⟩, ⟨areaIndex (0,6,7),true,(41743/250000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 75,[498, 12, 478],⟨areaIndex (0,1,3),true,(426583/1000000)⟩⟩, .regular ⟨.polynomial 33,[499, 12, 471],⟨areaIndex (0,1,7),true,(88243/250000)⟩⟩,
   .regular ⟨.polynomial 34,[500, 12, 41],⟨areaIndex (0,1,9),true,(34597/100000)⟩⟩, .regular ⟨.polynomial 64,[7, 12, 3],⟨areaIndex (0,4,9),true,(223019/500000)⟩⟩,
   .regular ⟨.polynomial 65,[44, 13, 449],⟨areaIndex (0,5,9),true,(412033/1000000)⟩⟩, .regular ⟨.polynomial 39,[20, 482, 470],⟨areaIndex (1,2,3),true,(209537/500000)⟩⟩,
   .regular ⟨.polynomial 41,[483, 13, 457],⟨areaIndex (1,3,9),true,(49049/125000)⟩⟩, .regular ⟨.polynomial 76,[472, 24, 25],⟨areaIndex (2,3,4),true,(222791/500000)⟩⟩,
   .regular ⟨.polynomial 77,[376, 433, 61],⟨areaIndex (3,5,9),false,(768367/1000000)⟩⟩, .regular ⟨.polynomial 78,[474, 11, 461],⟨areaIndex (2,3,8),true,(93011/250000)⟩⟩,
   .regular ⟨.polynomial 43,[469, 12, 43],⟨areaIndex (2,5,7),true,(384367/1000000)⟩⟩, .regular ⟨.polynomial 44,[470, 24, 456],⟨areaIndex (2,5,9),true,(389557/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(389557/1000000)⟩, ⟨areaIndex (2,5,7),true,(384367/1000000)⟩, ⟨areaIndex (2,3,8),true,(93011/250000)⟩,
   ⟨areaIndex (3,5,9),false,(768367/1000000)⟩, ⟨areaIndex (2,3,4),true,(222791/500000)⟩, ⟨areaIndex (1,3,9),true,(49049/125000)⟩,
   ⟨areaIndex (1,2,3),true,(209537/500000)⟩, ⟨areaIndex (0,5,9),true,(412033/1000000)⟩, ⟨areaIndex (0,4,9),true,(223019/500000)⟩,
   ⟨areaIndex (0,1,9),true,(34597/100000)⟩, ⟨areaIndex (0,1,7),true,(88243/250000)⟩, ⟨areaIndex (0,1,3),true,(426583/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 45,[30, 463, 460],⟨areaIndex (3,4,9),true,(334311/1000000)⟩⟩, .regular ⟨.polynomial 46,[27, 464, 14],⟨areaIndex (3,5,9),true,(221207/500000)⟩⟩,
   .regular ⟨.polynomial 66,[8],⟨areaIndex (1,2,5),true,(209537/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[459, 499, 509, 513, 41, 487, 4],⟨areaIndex (5,6,7),true,(433981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[456, 53, 20, 507, 517, 10, 41],⟨areaIndex (1,2,8),true,(343107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[456, 20, 57, 508, 15, 494, 489],⟨areaIndex (1,7,8),true,(260053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[457, 21, 58, 509, 15, 11, 489],⟨areaIndex (1,8,9),true,(10199/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,3, true⟩,[454, 484, 496, 34, 18, 515],⟨areaIndex (0,3,7),true,(17241/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[455, 485, 497, 35, 54, 25, 511],⟨areaIndex (0,7,8),true,(120521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[456, 486, 498, 36, 6, 389],⟨areaIndex (2,5,7),false,(593437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[457, 487, 499, 37, 502, 14],⟨areaIndex (3,4,7),true,(37089/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[457, 484, 497, 6, 30, 479, 471],⟨areaIndex (7,8,9),true,(107441/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(107441/1000000)⟩, ⟨areaIndex (3,4,7),true,(37089/250000)⟩, ⟨areaIndex (2,5,7),false,(593437/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(120521/1000000)⟩, ⟨areaIndex (0,3,7),true,(17241/125000)⟩, ⟨areaIndex (1,8,9),true,(10199/25000)⟩,
   ⟨areaIndex (1,7,8),true,(260053/1000000)⟩, ⟨areaIndex (1,2,8),true,(343107/1000000)⟩, ⟨areaIndex (5,6,7),true,(433981/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(209537/500000)⟩, ⟨areaIndex (3,5,9),true,(221207/500000)⟩, ⟨areaIndex (3,4,9),true,(334311/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[453, 24, 5, 498, 523, 513, 19],⟨areaIndex (0,5,8),true,(15997/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[384, 9, 495, 498, 496, 32],⟨areaIndex (1,6,9),true,(10317/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[385, 10, 496, 499, 507, 14, 482],⟨areaIndex (2,6,9),true,(6349/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[455, 472, 8, 43, 507, 482, 14],⟨areaIndex (3,4,8),true,(193727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[456, 473, 9, 44, 52, 385, 476],⟨areaIndex (4,7,8),true,(2349/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[397, 43, 18, 494, 397],⟨areaIndex (3,5,7),false,(429633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,1, false⟩,[8, 63, 32, 489, 531, 529, 28],⟨areaIndex (0,1,8),true,(5211/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[453, 479, 482, 8, 34, 480, 476],⟨areaIndex (5,7,8),true,(105359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[23, 33, 483, 46, 54, 38, 5],⟨areaIndex (2,6,7),true,(181057/1000000)⟩⟩, .support 67 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [21, 457] ⟨areaIndex (2,4,9),true,(246707/1000000)⟩,
   .regular ⟨.polynomial 51,[486, 2],⟨areaIndex (2,3,5),true,(705209/1000000)⟩⟩, .regular ⟨.polynomial 53,[526, 10, 38],⟨areaIndex (0,3,5),true,(403051/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(403051/1000000)⟩, ⟨areaIndex (2,3,5),true,(705209/1000000)⟩, ⟨areaIndex (2,4,9),true,(246707/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(181057/1000000)⟩, ⟨areaIndex (5,7,8),true,(105359/1000000)⟩, ⟨areaIndex (0,1,8),true,(5211/31250)⟩,
   ⟨areaIndex (3,5,7),false,(429633/1000000)⟩, ⟨areaIndex (4,7,8),true,(2349/15625)⟩, ⟨areaIndex (3,4,8),true,(193727/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(6349/50000)⟩, ⟨areaIndex (1,6,9),true,(10317/100000)⟩, ⟨areaIndex (0,5,8),true,(15997/125000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 79,[16, 44, 487],⟨areaIndex (0,3,9),true,(407641/1000000)⟩⟩, .regular ⟨.polynomial 68,[41, 16, 8],⟨areaIndex (0,4,7),true,(369021/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[13, 17, 6],⟨areaIndex (0,5,7),true,(5529/15625)⟩⟩, .regular ⟨.polynomial 1,[22, 513, 500],⟨areaIndex (1,2,4),true,(529107/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[514, 22, 11],⟨areaIndex (1,4,7),true,(503389/1000000)⟩⟩, .regular ⟨.polynomial 80,[506, 58, 18],⟨areaIndex (2,3,4),true,(445627/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[507, 9, 495],⟨areaIndex (2,3,6),true,(367057/1000000)⟩⟩, .regular ⟨.polynomial 69,[502, 45, 11],⟨areaIndex (2,5,7),true,(384403/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[21, 495, 492],⟨areaIndex (3,4,9),true,(83589/250000)⟩⟩, .regular ⟨.polynomial 58,[497, 496, 21],⟨areaIndex (3,8,9),true,(293441/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[526, 511, 523, 4, 481],⟨areaIndex (3,4,7),true,(74181/500000)⟩⟩, .regular ⟨.polynomial 70,[7, 495, 6, 13, 476],⟨areaIndex (2,4,7),true,(204409/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(204409/1000000)⟩, ⟨areaIndex (3,4,7),true,(74181/500000)⟩, ⟨areaIndex (3,8,9),true,(293441/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(83589/250000)⟩, ⟨areaIndex (2,5,7),true,(384403/1000000)⟩, ⟨areaIndex (2,3,6),true,(367057/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(445627/1000000)⟩, ⟨areaIndex (1,4,7),true,(503389/1000000)⟩, ⟨areaIndex (1,2,4),true,(529107/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(5529/15625)⟩, ⟨areaIndex (0,4,7),true,(369021/1000000)⟩, ⟨areaIndex (0,3,9),true,(407641/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 59,[33, 16, 520, 507, 26],⟨areaIndex (1,5,8),true,(91581/500000)⟩⟩, .regular ⟨.polynomial 13,[526, 5, 521, 514, 19],⟨areaIndex (1,2,7),true,(46687/200000)⟩⟩,
   .regular ⟨.polynomial 13,[527, 6, 522, 515, 468],⟨areaIndex (3,5,7),true,(210559/1000000)⟩⟩, .regular ⟨.polynomial 19,[510, 14, 496, 547, 39, 542, 490],⟨areaIndex (2,8,9),true,(203611/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[46, 539, 17, 550, 531, 546, 485],⟨areaIndex (0,3,6),true,(240687/1000000)⟩⟩, .regular ⟨.polynomial 20,[9, 551, 525, 547, 3, 540, 486],⟨areaIndex (0,6,7),true,(83537/500000)⟩⟩,
   .regular ⟨.polynomial 21,[42, 552, 525, 548, 535, 541, 487],⟨areaIndex (0,6,9),true,(29969/200000)⟩⟩, .regular ⟨.polynomial 61,[41, 24, 526, 546, 48, 30, 486],⟨areaIndex (0,8,9),true,(23901/125000)⟩⟩,
   .regular ⟨.polynomial 72,[18, 519, 504, 552, 52, 521, 423],⟨areaIndex (0,7,9),true,(176809/1000000)⟩⟩, .regular ⟨.polynomial 25,[529, 520, 58, 51, 528, 522, 425],⟨areaIndex (1,7,9),true,(51629/250000)⟩⟩,
   .regular ⟨.polynomial 26,[557, 25, 530, 552, 19, 542, 500],⟨areaIndex (2,5,6),true,(215263/1000000)⟩⟩, .regular ⟨.polynomial 82,[58, 518, 23, 42, 558, 49, 490],⟨areaIndex (0,2,8),true,(215579/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(215579/1000000)⟩, ⟨areaIndex (2,5,6),true,(215263/1000000)⟩, ⟨areaIndex (1,7,9),true,(51629/250000)⟩,
   ⟨areaIndex (0,7,9),true,(176809/1000000)⟩, ⟨areaIndex (0,8,9),true,(23901/125000)⟩, ⟨areaIndex (0,6,9),true,(29969/200000)⟩,
   ⟨areaIndex (0,6,7),true,(83537/500000)⟩, ⟨areaIndex (0,3,6),true,(240687/1000000)⟩, ⟨areaIndex (2,8,9),true,(203611/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(210559/1000000)⟩, ⟨areaIndex (1,2,7),true,(46687/200000)⟩, ⟨areaIndex (1,5,8),true,(91581/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 73,[559, 31, 21, 534, 58, 509, 419],⟨areaIndex (0,4,8),true,(12277/125000)⟩⟩, .regular ⟨.polynomial 30,[541, 506, 16, 12, 54, 510, 490],⟨areaIndex (3,5,8),true,(91097/500000)⟩⟩,
   .regular ⟨.polynomial 74,[12, 507, 44, 50, 45, 63, 490],⟨areaIndex (2,7,8),true,(186229/1000000)⟩⟩, .regular ⟨.polynomial 32,[518, 519, 525, 514, 28, 511, 430],⟨areaIndex (5,7,9),true,(69473/500000)⟩⟩,
   .regular ⟨.polynomial 63,[22, 509, 519, 12, 526, 18, 432],⟨areaIndex (4,8,9),true,(78417/500000)⟩⟩, .regular ⟨.polynomial 75,[563, 12, 543],⟨areaIndex (0,1,3),true,(426687/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[564, 12, 536],⟨areaIndex (0,1,7),true,(176537/500000)⟩⟩, .regular ⟨.polynomial 34,[565, 12, 41],⟨areaIndex (0,1,9),true,(69203/200000)⟩⟩,
   .regular ⟨.polynomial 65,[43, 12, 513],⟨areaIndex (0,5,9),true,(51523/125000)⟩⟩, .regular ⟨.polynomial 39,[19, 546, 534],⟨areaIndex (1,2,3),true,(83887/200000)⟩⟩,
   .regular ⟨.polynomial 41,[547, 12, 521],⟨areaIndex (1,3,9),true,(98129/250000)⟩⟩, .regular ⟨.polynomial 76,[536, 23, 24],⟨areaIndex (2,3,4),true,(445771/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(445771/1000000)⟩, ⟨areaIndex (1,3,9),true,(98129/250000)⟩, ⟨areaIndex (1,2,3),true,(83887/200000)⟩,
   ⟨areaIndex (0,5,9),true,(51523/125000)⟩, ⟨areaIndex (0,1,9),true,(69203/200000)⟩, ⟨areaIndex (0,1,7),true,(176537/500000)⟩,
   ⟨areaIndex (0,1,3),true,(426687/1000000)⟩, ⟨areaIndex (4,8,9),true,(78417/500000)⟩, ⟨areaIndex (5,7,9),true,(69473/500000)⟩,
   ⟨areaIndex (2,7,8),true,(186229/1000000)⟩, ⟨areaIndex (3,5,8),true,(91097/500000)⟩, ⟨areaIndex (0,4,8),true,(12277/125000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 77,[440, 497, 60],⟨areaIndex (3,5,9),false,(768249/1000000)⟩⟩, .regular ⟨.polynomial 43,[532, 10, 41],⟨areaIndex (2,5,7),true,(96147/250000)⟩⟩,
   .regular ⟨.polynomial 44,[533, 22, 519],⟨areaIndex (2,5,9),true,(389611/1000000)⟩⟩, .regular ⟨.polynomial 45,[28, 526, 523],⟨areaIndex (3,4,9),true,(167181/500000)⟩⟩,
   .regular ⟨.polynomial 46,[25, 527, 12],⟨areaIndex (3,5,9),true,(88501/200000)⟩⟩, .regular ⟨.polynomial 66,[7],⟨areaIndex (1,2,5),true,(83887/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[522, 562, 572, 576, 39, 550, 4],⟨areaIndex (5,6,7),true,(27133/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[519, 51, 18, 570, 580, 9, 39],⟨areaIndex (1,2,8),true,(17161/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[519, 18, 55, 571, 13, 557, 552],⟨areaIndex (1,7,8),true,(260133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[520, 19, 56, 572, 13, 10, 552],⟨areaIndex (1,8,9),true,(408017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,3, true⟩,[517, 547, 559, 32, 16, 578],⟨areaIndex (0,3,7),true,(68971/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[518, 548, 560, 33, 52, 23, 574],⟨areaIndex (0,7,8),true,(15071/125000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(15071/125000)⟩, ⟨areaIndex (0,3,7),true,(68971/500000)⟩, ⟨areaIndex (1,8,9),true,(408017/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(260133/1000000)⟩, ⟨areaIndex (1,2,8),true,(17161/50000)⟩, ⟨areaIndex (5,6,7),true,(27133/62500)⟩,
   ⟨areaIndex (1,2,5),true,(83887/200000)⟩, ⟨areaIndex (3,5,9),true,(88501/200000)⟩, ⟨areaIndex (3,4,9),true,(167181/500000)⟩,
   ⟨areaIndex (2,5,9),true,(389611/1000000)⟩, ⟨areaIndex (2,5,7),true,(96147/250000)⟩, ⟨areaIndex (3,5,9),false,(768249/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[519, 549, 561, 34, 6, 452],⟨areaIndex (2,5,7),false,(296693/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[520, 550, 562, 35, 565, 13],⟨areaIndex (3,4,7),true,(74191/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[520, 547, 560, 6, 28, 542, 534],⟨areaIndex (7,8,9),true,(107457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[516, 22, 5, 561, 586, 576, 18],⟨areaIndex (0,5,8),true,(127993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[447, 9, 558, 561, 559, 30],⟨areaIndex (1,6,9),true,(6449/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[448, 10, 559, 562, 570, 14, 545],⟨areaIndex (2,6,9),true,(63493/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[518, 535, 8, 41, 570, 545, 14],⟨areaIndex (3,4,8),true,(193789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[519, 536, 9, 42, 50, 448, 539],⟨areaIndex (4,7,8),true,(150361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[460, 41, 18, 557, 460],⟨areaIndex (3,5,7),false,(107353/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,1, false⟩,[8, 61, 30, 552, 594, 592, 26],⟨areaIndex (0,1,8),true,(83393/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[516, 542, 545, 8, 32, 543, 539],⟨areaIndex (5,7,8),true,(843/8000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[22, 31, 546, 44, 52, 36, 5],⟨areaIndex (2,6,7),true,(181091/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(181091/1000000)⟩, ⟨areaIndex (5,7,8),true,(843/8000)⟩, ⟨areaIndex (0,1,8),true,(83393/500000)⟩,
   ⟨areaIndex (3,5,7),false,(107353/250000)⟩, ⟨areaIndex (4,7,8),true,(150361/1000000)⟩, ⟨areaIndex (3,4,8),true,(193789/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(63493/500000)⟩, ⟨areaIndex (1,6,9),true,(6449/62500)⟩, ⟨areaIndex (0,5,8),true,(127993/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(107457/1000000)⟩, ⟨areaIndex (3,4,7),true,(74191/500000)⟩, ⟨areaIndex (2,5,7),false,(296693/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.support 67 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [21, 520] ⟨areaIndex (2,4,9),true,(246741/1000000)⟩, .regular ⟨.polynomial 51,[549, 2],⟨areaIndex (2,3,5),true,(28209/40000)⟩⟩,
   .regular ⟨.polynomial 79,[15, 41, 549],⟨areaIndex (0,3,9),true,(407751/1000000)⟩⟩, .regular ⟨.polynomial 54,[11, 15, 4],⟨areaIndex (0,5,7),true,(22121/62500)⟩⟩,
   .regular ⟨.polynomial 1,[20, 574, 561],⟨areaIndex (1,2,4),true,(26461/50000)⟩⟩, .regular ⟨.polynomial 55,[575, 20, 9],⟨areaIndex (1,4,7),true,(251747/500000)⟩⟩,
   .regular ⟨.polynomial 80,[567, 54, 16],⟨areaIndex (2,3,4),true,(445791/1000000)⟩⟩, .regular ⟨.polynomial 56,[568, 7, 556],⟨areaIndex (2,3,6),true,(367091/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[563, 41, 9],⟨areaIndex (2,5,7),true,(96151/250000)⟩⟩, .regular ⟨.polynomial 81,[19, 556, 553],⟨areaIndex (3,4,9),true,(167191/500000)⟩⟩,
   .regular ⟨.polynomial 58,[558, 557, 19],⟨areaIndex (3,8,9),true,(293457/1000000)⟩⟩, .regular ⟨.polynomial 9,[587, 572, 584, 4, 542],⟨areaIndex (3,4,7),true,(29677/200000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(29677/200000)⟩, ⟨areaIndex (3,8,9),true,(293457/1000000)⟩, ⟨areaIndex (3,4,9),true,(167191/500000)⟩,
   ⟨areaIndex (2,5,7),true,(96151/250000)⟩, ⟨areaIndex (2,3,6),true,(367091/1000000)⟩, ⟨areaIndex (2,3,4),true,(445791/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(251747/500000)⟩, ⟨areaIndex (1,2,4),true,(26461/50000)⟩, ⟨areaIndex (0,5,7),true,(22121/62500)⟩,
   ⟨areaIndex (0,3,9),true,(407751/1000000)⟩, ⟨areaIndex (2,3,5),true,(28209/40000)⟩, ⟨areaIndex (2,4,9),true,(246741/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 70,[7, 556, 6, 11, 537],⟨areaIndex (2,4,7),true,(25559/125000)⟩⟩, .regular ⟨.polynomial 59,[31, 14, 581, 568, 24],⟨areaIndex (1,5,8),true,(183253/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[587, 5, 582, 575, 17],⟨areaIndex (1,2,7),true,(116799/500000)⟩⟩, .regular ⟨.polynomial 13,[588, 6, 583, 576, 529],⟨areaIndex (3,5,7),true,(105299/500000)⟩⟩,
   .regular ⟨.polynomial 19,[571, 13, 557, 608, 37, 603, 551],⟨areaIndex (2,8,9),true,(50909/250000)⟩⟩, .regular ⟨.polynomial 71,[43, 600, 15, 611, 592, 607, 546],⟨areaIndex (0,3,6),true,(48147/200000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 612, 586, 608, 3, 601, 547],⟨areaIndex (0,6,7),true,(2089/12500)⟩⟩, .regular ⟨.polynomial 21,[40, 613, 586, 609, 596, 602, 548],⟨areaIndex (0,6,9),true,(37463/250000)⟩⟩,
   .regular ⟨.polynomial 61,[39, 22, 587, 607, 45, 28, 547],⟨areaIndex (0,8,9),true,(191261/1000000)⟩⟩, .regular ⟨.polynomial 25,[589, 580, 53, 47, 588, 582, 485],⟨areaIndex (1,7,9),true,(103287/500000)⟩⟩,
   .regular ⟨.polynomial 26,[617, 22, 590, 612, 18, 602, 560],⟨areaIndex (2,5,6),true,(215283/1000000)⟩⟩, .regular ⟨.polynomial 73,[618, 27, 19, 593, 52, 568, 478],⟨areaIndex (0,4,8),true,(307/3125)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(307/3125)⟩, ⟨areaIndex (2,5,6),true,(215283/1000000)⟩, ⟨areaIndex (1,7,9),true,(103287/500000)⟩,
   ⟨areaIndex (0,8,9),true,(191261/1000000)⟩, ⟨areaIndex (0,6,9),true,(37463/250000)⟩, ⟨areaIndex (0,6,7),true,(2089/12500)⟩,
   ⟨areaIndex (0,3,6),true,(48147/200000)⟩, ⟨areaIndex (2,8,9),true,(50909/250000)⟩, ⟨areaIndex (3,5,7),true,(105299/500000)⟩,
   ⟨areaIndex (1,2,7),true,(116799/500000)⟩, ⟨areaIndex (1,5,8),true,(183253/1000000)⟩, ⟨areaIndex (2,4,7),true,(25559/125000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 30,[600, 565, 14, 10, 49, 569, 549],⟨areaIndex (3,5,8),true,(182249/1000000)⟩⟩, .regular ⟨.polynomial 74,[10, 566, 40, 46, 41, 57, 549],⟨areaIndex (2,7,8),true,(93157/500000)⟩⟩,
   .regular ⟨.polynomial 32,[577, 578, 584, 573, 24, 570, 489],⟨areaIndex (5,7,9),true,(34737/250000)⟩⟩, .regular ⟨.polynomial 63,[20, 568, 578, 10, 585, 16, 491],⟨areaIndex (4,8,9),true,(156859/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[622, 10, 602],⟨areaIndex (0,1,3),true,(85347/200000)⟩⟩, .regular ⟨.polynomial 33,[623, 10, 595],⟨areaIndex (0,1,7),true,(2207/6250)⟩⟩,
   .regular ⟨.polynomial 34,[624, 10, 37],⟨areaIndex (0,1,9),true,(86509/250000)⟩⟩, .regular ⟨.polynomial 65,[39, 10, 572],⟨areaIndex (0,5,9),true,(206127/500000)⟩⟩,
   .regular ⟨.polynomial 39,[17, 605, 593],⟨areaIndex (1,2,3),true,(209799/500000)⟩⟩, .regular ⟨.polynomial 41,[606, 11, 580],⟨areaIndex (1,3,9),true,(196287/500000)⟩⟩,
   .regular ⟨.polynomial 76,[595, 21, 22],⟨areaIndex (2,3,4),true,(445857/1000000)⟩⟩, .regular ⟨.polynomial 77,[499, 556, 56],⟨areaIndex (3,5,9),false,(153639/200000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(153639/200000)⟩, ⟨areaIndex (2,3,4),true,(445857/1000000)⟩, ⟨areaIndex (1,3,9),true,(196287/500000)⟩,
   ⟨areaIndex (1,2,3),true,(209799/500000)⟩, ⟨areaIndex (0,5,9),true,(206127/500000)⟩, ⟨areaIndex (0,1,9),true,(86509/250000)⟩,
   ⟨areaIndex (0,1,7),true,(2207/6250)⟩, ⟨areaIndex (0,1,3),true,(85347/200000)⟩, ⟨areaIndex (4,8,9),true,(156859/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(34737/250000)⟩, ⟨areaIndex (2,7,8),true,(93157/500000)⟩, ⟨areaIndex (3,5,8),true,(182249/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 78,[597, 10, 584],⟨areaIndex (2,3,8),true,(186157/500000)⟩⟩, .regular ⟨.polynomial 43,[592, 11, 38],⟨areaIndex (2,5,7),true,(384689/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[593, 21, 579],⟨areaIndex (2,5,9),true,(97409/250000)⟩⟩, .regular ⟨.polynomial 46,[23, 586, 12],⟨areaIndex (3,5,9),true,(221273/500000)⟩⟩,
   .regular ⟨.polynomial 66,[7],⟨areaIndex (1,2,5),true,(209799/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[581, 621, 631, 635, 37, 609, 3],⟨areaIndex (5,6,7),true,(86839/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[578, 47, 18, 629, 639, 9, 37],⟨areaIndex (1,2,8),true,(42909/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[578, 18, 51, 630, 13, 616, 611],⟨areaIndex (1,7,8),true,(260169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[579, 19, 52, 631, 13, 10, 611],⟨areaIndex (1,8,9),true,(102011/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[576, 606, 618, 30, 4, 509],⟨areaIndex (2,5,7),false,(593363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[577, 607, 619, 31, 622, 11],⟨areaIndex (3,4,7),true,(74197/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[572, 19, 2, 617, 642, 632, 15],⟨areaIndex (0,5,8),true,(16/125)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(16/125)⟩, ⟨areaIndex (3,4,7),true,(74197/500000)⟩, ⟨areaIndex (2,5,7),false,(593363/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(102011/250000)⟩, ⟨areaIndex (1,7,8),true,(260169/1000000)⟩, ⟨areaIndex (1,2,8),true,(42909/125000)⟩,
   ⟨areaIndex (5,6,7),true,(86839/200000)⟩, ⟨areaIndex (1,2,5),true,(209799/500000)⟩, ⟨areaIndex (3,5,9),true,(221273/500000)⟩,
   ⟨areaIndex (2,5,9),true,(97409/250000)⟩, ⟨areaIndex (2,5,7),true,(384689/1000000)⟩, ⟨areaIndex (2,3,8),true,(186157/500000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[503, 6, 614, 617, 615, 26],⟨areaIndex (1,6,9),true,(10319/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[504, 7, 615, 618, 626, 10, 601],⟨areaIndex (2,6,9),true,(126989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[574, 591, 5, 36, 44, 503, 594],⟨areaIndex (4,7,8),true,(150373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[515, 35, 13, 612, 515],⟨areaIndex (3,5,7),false,(429311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,1, false⟩,[6, 53, 26, 607, 649, 647, 22],⟨areaIndex (0,1,8),true,(166801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[571, 597, 600, 6, 28, 598, 594],⟨areaIndex (5,7,8),true,(105383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[18, 27, 601, 38, 46, 31, 4],⟨areaIndex (2,6,7),true,(90553/500000)⟩⟩, .support 67 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [16, 575] ⟨areaIndex (2,4,9),true,(246757/1000000)⟩,
   .regular ⟨.polynomial 53,[643, 8, 31],⟨areaIndex (0,3,5),true,(403249/1000000)⟩⟩, .regular ⟨.polynomial 1,[14, 627, 614],⟨areaIndex (1,2,4),true,(66159/125000)⟩⟩,
   .regular ⟨.polynomial 55,[628, 14, 7],⟨areaIndex (1,4,7),true,(251771/500000)⟩⟩, .regular ⟨.polynomial 80,[620, 46, 12],⟨areaIndex (2,3,4),true,(222933/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(222933/500000)⟩, ⟨areaIndex (1,4,7),true,(251771/500000)⟩, ⟨areaIndex (1,2,4),true,(66159/125000)⟩,
   ⟨areaIndex (0,3,5),true,(403249/1000000)⟩, ⟨areaIndex (2,4,9),true,(246757/1000000)⟩, ⟨areaIndex (2,6,7),true,(90553/500000)⟩,
   ⟨areaIndex (5,7,8),true,(105383/1000000)⟩, ⟨areaIndex (0,1,8),true,(166801/1000000)⟩, ⟨areaIndex (3,5,7),false,(429311/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(150373/1000000)⟩, ⟨areaIndex (2,6,9),true,(126989/1000000)⟩, ⟨areaIndex (1,6,9),true,(10319/100000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 56,[621, 5, 609],⟨areaIndex (2,3,6),true,(183553/500000)⟩⟩, .regular ⟨.polynomial 69,[616, 35, 7],⟨areaIndex (2,5,7),true,(384697/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[15, 609, 606],⟨areaIndex (3,4,9),true,(167197/500000)⟩⟩, .regular ⟨.polynomial 9,[639, 624, 636, 3, 594],⟨areaIndex (3,4,7),true,(29679/200000)⟩⟩,
   .regular ⟨.polynomial 70,[6, 608, 5, 8, 589],⟨areaIndex (2,4,7),true,(204501/1000000)⟩⟩, .regular ⟨.polynomial 59,[24, 11, 633, 620, 19],⟨areaIndex (1,5,8),true,(36659/200000)⟩⟩,
   .regular ⟨.polynomial 13,[639, 4, 634, 627, 14],⟨areaIndex (1,2,7),true,(116837/500000)⟩⟩, .regular ⟨.polynomial 21,[28, 661, 634, 657, 644, 650, 596],⟨areaIndex (0,6,9),true,(29971/200000)⟩⟩,
   .regular ⟨.polynomial 61,[28, 15, 635, 655, 34, 20, 595],⟨areaIndex (0,8,9),true,(38257/200000)⟩⟩, .regular ⟨.polynomial 25,[637, 628, 42, 36, 636, 630, 533],⟨areaIndex (1,7,9),true,(1033/5000)⟩⟩,
   .regular ⟨.polynomial 82,[41, 625, 13, 27, 665, 33, 597],⟨areaIndex (0,2,8),true,(43151/200000)⟩⟩, .regular ⟨.polynomial 30,[647, 612, 8, 5, 37, 616, 596],⟨areaIndex (3,5,8),true,(7291/40000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(7291/40000)⟩, ⟨areaIndex (0,2,8),true,(43151/200000)⟩, ⟨areaIndex (1,7,9),true,(1033/5000)⟩,
   ⟨areaIndex (0,8,9),true,(38257/200000)⟩, ⟨areaIndex (0,6,9),true,(29971/200000)⟩, ⟨areaIndex (1,2,7),true,(116837/500000)⟩,
   ⟨areaIndex (1,5,8),true,(36659/200000)⟩, ⟨areaIndex (2,4,7),true,(204501/1000000)⟩, ⟨areaIndex (3,4,7),true,(29679/200000)⟩,
   ⟨areaIndex (3,4,9),true,(167197/500000)⟩, ⟨areaIndex (2,5,7),true,(384697/1000000)⟩, ⟨areaIndex (2,3,6),true,(183553/500000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 34,[666, 4, 23],⟨areaIndex (0,1,9),true,(69209/200000)⟩⟩, .regular ⟨.polynomial 65,[25, 4, 614],⟨areaIndex (0,5,9),true,(82457/200000)⟩⟩,
   .regular ⟨.polynomial 41,[647, 4, 621],⟨areaIndex (1,3,9),true,(1963/5000)⟩⟩, .regular ⟨.polynomial 76,[636, 10, 11],⟨areaIndex (2,3,4),true,(55737/125000)⟩⟩,
   .regular ⟨.polynomial 45,[12, 623, 620],⟨areaIndex (3,4,9),true,(66879/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[612, 5, 29, 664, 4, 2, 644],⟨areaIndex (1,8,9),true,(51007/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[609, 639, 651, 11, 25, 7, 665],⟨areaIndex (0,7,8),true,(120599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[610, 640, 652, 12, 655, 3],⟨areaIndex (3,4,7),true,(371/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[604, 621, 2, 14, 656, 631, 3],⟨areaIndex (3,4,8),true,(193831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[599, 625, 628, 1, 9, 626, 622],⟨areaIndex (5,7,8),true,(52693/500000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(52693/500000)⟩, ⟨areaIndex (3,4,8),true,(193831/1000000)⟩, ⟨areaIndex (3,4,7),true,(371/2500)⟩,
   ⟨areaIndex (0,7,8),true,(120599/1000000)⟩, ⟨areaIndex (1,8,9),true,(51007/125000)⟩, ⟨areaIndex (3,4,9),true,(66879/200000)⟩,
   ⟨areaIndex (2,3,4),true,(55737/125000)⟩, ⟨areaIndex (1,3,9),true,(1963/5000)⟩, ⟨areaIndex (0,5,9),true,(82457/200000)⟩,
   ⟨areaIndex (0,1,9),true,(69209/200000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,3,5),false,(154483/250000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(82457/200000)⟩, ⟨areaIndex (0,7,8),true,(120599/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(66159/125000)⟩, ⟨areaIndex (1,3,9),true,(1963/5000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(1033/5000)⟩, ⟨areaIndex (2,3,6),true,(183553/500000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(193831/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(52693/500000)⟩]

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
  have hsub : exported.all (state49.contains) = true := by decide +kernel
  intro e he
  exact hb50 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmplhmStage1
