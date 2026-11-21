module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmpmpmpmp-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpmpmpmpStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((25699/200000),(61351/100000)), ((106711/1000000),(14853/50000)), ((93/250),(881577/1000000)), ((208219/500000),(907/1000)), ((106711/1000000),(14853/50000)), ((60679/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((294683/1000000),(725727/1000000)), ((38773/200000),(160501/250000)), ((17969/40000),(907/1000)), ((175423/500000),(215059/250000)), ((557633/1000000),(1)), ((24003/200000),(36817/62500))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (2,4,7) false,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (4,7,9) true,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (0,2,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,2,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (3,5,7) true, Bracket.fact (2,4,8) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,8,9),false,(4247680397/8000000000)⟩, ⟨areaIndex (2,7,9),false,(28045236989/62500000000)⟩,
   ⟨areaIndex (2,5,9),false,(13236481/15625000)⟩, ⟨areaIndex (2,4,9),false,(49017145113/62500000000)⟩, ⟨areaIndex (2,3,9),false,(24711329/50000000)⟩,
   ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(868617123/1000000000)⟩, ⟨areaIndex (1,5,9),false,(59759341387/62500000000)⟩,
   ⟨areaIndex (1,4,9),false,(893289/1000000)⟩, ⟨areaIndex (1,3,9),false,(140601008733/200000000000)⟩, ⟨areaIndex (1,3,5),false,(990075877/1000000000)⟩,
   ⟨areaIndex (1,3,4),false,(893289/1000000)⟩, ⟨areaIndex (1,2,4),false,(387433/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,8,9),false,(18485809/25000000)⟩, ⟨areaIndex (0,5,9),false,(174301/200000)⟩, ⟨areaIndex (0,4,9),false,(546265043/625000000)⟩,
   ⟨areaIndex (0,3,5),false,(174301/200000)⟩, ⟨areaIndex (0,3,4),false,(840778314527/1000000000000)⟩, ⟨areaIndex (0,2,9),false,(75552383/125000000)⟩,
   ⟨areaIndex (0,2,4),false,(161293897617/200000000000)⟩, ⟨areaIndex (0,2,3),false,(87224403373/100000000000)⟩, ⟨areaIndex (0,1,8),false,(15743649889/25000000000)⟩,
   ⟨areaIndex (0,1,5),false,(2588892753/10000000000)⟩, ⟨areaIndex (0,1,4),false,(14853/50000)⟩, ⟨areaIndex (0,1,3),false,(3503470697/5000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(106711/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(106711/1000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(35147/50000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(166839559/1600000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(20924254561/100000000000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(106711/1000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (4247680397/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,7,9) false false
      [((-1),[8, 13]), ((1),[2, 13]), ((1),[9, 12]), ((-1),[2, 9])] (28045236989/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (13236481/15625000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (49017145113/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (24711329/50000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (868617123/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (59759341387/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (893289/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140601008733/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (990075877/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (893289/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387433/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (18485809/25000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (174301/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (546265043/625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (174301/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (840778314527/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (75552383/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (161293897617/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (87224403373/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (15743649889/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (2588892753/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (14853/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (3503470697/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (106711/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (106711/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (35147/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (166839559/1600000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (20924254561/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (106711/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,3,4) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (2,3,4) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,1,2,3,7⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 8 2 3 4 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 4 0 3 5 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 4 1 3 5 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 4 1 3 7 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 7 1 3 4 5

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 3 5 0 2 4 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 7 8 1 2 3 4

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,1,3,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,2,3,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,2,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,3,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,4,7,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,4,7,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,5,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (0,1,8) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,3,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (1,3,5) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (1,5,8) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (2,4,8) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (3,4,7) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (3,5,7) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 0 3 1 5 7 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 2 3 4 5 7 9

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 3 5 0 2 4 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 3 5 1 2 4 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (0,3,4,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (2,4,7,9)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (2,5,7,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (3,5,7,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def terms42 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation43 : Relation := .fan (0,1,3) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 2 7 0 1 3 4

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (0,1,3,4)

def clause46 : Clause := [(relation46.index facts false).getD []]

def terms47 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation48 : Relation := .six 7 9 2 3 4 5

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 0 7 2 3 4 5

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (1,5,7,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (2,3,4,7)

def clause51 : Clause := [(relation51.index facts true).getD []]

def terms52 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation53 : Relation := .six 8 9 2 3 4 5

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (3,5,8,9)

def clause54 : Clause := [(relation54.index facts false).getD []]

def terms55 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation56 : Relation := .fan (2,3,5) 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (2,4,9) 7

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .fan (2,5,9) 7

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   clause47_holds S hs,
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   clause52_holds S hs,
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   clause55_holds S hs,
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[19, 69, 39],⟨areaIndex (0,4,8),false,(654779/1000000)⟩⟩, .regular ⟨.polynomial 1,[19, 70, 37],⟨areaIndex (0,5,8),false,(137101/200000)⟩⟩,
   .regular ⟨.polynomial 2,[14, 57, 41],⟨areaIndex (1,4,8),false,(707289/1000000)⟩⟩, .regular ⟨.polynomial 3,[10, 52, 48],⟨areaIndex (3,4,7),false,(341309/500000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 52, 43],⟨areaIndex (2,4,8),false,(341309/500000)⟩⟩, .regular ⟨.polynomial 5,[85, 62, 84, 66, 31],⟨areaIndex (1,2,4),true,(107461/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[86, 62, 84, 67, 32],⟨areaIndex (1,2,5),true,(52227/500000)⟩⟩, .regular ⟨.polynomial 7,[64, 59, 62, 60, 4],⟨areaIndex (1,3,7),true,(6541/62500)⟩⟩,
   .regular ⟨.polynomial 8,[2, 55, 66, 58, 12],⟨areaIndex (1,2,3),true,(47519/500000)⟩⟩, .regular ⟨.polynomial 9,[0, 47, 66, 56, 16],⟨areaIndex (1,3,9),true,(105787/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[67, 45, 2, 49, 6],⟨areaIndex (1,3,8),true,(110027/1000000)⟩⟩, .regular ⟨.polynomial 11,[5, 51, 68, 56, 18],⟨areaIndex (1,4,7),true,(109777/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(109777/1000000)⟩, ⟨areaIndex (1,3,8),true,(110027/1000000)⟩, ⟨areaIndex (1,3,9),true,(105787/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(47519/500000)⟩, ⟨areaIndex (1,3,7),true,(6541/62500)⟩, ⟨areaIndex (1,2,5),true,(52227/500000)⟩,
   ⟨areaIndex (1,2,4),true,(107461/1000000)⟩, ⟨areaIndex (2,4,8),false,(341309/500000)⟩, ⟨areaIndex (3,4,7),false,(341309/500000)⟩,
   ⟨areaIndex (1,4,8),false,(707289/1000000)⟩, ⟨areaIndex (0,5,8),false,(137101/200000)⟩, ⟨areaIndex (0,4,8),false,(654779/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[62, 64, 52, 71, 57, 1, 9],⟨areaIndex (2,3,7),true,(28481/200000)⟩⟩, .regular ⟨.polynomial 13,[84, 57, 49, 88, 82, 59, 20],⟨areaIndex (0,5,8),true,(61721/500000)⟩⟩,
   .regular ⟨.polynomial 14,[70, 59, 51, 8, 6, 60, 21],⟨areaIndex (1,5,7),true,(121677/1000000)⟩⟩, .regular ⟨.polynomial 15,[50, 9, 67, 65, 4, 60, 10],⟨areaIndex (1,3,7),true,(124181/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[57, 76, 70, 3, 72, 61, 28],⟨areaIndex (2,5,7),true,(19789/200000)⟩⟩, .regular ⟨.polynomial 17,[92, 53, 61, 88, 90, 58, 23],⟨areaIndex (0,4,8),true,(7979/62500)⟩⟩,
   .regular ⟨.polynomial 18,[9, 49, 68, 70, 12, 53, 30],⟨areaIndex (2,7,8),true,(46667/500000)⟩⟩, .regular ⟨.polynomial 19,[96, 89, 3],⟨areaIndex (0,1,3),true,(310181/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[94, 90, 7],⟨areaIndex (0,2,3),true,(65681/200000)⟩⟩, .regular ⟨.polynomial 21,[95, 85, 2],⟨areaIndex (0,2,8),true,(139667/500000)⟩⟩,
   .regular ⟨.polynomial 22,[91, 8, 58],⟨areaIndex (0,3,5),true,(154721/500000)⟩⟩, .regular ⟨.polynomial 23,[11, 75, 54],⟨areaIndex (1,4,8),true,(295777/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(295777/1000000)⟩, ⟨areaIndex (0,3,5),true,(154721/500000)⟩, ⟨areaIndex (0,2,8),true,(139667/500000)⟩,
   ⟨areaIndex (0,2,3),true,(65681/200000)⟩, ⟨areaIndex (0,1,3),true,(310181/1000000)⟩, ⟨areaIndex (2,7,8),true,(46667/500000)⟩,
   ⟨areaIndex (0,4,8),true,(7979/62500)⟩, ⟨areaIndex (2,5,7),true,(19789/200000)⟩, ⟨areaIndex (1,3,7),true,(124181/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(121677/1000000)⟩, ⟨areaIndex (0,5,8),true,(61721/500000)⟩, ⟨areaIndex (2,3,7),true,(28481/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[69, 5, 55],⟨areaIndex (2,4,8),true,(139667/500000)⟩⟩, .regular ⟨.polynomial 25,[8, 67, 53],⟨areaIndex (2,5,9),true,(56989/200000)⟩⟩,
   .regular ⟨.polynomial 26,[67],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,4, false⟩,[50, 79, 91, 104, 52, 26],⟨areaIndex (0,4,7),false,(101051/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[51, 80, 92, 105, 52, 26],⟨areaIndex (0,5,7),false,(521269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[52, 81, 93, 106, 97, 19, 63],⟨areaIndex (3,7,9),true,(30589/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[53, 82, 94, 107, 97, 84, 63],⟨areaIndex (4,5,7),true,(5939/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[50, 70, 13, 100, 11, 88],⟨areaIndex (1,3,8),true,(112063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[51, 71, 14, 101, 11, 82],⟨areaIndex (2,3,8),true,(11309/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[51, 69, 19, 102, 112, 45, 87],⟨areaIndex (1,4,8),false,(339933/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[52, 70, 20, 103, 109, 41, 80],⟨areaIndex (2,4,8),false,(324759/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[52, 65, 98, 101, 115, 29, 93],⟨areaIndex (1,2,7),true,(47269/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(47269/500000)⟩, ⟨areaIndex (2,4,8),false,(324759/500000)⟩, ⟨areaIndex (1,4,8),false,(339933/500000)⟩,
   ⟨areaIndex (2,3,8),true,(11309/100000)⟩, ⟨areaIndex (1,3,8),true,(112063/1000000)⟩, ⟨areaIndex (4,5,7),true,(5939/62500)⟩,
   ⟨areaIndex (3,7,9),true,(30589/250000)⟩, ⟨areaIndex (0,5,7),false,(521269/1000000)⟩, ⟨areaIndex (0,4,7),false,(101051/200000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,5,9),true,(56989/200000)⟩, ⟨areaIndex (2,4,8),true,(139667/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[52, 64, 99, 101, 18, 69, 65],⟨areaIndex (4,7,8),true,(96699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[49, 76, 13, 5, 63, 62],⟨areaIndex (0,1,8),false,(57711/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[50, 77, 14, 6, 116, 15, 105],⟨areaIndex (0,5,8),true,(82333/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[51, 78, 15, 7, 97, 86, 82],⟨areaIndex (2,8,9),true,(116333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[6, 3, 92, 28, 31, 90, 7],⟨areaIndex (2,3,7),true,(35977/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[7, 4, 93, 29, 99, 84, 1],⟨areaIndex (2,7,9),true,(12221/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[50, 70, 93, 27, 18, 75, 71],⟨areaIndex (4,7,8),true,(112723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[50, 83, 88, 2, 36, 99, 97],⟨areaIndex (1,5,7),true,(84021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[51, 84, 89, 3, 51],⟨areaIndex (3,4,7),false,(595733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[52, 85, 90, 4, 18, 86],⟨areaIndex (3,5,7),false,(602797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[11, 3, 27, 91, 126, 125, 122],⟨areaIndex (0,1,7),true,(60801/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[50, 75, 5, 30, 22, 80, 76],⟨areaIndex (4,7,8),true,(7091/62500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(7091/62500)⟩, ⟨areaIndex (0,1,7),true,(60801/500000)⟩, ⟨areaIndex (3,5,7),false,(602797/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(595733/1000000)⟩, ⟨areaIndex (1,5,7),true,(84021/500000)⟩, ⟨areaIndex (4,7,8),true,(112723/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(12221/100000)⟩, ⟨areaIndex (2,3,7),true,(35977/200000)⟩, ⟨areaIndex (2,8,9),true,(116333/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(82333/500000)⟩, ⟨areaIndex (0,1,8),false,(57711/100000)⟩, ⟨areaIndex (4,7,8),true,(96699/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[3, 0, 83, 87, 105, 32],⟨areaIndex (1,3,8),true,(64561/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[4, 1, 84, 88, 99, 8],⟨areaIndex (2,3,8),true,(68211/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[50, 79, 84, 89, 87, 19, 78],⟨areaIndex (5,7,8),true,(29549/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,4, false⟩,[5, 0, 86, 87, 70, 118, 23],⟨areaIndex (0,4,8),false,(12899/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, false⟩,[6, 1, 87, 88, 70, 23],⟨areaIndex (0,5,8),false,(341507/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[7, 2, 88, 89, 100, 27, 11],⟨areaIndex (2,8,9),true,(127119/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 118, 106],⟨areaIndex (0,1,8),true,(153801/500000)⟩⟩, .regular ⟨.polynomial 1,[124, 16, 91],⟨areaIndex (0,3,5),true,(175333/500000)⟩⟩,
   .regular ⟨.polynomial 28,[126, 119, 26],⟨areaIndex (0,3,9),true,(77089/250000)⟩⟩, .regular ⟨.polynomial 2,[69, 8, 96],⟨areaIndex (1,4,8),false,(671167/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[69, 9, 94],⟨areaIndex (1,5,8),false,(383977/500000)⟩⟩, .regular ⟨.polynomial 30,[15, 111, 8],⟨areaIndex (1,5,8),true,(189619/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(189619/500000)⟩, ⟨areaIndex (1,5,8),false,(383977/500000)⟩, ⟨areaIndex (1,4,8),false,(671167/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(77089/250000)⟩, ⟨areaIndex (0,3,5),true,(175333/500000)⟩, ⟨areaIndex (0,1,8),true,(153801/500000)⟩,
   ⟨areaIndex (2,8,9),true,(127119/1000000)⟩, ⟨areaIndex (0,5,8),false,(341507/500000)⟩, ⟨areaIndex (0,4,8),false,(12899/20000)⟩,
   ⟨areaIndex (5,7,8),true,(29549/250000)⟩, ⟨areaIndex (2,3,8),true,(68211/500000)⟩, ⟨areaIndex (1,3,8),true,(64561/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 4,[67, 10, 99],⟨areaIndex (2,4,8),false,(159799/250000)⟩⟩, .regular ⟨.polynomial 31,[106, 42, 13],⟨areaIndex (2,4,8),true,(29979/100000)⟩⟩,
   .regular ⟨.polynomial 32,[101, 97, 14],⟨areaIndex (3,4,7),true,(4679/15625)⟩⟩, .regular ⟨.polynomial 33,[99, 98, 12],⟨areaIndex (3,5,7),true,(76049/250000)⟩⟩,
   .regular ⟨.polynomial 5,[144, 121, 143, 55, 90],⟨areaIndex (1,2,4),true,(107771/1000000)⟩⟩, .regular ⟨.polynomial 6,[145, 121, 143, 56, 91],⟨areaIndex (1,2,5),true,(4189/40000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 113, 124, 116, 70],⟨areaIndex (1,2,3),true,(47537/500000)⟩⟩, .regular ⟨.polynomial 9,[0, 105, 124, 114, 74],⟨areaIndex (1,3,9),true,(105799/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[24, 137, 120, 12, 8, 138, 94],⟨areaIndex (5,7,8),true,(5959/50000)⟩⟩, .regular ⟨.polynomial 35,[38, 116, 97, 119, 101, 28, 42],⟨areaIndex (4,7,9),true,(99347/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[105, 5, 122, 120, 21, 115, 9],⟨areaIndex (1,3,7),true,(1693/12500)⟩⟩, .regular ⟨.polynomial 16,[112, 35, 125, 30, 127, 116, 83],⟨areaIndex (2,5,7),true,(103583/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(103583/1000000)⟩, ⟨areaIndex (1,3,7),true,(1693/12500)⟩, ⟨areaIndex (4,7,9),true,(99347/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(5959/50000)⟩, ⟨areaIndex (1,3,9),true,(105799/1000000)⟩, ⟨areaIndex (1,2,3),true,(47537/500000)⟩,
   ⟨areaIndex (1,2,5),true,(4189/40000)⟩, ⟨areaIndex (1,2,4),true,(107771/1000000)⟩, ⟨areaIndex (3,5,7),true,(76049/250000)⟩,
   ⟨areaIndex (3,4,7),true,(4679/15625)⟩, ⟨areaIndex (2,4,8),true,(29979/100000)⟩, ⟨areaIndex (2,4,8),false,(159799/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 36,[147, 8, 117, 16, 146, 113, 45],⟨areaIndex (0,4,7),true,(28917/250000)⟩⟩, .regular ⟨.polynomial 17,[148, 109, 11, 17, 51, 114, 46],⟨areaIndex (0,4,8),true,(166001/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 10, 119, 130, 38, 115, 47],⟨areaIndex (1,4,7),true,(58499/500000)⟩⟩, .regular ⟨.polynomial 18,[8, 27, 125, 127, 10, 110, 87],⟨areaIndex (2,7,8),true,(95547/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[150, 140, 0],⟨areaIndex (0,2,8),true,(281547/1000000)⟩⟩, .regular ⟨.polynomial 38,[146, 3, 116],⟨areaIndex (0,3,4),true,(352001/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[3, 130, 30],⟨areaIndex (1,4,8),true,(161727/500000)⟩⟩, .regular ⟨.polynomial 24,[124, 3, 31],⟨areaIndex (2,4,8),true,(302003/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[125, 38, 10],⟨areaIndex (2,4,9),true,(314557/1000000)⟩⟩, .regular ⟨.polynomial 40,[9, 5, 12],⟨areaIndex (2,5,8),true,(31831/100000)⟩⟩,
   .regular ⟨.polynomial 25,[10, 40, 110],⟨areaIndex (2,5,9),true,(318793/1000000)⟩⟩, .regular ⟨.polynomial 41,[119, 118, 14],⟨areaIndex (3,5,7),true,(15259/50000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(15259/50000)⟩, ⟨areaIndex (2,5,9),true,(318793/1000000)⟩, ⟨areaIndex (2,5,8),true,(31831/100000)⟩,
   ⟨areaIndex (2,4,9),true,(314557/1000000)⟩, ⟨areaIndex (2,4,8),true,(302003/1000000)⟩, ⟨areaIndex (1,4,8),true,(161727/500000)⟩,
   ⟨areaIndex (0,3,4),true,(352001/1000000)⟩, ⟨areaIndex (0,2,8),true,(281547/1000000)⟩, ⟨areaIndex (2,7,8),true,(95547/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(58499/500000)⟩, ⟨areaIndex (0,4,8),true,(166001/1000000)⟩, ⟨areaIndex (0,4,7),true,(28917/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,0,4, false⟩,[46, 136, 148, 37, 109, 32],⟨areaIndex (0,4,7),false,(484957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[47, 137, 149, 38, 109, 32],⟨areaIndex (0,5,7),false,(252301/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[48, 138, 150, 39, 165, 28],⟨areaIndex (1,4,7),false,(437657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,5, false⟩,[49, 139, 151, 40, 165, 28],⟨areaIndex (1,5,7),false,(25273/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[50, 140, 152, 41, 31, 20, 122],⟨areaIndex (3,7,9),true,(64883/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[51, 141, 153, 42, 156, 143, 122],⟨areaIndex (4,5,7),true,(95209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[107, 20, 153, 17, 170, 25, 148],⟨areaIndex (1,2,7),true,(94571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[103, 130, 12, 42, 117, 116],⟨areaIndex (0,1,8),false,(284701/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[104, 131, 13, 43, 170, 36, 159],⟨areaIndex (0,5,8),true,(186299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[35, 45, 145, 18, 26, 143, 43],⟨areaIndex (2,3,7),true,(185271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[36, 46, 146, 19, 152, 13, 40],⟨areaIndex (2,7,9),true,(129647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[103, 123, 146, 51, 16, 128, 124],⟨areaIndex (4,7,8),true,(23083/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(23083/200000)⟩, ⟨areaIndex (2,7,9),true,(129647/1000000)⟩, ⟨areaIndex (2,3,7),true,(185271/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(186299/1000000)⟩, ⟨areaIndex (0,1,8),false,(284701/500000)⟩, ⟨areaIndex (1,2,7),true,(94571/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(95209/1000000)⟩, ⟨areaIndex (3,7,9),true,(64883/500000)⟩, ⟨areaIndex (1,5,7),false,(25273/50000)⟩,
   ⟨areaIndex (1,4,7),false,(437657/1000000)⟩, ⟨areaIndex (0,5,7),false,(252301/500000)⟩, ⟨areaIndex (0,4,7),false,(484957/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[103, 33, 141, 2, 30, 152, 150],⟨areaIndex (1,5,7),true,(2103/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[104, 34, 142, 3, 104],⟨areaIndex (3,4,7),false,(590347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[105, 35, 143, 4, 71, 139],⟨areaIndex (3,5,7),false,(596597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[72, 135, 17, 49, 106, 145],⟨areaIndex (2,4,8),false,(316427/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 4, 24, 145, 180, 179, 45],⟨areaIndex (0,1,7),true,(63303/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[104, 129, 6, 29, 21, 134, 130],⟨areaIndex (4,7,8),true,(14493/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[4, 0, 137, 141, 159, 31],⟨areaIndex (1,3,8),true,(132073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[103, 132, 137, 142, 19, 13, 131],⟨areaIndex (5,7,8),true,(121729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,4, false⟩,[5, 0, 139, 140, 123, 171, 19],⟨areaIndex (0,4,8),false,(639751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, false⟩,[6, 1, 140, 141, 123, 19],⟨areaIndex (0,5,8),false,(678457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[7, 2, 141, 142, 118, 160, 19],⟨areaIndex (1,4,8),false,(33319/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[8, 3, 142, 143, 118, 19],⟨areaIndex (1,5,8),false,(152039/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(152039/200000)⟩, ⟨areaIndex (1,4,8),false,(33319/50000)⟩, ⟨areaIndex (0,5,8),false,(678457/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(639751/1000000)⟩, ⟨areaIndex (5,7,8),true,(121729/1000000)⟩, ⟨areaIndex (1,3,8),true,(132073/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(14493/125000)⟩, ⟨areaIndex (0,1,7),true,(63303/500000)⟩, ⟨areaIndex (2,4,8),false,(316427/500000)⟩,
   ⟨areaIndex (3,5,7),false,(596597/1000000)⟩, ⟨areaIndex (3,4,7),false,(590347/1000000)⟩, ⟨areaIndex (1,5,7),true,(2103/12500)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[9, 4, 143, 144, 155, 25, 13],⟨areaIndex (2,8,9),true,(13391/100000)⟩⟩, .regular ⟨.polynomial 42,[33, 144],⟨areaIndex (2,3,4),true,(695397/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[9, 180, 39],⟨areaIndex (0,1,3),true,(177523/500000)⟩⟩, .regular ⟨.polynomial 27,[10, 175, 163],⟨areaIndex (0,1,8),true,(156303/500000)⟩⟩,
   .regular ⟨.polynomial 1,[181, 19, 148],⟨areaIndex (0,3,5),true,(372299/1000000)⟩⟩, .regular ⟨.polynomial 28,[183, 176, 24],⟨areaIndex (0,3,9),true,(157883/500000)⟩⟩,
   .regular ⟨.polynomial 30,[17, 166, 10],⟨areaIndex (1,5,8),true,(382969/1000000)⟩⟩, .regular ⟨.polynomial 31,[160, 39, 13],⟨areaIndex (2,4,8),true,(304491/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[155, 151, 14],⟨areaIndex (3,4,7),true,(37743/125000)⟩⟩, .regular ⟨.polynomial 33,[153, 152, 13],⟨areaIndex (3,5,7),true,(307729/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[198, 175, 197, 51, 144],⟨areaIndex (1,2,4),true,(107777/1000000)⟩⟩, .regular ⟨.polynomial 6,[199, 175, 197, 52, 145],⟨areaIndex (1,2,5),true,(10473/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(10473/100000)⟩, ⟨areaIndex (1,2,4),true,(107777/1000000)⟩, ⟨areaIndex (3,5,7),true,(307729/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(37743/125000)⟩, ⟨areaIndex (2,4,8),true,(304491/1000000)⟩, ⟨areaIndex (1,5,8),true,(382969/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(157883/500000)⟩, ⟨areaIndex (0,3,5),true,(372299/1000000)⟩, ⟨areaIndex (0,1,8),true,(156303/500000)⟩,
   ⟨areaIndex (0,1,3),true,(177523/500000)⟩, ⟨areaIndex (2,3,4),true,(695397/1000000)⟩, ⟨areaIndex (2,8,9),true,(13391/100000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 8,[1, 167, 178, 10, 124],⟨areaIndex (1,2,3),true,(95241/1000000)⟩⟩, .regular ⟨.polynomial 9,[0, 159, 178, 168, 128],⟨areaIndex (1,3,9),true,(26463/250000)⟩⟩,
   .regular ⟨.polynomial 44,[12, 157, 28, 161, 24],⟨areaIndex (2,3,8),true,(27747/200000)⟩⟩, .regular ⟨.polynomial 34,[26, 192, 175, 10, 8, 193, 149],⟨areaIndex (5,7,8),true,(122573/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[34, 171, 152, 14, 156, 30, 97],⟨areaIndex (4,7,9),true,(50031/500000)⟩⟩, .regular ⟨.polynomial 15,[160, 6, 177, 15, 22, 170, 25],⟨areaIndex (1,3,7),true,(137437/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[15, 171, 48, 35, 205, 32, 138],⟨areaIndex (0,2,7),true,(96361/1000000)⟩⟩, .regular ⟨.polynomial 16,[168, 36, 181, 33, 183, 172, 139],⟨areaIndex (2,5,7),true,(10423/100000)⟩⟩,
   .regular ⟨.polynomial 36,[203, 10, 173, 15, 1, 169, 101],⟨areaIndex (0,4,7),true,(59523/500000)⟩⟩, .regular ⟨.polynomial 17,[204, 165, 13, 16, 52, 170, 102],⟨areaIndex (0,4,8),true,(43827/250000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 12, 175, 186, 39, 171, 103],⟨areaIndex (1,4,7),true,(117423/1000000)⟩⟩, .regular ⟨.polynomial 18,[10, 29, 21, 183, 12, 166, 143],⟨areaIndex (2,7,8),true,(95979/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(95979/1000000)⟩, ⟨areaIndex (1,4,7),true,(117423/1000000)⟩, ⟨areaIndex (0,4,8),true,(43827/250000)⟩,
   ⟨areaIndex (0,4,7),true,(59523/500000)⟩, ⟨areaIndex (2,5,7),true,(10423/100000)⟩, ⟨areaIndex (0,2,7),true,(96361/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(137437/1000000)⟩, ⟨areaIndex (4,7,9),true,(50031/500000)⟩, ⟨areaIndex (5,7,8),true,(122573/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(27747/200000)⟩, ⟨areaIndex (1,3,9),true,(26463/250000)⟩, ⟨areaIndex (1,2,3),true,(95241/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 46,[21, 157, 144],⟨areaIndex (0,3,4),false,(835303/1000000)⟩⟩, .regular ⟨.polynomial 21,[6, 197, 1],⟨areaIndex (0,2,8),true,(14267/50000)⟩⟩,
   .regular ⟨.polynomial 38,[203, 4, 173],⟨areaIndex (0,3,4),true,(90327/250000)⟩⟩, .regular ⟨.polynomial 23,[4, 187, 33],⟨areaIndex (1,4,8),true,(326367/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[181, 4, 34],⟨areaIndex (2,4,8),true,(304923/1000000)⟩⟩, .regular ⟨.polynomial 39,[182, 42, 12],⟨areaIndex (2,4,9),true,(322709/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 6, 14],⟨areaIndex (2,5,8),true,(161391/500000)⟩⟩, .regular ⟨.polynomial 25,[11, 44, 167],⟨areaIndex (2,5,9),true,(326877/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[176, 175, 16],⟨areaIndex (3,5,7),true,(308573/1000000)⟩⟩, .support 47 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [29, 34] ⟨areaIndex (0,1,4),true,(4359/40000)⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,4, false⟩,[50, 194, 206, 41, 167, 37],⟨areaIndex (0,4,7),false,(47929/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[51, 195, 207, 42, 167, 37],⟨areaIndex (0,5,7),false,(249559/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(249559/500000)⟩, ⟨areaIndex (0,4,7),false,(47929/100000)⟩, ⟨areaIndex (0,1,4),true,(4359/40000)⟩,
   ⟨areaIndex (3,5,7),true,(308573/1000000)⟩, ⟨areaIndex (2,5,9),true,(326877/1000000)⟩, ⟨areaIndex (2,5,8),true,(161391/500000)⟩,
   ⟨areaIndex (2,4,9),true,(322709/1000000)⟩, ⟨areaIndex (2,4,8),true,(304923/1000000)⟩, ⟨areaIndex (1,4,8),true,(326367/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(90327/250000)⟩, ⟨areaIndex (0,2,8),true,(14267/50000)⟩, ⟨areaIndex (0,3,4),false,(835303/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[52, 196, 208, 43, 2, 37],⟨areaIndex (1,4,7),false,(430903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,5, false⟩,[53, 197, 209, 44, 223, 37],⟨areaIndex (1,5,7),false,(248341/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[54, 198, 210, 45, 32, 24, 180],⟨areaIndex (3,7,9),true,(131483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[164, 22, 210, 18, 227, 28, 205],⟨areaIndex (1,2,7),true,(23643/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[160, 187, 12, 45, 174, 173],⟨areaIndex (0,1,8),false,(142017/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[161, 188, 13, 46, 227, 36, 216],⟨areaIndex (0,5,8),true,(195043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[43, 48, 202, 19, 29, 40, 27],⟨areaIndex (2,3,7),true,(93331/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[44, 49, 203, 20, 209, 13, 42],⟨areaIndex (2,7,9),true,(66133/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[159, 35, 197, 1, 32, 208, 206],⟨areaIndex (1,5,7),true,(84123/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[160, 36, 198, 2, 160],⟨areaIndex (3,4,7),false,(147239/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[161, 37, 199, 3, 127, 195],⟨areaIndex (3,5,7),false,(118999/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[128, 191, 16, 32, 162, 201],⟨areaIndex (2,4,8),false,(630367/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(630367/1000000)⟩, ⟨areaIndex (3,5,7),false,(118999/200000)⟩, ⟨areaIndex (3,4,7),false,(147239/250000)⟩,
   ⟨areaIndex (1,5,7),true,(84123/500000)⟩, ⟨areaIndex (2,7,9),true,(66133/500000)⟩, ⟨areaIndex (2,3,7),true,(93331/500000)⟩,
   ⟨areaIndex (0,5,8),true,(195043/1000000)⟩, ⟨areaIndex (0,1,8),false,(142017/250000)⟩, ⟨areaIndex (1,2,7),true,(23643/250000)⟩,
   ⟨areaIndex (3,7,9),true,(131483/1000000)⟩, ⟨areaIndex (1,5,7),false,(248341/500000)⟩, ⟨areaIndex (1,4,7),false,(430903/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 54, 24, 201, 236, 14, 44],⟨areaIndex (0,1,7),true,(127831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[160, 185, 5, 29, 20, 190, 186],⟨areaIndex (4,7,8),true,(23253/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[4, 0, 193, 197, 215, 32],⟨areaIndex (1,3,8),true,(132701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,4, false⟩,[4, 35, 194, 195, 26, 226, 16],⟨areaIndex (0,4,8),false,(1983/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, false⟩,[5, 36, 195, 196, 178, 16],⟨areaIndex (0,5,8),false,(16927/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[6, 37, 196, 197, 173, 215, 16],⟨areaIndex (1,4,8),false,(664713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[7, 38, 197, 198, 173, 16],⟨areaIndex (1,5,8),false,(189551/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[8, 39, 198, 199, 210, 23, 11],⟨areaIndex (2,8,9),true,(135693/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[32, 199],⟨areaIndex (2,3,4),true,(695829/1000000)⟩⟩, .regular ⟨.polynomial 43,[8, 235, 39],⟨areaIndex (0,1,3),true,(89567/250000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 230, 218],⟨areaIndex (0,1,8),true,(313831/1000000)⟩⟩, .regular ⟨.polynomial 1,[236, 17, 203],⟨areaIndex (0,3,5),true,(381043/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(381043/1000000)⟩, ⟨areaIndex (0,1,8),true,(313831/1000000)⟩, ⟨areaIndex (0,1,3),true,(89567/250000)⟩,
   ⟨areaIndex (2,3,4),true,(695829/1000000)⟩, ⟨areaIndex (2,8,9),true,(135693/1000000)⟩, ⟨areaIndex (1,5,8),false,(189551/250000)⟩,
   ⟨areaIndex (1,4,8),false,(664713/1000000)⟩, ⟨areaIndex (0,5,8),false,(16927/25000)⟩, ⟨areaIndex (0,4,8),false,(1983/3125)⟩,
   ⟨areaIndex (1,3,8),true,(132701/1000000)⟩, ⟨areaIndex (4,7,8),true,(23253/200000)⟩, ⟨areaIndex (0,1,7),true,(127831/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 28,[238, 231, 21],⟨areaIndex (0,3,9),true,(317483/1000000)⟩⟩, .regular ⟨.polynomial 30,[16, 221, 45],⟨areaIndex (1,5,8),true,(383819/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[215, 38, 12],⟨areaIndex (2,4,8),true,(76311/250000)⟩⟩, .regular ⟨.polynomial 32,[210, 206, 13],⟨areaIndex (3,4,7),true,(60453/200000)⟩⟩,
   .regular ⟨.polynomial 5,[252, 229, 30, 51, 198],⟨areaIndex (1,2,4),true,(10811/100000)⟩⟩, .regular ⟨.polynomial 6,[253, 229, 251, 52, 199],⟨areaIndex (1,2,5),true,(6547/62500)⟩⟩,
   .regular ⟨.polynomial 8,[1, 221, 232, 9, 178],⟨areaIndex (1,2,3),true,(95331/1000000)⟩⟩, .regular ⟨.polynomial 9,[0, 213, 232, 222, 182],⟨areaIndex (1,3,9),true,(105881/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 211, 25, 215, 22],⟨areaIndex (2,3,8),true,(139351/1000000)⟩⟩, .regular ⟨.polynomial 34,[24, 246, 229, 9, 7, 247, 203],⟨areaIndex (5,7,8),true,(123847/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[213, 5, 230, 13, 19, 223, 22],⟨areaIndex (1,3,7),true,(27637/200000)⟩⟩, .regular ⟨.polynomial 45,[13, 224, 44, 31, 37, 28, 191],⟨areaIndex (0,2,7),true,(49161/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(49161/500000)⟩, ⟨areaIndex (1,3,7),true,(27637/200000)⟩, ⟨areaIndex (5,7,8),true,(123847/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(139351/1000000)⟩, ⟨areaIndex (1,3,9),true,(105881/1000000)⟩, ⟨areaIndex (1,2,3),true,(95331/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(6547/62500)⟩, ⟨areaIndex (1,2,4),true,(10811/100000)⟩, ⟨areaIndex (3,4,7),true,(60453/200000)⟩,
   ⟨areaIndex (2,4,8),true,(76311/250000)⟩, ⟨areaIndex (1,5,8),true,(383819/1000000)⟩, ⟨areaIndex (0,3,9),true,(317483/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 16,[221, 32, 234, 29, 236, 225, 192],⟨areaIndex (2,5,7),true,(26099/250000)⟩⟩, .regular ⟨.polynomial 36,[256, 40, 226, 13, 1, 222, 154],⟨areaIndex (0,4,7),true,(120339/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[257, 218, 11, 14, 48, 223, 155],⟨areaIndex (0,4,8),true,(178949/1000000)⟩⟩, .regular ⟨.polynomial 37,[10, 42, 228, 239, 35, 224, 156],⟨areaIndex (1,4,7),true,(117637/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 26, 19, 236, 11, 219, 196],⟨areaIndex (2,7,8),true,(19221/200000)⟩⟩, .regular ⟨.polynomial 48,[20, 213, 226, 33, 231, 38, 158],⟨areaIndex (4,7,9),true,(50189/500000)⟩⟩,
   .regular ⟨.polynomial 46,[20, 211, 198],⟨areaIndex (0,3,4),false,(832081/1000000)⟩⟩, .regular ⟨.polynomial 21,[7, 251, 2],⟨areaIndex (0,2,8),true,(287427/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[257, 5, 227],⟨areaIndex (0,3,4),true,(364949/1000000)⟩⟩, .regular ⟨.polynomial 23,[5, 241, 31],⟨areaIndex (1,4,8),true,(163451/500000)⟩⟩,
   .regular ⟨.polynomial 24,[235, 5, 32],⟨areaIndex (2,4,8),true,(30537/100000)⟩⟩, .regular ⟨.polynomial 39,[236, 39, 5],⟨areaIndex (2,4,9),true,(81411/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(81411/250000)⟩, ⟨areaIndex (2,4,8),true,(30537/100000)⟩, ⟨areaIndex (1,4,8),true,(163451/500000)⟩,
   ⟨areaIndex (0,3,4),true,(364949/1000000)⟩, ⟨areaIndex (0,2,8),true,(287427/1000000)⟩, ⟨areaIndex (0,3,4),false,(832081/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(50189/500000)⟩, ⟨areaIndex (2,7,8),true,(19221/200000)⟩, ⟨areaIndex (1,4,7),true,(117637/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(178949/1000000)⟩, ⟨areaIndex (0,4,7),true,(120339/1000000)⟩, ⟨areaIndex (2,5,7),true,(26099/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 40,[11, 7, 14],⟨areaIndex (2,5,8),true,(81087/250000)⟩⟩, .regular ⟨.polynomial 25,[12, 41, 221],⟨areaIndex (2,5,9),true,(164831/500000)⟩⟩,
   .regular ⟨.polynomial 41,[230, 229, 16],⟨areaIndex (3,5,7),true,(309847/1000000)⟩⟩, .support 47 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [28, 33] ⟨areaIndex (0,1,4),true,(109913/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,4, false⟩,[47, 248, 260, 39, 221, 36],⟨areaIndex (0,4,7),false,(237711/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[48, 249, 261, 40, 221, 36],⟨areaIndex (0,5,7),false,(497771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[49, 250, 262, 41, 2, 36],⟨areaIndex (1,4,7),false,(17163/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,5, false⟩,[50, 251, 263, 42, 277, 36],⟨areaIndex (1,5,7),false,(123681/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[51, 252, 264, 43, 31, 24, 234],⟨areaIndex (3,7,9),true,(131859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[218, 15, 264, 19, 281, 28, 259],⟨areaIndex (1,2,7),true,(94607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[214, 30, 18, 23, 280, 34, 269],⟨areaIndex (0,5,7),true,(32733/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[215, 242, 13, 44, 229, 228],⟨areaIndex (0,1,8),false,(70973/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(70973/125000)⟩, ⟨areaIndex (0,5,7),true,(32733/250000)⟩, ⟨areaIndex (1,2,7),true,(94607/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(131859/1000000)⟩, ⟨areaIndex (1,5,7),false,(123681/250000)⟩, ⟨areaIndex (1,4,7),false,(17163/40000)⟩,
   ⟨areaIndex (0,5,7),false,(497771/1000000)⟩, ⟨areaIndex (0,4,7),false,(237711/500000)⟩, ⟨areaIndex (0,1,4),true,(109913/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(309847/1000000)⟩, ⟨areaIndex (2,5,9),true,(164831/500000)⟩, ⟨areaIndex (2,5,8),true,(81087/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[216, 243, 14, 45, 282, 36, 271],⟨areaIndex (0,5,8),true,(19841/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[43, 47, 257, 21, 30, 40, 28],⟨areaIndex (2,3,7),true,(187137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[44, 48, 258, 22, 264, 14, 42],⟨areaIndex (2,7,9),true,(8319/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[214, 35, 252, 1, 33, 263, 261],⟨areaIndex (1,5,7),true,(84131/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[215, 36, 253, 2, 215],⟨areaIndex (3,4,7),false,(588481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[216, 37, 254, 3, 182, 250],⟨areaIndex (3,5,7),false,(594449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[183, 246, 17, 33, 217, 256],⟨areaIndex (2,4,8),false,(78713/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 53, 26, 256, 291, 15, 44],⟨areaIndex (0,1,7),true,(25639/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[215, 240, 5, 31, 21, 245, 241],⟨areaIndex (4,7,8),true,(58157/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[4, 0, 248, 252, 270, 34],⟨areaIndex (1,3,8),true,(66463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,4, false⟩,[4, 36, 249, 250, 27, 281, 17],⟨areaIndex (0,4,8),false,(631557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, false⟩,[5, 37, 250, 251, 233, 17],⟨areaIndex (0,5,8),false,(676691/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(676691/1000000)⟩, ⟨areaIndex (0,4,8),false,(631557/1000000)⟩, ⟨areaIndex (1,3,8),true,(66463/500000)⟩,
   ⟨areaIndex (4,7,8),true,(58157/500000)⟩, ⟨areaIndex (0,1,7),true,(25639/200000)⟩, ⟨areaIndex (2,4,8),false,(78713/125000)⟩,
   ⟨areaIndex (3,5,7),false,(594449/1000000)⟩, ⟨areaIndex (3,4,7),false,(588481/1000000)⟩, ⟨areaIndex (1,5,7),true,(84131/500000)⟩,
   ⟨areaIndex (2,7,9),true,(8319/62500)⟩, ⟨areaIndex (2,3,7),true,(187137/1000000)⟩, ⟨areaIndex (0,5,8),true,(19841/100000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[6, 38, 251, 252, 228, 270, 17],⟨areaIndex (1,4,8),false,(664217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[7, 39, 252, 253, 228, 17],⟨areaIndex (1,5,8),false,(151537/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[8, 40, 253, 254, 265, 24, 11],⟨areaIndex (2,8,9),true,(136299/1000000)⟩⟩, .regular ⟨.polynomial 42,[34, 254],⟨areaIndex (2,3,4),true,(139191/200000)⟩⟩,
   .regular ⟨.polynomial 43,[8, 290, 41],⟨areaIndex (0,1,3),true,(17969/50000)⟩⟩, .regular ⟨.polynomial 27,[9, 285, 273],⟨areaIndex (0,1,8),true,(62839/200000)⟩⟩,
   .regular ⟨.polynomial 1,[291, 17, 258],⟨areaIndex (0,3,5),true,(38441/100000)⟩⟩, .regular ⟨.polynomial 28,[293, 286, 22],⟨areaIndex (0,3,9),true,(317859/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[16, 276, 46],⟨areaIndex (1,5,8),true,(385109/1000000)⟩⟩, .regular ⟨.polynomial 31,[270, 40, 12],⟨areaIndex (2,4,8),true,(305419/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[265, 261, 13],⟨areaIndex (3,4,7),true,(151157/500000)⟩⟩, .regular ⟨.polynomial 5,[307, 284, 31, 52, 253],⟨areaIndex (1,2,4),true,(108251/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(108251/1000000)⟩, ⟨areaIndex (3,4,7),true,(151157/500000)⟩, ⟨areaIndex (2,4,8),true,(305419/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(385109/1000000)⟩, ⟨areaIndex (0,3,9),true,(317859/1000000)⟩, ⟨areaIndex (0,3,5),true,(38441/100000)⟩,
   ⟨areaIndex (0,1,8),true,(62839/200000)⟩, ⟨areaIndex (0,1,3),true,(17969/50000)⟩, ⟨areaIndex (2,3,4),true,(139191/200000)⟩,
   ⟨areaIndex (2,8,9),true,(136299/1000000)⟩, ⟨areaIndex (1,5,8),false,(151537/200000)⟩, ⟨areaIndex (1,4,8),false,(664217/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 6,[308, 284, 306, 53, 254],⟨areaIndex (1,2,5),true,(26191/250000)⟩⟩, .regular ⟨.polynomial 8,[1, 276, 287, 9, 233],⟨areaIndex (1,2,3),true,(95363/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[0, 268, 287, 277, 237],⟨areaIndex (1,3,9),true,(26473/250000)⟩⟩, .regular ⟨.polynomial 44,[11, 266, 25, 270, 22],⟨areaIndex (2,3,8),true,(69779/500000)⟩⟩,
   .regular ⟨.polynomial 34,[24, 301, 284, 9, 7, 302, 258],⟨areaIndex (5,7,8),true,(124467/1000000)⟩⟩, .regular ⟨.polynomial 49,[13, 30, 274, 53, 279, 303, 206],⟨areaIndex (0,4,7),true,(121489/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[269, 6, 286, 14, 20, 279, 23],⟨areaIndex (1,3,7),true,(138403/1000000)⟩⟩, .regular ⟨.polynomial 45,[14, 280, 46, 33, 39, 29, 247],⟨areaIndex (0,2,7),true,(24773/250000)⟩⟩,
   .regular ⟨.polynomial 16,[277, 34, 290, 30, 292, 281, 248],⟨areaIndex (2,5,7),true,(13057/125000)⟩⟩, .regular ⟨.polynomial 17,[312, 273, 11, 14, 49, 278, 210],⟨areaIndex (0,4,8),true,(18037/100000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 43, 283, 294, 36, 279, 211],⟨areaIndex (1,4,7),true,(1473/12500)⟩⟩, .regular ⟨.polynomial 18,[9, 26, 19, 291, 11, 274, 251],⟨areaIndex (2,7,8),true,(48071/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(48071/500000)⟩, ⟨areaIndex (1,4,7),true,(1473/12500)⟩, ⟨areaIndex (0,4,8),true,(18037/100000)⟩,
   ⟨areaIndex (2,5,7),true,(13057/125000)⟩, ⟨areaIndex (0,2,7),true,(24773/250000)⟩, ⟨areaIndex (1,3,7),true,(138403/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(121489/1000000)⟩, ⟨areaIndex (5,7,8),true,(124467/1000000)⟩, ⟨areaIndex (2,3,8),true,(69779/500000)⟩,
   ⟨areaIndex (1,3,9),true,(26473/250000)⟩, ⟨areaIndex (1,2,3),true,(95363/1000000)⟩, ⟨areaIndex (1,2,5),true,(26191/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 48,[20, 268, 281, 33, 286, 39, 213],⟨areaIndex (4,7,9),true,(100521/1000000)⟩⟩, .regular ⟨.polynomial 46,[20, 266, 253],⟨areaIndex (0,3,4),false,(830969/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[6, 306, 2],⟨areaIndex (0,2,8),true,(144117/500000)⟩⟩, .regular ⟨.polynomial 38,[312, 5, 282],⟨areaIndex (0,3,4),true,(36637/100000)⟩⟩,
   .regular ⟨.polynomial 23,[5, 296, 31],⟨areaIndex (1,4,8),true,(163577/500000)⟩⟩, .regular ⟨.polynomial 24,[290, 5, 32],⟨areaIndex (2,4,8),true,(19091/62500)⟩⟩,
   .regular ⟨.polynomial 39,[291, 39, 5],⟨areaIndex (2,4,9),true,(2613/8000)⟩⟩, .regular ⟨.polynomial 40,[10, 7, 14],⟨areaIndex (2,5,8),true,(65013/200000)⟩⟩,
   .regular ⟨.polynomial 25,[11, 41, 276],⟨areaIndex (2,5,9),true,(1033/3125)⟩⟩, .regular ⟨.polynomial 41,[285, 284, 16],⟨areaIndex (3,5,7),true,(310467/1000000)⟩⟩,
   .support 47 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [28, 33] ⟨areaIndex (0,1,4),true,(110193/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,4, false⟩,[47, 303, 315, 39, 276, 36],⟨areaIndex (0,4,7),false,(473323/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(473323/1000000)⟩, ⟨areaIndex (0,1,4),true,(110193/1000000)⟩, ⟨areaIndex (3,5,7),true,(310467/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(1033/3125)⟩, ⟨areaIndex (2,5,8),true,(65013/200000)⟩, ⟨areaIndex (2,4,9),true,(2613/8000)⟩,
   ⟨areaIndex (2,4,8),true,(19091/62500)⟩, ⟨areaIndex (1,4,8),true,(163577/500000)⟩, ⟨areaIndex (0,3,4),true,(36637/100000)⟩,
   ⟨areaIndex (0,2,8),true,(144117/500000)⟩, ⟨areaIndex (0,3,4),false,(830969/1000000)⟩, ⟨areaIndex (4,7,9),true,(100521/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[48, 304, 316, 40, 276, 36],⟨areaIndex (0,5,7),false,(497419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[49, 305, 317, 41, 2, 36],⟨areaIndex (1,4,7),false,(214289/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,5, false⟩,[50, 306, 318, 42, 332, 36],⟨areaIndex (1,5,7),false,(494243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[51, 307, 319, 43, 31, 24, 289],⟨areaIndex (3,7,9),true,(65971/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[273, 15, 319, 22, 336, 28, 314],⟨areaIndex (1,2,7),true,(47311/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[269, 30, 18, 22, 335, 34, 324],⟨areaIndex (0,5,7),true,(131441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[270, 297, 13, 44, 284, 283],⟨areaIndex (0,1,8),false,(567683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[271, 298, 14, 45, 337, 36, 326],⟨areaIndex (0,5,8),true,(49931/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[43, 47, 312, 21, 30, 40, 28],⟨areaIndex (2,3,7),true,(37459/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[44, 48, 313, 22, 319, 14, 42],⟨areaIndex (2,7,9),true,(8337/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[269, 35, 307, 1, 33, 318, 316],⟨areaIndex (1,5,7),true,(168271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[270, 36, 308, 2, 270],⟨areaIndex (3,4,7),false,(588323/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(588323/1000000)⟩, ⟨areaIndex (1,5,7),true,(168271/1000000)⟩, ⟨areaIndex (2,7,9),true,(8337/62500)⟩,
   ⟨areaIndex (2,3,7),true,(37459/200000)⟩, ⟨areaIndex (0,5,8),true,(49931/250000)⟩, ⟨areaIndex (0,1,8),false,(567683/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(131441/1000000)⟩, ⟨areaIndex (1,2,7),true,(47311/500000)⟩, ⟨areaIndex (3,7,9),true,(65971/500000)⟩,
   ⟨areaIndex (1,5,7),false,(494243/1000000)⟩, ⟨areaIndex (1,4,7),false,(214289/500000)⟩, ⟨areaIndex (0,5,7),false,(497419/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[271, 37, 309, 3, 237, 305],⟨areaIndex (3,5,7),false,(594267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[238, 301, 17, 33, 272, 311],⟨areaIndex (2,4,8),false,(314741/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 53, 26, 311, 346, 15, 44],⟨areaIndex (0,1,7),true,(25661/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[270, 295, 5, 30, 21, 300, 296],⟨areaIndex (4,7,8),true,(116323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[4, 0, 303, 307, 325, 33],⟨areaIndex (1,3,8),true,(33249/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,4, false⟩,[4, 36, 304, 305, 27, 336, 17],⟨areaIndex (0,4,8),false,(630403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, false⟩,[5, 37, 305, 306, 288, 17],⟨areaIndex (0,5,8),false,(21143/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[6, 38, 306, 307, 283, 325, 17],⟨areaIndex (1,4,8),false,(664069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[7, 39, 307, 308, 283, 17],⟨areaIndex (1,5,8),false,(757539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[8, 40, 308, 309, 320, 24, 11],⟨areaIndex (2,8,9),true,(68249/500000)⟩⟩,
   .regular ⟨.polynomial 42,[34, 309],⟨areaIndex (2,3,4),true,(86999/125000)⟩⟩, .regular ⟨.polynomial 43,[8, 345, 40],⟨areaIndex (0,1,3),true,(89927/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(89927/250000)⟩, ⟨areaIndex (2,3,4),true,(86999/125000)⟩, ⟨areaIndex (2,8,9),true,(68249/500000)⟩,
   ⟨areaIndex (1,5,8),false,(757539/1000000)⟩, ⟨areaIndex (1,4,8),false,(664069/1000000)⟩, ⟨areaIndex (0,5,8),false,(21143/31250)⟩,
   ⟨areaIndex (0,4,8),false,(630403/1000000)⟩, ⟨areaIndex (1,3,8),true,(33249/250000)⟩, ⟨areaIndex (4,7,8),true,(116323/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(25661/200000)⟩, ⟨areaIndex (2,4,8),false,(314741/500000)⟩, ⟨areaIndex (3,5,7),false,(594267/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 27,[9, 340, 328],⟨areaIndex (0,1,8),true,(62861/200000)⟩⟩, .regular ⟨.polynomial 1,[346, 17, 313],⟨areaIndex (0,3,5),true,(96431/250000)⟩⟩,
   .regular ⟨.polynomial 28,[348, 341, 22],⟨areaIndex (0,3,9),true,(158971/500000)⟩⟩, .regular ⟨.polynomial 30,[16, 331, 46],⟨areaIndex (1,5,8),true,(192869/500000)⟩⟩,
   .regular ⟨.polynomial 31,[325, 40, 12],⟨areaIndex (2,4,8),true,(61093/200000)⟩⟩, .regular ⟨.polynomial 32,[320, 316, 13],⟨areaIndex (3,4,7),true,(302323/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[362, 339, 31, 52, 308],⟨areaIndex (1,2,4),true,(21659/200000)⟩⟩, .regular ⟨.polynomial 6,[363, 339, 361, 53, 309],⟨areaIndex (1,2,5),true,(1637/15625)⟩⟩,
   .regular ⟨.polynomial 8,[1, 331, 342, 9, 288],⟨areaIndex (1,2,3),true,(95373/1000000)⟩⟩, .regular ⟨.polynomial 9,[0, 323, 342, 332, 292],⟨areaIndex (1,3,9),true,(21179/200000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 321, 25, 325, 22],⟨areaIndex (2,3,8),true,(69813/500000)⟩⟩, .regular ⟨.polynomial 34,[24, 356, 339, 9, 7, 357, 313],⟨areaIndex (5,7,8),true,(62363/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(62363/500000)⟩, ⟨areaIndex (2,3,8),true,(69813/500000)⟩, ⟨areaIndex (1,3,9),true,(21179/200000)⟩,
   ⟨areaIndex (1,2,3),true,(95373/1000000)⟩, ⟨areaIndex (1,2,5),true,(1637/15625)⟩, ⟨areaIndex (1,2,4),true,(21659/200000)⟩,
   ⟨areaIndex (3,4,7),true,(302323/1000000)⟩, ⟨areaIndex (2,4,8),true,(61093/200000)⟩, ⟨areaIndex (1,5,8),true,(192869/500000)⟩,
   ⟨areaIndex (0,3,9),true,(158971/500000)⟩, ⟨areaIndex (0,3,5),true,(96431/250000)⟩, ⟨areaIndex (0,1,8),true,(62861/200000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 49,[13, 30, 329, 52, 334, 358, 261],⟨areaIndex (0,4,7),true,(30491/250000)⟩⟩, .regular ⟨.polynomial 15,[324, 6, 341, 14, 20, 334, 23],⟨areaIndex (1,3,7),true,(69237/500000)⟩⟩,
   .regular ⟨.polynomial 45,[14, 335, 46, 33, 39, 29, 302],⟨areaIndex (0,2,7),true,(99361/1000000)⟩⟩, .regular ⟨.polynomial 16,[332, 34, 345, 30, 347, 336, 303],⟨areaIndex (2,5,7),true,(104477/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[367, 328, 11, 14, 49, 333, 265],⟨areaIndex (0,4,8),true,(36183/200000)⟩⟩, .regular ⟨.polynomial 37,[10, 43, 338, 349, 36, 334, 266],⟨areaIndex (1,4,7),true,(117931/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 26, 19, 346, 11, 329, 306],⟨areaIndex (2,7,8),true,(96153/1000000)⟩⟩, .regular ⟨.polynomial 48,[20, 323, 336, 33, 341, 39, 268],⟨areaIndex (4,7,9),true,(25141/250000)⟩⟩,
   .regular ⟨.polynomial 46,[20, 321, 308],⟨areaIndex (0,3,4),false,(830641/1000000)⟩⟩, .regular ⟨.polynomial 21,[6, 361, 2],⟨areaIndex (0,2,8),true,(144257/500000)⟩⟩,
   .regular ⟨.polynomial 38,[367, 5, 337],⟨areaIndex (0,3,4),true,(73383/200000)⟩⟩, .regular ⟨.polynomial 23,[5, 351, 31],⟨areaIndex (1,4,8),true,(163627/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(163627/500000)⟩, ⟨areaIndex (0,3,4),true,(73383/200000)⟩, ⟨areaIndex (0,2,8),true,(144257/500000)⟩,
   ⟨areaIndex (0,3,4),false,(830641/1000000)⟩, ⟨areaIndex (4,7,9),true,(25141/250000)⟩, ⟨areaIndex (2,7,8),true,(96153/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(117931/1000000)⟩, ⟨areaIndex (0,4,8),true,(36183/200000)⟩, ⟨areaIndex (2,5,7),true,(104477/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(99361/1000000)⟩, ⟨areaIndex (1,3,7),true,(69237/500000)⟩, ⟨areaIndex (0,4,7),true,(30491/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 24,[345, 5, 32],⟨areaIndex (2,4,8),true,(76369/250000)⟩⟩, .regular ⟨.polynomial 39,[346, 39, 5],⟨areaIndex (2,4,9),true,(81739/250000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 7, 14],⟨areaIndex (2,5,8),true,(81339/250000)⟩⟩, .regular ⟨.polynomial 25,[11, 41, 331],⟨areaIndex (2,5,9),true,(330869/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[340, 339, 16],⟨areaIndex (3,5,7),true,(155363/500000)⟩⟩, .support 47 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [28, 33] ⟨areaIndex (0,1,4),true,(110277/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,4, false⟩,[47, 358, 370, 39, 331, 36],⟨areaIndex (0,4,7),false,(472519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[48, 359, 371, 40, 331, 36],⟨areaIndex (0,5,7),false,(49731/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[49, 360, 372, 41, 2, 36],⟨areaIndex (1,4,7),false,(428423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,5, false⟩,[50, 361, 373, 42, 387, 36],⟨areaIndex (1,5,7),false,(247049/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[51, 362, 374, 43, 31, 24, 344],⟨areaIndex (3,7,9),true,(131963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[328, 15, 374, 22, 391, 28, 369],⟨areaIndex (1,2,7),true,(94627/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(94627/1000000)⟩, ⟨areaIndex (3,7,9),true,(131963/1000000)⟩, ⟨areaIndex (1,5,7),false,(247049/500000)⟩,
   ⟨areaIndex (1,4,7),false,(428423/1000000)⟩, ⟨areaIndex (0,5,7),false,(49731/100000)⟩, ⟨areaIndex (0,4,7),false,(472519/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(110277/1000000)⟩, ⟨areaIndex (3,5,7),true,(155363/500000)⟩, ⟨areaIndex (2,5,9),true,(330869/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(81339/250000)⟩, ⟨areaIndex (2,4,9),true,(81739/250000)⟩, ⟨areaIndex (2,4,8),true,(76369/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[324, 30, 18, 22, 390, 34, 379],⟨areaIndex (0,5,7),true,(26329/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[325, 352, 13, 44, 339, 338],⟨areaIndex (0,1,8),false,(567651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[326, 353, 14, 45, 392, 36, 381],⟨areaIndex (0,5,8),true,(100119/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[43, 47, 367, 21, 30, 40, 28],⟨areaIndex (2,3,7),true,(37469/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[44, 48, 368, 22, 374, 14, 42],⟨areaIndex (2,7,9),true,(133489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[324, 35, 362, 1, 33, 373, 371],⟨areaIndex (1,5,7),true,(84137/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[325, 36, 363, 2, 325],⟨areaIndex (3,4,7),false,(588273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[326, 37, 364, 3, 292, 360],⟨areaIndex (3,5,7),false,(594209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[293, 356, 17, 33, 327, 366],⟨areaIndex (2,4,8),false,(629409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 53, 26, 366, 401, 15, 44],⟨areaIndex (0,1,7),true,(64169/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[325, 350, 5, 30, 21, 355, 351],⟨areaIndex (4,7,8),true,(58163/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[4, 0, 358, 362, 380, 33],⟨areaIndex (1,3,8),true,(133019/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(133019/1000000)⟩, ⟨areaIndex (4,7,8),true,(58163/500000)⟩, ⟨areaIndex (0,1,7),true,(64169/500000)⟩,
   ⟨areaIndex (2,4,8),false,(629409/1000000)⟩, ⟨areaIndex (3,5,7),false,(594209/1000000)⟩, ⟨areaIndex (3,4,7),false,(588273/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(84137/500000)⟩, ⟨areaIndex (2,7,9),true,(133489/1000000)⟩, ⟨areaIndex (2,3,7),true,(37469/200000)⟩,
   ⟨areaIndex (0,5,8),true,(100119/500000)⟩, ⟨areaIndex (0,1,8),false,(567651/1000000)⟩, ⟨areaIndex (0,5,7),true,(26329/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,4, false⟩,[4, 36, 359, 360, 27, 391, 17],⟨areaIndex (0,4,8),false,(39377/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, false⟩,[5, 37, 360, 361, 343, 17],⟨areaIndex (0,5,8),false,(33827/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[6, 38, 361, 362, 338, 380, 17],⟨areaIndex (1,4,8),false,(332011/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[7, 39, 362, 363, 338, 17],⟨areaIndex (1,5,8),false,(757493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[8, 40, 363, 364, 375, 24, 11],⟨areaIndex (2,8,9),true,(27313/200000)⟩⟩, .regular ⟨.polynomial 42,[34, 364],⟨areaIndex (2,3,4),true,(696003/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[8, 400, 40],⟨areaIndex (0,1,3),true,(89953/250000)⟩⟩, .regular ⟨.polynomial 27,[9, 395, 383],⟨areaIndex (0,1,8),true,(157169/500000)⟩⟩,
   .regular ⟨.polynomial 1,[401, 17, 368],⟨areaIndex (0,3,5),true,(193119/500000)⟩⟩, .regular ⟨.polynomial 28,[403, 396, 22],⟨areaIndex (0,3,9),true,(317963/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[16, 386, 46],⟨areaIndex (1,5,8),true,(193/500)⟩⟩, .regular ⟨.polynomial 31,[380, 40, 12],⟨areaIndex (2,4,8),true,(305479/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(305479/1000000)⟩, ⟨areaIndex (1,5,8),true,(193/500)⟩, ⟨areaIndex (0,3,9),true,(317963/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(193119/500000)⟩, ⟨areaIndex (0,1,8),true,(157169/500000)⟩, ⟨areaIndex (0,1,3),true,(89953/250000)⟩,
   ⟨areaIndex (2,3,4),true,(696003/1000000)⟩, ⟨areaIndex (2,8,9),true,(27313/200000)⟩, ⟨areaIndex (1,5,8),false,(757493/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(332011/500000)⟩, ⟨areaIndex (0,5,8),false,(33827/50000)⟩, ⟨areaIndex (0,4,8),false,(39377/62500)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 32,[375, 371, 13],⟨areaIndex (3,4,7),true,(151163/500000)⟩⟩, .regular ⟨.polynomial 5,[417, 394, 31, 52, 363],⟨areaIndex (1,2,4),true,(27077/250000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 385, 396, 8, 342],⟨areaIndex (1,2,3),true,(763/8000)⟩⟩, .regular ⟨.polynomial 44,[9, 374, 23, 378, 20],⟨areaIndex (2,3,8),true,(2182/15625)⟩⟩,
   .regular ⟨.polynomial 34,[22, 409, 392, 7, 5, 410, 366],⟨areaIndex (5,7,8),true,(124829/1000000)⟩⟩, .regular ⟨.polynomial 49,[11, 28, 382, 50, 387, 411, 314],⟨areaIndex (0,4,7),true,(122149/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[377, 4, 394, 12, 18, 387, 21],⟨areaIndex (1,3,7),true,(138497/1000000)⟩⟩, .regular ⟨.polynomial 45,[12, 388, 44, 31, 37, 27, 355],⟨areaIndex (0,2,7),true,(19891/200000)⟩⟩,
   .regular ⟨.polynomial 16,[385, 32, 398, 28, 400, 389, 356],⟨areaIndex (2,5,7),true,(104483/1000000)⟩⟩, .regular ⟨.polynomial 17,[420, 381, 9, 12, 47, 386, 318],⟨areaIndex (0,4,8),true,(181123/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[8, 41, 391, 402, 34, 387, 319],⟨areaIndex (1,4,7),true,(117967/1000000)⟩⟩, .regular ⟨.polynomial 18,[8, 24, 17, 399, 9, 382, 359],⟨areaIndex (2,7,8),true,(24039/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(24039/250000)⟩, ⟨areaIndex (1,4,7),true,(117967/1000000)⟩, ⟨areaIndex (0,4,8),true,(181123/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(104483/1000000)⟩, ⟨areaIndex (0,2,7),true,(19891/200000)⟩, ⟨areaIndex (1,3,7),true,(138497/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(122149/1000000)⟩, ⟨areaIndex (5,7,8),true,(124829/1000000)⟩, ⟨areaIndex (2,3,8),true,(2182/15625)⟩,
   ⟨areaIndex (1,2,3),true,(763/8000)⟩, ⟨areaIndex (1,2,4),true,(27077/250000)⟩, ⟨areaIndex (3,4,7),true,(151163/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 48,[18, 376, 389, 31, 394, 37, 321],⟨areaIndex (4,7,9),true,(50289/500000)⟩⟩, .regular ⟨.polynomial 46,[18, 374, 361],⟨areaIndex (0,3,4),false,(830537/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[6, 414, 2],⟨areaIndex (0,2,8),true,(288611/1000000)⟩⟩, .regular ⟨.polynomial 38,[420, 5, 390],⟨areaIndex (0,3,4),true,(367123/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[5, 404, 29],⟨areaIndex (1,4,8),true,(327293/1000000)⟩⟩, .regular ⟨.polynomial 50,[35, 405, 12],⟨areaIndex (1,5,8),true,(386103/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[361, 399, 17],⟨areaIndex (2,3,7),false,(118323/250000)⟩⟩, .regular ⟨.polynomial 24,[400, 7, 32],⟨areaIndex (2,4,8),true,(152741/500000)⟩⟩,
   .regular ⟨.polynomial 39,[401, 39, 7],⟨areaIndex (2,4,9),true,(327067/1000000)⟩⟩, .regular ⟨.polynomial 40,[12, 9, 16],⟨areaIndex (2,5,8),true,(81367/250000)⟩⟩,
   .regular ⟨.polynomial 25,[13, 41, 386],⟨areaIndex (2,5,9),true,(82743/250000)⟩⟩, .regular ⟨.polynomial 41,[395, 394, 18],⟨areaIndex (3,5,7),true,(310829/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(310829/1000000)⟩, ⟨areaIndex (2,5,9),true,(82743/250000)⟩, ⟨areaIndex (2,5,8),true,(81367/250000)⟩,
   ⟨areaIndex (2,4,9),true,(327067/1000000)⟩, ⟨areaIndex (2,4,8),true,(152741/500000)⟩, ⟨areaIndex (2,3,7),false,(118323/250000)⟩,
   ⟨areaIndex (1,5,8),true,(386103/1000000)⟩, ⟨areaIndex (1,4,8),true,(327293/1000000)⟩, ⟨areaIndex (0,3,4),true,(367123/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(288611/1000000)⟩, ⟨areaIndex (0,3,4),false,(830537/1000000)⟩, ⟨areaIndex (4,7,9),true,(50289/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.support 47 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [28, 33] ⟨areaIndex (0,1,4),true,(110303/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,4, false⟩,[47, 413, 425, 39, 386, 36],⟨areaIndex (0,4,7),false,(472261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[48, 414, 426, 40, 386, 36],⟨areaIndex (0,5,7),false,(124319/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[49, 415, 427, 41, 2, 36],⟨areaIndex (1,4,7),false,(214187/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,5, false⟩,[50, 416, 428, 42, 442, 36],⟨areaIndex (1,5,7),false,(123513/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[51, 417, 429, 43, 31, 79, 399],⟨areaIndex (3,7,9),true,(131969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[383, 17, 429, 24, 446, 28, 424],⟨areaIndex (1,2,7),true,(23657/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[379, 30, 20, 24, 445, 34, 434],⟨areaIndex (0,5,7),true,(32931/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[380, 407, 15, 44, 394, 393],⟨areaIndex (0,1,8),false,(567641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[381, 408, 16, 45, 447, 36, 436],⟨areaIndex (0,5,8),true,(200439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[43, 47, 422, 23, 31, 40, 30],⟨areaIndex (2,3,7),true,(187361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[44, 48, 423, 24, 429, 14, 42],⟨areaIndex (2,7,9),true,(133521/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(133521/1000000)⟩, ⟨areaIndex (2,3,7),true,(187361/1000000)⟩, ⟨areaIndex (0,5,8),true,(200439/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(567641/1000000)⟩, ⟨areaIndex (0,5,7),true,(32931/250000)⟩, ⟨areaIndex (1,2,7),true,(23657/250000)⟩,
   ⟨areaIndex (3,7,9),true,(131969/1000000)⟩, ⟨areaIndex (1,5,7),false,(123513/250000)⟩, ⟨areaIndex (1,4,7),false,(214187/500000)⟩,
   ⟨areaIndex (0,5,7),false,(124319/250000)⟩, ⟨areaIndex (0,4,7),false,(472261/1000000)⟩, ⟨areaIndex (0,1,4),true,(110303/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,2, true⟩,[379, 35, 417, 1, 386, 385],⟨areaIndex (1,2,7),false,(496513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[380, 36, 418, 2, 380],⟨areaIndex (3,4,7),false,(588257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[381, 37, 419, 3, 347, 415],⟨areaIndex (3,5,7),false,(594191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[348, 411, 17, 35, 382, 421],⟨areaIndex (2,4,8),false,(125877/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 53, 28, 421, 456, 15, 44],⟨areaIndex (0,1,7),true,(128349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[3, 54, 412, 416, 434, 34],⟨areaIndex (1,3,8),true,(66513/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,4, false⟩,[3, 37, 413, 414, 28, 445, 16],⟨areaIndex (0,4,8),false,(314957/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, false⟩,[4, 38, 414, 415, 397, 16],⟨areaIndex (0,5,8),false,(676529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[5, 39, 415, 416, 392, 434, 16],⟨areaIndex (1,4,8),false,(83001/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[6, 40, 416, 417, 392, 16],⟨areaIndex (1,5,8),false,(757479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[7, 41, 417, 418, 429, 23, 10],⟨areaIndex (2,8,9),true,(34147/250000)⟩⟩, .regular ⟨.polynomial 42,[35, 418],⟨areaIndex (2,3,4),true,(348003/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(348003/500000)⟩, ⟨areaIndex (2,8,9),true,(34147/250000)⟩, ⟨areaIndex (1,5,8),false,(757479/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(83001/125000)⟩, ⟨areaIndex (0,5,8),false,(676529/1000000)⟩, ⟨areaIndex (0,4,8),false,(314957/500000)⟩,
   ⟨areaIndex (1,3,8),true,(66513/500000)⟩, ⟨areaIndex (0,1,7),true,(128349/1000000)⟩, ⟨areaIndex (2,4,8),false,(125877/200000)⟩,
   ⟨areaIndex (3,5,7),false,(594191/1000000)⟩, ⟨areaIndex (3,4,7),false,(588257/1000000)⟩, ⟨areaIndex (1,2,7),false,(496513/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 43,[7, 454, 41],⟨areaIndex (0,1,3),true,(179923/500000)⟩⟩, .regular ⟨.polynomial 27,[8, 449, 437],⟨areaIndex (0,1,8),true,(314349/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[455, 16, 422],⟨areaIndex (0,3,5),true,(386439/1000000)⟩⟩, .regular ⟨.polynomial 28,[457, 450, 21],⟨areaIndex (0,3,9),true,(317969/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[468, 445, 27, 49, 414],⟨areaIndex (1,2,4),true,(108311/1000000)⟩⟩, .regular ⟨.polynomial 6,[469, 445, 467, 50, 415],⟨areaIndex (1,2,5),true,(10477/100000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 437, 448, 6, 394],⟨areaIndex (1,2,3),true,(5961/62500)⟩⟩, .regular ⟨.polynomial 9,[0, 429, 448, 438, 398],⟨areaIndex (1,3,9),true,(13237/125000)⟩⟩,
   .regular ⟨.polynomial 44,[8, 427, 21, 431, 18],⟨areaIndex (2,3,8),true,(27931/200000)⟩⟩, .regular ⟨.polynomial 34,[75, 462, 445, 6, 39, 463, 419],⟨areaIndex (5,7,8),true,(12487/100000)⟩⟩,
   .regular ⟨.polynomial 49,[10, 26, 435, 50, 440, 464, 367],⟨areaIndex (0,4,7),true,(6111/50000)⟩⟩, .regular ⟨.polynomial 15,[430, 6, 447, 11, 17, 440, 19],⟨areaIndex (1,3,7),true,(17313/125000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(17313/125000)⟩, ⟨areaIndex (0,4,7),true,(6111/50000)⟩, ⟨areaIndex (5,7,8),true,(12487/100000)⟩,
   ⟨areaIndex (2,3,8),true,(27931/200000)⟩, ⟨areaIndex (1,3,9),true,(13237/125000)⟩, ⟨areaIndex (1,2,3),true,(5961/62500)⟩,
   ⟨areaIndex (1,2,5),true,(10477/100000)⟩, ⟨areaIndex (1,2,4),true,(108311/1000000)⟩, ⟨areaIndex (0,3,9),true,(317969/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(386439/1000000)⟩, ⟨areaIndex (0,1,8),true,(314349/1000000)⟩, ⟨areaIndex (0,1,3),true,(179923/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 45,[11, 441, 44, 29, 35, 25, 408],⟨areaIndex (0,2,7),true,(3109/31250)⟩⟩, .regular ⟨.polynomial 16,[438, 30, 451, 26, 453, 442, 409],⟨areaIndex (2,5,7),true,(20897/200000)⟩⟩,
   .regular ⟨.polynomial 17,[473, 434, 42, 11, 47, 439, 371],⟨areaIndex (0,4,8),true,(90601/500000)⟩⟩, .regular ⟨.polynomial 37,[10, 39, 444, 455, 32, 440, 372],⟨areaIndex (1,4,7),true,(5899/50000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 77, 16, 452, 11, 435, 412],⟨areaIndex (2,7,8),true,(96157/1000000)⟩⟩, .regular ⟨.polynomial 48,[17, 429, 442, 29, 447, 35, 374],⟨areaIndex (4,7,9),true,(50291/500000)⟩⟩,
   .regular ⟨.polynomial 46,[17, 427, 414],⟨areaIndex (0,3,4),false,(830503/1000000)⟩⟩, .regular ⟨.polynomial 21,[6, 467, 2],⟨areaIndex (0,2,8),true,(57729/200000)⟩⟩,
   .regular ⟨.polynomial 38,[473, 5, 443],⟨areaIndex (0,3,4),true,(183601/500000)⟩⟩, .regular ⟨.polynomial 23,[5, 457, 82],⟨areaIndex (1,4,8),true,(163653/500000)⟩⟩,
   .regular ⟨.polynomial 24,[451, 5, 83],⟨areaIndex (2,4,8),true,(305483/1000000)⟩⟩, .regular ⟨.polynomial 39,[452, 35, 5],⟨areaIndex (2,4,9),true,(327103/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(327103/1000000)⟩, ⟨areaIndex (2,4,8),true,(305483/1000000)⟩, ⟨areaIndex (1,4,8),true,(163653/500000)⟩,
   ⟨areaIndex (0,3,4),true,(183601/500000)⟩, ⟨areaIndex (0,2,8),true,(57729/200000)⟩, ⟨areaIndex (0,3,4),false,(830503/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(50291/500000)⟩, ⟨areaIndex (2,7,8),true,(96157/1000000)⟩, ⟨areaIndex (1,4,7),true,(5899/50000)⟩,
   ⟨areaIndex (0,4,8),true,(90601/500000)⟩, ⟨areaIndex (2,5,7),true,(20897/200000)⟩, ⟨areaIndex (0,2,7),true,(3109/31250)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 40,[10, 7, 14],⟨areaIndex (2,5,8),true,(40689/125000)⟩⟩, .regular ⟨.polynomial 25,[11, 37, 437],⟨areaIndex (2,5,9),true,(165503/500000)⟩⟩,
   .regular ⟨.polynomial 41,[446, 445, 16],⟨areaIndex (3,5,7),true,(31087/100000)⟩⟩, .support 47 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [25, 30] ⟨areaIndex (0,1,4),true,(110311/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,4, false⟩,[43, 464, 476, 35, 437, 33],⟨areaIndex (0,4,7),false,(236089/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[44, 465, 477, 36, 437, 33],⟨areaIndex (0,5,7),false,(99453/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[45, 466, 478, 37, 2, 33],⟨areaIndex (1,4,7),false,(428359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,5, false⟩,[46, 467, 479, 38, 493, 33],⟨areaIndex (1,5,7),false,(247019/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[47, 468, 480, 39, 28, 24, 450],⟨areaIndex (3,7,9),true,(13197/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[434, 15, 480, 22, 497, 28, 475],⟨areaIndex (1,2,7),true,(94629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[430, 457, 12, 40, 444, 443],⟨areaIndex (0,1,8),false,(283819/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[431, 458, 13, 41, 499, 441, 440],⟨areaIndex (0,2,8),false,(380979/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(380979/500000)⟩, ⟨areaIndex (0,1,8),false,(283819/500000)⟩, ⟨areaIndex (1,2,7),true,(94629/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(13197/100000)⟩, ⟨areaIndex (1,5,7),false,(247019/500000)⟩, ⟨areaIndex (1,4,7),false,(428359/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(99453/200000)⟩, ⟨areaIndex (0,4,7),false,(236089/500000)⟩, ⟨areaIndex (0,1,4),true,(110311/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(31087/100000)⟩, ⟨areaIndex (2,5,9),true,(165503/500000)⟩, ⟨areaIndex (2,5,8),true,(40689/125000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[432, 459, 14, 42, 498, 33, 487],⟨areaIndex (0,5,8),true,(200517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[40, 98, 473, 21, 30, 37, 28],⟨areaIndex (2,3,7),true,(93683/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[41, 99, 474, 22, 480, 14, 39],⟨areaIndex (2,7,9),true,(33383/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[430, 86, 468, 1, 33, 479, 477],⟨areaIndex (1,5,7),true,(6731/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[431, 87, 469, 2, 431],⟨areaIndex (3,4,7),false,(147063/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[432, 88, 470, 3, 398, 466],⟨areaIndex (3,5,7),false,(118837/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[433, 465, 19, 33, 433],⟨areaIndex (2,3,8),false,(94027/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[434, 466, 20, 34, 432, 427],⟨areaIndex (3,8,9),false,(428539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[401, 464, 19, 35, 435, 474],⟨areaIndex (2,4,8),false,(629377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 106, 28, 474, 509, 17, 43],⟨areaIndex (0,1,7),true,(4011/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[5, 107, 465, 469, 487, 34],⟨areaIndex (1,3,8),true,(33257/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[6, 108, 466, 470, 47, 9],⟨areaIndex (2,3,8),true,(139657/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(139657/1000000)⟩, ⟨areaIndex (1,3,8),true,(33257/250000)⟩, ⟨areaIndex (0,1,7),true,(4011/31250)⟩,
   ⟨areaIndex (2,4,8),false,(629377/1000000)⟩, ⟨areaIndex (3,8,9),false,(428539/1000000)⟩, ⟨areaIndex (2,3,8),false,(94027/200000)⟩,
   ⟨areaIndex (3,5,7),false,(118837/200000)⟩, ⟨areaIndex (3,4,7),false,(147063/250000)⟩, ⟨areaIndex (1,5,7),true,(6731/40000)⟩,
   ⟨areaIndex (2,7,9),true,(33383/250000)⟩, ⟨areaIndex (2,3,7),true,(93683/500000)⟩, ⟨areaIndex (0,5,8),true,(200517/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,4, false⟩,[6, 38, 467, 468, 29, 499, 19],⟨areaIndex (0,4,8),false,(157469/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, false⟩,[7, 39, 468, 469, 451, 19],⟨areaIndex (0,5,8),false,(27061/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[8, 40, 469, 470, 446, 488, 19],⟨areaIndex (1,4,8),false,(664003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[9, 41, 470, 471, 446, 19],⟨areaIndex (1,5,8),false,(378737/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[10, 42, 471, 472, 483, 26, 13],⟨areaIndex (2,8,9),true,(27319/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,4,9, true⟩,[11, 43, 472, 473, 437, 469, 35],⟨areaIndex (4,8,9),false,(55807/125000)⟩⟩,
   .regular ⟨.polynomial 42,[37, 473],⟨areaIndex (2,3,4),true,(696007/1000000)⟩⟩, .regular ⟨.polynomial 42,[446, 38],⟨areaIndex (3,7,8),false,(265611/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[39, 475],⟨areaIndex (2,3,5),true,(696007/1000000)⟩⟩, .regular ⟨.polynomial 43,[11, 511, 45],⟨areaIndex (0,1,3),true,(22491/62500)⟩⟩,
   .regular ⟨.polynomial 27,[12, 506, 494],⟨areaIndex (0,1,8),true,(19647/62500)⟩⟩, .regular ⟨.polynomial 1,[512, 22, 479],⟨areaIndex (0,3,5),true,(386517/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(386517/1000000)⟩, ⟨areaIndex (0,1,8),true,(19647/62500)⟩, ⟨areaIndex (0,1,3),true,(22491/62500)⟩,
   ⟨areaIndex (2,3,5),true,(696007/1000000)⟩, ⟨areaIndex (3,7,8),false,(265611/1000000)⟩, ⟨areaIndex (2,3,4),true,(696007/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(55807/125000)⟩, ⟨areaIndex (2,8,9),true,(27319/200000)⟩, ⟨areaIndex (1,5,8),false,(378737/500000)⟩,
   ⟨areaIndex (1,4,8),false,(664003/1000000)⟩, ⟨areaIndex (0,5,8),false,(27061/40000)⟩, ⟨areaIndex (0,4,8),false,(157469/250000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 30,[20, 496, 50],⟨areaIndex (1,5,8),true,(77229/200000)⟩⟩, .regular ⟨.polynomial 5,[525, 502, 33, 54, 471],⟨areaIndex (1,2,4),true,(108313/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 493, 504, 7, 450],⟨areaIndex (1,2,3),true,(95377/1000000)⟩⟩, .regular ⟨.polynomial 34,[23, 516, 499, 3, 2, 517, 473],⟨areaIndex (5,7,8),true,(62443/500000)⟩⟩,
   .regular ⟨.polynomial 15,[483, 2, 500, 9, 17, 493, 19],⟨areaIndex (1,3,7),true,(138507/1000000)⟩⟩, .regular ⟨.polynomial 45,[7, 494, 44, 31, 37, 27, 461],⟨areaIndex (0,2,7),true,(199/2000)⟩⟩,
   .regular ⟨.polynomial 16,[491, 32, 504, 28, 506, 495, 462],⟨areaIndex (2,5,7),true,(52243/500000)⟩⟩, .regular ⟨.polynomial 17,[526, 487, 44, 7, 47, 492, 424],⟨areaIndex (0,4,8),true,(11327/62500)⟩⟩,
   .regular ⟨.polynomial 37,[6, 41, 497, 508, 34, 493, 425],⟨areaIndex (1,4,7),true,(58993/500000)⟩⟩, .regular ⟨.polynomial 48,[14, 481, 494, 30, 499, 36, 426],⟨areaIndex (4,7,9),true,(12573/125000)⟩⟩,
   .regular ⟨.polynomial 53,[495, 17, 500, 488, 13, 483, 461],⟨areaIndex (5,8,9),true,(100569/1000000)⟩⟩, .regular ⟨.polynomial 46,[13, 480, 467],⟨areaIndex (0,3,4),false,(830493/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(830493/1000000)⟩, ⟨areaIndex (5,8,9),true,(100569/1000000)⟩, ⟨areaIndex (4,7,9),true,(12573/125000)⟩,
   ⟨areaIndex (1,4,7),true,(58993/500000)⟩, ⟨areaIndex (0,4,8),true,(11327/62500)⟩, ⟨areaIndex (2,5,7),true,(52243/500000)⟩,
   ⟨areaIndex (0,2,7),true,(199/2000)⟩, ⟨areaIndex (1,3,7),true,(138507/1000000)⟩, ⟨areaIndex (5,7,8),true,(62443/500000)⟩,
   ⟨areaIndex (1,2,3),true,(95377/1000000)⟩, ⟨areaIndex (1,2,4),true,(108313/1000000)⟩, ⟨areaIndex (1,5,8),true,(77229/200000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 21,[6, 520, 55],⟨areaIndex (0,2,8),true,(288657/1000000)⟩⟩, .regular ⟨.polynomial 38,[526, 5, 496],⟨areaIndex (0,3,4),true,(5738/15625)⟩⟩,
   .regular ⟨.polynomial 23,[5, 510, 135],⟨areaIndex (1,4,8),true,(20457/62500)⟩⟩, .regular ⟨.polynomial 50,[35, 511, 11],⟨areaIndex (1,5,8),true,(386161/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[505, 37, 6],⟨areaIndex (2,4,9),true,(81779/250000)⟩⟩, .regular ⟨.polynomial 40,[10, 60, 13],⟨areaIndex (2,5,8),true,(325529/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[11, 39, 490],⟨areaIndex (2,5,9),true,(165509/500000)⟩⟩, .regular ⟨.polynomial 41,[499, 498, 15],⟨areaIndex (3,5,7),true,(155443/500000)⟩⟩,
   .regular ⟨.polynomial 54,[500, 498, 9],⟨areaIndex (3,5,9),true,(286569/1000000)⟩⟩, .support 47 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [22, 30] ⟨areaIndex (0,1,4),true,(55157/500000)⟩,
   .regular ⟨.polynomial 55,[27],⟨areaIndex (2,4,5),false,(303993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,2, true⟩,[48, 519, 531, 37, 547, 47],⟨areaIndex (0,2,7),false,(62131/125000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(62131/125000)⟩, ⟨areaIndex (2,4,5),false,(303993/1000000)⟩, ⟨areaIndex (0,1,4),true,(55157/500000)⟩,
   ⟨areaIndex (3,5,9),true,(286569/1000000)⟩, ⟨areaIndex (3,5,7),true,(155443/500000)⟩, ⟨areaIndex (2,5,9),true,(165509/500000)⟩,
   ⟨areaIndex (2,5,8),true,(325529/1000000)⟩, ⟨areaIndex (2,4,9),true,(81779/250000)⟩, ⟨areaIndex (1,5,8),true,(386161/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(20457/62500)⟩, ⟨areaIndex (0,3,4),true,(5738/15625)⟩, ⟨areaIndex (0,2,8),true,(288657/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,0,4, false⟩,[49, 520, 532, 38, 493, 35],⟨areaIndex (0,4,7),false,(59019/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[50, 521, 533, 39, 493, 35],⟨areaIndex (0,5,7),false,(248631/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[51, 522, 534, 40, 4, 35],⟨areaIndex (1,4,7),false,(214177/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,5, false⟩,[52, 523, 535, 41, 549, 35],⟨areaIndex (1,5,7),false,(494033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[484, 511, 13, 41, 498, 497],⟨areaIndex (0,1,8),false,(567637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[485, 512, 14, 42, 551, 29, 540],⟨areaIndex (0,5,8),true,(50137/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[39, 151, 526, 21, 27, 35, 42],⟨areaIndex (2,3,7),true,(187369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[40, 152, 527, 22, 533, 14, 38],⟨areaIndex (2,7,9),true,(4173/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,3, true⟩,[483, 139, 521, 1, 29, 488],⟨areaIndex (1,3,7),false,(226769/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[484, 140, 522, 2, 484],⟨areaIndex (3,4,7),false,(588249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[485, 141, 523, 3, 451, 519],⟨areaIndex (3,5,7),false,(594181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[452, 515, 17, 47, 486, 525],⟨areaIndex (2,4,8),false,(1007/1600)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(1007/1600)⟩, ⟨areaIndex (3,5,7),false,(594181/1000000)⟩, ⟨areaIndex (3,4,7),false,(588249/1000000)⟩,
   ⟨areaIndex (1,3,7),false,(226769/500000)⟩, ⟨areaIndex (2,7,9),true,(4173/31250)⟩, ⟨areaIndex (2,3,7),true,(187369/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(50137/250000)⟩, ⟨areaIndex (0,1,8),false,(567637/1000000)⟩, ⟨areaIndex (1,5,7),false,(494033/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(214177/500000)⟩, ⟨areaIndex (0,5,7),false,(248631/500000)⟩, ⟨areaIndex (0,4,7),false,(59019/125000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 157, 79, 525, 560, 14, 37],⟨areaIndex (0,1,7),true,(128353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,8,9, false⟩,[1, 158, 80, 526, 482, 43],⟨areaIndex (7,8,9),false,(54949/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[4, 159, 517, 521, 539, 33],⟨areaIndex (1,3,8),true,(133029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[5, 160, 518, 522, 44, 8],⟨areaIndex (2,3,8),true,(69829/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,4, false⟩,[5, 36, 519, 520, 28, 551, 15],⟨areaIndex (0,4,8),false,(629863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, false⟩,[6, 37, 520, 521, 503, 15],⟨areaIndex (0,5,8),false,(169131/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[7, 38, 521, 522, 498, 540, 15],⟨areaIndex (1,4,8),false,(664001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[8, 39, 522, 523, 498, 15],⟨areaIndex (1,5,8),false,(23671/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[9, 40, 523, 524, 535, 25, 12],⟨areaIndex (2,8,9),true,(68299/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,7, true⟩,[10, 41, 524, 525, 10],⟨areaIndex (5,7,8),false,(408181/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[9, 560, 41],⟨areaIndex (0,1,3),true,(17993/50000)⟩⟩, .regular ⟨.polynomial 27,[10, 555, 543],⟨areaIndex (0,1,8),true,(314353/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(314353/1000000)⟩, ⟨areaIndex (0,1,3),true,(17993/50000)⟩, ⟨areaIndex (5,7,8),false,(408181/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(68299/500000)⟩, ⟨areaIndex (1,5,8),false,(23671/31250)⟩, ⟨areaIndex (1,4,8),false,(664001/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(169131/250000)⟩, ⟨areaIndex (0,4,8),false,(629863/1000000)⟩, ⟨areaIndex (2,3,8),true,(69829/500000)⟩,
   ⟨areaIndex (1,3,8),true,(133029/1000000)⟩, ⟨areaIndex (7,8,9),false,(54949/125000)⟩, ⟨areaIndex (0,1,7),true,(128353/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 27,[19, 11, 544],⟨areaIndex (0,7,8),false,(86571/250000)⟩⟩, .regular ⟨.polynomial 1,[562, 19, 529],⟨areaIndex (0,3,5),true,(96637/250000)⟩⟩,
   .regular ⟨.polynomial 56,[467, 10, 530],⟨areaIndex (2,5,8),false,(337171/500000)⟩⟩, .regular ⟨.polynomial 57,[540, 19, 41],⟨areaIndex (2,4,9),true,(4089/12500)⟩⟩,
   .regular ⟨.polynomial 58,[45, 20, 524],⟨areaIndex (2,5,9),true,(165511/500000)⟩⟩, .regular ⟨.polynomial 59,[575, 56, 3, 107, 508],⟨areaIndex (0,2,5),true,(53141/500000)⟩⟩,
   .regular ⟨.polynomial 34,[74, 567, 550, 4, 38, 568, 524],⟨areaIndex (5,7,8),true,(31223/250000)⟩⟩, .regular ⟨.polynomial 45,[8, 544, 41, 81, 33, 24, 511],⟨areaIndex (0,2,7),true,(19901/200000)⟩⟩,
   .regular ⟨.polynomial 17,[575, 536, 93, 6, 43, 541, 473],⟨areaIndex (0,4,8),true,(45311/250000)⟩⟩, .regular ⟨.polynomial 37,[55, 37, 546, 557, 83, 542, 474],⟨areaIndex (1,4,7),true,(29497/250000)⟩⟩,
   .regular ⟨.polynomial 46,[11, 527, 514],⟨areaIndex (0,3,4),false,(830489/1000000)⟩⟩, .regular ⟨.polynomial 20,[3, 573, 28],⟨areaIndex (0,2,3),true,(189937/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(189937/500000)⟩, ⟨areaIndex (0,3,4),false,(830489/1000000)⟩, ⟨areaIndex (1,4,7),true,(29497/250000)⟩,
   ⟨areaIndex (0,4,8),true,(45311/250000)⟩, ⟨areaIndex (0,2,7),true,(19901/200000)⟩, ⟨areaIndex (5,7,8),true,(31223/250000)⟩,
   ⟨areaIndex (0,2,5),true,(53141/500000)⟩, ⟨areaIndex (2,5,9),true,(165511/500000)⟩, ⟨areaIndex (2,4,9),true,(4089/12500)⟩,
   ⟨areaIndex (2,5,8),false,(337171/500000)⟩, ⟨areaIndex (0,3,5),true,(96637/250000)⟩, ⟨areaIndex (0,7,8),false,(86571/250000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 21,[4, 568, 103],⟨areaIndex (0,2,8),true,(144331/500000)⟩⟩, .regular ⟨.polynomial 38,[574, 4, 544],⟨areaIndex (0,3,4),true,(91811/250000)⟩⟩,
   .regular ⟨.polynomial 23,[4, 558, 183],⟨areaIndex (1,4,8),true,(163657/500000)⟩⟩, .regular ⟨.polynomial 40,[56, 106, 8],⟨areaIndex (2,5,8),true,(65107/200000)⟩⟩,
   .regular ⟨.polynomial 41,[544, 543, 9],⟨areaIndex (3,5,7),true,(77723/250000)⟩⟩, .support 47 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [17, 22] ⟨areaIndex (0,1,4),true,(22063/200000)⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,4, false⟩,[37, 562, 574, 29, 535, 25],⟨areaIndex (0,4,7),false,(472143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[38, 563, 575, 30, 535, 25],⟨areaIndex (0,5,7),false,(497261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[39, 564, 576, 31, 2, 25],⟨areaIndex (1,4,7),false,(6693/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[525, 552, 6, 30, 539, 538],⟨areaIndex (0,1,8),false,(141909/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[27, 191, 566, 12, 572, 18, 25],⟨areaIndex (2,7,9),true,(133537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[488, 6, 64, 40, 488],⟨areaIndex (2,5,7),false,(408739/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(408739/1000000)⟩, ⟨areaIndex (2,7,9),true,(133537/1000000)⟩, ⟨areaIndex (0,1,8),false,(141909/250000)⟩,
   ⟨areaIndex (1,4,7),false,(6693/15625)⟩, ⟨areaIndex (0,5,7),false,(497261/1000000)⟩, ⟨areaIndex (0,4,7),false,(472143/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(22063/200000)⟩, ⟨areaIndex (3,5,7),true,(77723/250000)⟩, ⟨areaIndex (2,5,8),true,(65107/200000)⟩,
   ⟨areaIndex (1,4,8),true,(163657/500000)⟩, ⟨areaIndex (0,3,4),true,(91811/250000)⟩, ⟨areaIndex (0,2,8),true,(144331/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[489, 552, 8, 32, 523, 562],⟨areaIndex (2,4,8),false,(314687/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,4, false⟩,[38, 18, 552, 553, 14, 584, 6],⟨areaIndex (0,4,8),false,(629859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, false⟩,[39, 19, 553, 554, 536, 6],⟨areaIndex (0,5,8),false,(676523/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(676523/1000000)⟩, ⟨areaIndex (0,4,8),false,(629859/1000000)⟩, ⟨areaIndex (2,4,8),false,(314687/500000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),false,(3503470697/5000000000)⟩, ⟨areaIndex (0,1,7),true,(128353/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(314353/1000000)⟩, ⟨areaIndex (0,1,8),false,(141909/250000)⟩, ⟨areaIndex (0,2,3),true,(189937/500000)⟩,
   ⟨areaIndex (0,2,4),true,(20924254561/100000000000)⟩, ⟨areaIndex (0,2,4),false,(161293897617/200000000000)⟩, ⟨areaIndex (0,2,5),true,(53141/500000)⟩,
   ⟨areaIndex (0,2,7),true,(19901/200000)⟩, ⟨areaIndex (0,2,7),false,(62131/125000)⟩, ⟨areaIndex (0,2,8),true,(144331/500000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,9),false,(75552383/125000000)⟩, ⟨areaIndex (0,3,4),true,(91811/250000)⟩,
   ⟨areaIndex (0,3,4),false,(830489/1000000)⟩, ⟨areaIndex (0,3,5),true,(96637/250000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(45311/250000)⟩,
   ⟨areaIndex (0,4,8),false,(629859/1000000)⟩, ⟨areaIndex (0,5,8),false,(676523/1000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),false,(86571/250000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),false,(18485809/25000000)⟩, ⟨areaIndex (1,2,3),true,(95377/1000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (1,2,4),true,(108313/1000000)⟩, ⟨areaIndex (1,2,5),true,(10477/100000)⟩, ⟨areaIndex (1,2,7),true,(94629/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(496513/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(35147/50000)⟩,
   ⟨areaIndex (1,3,4),false,(893289/1000000)⟩, ⟨areaIndex (1,3,7),true,(138507/1000000)⟩, ⟨areaIndex (1,3,7),false,(226769/500000)⟩,
   ⟨areaIndex (1,3,8),true,(133029/1000000)⟩, ⟨areaIndex (1,3,9),false,(140601008733/200000000000)⟩, ⟨areaIndex (1,4,7),true,(29497/250000)⟩,
   ⟨areaIndex (1,4,7),false,(6693/15625)⟩, ⟨areaIndex (1,4,8),true,(163657/500000)⟩, ⟨areaIndex (1,4,8),false,(664001/1000000)⟩,
   ⟨areaIndex (1,4,9),false,(893289/1000000)⟩, ⟨areaIndex (1,5,8),false,(23671/31250)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(696007/1000000)⟩, ⟨areaIndex (2,3,4),false,(868617123/1000000000)⟩, ⟨areaIndex (2,3,5),true,(696007/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,7),true,(187369/1000000)⟩, ⟨areaIndex (2,3,7),false,(118323/250000)⟩,
   ⟨areaIndex (2,3,8),true,(69829/500000)⟩, ⟨areaIndex (2,3,8),false,(94027/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(106711/1000000)⟩, ⟨areaIndex (2,4,5),false,(303993/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(305483/1000000)⟩, ⟨areaIndex (2,4,8),false,(314687/500000)⟩, ⟨areaIndex (2,5,7),true,(52243/500000)⟩,
   ⟨areaIndex (2,5,7),false,(408739/1000000)⟩, ⟨areaIndex (2,5,8),true,(65107/200000)⟩, ⟨areaIndex (2,5,8),false,(337171/500000)⟩,
   ⟨areaIndex (2,5,9),true,(165511/500000)⟩, ⟨areaIndex (2,7,8),true,(96157/1000000)⟩, ⟨areaIndex (2,7,9),true,(133537/1000000)⟩,
   ⟨areaIndex (2,7,9),false,(28045236989/62500000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(286569/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),false,(265611/1000000)⟩, ⟨areaIndex (3,8,9),false,(428539/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(58163/500000)⟩, ⟨areaIndex (5,7,8),true,(31223/250000)⟩,
   ⟨areaIndex (5,7,8),false,(408181/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),false,(54949/125000)⟩]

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
  have hsub : exported.all (state43.contains) = true := by decide +kernel
  intro e he
  exact hb44 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpmpmpmpStage2
