module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpmmmppmmpmHm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmpmhmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((78343/500000),(554719/1000000)), ((55137/500000),(285151/1000000)), ((135501/250000),(881577/1000000)), ((30459/50000),(907/1000)), ((458097/1000000),(718893/1000000)), ((11253/15625),(1)), ((1427/10000),(49387/125000)), ((154211/1000000),(547889/1000000)), ((584111/1000000),(429117/500000)), ((218689/1000000),(302411/500000)), ((412219/1000000),(683333/1000000)), ((247569/500000),(54293/62500)), ((211553/250000),(1)), ((4823/40000),(48267/100000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false, Bracket.fact (0,4,6) false,
   Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (6,7,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (2,4,6) true, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (3,5,6) true, Bracket.fact (4,6,7) true, Bracket.fact (4,6,9) true,
   Bracket.fact (5,6,8) true, Bracket.fact (5,6,9) true, Bracket.fact (6,8,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (5,6,7) true, Bracket.fact (1,5,6) false,
   Bracket.fact (0,3,6) false, Bracket.fact (1,4,6) true, Bracket.fact (0,6,8) true,
   Bracket.fact (1,6,7) false, Bracket.fact (1,6,8) false, Bracket.fact (3,6,7) true,
   Bracket.fact (3,6,8) false, Bracket.fact (4,6,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(710868463981/1000000000000)⟩, ⟨areaIndex (2,6,9),false,(110915758031/250000000000)⟩, ⟨areaIndex (2,5,9),false,(17990126767/25000000000)⟩,
   ⟨areaIndex (2,4,9),false,(49849539169/100000000000)⟩, ⟨areaIndex (2,4,5),false,(11943957573/15625000000)⟩, ⟨areaIndex (2,3,4),false,(534099649/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(47147597579/50000000000)⟩, ⟨areaIndex (1,4,9),false,(33911489671/40000000000)⟩, ⟨areaIndex (1,4,5),false,(718893/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(494872259/500000000)⟩, ⟨areaIndex (1,3,4),false,(33891959243/50000000000)⟩, ⟨areaIndex (1,2,4),false,(771303/1000000)⟩,
   ⟨areaIndex (0,5,9),false,(421657/500000)⟩, ⟨areaIndex (0,4,9),false,(869273945123/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(107010836847/125000000000)⟩,
   ⟨areaIndex (0,1,9),false,(273386934287/500000000000)⟩, ⟨areaIndex (0,1,8),false,(234293186373/500000000000)⟩, ⟨areaIndex (0,1,5),false,(120235915207/500000000000)⟩,
   ⟨areaIndex (0,1,4),false,(262877964249/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,6,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(458097/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,6,8),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(5637083469/15625000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(63588840357/500000000000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(495459192867/1000000000000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (710868463981/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,6,9) false false
      [((-1),[6, 13]), ((1),[2, 13]), ((1),[7, 12]), ((-1),[2, 7])] (110915758031/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (17990126767/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (49849539169/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (11943957573/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (534099649/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (47147597579/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (33911489671/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (718893/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (494872259/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (33891959243/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (771303/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (421657/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (869273945123/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (107010836847/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (273386934287/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (234293186373/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (120235915207/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (262877964249/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (458097/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (5637083469/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,8) true true
      [((-1),[2, 11]), ((1),[1, 11])] (63588840357/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (495459192867/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,4,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,4,5,6,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨9,1,2,5,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨9,1,4,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 4 0 3 5 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 4 0 5 6 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 4 0 1 3 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 4 0 5 7 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 4 0 7 8 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 2 4 3 5 8 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 5 9 1 2 4 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 5 9 1 4 7 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 5 9 2 3 4 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 6 8 1 2 3 5

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,4,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,4,8,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,5,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,7,8,9)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (1,2,4,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,3,4,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,7,8,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (2,3,4,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (3,5,6,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (3,5,8,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (4,5,7,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def terms31 : SignedPoly := [((1),[(0,1,9)]), ((-1),[(0,4,9)]), ((-93/91),[])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,9,4)) (ps := [6, 7, 8]) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[(2,8,9),(2,6,9)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(6,8,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 8) (c := 5) (d := 6) (e := 2) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation35 : Relation := .fan (1,2,3) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,8,9) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (2,3,4) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (3,5,9) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (4,5,7) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨4,1,5,7,8⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨4,1,7,8,9⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 2 4 1 7 8 9

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 2 4 3 7 8 9

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 6 8 1 2 3 4

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (2,3,7,8)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (2,4,7,9)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 0 8 1 2 4 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 1 4 2 3 6 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (0,2,4) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def terms52 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation53 : Relation := .affine (0,2,4,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   clause52_holds S hs,
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[57, 51, 39],⟨areaIndex (1,2,4),true,(313177/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 52, 25],⟨areaIndex (1,8,9),false,(165447/250000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 42, 37],⟨areaIndex (4,7,9),false,(19531/62500)⟩⟩, .regular ⟨.polynomial 3,[56, 51, 53, 52, 11],⟨areaIndex (1,6,9),true,(179559/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[78, 28, 69, 55, 11],⟨areaIndex (0,4,8),true,(21347/200000)⟩⟩, .regular ⟨.polynomial 5,[59, 44, 56, 46, 16],⟨areaIndex (4,5,8),true,(19747/200000)⟩⟩,
   .regular ⟨.polynomial 6,[57, 44, 56, 45, 17],⟨areaIndex (4,8,9),true,(117319/1000000)⟩⟩, .regular ⟨.polynomial 7,[72, 28, 69, 34, 4],⟨areaIndex (0,5,9),true,(9049/31250)⟩⟩,
   .regular ⟨.polynomial 8,[64, 28, 56, 42, 6],⟨areaIndex (2,5,9),true,(305649/1000000)⟩⟩, .regular ⟨.polynomial 9,[59, 28, 54, 2, 7],⟨areaIndex (4,7,9),true,(114013/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[79, 61, 41, 84, 78, 64, 20],⟨areaIndex (0,5,8),true,(15757/125000)⟩⟩, .regular ⟨.polynomial 11,[75, 62, 74, 65, 0, 64, 29],⟨areaIndex (5,6,8),true,(25641/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(25641/250000)⟩, ⟨areaIndex (0,5,8),true,(15757/125000)⟩, ⟨areaIndex (4,7,9),true,(114013/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(305649/1000000)⟩, ⟨areaIndex (0,5,9),true,(9049/31250)⟩, ⟨areaIndex (4,8,9),true,(117319/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(19747/200000)⟩, ⟨areaIndex (0,4,8),true,(21347/200000)⟩, ⟨areaIndex (1,6,9),true,(179559/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(19531/62500)⟩, ⟨areaIndex (1,8,9),false,(165447/250000)⟩, ⟨areaIndex (1,2,4),true,(313177/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[87, 51, 80, 11, 83, 56, 26],⟨areaIndex (1,3,8),true,(155257/1000000)⟩⟩, .regular ⟨.polynomial 13,[34, 83, 75, 54, 5, 53, 16],⟨areaIndex (0,5,7),true,(115959/500000)⟩⟩,
   .regular ⟨.polynomial 14,[33, 84, 75, 54, 76, 53, 17],⟨areaIndex (0,7,8),true,(80917/500000)⟩⟩, .regular ⟨.polynomial 15,[46, 53, 35, 59, 45, 54, 19],⟨areaIndex (3,8,9),true,(101831/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[15, 36, 55, 64, 67, 7, 16],⟨areaIndex (1,2,8),true,(171751/1000000)⟩⟩, .regular ⟨.polynomial 17,[69, 37, 42, 65, 68, 38, 17],⟨areaIndex (1,7,8),true,(6973/50000)⟩⟩,
   .regular ⟨.polynomial 18,[62, 39, 58, 48, 60, 45, 20],⟨areaIndex (3,4,7),true,(108171/1000000)⟩⟩, .regular ⟨.polynomial 19,[79, 7, 62, 65, 78, 48, 28],⟨areaIndex (2,6,8),true,(60169/500000)⟩⟩,
   .regular ⟨.polynomial 20,[15, 5, 45],⟨areaIndex (0,4,7),true,(361569/1000000)⟩⟩, .regular ⟨.polynomial 21,[16, 34, 14],⟨areaIndex (0,8,9),false,(32261/50000)⟩⟩,
   .regular ⟨.polynomial 22,[8, 84, 43],⟨areaIndex (0,5,9),true,(208959/500000)⟩⟩, .regular ⟨.polynomial 23,[8, 85, 42],⟨areaIndex (0,8,9),true,(173917/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(173917/500000)⟩, ⟨areaIndex (0,5,9),true,(208959/500000)⟩, ⟨areaIndex (0,8,9),false,(32261/50000)⟩,
   ⟨areaIndex (0,4,7),true,(361569/1000000)⟩, ⟨areaIndex (2,6,8),true,(60169/500000)⟩, ⟨areaIndex (3,4,7),true,(108171/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(6973/50000)⟩, ⟨areaIndex (1,2,8),true,(171751/1000000)⟩, ⟨areaIndex (3,8,9),true,(101831/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(80917/500000)⟩, ⟨areaIndex (0,5,7),true,(115959/500000)⟩, ⟨areaIndex (1,3,8),true,(155257/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[7, 75, 63],⟨areaIndex (1,2,4),true,(357751/1000000)⟩⟩, .regular ⟨.polynomial 25,[12, 76, 58],⟨areaIndex (1,3,4),true,(341257/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 71, 45],⟨areaIndex (1,8,9),true,(16273/50000)⟩⟩, .regular ⟨.polynomial 27,[69, 67, 8],⟨areaIndex (2,3,4),true,(294171/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[59, 57, 16],⟨areaIndex (3,5,6),true,(72141/250000)⟩⟩, .regular ⟨.polynomial 29,[60, 13, 49],⟨areaIndex (3,5,9),true,(287831/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[24, 55, 52],⟨areaIndex (4,5,7),true,(56947/200000)⟩⟩, .regular ⟨.polynomial 31,[44],⟨areaIndex (0,1,9),true,(2386/15625)⟩⟩,
   .support 32 ⟨areaIndex (2,8,9), areaIndex (2,6,9), areaIndex (6,8,9), (1023/1000)⟩ [66, 33] ⟨areaIndex (6,8,9),true,(79/500)⟩, .regular ⟨.polynomial 33,[76],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 34,[6],⟨areaIndex (2,4,5),false,(705829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 6,4,9, false⟩,[53, 88, 101, 107, 48, 42],⟨areaIndex (4,6,9),false,(711709/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,6,9),false,(711709/1000000)⟩, ⟨areaIndex (2,4,5),false,(705829/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (6,8,9),true,(79/500)⟩, ⟨areaIndex (0,1,9),true,(2386/15625)⟩, ⟨areaIndex (4,5,7),true,(56947/200000)⟩,
   ⟨areaIndex (3,5,9),true,(287831/1000000)⟩, ⟨areaIndex (3,5,6),true,(72141/250000)⟩, ⟨areaIndex (2,3,4),true,(294171/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(16273/50000)⟩, ⟨areaIndex (1,3,4),true,(341257/1000000)⟩, ⟨areaIndex (1,2,4),true,(357751/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 6,4,5, false⟩,[52, 82, 99, 108, 103, 90, 30],⟨areaIndex (4,5,6),true,(147283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[50, 27, 99, 16, 113, 12, 93],⟨areaIndex (1,2,7),true,(30331/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[51, 28, 100, 17, 6, 88],⟨areaIndex (1,7,9),true,(23569/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[52, 32, 15, 34, 115, 14, 95],⟨areaIndex (1,2,8),true,(99469/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,0,1, true⟩,[52, 61, 102, 26, 57, 55],⟨areaIndex (0,1,7),false,(226349/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,4, false⟩,[53, 62, 103, 27, 115, 95, 48],⟨areaIndex (1,4,7),false,(590247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[54, 63, 104, 28, 115, 48],⟨areaIndex (1,5,7),false,(9059/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[21, 62, 105, 28, 108, 36],⟨areaIndex (4,7,9),true,(5847/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,1, true⟩,[2, 69, 26, 95, 62, 3],⟨areaIndex (0,1,8),false,(431407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,5, false⟩,[3, 70, 27, 96, 99, 14],⟨areaIndex (4,5,8),true,(101707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[4, 71, 28, 97, 96, 2],⟨areaIndex (4,8,9),true,(31943/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[54, 0, 20, 98, 121, 112],⟨areaIndex (0,4,8),true,(59089/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(59089/500000)⟩, ⟨areaIndex (4,8,9),true,(31943/250000)⟩, ⟨areaIndex (4,5,8),true,(101707/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(431407/1000000)⟩, ⟨areaIndex (4,7,9),true,(5847/50000)⟩, ⟨areaIndex (1,5,7),false,(9059/12500)⟩,
   ⟨areaIndex (1,4,7),false,(590247/1000000)⟩, ⟨areaIndex (0,1,7),false,(226349/500000)⟩, ⟨areaIndex (1,2,8),true,(99469/500000)⟩,
   ⟨areaIndex (1,7,9),true,(23569/250000)⟩, ⟨areaIndex (1,2,7),true,(30331/250000)⟩, ⟨areaIndex (4,5,6),true,(147283/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[55, 1, 21, 99, 16, 61],⟨areaIndex (0,8,9),false,(619893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[56, 2, 22, 100, 56],⟨areaIndex (1,8,9),false,(78377/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,4, true⟩,[7, 73, 97, 99, 61, 15, 90],⟨areaIndex (2,4,6),false,(651989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[1, 70, 12, 33, 25, 84, 83],⟨areaIndex (3,4,7),true,(129821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[2, 71, 13, 34, 102, 5],⟨areaIndex (4,7,9),true,(61073/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[58, 1, 93, 95, 18, 19],⟨areaIndex (4,5,7),false,(513307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[59, 2, 94, 96, 91, 25, 17],⟨areaIndex (5,6,7),true,(17063/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 8,2,9, true⟩,[4, 81, 35, 94, 58, 56],⟨areaIndex (2,8,9),false,(419569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,6, true⟩,[0, 75, 91, 92, 114, 102, 52],⟨areaIndex (1,6,7),true,(56093/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 76, 92, 93, 29, 90, 89],⟨areaIndex (3,4,7),true,(13759/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 80, 83, 12, 90, 28, 86],⟨areaIndex (3,8,9),true,(128299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 8,0,5, true⟩,[23, 26, 12, 85, 126, 123, 36],⟨areaIndex (0,5,8),true,(135457/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(135457/1000000)⟩, ⟨areaIndex (3,8,9),true,(128299/1000000)⟩, ⟨areaIndex (3,4,7),true,(13759/100000)⟩,
   ⟨areaIndex (1,6,7),true,(56093/500000)⟩, ⟨areaIndex (2,8,9),false,(419569/1000000)⟩, ⟨areaIndex (5,6,7),true,(17063/125000)⟩,
   ⟨areaIndex (4,5,7),false,(513307/1000000)⟩, ⟨areaIndex (4,7,9),true,(61073/500000)⟩, ⟨areaIndex (3,4,7),true,(129821/1000000)⟩,
   ⟨areaIndex (2,4,6),false,(651989/1000000)⟩, ⟨areaIndex (1,8,9),false,(78377/125000)⟩, ⟨areaIndex (0,8,9),false,(619893/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 35,[22, 115, 102],⟨areaIndex (1,2,3),true,(76831/250000)⟩⟩, .regular ⟨.polynomial 0,[21, 112, 100],⟨areaIndex (1,2,4),true,(192469/500000)⟩⟩,
   .regular ⟨.polynomial 36,[44, 23, 81],⟨areaIndex (1,8,9),true,(20421/62500)⟩⟩, .regular ⟨.polynomial 37,[105, 103, 5],⟨areaIndex (2,3,4),true,(32359/100000)⟩⟩,
   .regular ⟨.polynomial 38,[95, 5, 84],⟨areaIndex (3,5,9),true,(314299/1000000)⟩⟩, .regular ⟨.polynomial 39,[19, 90, 87],⟨areaIndex (4,5,7),true,(287707/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[120, 91, 117, 0, 24],⟨areaIndex (4,5,8),true,(4087/40000)⟩⟩, .regular ⟨.polynomial 41,[118, 14, 117, 92, 25],⟨areaIndex (4,8,9),true,(8037/62500)⟩⟩,
   .regular ⟨.polynomial 42,[36, 15, 130, 118, 81],⟨areaIndex (1,7,9),true,(19141/200000)⟩⟩, .regular ⟨.polynomial 43,[134, 88, 131, 1, 20],⟨areaIndex (4,7,9),true,(12341/100000)⟩⟩,
   .regular ⟨.polynomial 11,[134, 121, 133, 124, 10, 123, 88],⟨areaIndex (5,6,8),true,(104227/1000000)⟩⟩, .regular ⟨.polynomial 13,[92, 141, 133, 112, 48, 111, 74],⟨areaIndex (0,5,7),true,(31983/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(31983/125000)⟩, ⟨areaIndex (5,6,8),true,(104227/1000000)⟩, ⟨areaIndex (4,7,9),true,(12341/100000)⟩,
   ⟨areaIndex (1,7,9),true,(19141/200000)⟩, ⟨areaIndex (4,8,9),true,(8037/62500)⟩, ⟨areaIndex (4,5,8),true,(4087/40000)⟩,
   ⟨areaIndex (4,5,7),true,(287707/1000000)⟩, ⟨areaIndex (3,5,9),true,(314299/1000000)⟩, ⟨areaIndex (2,3,4),true,(32359/100000)⟩,
   ⟨areaIndex (1,8,9),true,(20421/62500)⟩, ⟨areaIndex (1,2,4),true,(192469/500000)⟩, ⟨areaIndex (1,2,3),true,(76831/250000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 14,[91, 142, 48, 112, 134, 111, 75],⟨areaIndex (0,7,8),true,(43669/250000)⟩⟩, .regular ⟨.polynomial 44,[92, 11, 10, 113, 4, 112, 76],⟨areaIndex (1,7,8),true,(241/1600)⟩⟩,
   .regular ⟨.polynomial 45,[93, 10, 15, 114, 102, 113, 77],⟨areaIndex (3,7,8),true,(20331/200000)⟩⟩, .regular ⟨.polynomial 46,[14, 101, 11, 121, 13, 104, 85],⟨areaIndex (2,6,8),true,(223/1600)⟩⟩,
   .regular ⟨.polynomial 20,[28, 3, 101],⟨areaIndex (0,4,7),true,(192927/500000)⟩⟩, .regular ⟨.polynomial 22,[5, 139, 98],⟨areaIndex (0,5,9),true,(55233/125000)⟩⟩,
   .regular ⟨.polynomial 23,[5, 140, 97],⟨areaIndex (0,8,9),true,(90169/250000)⟩⟩, .regular ⟨.polynomial 26,[5, 10, 98],⟨areaIndex (1,8,9),true,(33933/100000)⟩⟩,
   .regular ⟨.polynomial 47,[122, 116, 5],⟨areaIndex (2,3,8),true,(57531/200000)⟩⟩, .regular ⟨.polynomial 48,[121, 116, 11],⟨areaIndex (2,4,9),true,(30941/100000)⟩⟩,
   .regular ⟨.polynomial 28,[113, 111, 11],⟨areaIndex (3,5,6),true,(290227/1000000)⟩⟩, .regular ⟨.polynomial 30,[16, 108, 105],⟨areaIndex (4,5,7),true,(11527/40000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(11527/40000)⟩, ⟨areaIndex (3,5,6),true,(290227/1000000)⟩, ⟨areaIndex (2,4,9),true,(30941/100000)⟩,
   ⟨areaIndex (2,3,8),true,(57531/200000)⟩, ⟨areaIndex (1,8,9),true,(33933/100000)⟩, ⟨areaIndex (0,8,9),true,(90169/250000)⟩,
   ⟨areaIndex (0,5,9),true,(55233/125000)⟩, ⟨areaIndex (0,4,7),true,(192927/500000)⟩, ⟨areaIndex (2,6,8),true,(223/1600)⟩,
   ⟨areaIndex (3,7,8),true,(20331/200000)⟩, ⟨areaIndex (1,7,8),true,(241/1600)⟩, ⟨areaIndex (0,7,8),true,(43669/250000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 34,[20],⟨areaIndex (2,4,5),false,(67641/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,4,5, false⟩,[40, 131, 148, 157, 152, 139, 18],⟨areaIndex (4,5,6),true,(76351/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[99, 16, 148, 9, 162, 24, 142],⟨areaIndex (1,2,7),true,(124233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[100, 17, 149, 10, 55, 137],⟨areaIndex (1,7,9),true,(95927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[101, 20, 9, 40, 164, 26, 144],⟨areaIndex (1,2,8),true,(214129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[40, 108, 151, 16, 44, 104],⟨areaIndex (0,1,7),false,(111859/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,2,3, false⟩,[98, 4, 139, 143, 29, 26, 133],⟨areaIndex (2,3,6),true,(7189/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,1, true⟩,[49, 116, 17, 142, 109, 1],⟨areaIndex (0,1,8),false,(215289/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,5, false⟩,[50, 117, 18, 143, 146, 8],⟨areaIndex (4,5,8),true,(102249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[51, 118, 19, 144, 143, 23],⟨areaIndex (4,8,9),true,(16099/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[101, 0, 14, 145, 168, 159],⟨areaIndex (0,4,8),true,(59257/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[102, 1, 15, 146, 63, 108],⟨areaIndex (0,8,9),false,(618663/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(618663/1000000)⟩, ⟨areaIndex (0,4,8),true,(59257/500000)⟩, ⟨areaIndex (4,8,9),true,(16099/125000)⟩,
   ⟨areaIndex (4,5,8),true,(102249/1000000)⟩, ⟨areaIndex (0,1,8),false,(215289/500000)⟩, ⟨areaIndex (2,3,6),true,(7189/20000)⟩,
   ⟨areaIndex (0,1,7),false,(111859/250000)⟩, ⟨areaIndex (1,2,8),true,(214129/1000000)⟩, ⟨areaIndex (1,7,9),true,(95927/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(124233/1000000)⟩, ⟨areaIndex (4,5,6),true,(76351/500000)⟩, ⟨areaIndex (2,4,5),false,(67641/100000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 6,2,4, true⟩,[53, 41, 39, 145, 107, 11, 136],⟨areaIndex (2,4,6),false,(322851/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[102, 39, 137, 139, 12, 63],⟨areaIndex (4,5,7),false,(494133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[103, 40, 138, 140, 135, 15, 12],⟨areaIndex (5,6,7),true,(137737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 8,2,9, true⟩,[2, 125, 23, 138, 102, 100],⟨areaIndex (2,8,9),false,(1047/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,6, true⟩,[0, 119, 135, 136, 158, 146, 96],⟨areaIndex (1,6,7),true,(112221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 120, 136, 137, 37, 134, 133],⟨areaIndex (3,4,7),true,(28841/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 124, 127, 9, 134, 37, 130],⟨areaIndex (3,8,9),true,(2693/20000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 8,0,5, true⟩,[67, 70, 9, 129, 170, 167, 25],⟨areaIndex (0,5,8),true,(69293/500000)⟩⟩,
   .regular ⟨.polynomial 35,[17, 159, 146],⟨areaIndex (1,2,3),true,(310233/1000000)⟩⟩, .regular ⟨.polynomial 0,[16, 156, 144],⟨areaIndex (1,2,4),true,(400129/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[32, 18, 125],⟨areaIndex (1,8,9),true,(10611/31250)⟩⟩, .regular ⟨.polynomial 37,[149, 147, 5],⟨areaIndex (2,3,4),true,(66041/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(66041/200000)⟩, ⟨areaIndex (1,8,9),true,(10611/31250)⟩, ⟨areaIndex (1,2,4),true,(400129/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(310233/1000000)⟩, ⟨areaIndex (0,5,8),true,(69293/500000)⟩, ⟨areaIndex (3,8,9),true,(2693/20000)⟩,
   ⟨areaIndex (3,4,7),true,(28841/200000)⟩, ⟨areaIndex (1,6,7),true,(112221/1000000)⟩, ⟨areaIndex (2,8,9),false,(1047/2500)⟩,
   ⟨areaIndex (5,6,7),true,(137737/1000000)⟩, ⟨areaIndex (4,5,7),false,(494133/1000000)⟩, ⟨areaIndex (2,4,6),false,(322851/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 38,[139, 5, 128],⟨areaIndex (3,5,9),true,(6413/20000)⟩⟩, .regular ⟨.polynomial 39,[16, 134, 131],⟨areaIndex (4,5,7),true,(288249/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[164, 135, 161, 0, 68],⟨areaIndex (4,5,8),true,(5113/50000)⟩⟩, .regular ⟨.polynomial 43,[176, 130, 173, 17, 15],⟨areaIndex (4,7,9),true,(24737/200000)⟩⟩,
   .regular ⟨.polynomial 49,[6, 33, 30, 183, 168, 17, 119],⟨areaIndex (0,2,8),true,(71263/250000)⟩⟩, .regular ⟨.polynomial 11,[177, 164, 176, 167, 9, 166, 131],⟨areaIndex (5,6,8),true,(104781/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[23, 165, 143, 8, 33, 167, 124],⟨areaIndex (2,6,8),true,(143681/1000000)⟩⟩, .regular ⟨.polynomial 13,[136, 185, 177, 156, 37, 155, 118],⟨areaIndex (0,5,7),true,(260331/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[135, 186, 37, 156, 178, 155, 119],⟨areaIndex (0,7,8),true,(177071/1000000)⟩⟩, .regular ⟨.polynomial 44,[136, 11, 10, 157, 29, 156, 120],⟨areaIndex (1,7,8),true,(38973/250000)⟩⟩,
   .regular ⟨.polynomial 45,[137, 10, 15, 158, 146, 157, 121],⟨areaIndex (3,7,8),true,(52037/500000)⟩⟩, .regular ⟨.polynomial 20,[24, 2, 144],⟨areaIndex (0,4,7),true,(77717/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(77717/200000)⟩, ⟨areaIndex (3,7,8),true,(52037/500000)⟩, ⟨areaIndex (1,7,8),true,(38973/250000)⟩,
   ⟨areaIndex (0,7,8),true,(177071/1000000)⟩, ⟨areaIndex (0,5,7),true,(260331/1000000)⟩, ⟨areaIndex (2,6,8),true,(143681/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(104781/1000000)⟩, ⟨areaIndex (0,2,8),true,(71263/250000)⟩, ⟨areaIndex (4,7,9),true,(24737/200000)⟩,
   ⟨areaIndex (4,5,8),true,(5113/50000)⟩, ⟨areaIndex (4,5,7),true,(288249/1000000)⟩, ⟨areaIndex (3,5,9),true,(6413/20000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 22,[4, 182, 141],⟨areaIndex (0,5,9),true,(446331/1000000)⟩⟩, .regular ⟨.polynomial 23,[4, 183, 140],⟨areaIndex (0,8,9),true,(363071/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 34, 141],⟨areaIndex (1,8,9),true,(344819/1000000)⟩⟩, .regular ⟨.polynomial 47,[165, 159, 4],⟨areaIndex (2,3,8),true,(145037/500000)⟩⟩,
   .regular ⟨.polynomial 48,[164, 159, 12],⟨areaIndex (2,4,9),true,(61937/200000)⟩⟩, .regular ⟨.polynomial 28,[156, 154, 11],⟨areaIndex (3,5,6),true,(290781/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[15, 151, 148],⟨areaIndex (4,5,7),true,(14413/50000)⟩⟩, .regular ⟨.polynomial 34,[19],⟨areaIndex (2,4,5),false,(133959/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,4,5, false⟩,[36, 174, 191, 200, 195, 182, 17],⟨areaIndex (4,5,6),true,(38209/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[142, 17, 191, 9, 205, 23, 185],⟨areaIndex (1,2,7),true,(62929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[143, 18, 192, 10, 98, 180],⟨areaIndex (1,7,9),true,(3839/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[144, 37, 9, 36, 207, 25, 187],⟨areaIndex (1,2,8),true,(221279/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(221279/1000000)⟩, ⟨areaIndex (1,7,9),true,(3839/40000)⟩, ⟨areaIndex (1,2,7),true,(62929/500000)⟩,
   ⟨areaIndex (4,5,6),true,(38209/250000)⟩, ⟨areaIndex (2,4,5),false,(133959/200000)⟩, ⟨areaIndex (4,5,7),true,(14413/50000)⟩,
   ⟨areaIndex (3,5,6),true,(290781/1000000)⟩, ⟨areaIndex (2,4,9),true,(61937/200000)⟩, ⟨areaIndex (2,3,8),true,(145037/500000)⟩,
   ⟨areaIndex (1,8,9),true,(344819/1000000)⟩, ⟨areaIndex (0,8,9),true,(363071/1000000)⟩, ⟨areaIndex (0,5,9),true,(446331/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[36, 151, 194, 15, 40, 147],⟨areaIndex (0,1,7),false,(223557/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,2,3, false⟩,[141, 4, 182, 186, 28, 25, 176],⟨areaIndex (2,3,6),true,(181231/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,1, true⟩,[92, 159, 16, 185, 152, 1],⟨areaIndex (0,1,8),false,(430527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,5, false⟩,[93, 160, 17, 186, 189, 8],⟨areaIndex (4,5,8),true,(51131/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[94, 161, 18, 187, 186, 24],⟨areaIndex (4,8,9),true,(25767/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[144, 0, 14, 188, 211, 202],⟨areaIndex (0,4,8),true,(1852/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[145, 1, 15, 189, 106, 151],⟨areaIndex (0,8,9),false,(618611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,4, true⟩,[96, 40, 38, 188, 150, 11, 179],⟨areaIndex (2,4,6),false,(644673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[145, 38, 180, 182, 12, 106],⟨areaIndex (4,5,7),false,(244911/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[146, 39, 181, 183, 178, 15, 12],⟨areaIndex (5,6,7),true,(137857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 8,2,9, true⟩,[2, 168, 27, 181, 145, 143],⟨areaIndex (2,8,9),false,(418673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,6, true⟩,[0, 162, 178, 179, 201, 189, 139],⟨areaIndex (1,6,7),true,(112227/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,6,7),true,(112227/1000000)⟩, ⟨areaIndex (2,8,9),false,(418673/1000000)⟩, ⟨areaIndex (5,6,7),true,(137857/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(244911/500000)⟩, ⟨areaIndex (2,4,6),false,(644673/1000000)⟩, ⟨areaIndex (0,8,9),false,(618611/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(1852/15625)⟩, ⟨areaIndex (4,8,9),true,(25767/200000)⟩, ⟨areaIndex (4,5,8),true,(51131/500000)⟩,
   ⟨areaIndex (0,1,8),false,(430527/1000000)⟩, ⟨areaIndex (2,3,6),true,(181231/500000)⟩, ⟨areaIndex (0,1,7),false,(223557/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 163, 179, 180, 36, 177, 176],⟨areaIndex (3,4,7),true,(14569/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 167, 170, 9, 177, 36, 173],⟨areaIndex (3,8,9),true,(68111/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 8,0,5, true⟩,[110, 113, 9, 172, 213, 210, 25],⟨areaIndex (0,5,8),true,(13917/100000)⟩⟩, .regular ⟨.polynomial 51,[34, 9, 186],⟨areaIndex (0,2,4),true,(24829/50000)⟩⟩,
   .regular ⟨.polynomial 35,[18, 203, 190],⟨areaIndex (1,2,3),true,(155929/500000)⟩⟩, .regular ⟨.polynomial 0,[17, 200, 188],⟨areaIndex (1,2,4),true,(407279/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[32, 19, 169],⟨areaIndex (1,8,9),true,(344867/1000000)⟩⟩, .regular ⟨.polynomial 37,[193, 191, 6],⟨areaIndex (2,3,4),true,(33169/100000)⟩⟩,
   .regular ⟨.polynomial 38,[183, 6, 172],⟨areaIndex (3,5,9),true,(161111/500000)⟩⟩, .regular ⟨.polynomial 43,[218, 172, 215, 16, 14],⟨areaIndex (4,7,9),true,(61851/500000)⟩⟩,
   .regular ⟨.polynomial 49,[4, 32, 29, 225, 210, 16, 161],⟨areaIndex (0,2,8),true,(289337/1000000)⟩⟩, .regular ⟨.polynomial 11,[219, 206, 218, 209, 8, 208, 173],⟨areaIndex (5,6,8),true,(26221/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(26221/250000)⟩, ⟨areaIndex (0,2,8),true,(289337/1000000)⟩, ⟨areaIndex (4,7,9),true,(61851/500000)⟩,
   ⟨areaIndex (3,5,9),true,(161111/500000)⟩, ⟨areaIndex (2,3,4),true,(33169/100000)⟩, ⟨areaIndex (1,8,9),true,(344867/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(407279/1000000)⟩, ⟨areaIndex (1,2,3),true,(155929/500000)⟩, ⟨areaIndex (0,2,4),true,(24829/50000)⟩,
   ⟨areaIndex (0,5,8),true,(13917/100000)⟩, ⟨areaIndex (3,8,9),true,(68111/500000)⟩, ⟨areaIndex (3,4,7),true,(14569/100000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 50,[22, 207, 185, 6, 32, 209, 166],⟨areaIndex (2,6,8),true,(145407/1000000)⟩⟩, .regular ⟨.polynomial 13,[178, 9, 219, 198, 36, 197, 160],⟨areaIndex (0,5,7),true,(130687/500000)⟩⟩,
   .regular ⟨.polynomial 14,[177, 10, 36, 198, 220, 197, 161],⟨areaIndex (0,7,8),true,(177727/1000000)⟩⟩, .regular ⟨.polynomial 44,[178, 9, 8, 199, 28, 198, 162],⟨areaIndex (1,7,8),true,(79113/500000)⟩⟩,
   .regular ⟨.polynomial 45,[179, 8, 14, 200, 188, 199, 163],⟨areaIndex (3,7,8),true,(26161/250000)⟩⟩, .regular ⟨.polynomial 20,[23, 2, 186],⟨areaIndex (0,4,7),true,(77851/200000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 224, 183],⟨areaIndex (0,5,9),true,(223687/500000)⟩⟩, .regular ⟨.polynomial 23,[4, 225, 182],⟨areaIndex (0,8,9),true,(363727/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 33, 183],⟨areaIndex (1,8,9),true,(347201/1000000)⟩⟩, .regular ⟨.polynomial 47,[207, 201, 4],⟨areaIndex (2,3,8),true,(72661/250000)⟩⟩,
   .regular ⟨.polynomial 48,[206, 201, 12],⟨areaIndex (2,4,9),true,(154851/500000)⟩⟩, .regular ⟨.polynomial 28,[198, 196, 11],⟨areaIndex (3,5,6),true,(72721/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(72721/250000)⟩, ⟨areaIndex (2,4,9),true,(154851/500000)⟩, ⟨areaIndex (2,3,8),true,(72661/250000)⟩,
   ⟨areaIndex (1,8,9),true,(347201/1000000)⟩, ⟨areaIndex (0,8,9),true,(363727/1000000)⟩, ⟨areaIndex (0,5,9),true,(223687/500000)⟩,
   ⟨areaIndex (0,4,7),true,(77851/200000)⟩, ⟨areaIndex (3,7,8),true,(26161/250000)⟩, ⟨areaIndex (1,7,8),true,(79113/500000)⟩,
   ⟨areaIndex (0,7,8),true,(177727/1000000)⟩, ⟨areaIndex (0,5,7),true,(130687/500000)⟩, ⟨areaIndex (2,6,8),true,(145407/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 52,[19],⟨areaIndex (1,2,5),true,(155929/500000)⟩⟩, .regular ⟨.polynomial 34,[17],⟨areaIndex (2,4,5),false,(66831/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,4,5, false⟩,[35, 216, 233, 242, 237, 224, 34],⟨areaIndex (4,5,6),true,(152843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[184, 17, 233, 9, 247, 21, 227],⟨areaIndex (1,2,7),true,(126623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[185, 35, 8, 34, 248, 22, 228],⟨areaIndex (1,2,8),true,(112251/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[34, 192, 235, 14, 38, 188],⟨areaIndex (0,1,7),false,(223549/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,1,2, false⟩,[182, 3, 223, 227, 24, 5],⟨areaIndex (1,2,6),true,(93031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,2,3, false⟩,[183, 4, 224, 228, 26, 23, 218],⟨areaIndex (2,3,6),true,(363859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,1, true⟩,[134, 201, 16, 227, 194, 2],⟨areaIndex (0,1,8),false,(107631/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[135, 202, 17, 228, 227, 23],⟨areaIndex (4,8,9),true,(64419/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[185, 0, 13, 229, 252, 243],⟨areaIndex (0,4,8),true,(118529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[186, 1, 14, 230, 147, 192],⟨areaIndex (0,8,9),false,(38663/62500)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(38663/62500)⟩, ⟨areaIndex (0,4,8),true,(118529/1000000)⟩, ⟨areaIndex (4,8,9),true,(64419/500000)⟩,
   ⟨areaIndex (0,1,8),false,(107631/250000)⟩, ⟨areaIndex (2,3,6),true,(363859/1000000)⟩, ⟨areaIndex (1,2,6),true,(93031/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(223549/500000)⟩, ⟨areaIndex (1,2,8),true,(112251/500000)⟩, ⟨areaIndex (1,2,7),true,(126623/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(152843/1000000)⟩, ⟨areaIndex (2,4,5),false,(66831/100000)⟩, ⟨areaIndex (1,2,5),true,(155929/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 6,2,4, true⟩,[137, 38, 36, 229, 191, 10, 220],⟨areaIndex (2,4,6),false,(322221/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[186, 36, 221, 223, 11, 147],⟨areaIndex (4,5,7),false,(244427/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[187, 37, 222, 224, 219, 14, 11],⟨areaIndex (5,6,7),true,(34469/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 8,2,9, true⟩,[2, 209, 26, 222, 186, 184],⟨areaIndex (2,8,9),false,(83729/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,6, true⟩,[0, 203, 219, 220, 9, 230, 180],⟨areaIndex (1,6,7),true,(22447/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 204, 220, 221, 33, 218, 217],⟨areaIndex (3,4,7),true,(146023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 208, 211, 50, 218, 33, 214],⟨areaIndex (3,8,9),true,(136607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 8,0,5, true⟩,[151, 154, 9, 213, 254, 251, 24],⟨areaIndex (0,5,8),true,(69653/500000)⟩⟩,
   .regular ⟨.polynomial 51,[33, 9, 227],⟨areaIndex (0,2,4),true,(250433/500000)⟩⟩, .regular ⟨.polynomial 35,[17, 244, 231],⟨areaIndex (1,2,3),true,(312623/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[17, 241, 229],⟨areaIndex (1,2,4),true,(205251/500000)⟩⟩, .regular ⟨.polynomial 37,[233, 231, 5],⟨areaIndex (2,3,4),true,(332023/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(332023/1000000)⟩, ⟨areaIndex (1,2,4),true,(205251/500000)⟩, ⟨areaIndex (1,2,3),true,(312623/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(250433/500000)⟩, ⟨areaIndex (0,5,8),true,(69653/500000)⟩, ⟨areaIndex (3,8,9),true,(136607/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(146023/1000000)⟩, ⟨areaIndex (1,6,7),true,(22447/200000)⟩, ⟨areaIndex (2,8,9),false,(83729/200000)⟩,
   ⟨areaIndex (5,6,7),true,(34469/250000)⟩, ⟨areaIndex (4,5,7),false,(244427/500000)⟩, ⟨areaIndex (2,4,6),false,(322221/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 38,[223, 5, 212],⟨areaIndex (3,5,9),true,(322607/1000000)⟩⟩, .regular ⟨.polynomial 43,[258, 212, 255, 15, 13],⟨areaIndex (4,7,9),true,(123703/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[3, 30, 27, 265, 250, 15, 201],⟨areaIndex (0,2,8),true,(1819/6250)⟩⟩, .regular ⟨.polynomial 11,[259, 246, 258, 249, 7, 248, 213],⟨areaIndex (5,6,8),true,(26227/250000)⟩⟩,
   .regular ⟨.polynomial 50,[20, 247, 225, 5, 30, 249, 206],⟨areaIndex (2,6,8),true,(146119/1000000)⟩⟩, .regular ⟨.polynomial 13,[218, 8, 259, 238, 34, 237, 200],⟨areaIndex (0,5,7),true,(8199/31250)⟩⟩,
   .regular ⟨.polynomial 14,[217, 9, 34, 238, 260, 237, 201],⟨areaIndex (0,7,8),true,(178649/1000000)⟩⟩, .regular ⟨.polynomial 45,[218, 7, 12, 239, 227, 238, 202],⟨areaIndex (3,7,8),true,(52389/500000)⟩⟩,
   .regular ⟨.polynomial 53,[5, 21, 239],⟨areaIndex (0,2,4),true,(502569/1000000)⟩⟩, .regular ⟨.polynomial 20,[22, 2, 226],⟨areaIndex (0,4,7),true,(195089/500000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 264, 223],⟨areaIndex (0,5,9),true,(28023/62500)⟩⟩, .regular ⟨.polynomial 23,[4, 265, 222],⟨areaIndex (0,8,9),true,(364649/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(364649/1000000)⟩, ⟨areaIndex (0,5,9),true,(28023/62500)⟩, ⟨areaIndex (0,4,7),true,(195089/500000)⟩,
   ⟨areaIndex (0,2,4),true,(502569/1000000)⟩, ⟨areaIndex (3,7,8),true,(52389/500000)⟩, ⟨areaIndex (0,7,8),true,(178649/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(8199/31250)⟩, ⟨areaIndex (2,6,8),true,(146119/1000000)⟩, ⟨areaIndex (5,6,8),true,(26227/250000)⟩,
   ⟨areaIndex (0,2,8),true,(1819/6250)⟩, ⟨areaIndex (4,7,9),true,(123703/1000000)⟩, ⟨areaIndex (3,5,9),true,(322607/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 47,[246, 240, 4],⟨areaIndex (2,3,8),true,(145389/500000)⟩⟩, .regular ⟨.polynomial 48,[245, 240, 11],⟨areaIndex (2,4,9),true,(309703/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[237, 235, 10],⟨areaIndex (3,5,6),true,(72727/250000)⟩⟩, .regular ⟨.polynomial 52,[17],⟨areaIndex (1,2,5),true,(312623/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[16],⟨areaIndex (2,4,5),false,(667977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,4,5, false⟩,[32, 255, 272, 281, 276, 263, 73],⟨areaIndex (4,5,6),true,(38211/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[223, 16, 272, 8, 286, 19, 266],⟨areaIndex (1,2,7),true,(15871/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[224, 33, 7, 32, 287, 20, 267],⟨areaIndex (1,2,8),true,(226187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,1,2, false⟩,[220, 2, 261, 265, 21, 4],⟨areaIndex (1,2,6),true,(93547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,2,3, false⟩,[221, 3, 262, 266, 23, 21, 256],⟨areaIndex (2,3,6),true,(364469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,4, true⟩,[171, 31, 29, 263, 225, 5, 254],⟨areaIndex (2,4,6),false,(64439/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[220, 29, 255, 257, 6, 181],⟨areaIndex (4,5,7),false,(488637/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(488637/1000000)⟩, ⟨areaIndex (2,4,6),false,(64439/100000)⟩, ⟨areaIndex (2,3,6),true,(364469/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(93547/1000000)⟩, ⟨areaIndex (1,2,8),true,(226187/1000000)⟩, ⟨areaIndex (1,2,7),true,(15871/125000)⟩,
   ⟨areaIndex (4,5,6),true,(38211/250000)⟩, ⟨areaIndex (2,4,5),false,(667977/1000000)⟩, ⟨areaIndex (1,2,5),true,(312623/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(72727/250000)⟩, ⟨areaIndex (2,4,9),true,(309703/1000000)⟩, ⟨areaIndex (2,3,8),true,(145389/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[221, 30, 256, 258, 253, 9, 6],⟨areaIndex (5,6,7),true,(137881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 8,2,9, true⟩,[2, 243, 20, 256, 220, 218],⟨areaIndex (2,8,9),false,(209319/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,6, true⟩,[0, 237, 253, 254, 5, 264, 214],⟨areaIndex (1,6,7),true,(2247/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 238, 254, 255, 27, 252, 251],⟨areaIndex (3,4,7),true,(73049/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 242, 245, 84, 252, 27, 248],⟨areaIndex (3,8,9),true,(1367/10000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 8,0,5, true⟩,[185, 188, 43, 247, 288, 285, 18],⟨areaIndex (0,5,8),true,(34859/250000)⟩⟩,
   .regular ⟨.polynomial 35,[11, 277, 264],⟨areaIndex (1,2,3),true,(39121/125000)⟩⟩, .regular ⟨.polynomial 0,[11, 274, 262],⟨areaIndex (1,2,4),true,(412187/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[266, 264, 4],⟨areaIndex (2,3,4),true,(166049/500000)⟩⟩, .regular ⟨.polynomial 38,[256, 4, 245],⟨areaIndex (3,5,9),true,(3227/10000)⟩⟩,
   .regular ⟨.polynomial 49,[2, 22, 20, 297, 282, 47, 233],⟨areaIndex (0,2,8),true,(73053/250000)⟩⟩, .regular ⟨.polynomial 11,[291, 278, 290, 281, 5, 280, 245],⟨areaIndex (5,6,8),true,(104931/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(104931/1000000)⟩, ⟨areaIndex (0,2,8),true,(73053/250000)⟩, ⟨areaIndex (3,5,9),true,(3227/10000)⟩,
   ⟨areaIndex (2,3,4),true,(166049/500000)⟩, ⟨areaIndex (1,2,4),true,(412187/1000000)⟩, ⟨areaIndex (1,2,3),true,(39121/125000)⟩,
   ⟨areaIndex (0,5,8),true,(34859/250000)⟩, ⟨areaIndex (3,8,9),true,(1367/10000)⟩, ⟨areaIndex (3,4,7),true,(73049/500000)⟩,
   ⟨areaIndex (1,6,7),true,(2247/20000)⟩, ⟨areaIndex (2,8,9),false,(209319/500000)⟩, ⟨areaIndex (5,6,7),true,(137881/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 50,[14, 279, 257, 4, 23, 281, 238],⟨areaIndex (2,6,8),true,(36613/250000)⟩⟩, .regular ⟨.polynomial 13,[250, 28, 291, 270, 26, 269, 232],⟨areaIndex (0,5,7),true,(262871/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[249, 29, 26, 270, 292, 269, 233],⟨areaIndex (0,7,8),true,(179139/1000000)⟩⟩, .regular ⟨.polynomial 45,[250, 6, 10, 271, 259, 270, 234],⟨areaIndex (3,7,8),true,(104809/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[5, 53, 271],⟨areaIndex (0,2,4),true,(503741/1000000)⟩⟩, .regular ⟨.polynomial 22,[3, 295, 254],⟨areaIndex (0,5,9),true,(448871/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[3, 296, 253],⟨areaIndex (0,8,9),true,(365139/1000000)⟩⟩, .regular ⟨.polynomial 47,[277, 271, 3],⟨areaIndex (2,3,8),true,(290809/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[267, 265, 8],⟨areaIndex (3,5,6),true,(290931/1000000)⟩⟩, .regular ⟨.polynomial 52,[14],⟨areaIndex (1,2,5),true,(39121/125000)⟩⟩,
   .regular ⟨.polynomial 34,[13],⟨areaIndex (2,4,5),false,(333951/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[252, 61, 4, 60, 315, 15, 295],⟨areaIndex (1,2,8),true,(113537/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(113537/500000)⟩, ⟨areaIndex (2,4,5),false,(333951/500000)⟩, ⟨areaIndex (1,2,5),true,(39121/125000)⟩,
   ⟨areaIndex (3,5,6),true,(290931/1000000)⟩, ⟨areaIndex (2,3,8),true,(290809/1000000)⟩, ⟨areaIndex (0,8,9),true,(365139/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(448871/1000000)⟩, ⟨areaIndex (0,2,4),true,(503741/1000000)⟩, ⟨areaIndex (3,7,8),true,(104809/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(179139/1000000)⟩, ⟨areaIndex (0,5,7),true,(262871/1000000)⟩, ⟨areaIndex (2,6,8),true,(36613/250000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 6,1,2, false⟩,[248, 30, 289, 293, 16, 2],⟨areaIndex (1,2,6),true,(9381/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,2,3, false⟩,[249, 31, 290, 294, 18, 16, 284],⟨areaIndex (2,3,6),true,(72947/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,4, true⟩,[199, 25, 23, 291, 253, 3, 282],⟨areaIndex (2,4,6),false,(322181/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[248, 23, 283, 285, 4, 209],⟨areaIndex (4,5,7),false,(122147/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[249, 24, 284, 286, 281, 7, 34],⟨areaIndex (5,6,7),true,(27577/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 8,2,9, true⟩,[2, 271, 16, 284, 248, 246],⟨areaIndex (2,8,9),false,(83727/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,6, true⟩,[0, 265, 281, 282, 5, 292, 242],⟨areaIndex (1,6,7),true,(112409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 266, 282, 283, 22, 280, 279],⟨areaIndex (3,4,7),true,(29223/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 270, 273, 112, 280, 22, 276],⟨areaIndex (3,8,9),true,(68361/500000)⟩⟩, .regular ⟨.polynomial 0,[9, 300, 288],⟨areaIndex (1,2,4),true,(206537/500000)⟩⟩,
   .regular ⟨.polynomial 37,[292, 290, 2],⟨areaIndex (2,3,4),true,(66423/200000)⟩⟩, .regular ⟨.polynomial 38,[282, 2, 271],⟨areaIndex (3,5,9),true,(161361/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(161361/500000)⟩, ⟨areaIndex (2,3,4),true,(66423/200000)⟩, ⟨areaIndex (1,2,4),true,(206537/500000)⟩,
   ⟨areaIndex (3,8,9),true,(68361/500000)⟩, ⟨areaIndex (3,4,7),true,(29223/200000)⟩, ⟨areaIndex (1,6,7),true,(112409/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(83727/200000)⟩, ⟨areaIndex (5,6,7),true,(27577/200000)⟩, ⟨areaIndex (4,5,7),false,(122147/250000)⟩,
   ⟨areaIndex (2,4,6),false,(322181/500000)⟩, ⟨areaIndex (2,3,6),true,(72947/200000)⟩, ⟨areaIndex (1,2,6),true,(9381/100000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 49,[2, 17, 46, 323, 308, 73, 259],⟨areaIndex (0,2,8),true,(9151/31250)⟩⟩, .regular ⟨.polynomial 50,[11, 304, 282, 3, 17, 306, 263],⟨areaIndex (2,6,8),true,(29323/200000)⟩⟩,
   .regular ⟨.polynomial 13,[275, 21, 316, 295, 20, 294, 257],⟨areaIndex (0,5,7),true,(263183/1000000)⟩⟩, .regular ⟨.polynomial 14,[274, 22, 20, 295, 317, 294, 258],⟨areaIndex (0,7,8),true,(179449/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[3, 77, 295],⟨areaIndex (0,2,4),true,(504361/1000000)⟩⟩, .regular ⟨.polynomial 20,[78, 1, 282],⟨areaIndex (0,4,7),true,(195489/500000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 320, 279],⟨areaIndex (0,5,9),true,(449183/1000000)⟩⟩, .regular ⟨.polynomial 23,[3, 321, 278],⟨areaIndex (0,8,9),true,(365449/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[9],⟨areaIndex (2,4,5),false,(133577/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[274, 67, 323, 3, 337, 11, 317],⟨areaIndex (1,2,7),true,(127243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[275, 84, 2, 83, 338, 12, 318],⟨areaIndex (1,2,8),true,(227561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,4, true⟩,[220, 18, 16, 312, 274, 2, 303],⟨areaIndex (2,4,6),false,(644351/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,6),false,(644351/1000000)⟩, ⟨areaIndex (1,2,8),true,(227561/1000000)⟩, ⟨areaIndex (1,2,7),true,(127243/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(133577/200000)⟩, ⟨areaIndex (0,8,9),true,(365449/1000000)⟩, ⟨areaIndex (0,5,9),true,(449183/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(195489/500000)⟩, ⟨areaIndex (0,2,4),true,(504361/1000000)⟩, ⟨areaIndex (0,7,8),true,(179449/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(263183/1000000)⟩, ⟨areaIndex (2,6,8),true,(29323/200000)⟩, ⟨areaIndex (0,2,8),true,(9151/31250)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[269, 16, 304, 306, 3, 230],⟨areaIndex (4,5,7),false,(488577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 8,2,9, true⟩,[1, 291, 11, 304, 268, 266],⟨areaIndex (2,8,9),false,(418633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 285, 301, 302, 15, 299, 298],⟨areaIndex (3,4,7),true,(146119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[2, 289, 292, 131, 299, 15, 295],⟨areaIndex (3,8,9),true,(136727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 8,0,5, true⟩,[232, 235, 90, 294, 335, 332, 9],⟨areaIndex (0,5,8),true,(69771/500000)⟩⟩, .regular ⟨.polynomial 35,[7, 324, 311],⟨areaIndex (1,2,3),true,(313243/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[7, 321, 309],⟨areaIndex (1,2,4),true,(413561/1000000)⟩⟩, .regular ⟨.polynomial 37,[313, 311, 4],⟨areaIndex (2,3,4),true,(332119/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[1, 12, 66, 343, 328, 93, 279],⟨areaIndex (0,2,8),true,(293193/1000000)⟩⟩, .regular ⟨.polynomial 11,[337, 324, 336, 327, 4, 326, 291],⟨areaIndex (5,6,8),true,(2099/20000)⟩⟩,
   .regular ⟨.polynomial 13,[295, 17, 336, 315, 15, 314, 277],⟨areaIndex (0,5,7),true,(263357/1000000)⟩⟩, .regular ⟨.polynomial 14,[294, 18, 15, 315, 337, 314, 278],⟨areaIndex (0,7,8),true,(179623/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(179623/1000000)⟩, ⟨areaIndex (0,5,7),true,(263357/1000000)⟩, ⟨areaIndex (5,6,8),true,(2099/20000)⟩,
   ⟨areaIndex (0,2,8),true,(293193/1000000)⟩, ⟨areaIndex (2,3,4),true,(332119/1000000)⟩, ⟨areaIndex (1,2,4),true,(413561/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(313243/1000000)⟩, ⟨areaIndex (0,5,8),true,(69771/500000)⟩, ⟨areaIndex (3,8,9),true,(136727/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(146119/1000000)⟩, ⟨areaIndex (2,8,9),false,(418633/1000000)⟩, ⟨areaIndex (4,5,7),false,(488577/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 45,[295, 4, 8, 316, 304, 315, 279],⟨areaIndex (3,7,8),true,(52409/500000)⟩⟩, .regular ⟨.polynomial 53,[4, 98, 316],⟨areaIndex (0,2,4),true,(252361/500000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 340, 299],⟨areaIndex (0,5,9),true,(449357/1000000)⟩⟩, .regular ⟨.polynomial 23,[3, 341, 298],⟨areaIndex (0,8,9),true,(365623/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[322, 316, 3],⟨areaIndex (2,3,8),true,(145409/500000)⟩⟩, .regular ⟨.polynomial 28,[312, 310, 7],⟨areaIndex (3,5,6),true,(5819/20000)⟩⟩,
   .regular ⟨.polynomial 52,[12],⟨areaIndex (1,2,5),true,(313243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[296, 105, 3, 104, 359, 12, 339],⟨areaIndex (1,2,8),true,(22783/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,1,2, false⟩,[292, 74, 333, 337, 13, 1],⟨areaIndex (1,2,6),true,(94023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,2,3, false⟩,[293, 75, 334, 338, 15, 13, 328],⟨areaIndex (2,3,6),true,(364941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[291, 19, 326, 328, 323, 4, 76],⟨areaIndex (5,6,7),true,(4309/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,6, true⟩,[21, 306, 322, 323, 2, 333, 283],⟨areaIndex (1,6,7),true,(14057/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,6,7),true,(14057/125000)⟩, ⟨areaIndex (5,6,7),true,(4309/31250)⟩, ⟨areaIndex (2,3,6),true,(364941/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(94023/1000000)⟩, ⟨areaIndex (1,2,8),true,(22783/100000)⟩, ⟨areaIndex (1,2,5),true,(313243/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(5819/20000)⟩, ⟨areaIndex (2,3,8),true,(145409/500000)⟩, ⟨areaIndex (0,8,9),true,(365623/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(449357/1000000)⟩, ⟨areaIndex (0,2,4),true,(252361/500000)⟩, ⟨areaIndex (3,7,8),true,(52409/500000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[22, 307, 323, 324, 16, 321, 320],⟨areaIndex (3,4,7),true,(3653/25000)⟩⟩, .regular ⟨.polynomial 0,[5, 340, 328],⟨areaIndex (1,2,4),true,(41383/100000)⟩⟩,
   .regular ⟨.polynomial 37,[332, 330, 1],⟨areaIndex (2,3,4),true,(8303/25000)⟩⟩, .regular ⟨.polynomial 49,[1, 11, 85, 362, 347, 112, 298],⟨areaIndex (0,2,8),true,(146697/500000)⟩⟩,
   .regular ⟨.polynomial 50,[6, 343, 321, 2, 11, 345, 302],⟨areaIndex (2,6,8),true,(36687/250000)⟩⟩, .regular ⟨.polynomial 13,[314, 15, 355, 334, 14, 333, 296],⟨areaIndex (0,5,7),true,(263457/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[313, 16, 14, 334, 356, 333, 297],⟨areaIndex (0,7,8),true,(89861/500000)⟩⟩, .regular ⟨.polynomial 53,[3, 116, 334],⟨areaIndex (0,2,4),true,(504923/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[2, 358, 317],⟨areaIndex (0,5,9),true,(449457/1000000)⟩⟩, .regular ⟨.polynomial 23,[2, 359, 316],⟨areaIndex (0,8,9),true,(182861/500000)⟩⟩,
   .regular ⟨.polynomial 34,[7],⟨areaIndex (2,4,5),false,(16697/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,4, true⟩,[256, 12, 11, 348, 310, 0, 339],⟨areaIndex (2,4,6),false,(644343/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,6),false,(644343/1000000)⟩, ⟨areaIndex (2,4,5),false,(16697/25000)⟩, ⟨areaIndex (0,8,9),true,(182861/500000)⟩,
   ⟨areaIndex (0,5,9),true,(449457/1000000)⟩, ⟨areaIndex (0,2,4),true,(504923/1000000)⟩, ⟨areaIndex (0,7,8),true,(89861/500000)⟩,
   ⟨areaIndex (0,5,7),true,(263457/1000000)⟩, ⟨areaIndex (2,6,8),true,(36687/250000)⟩, ⟨areaIndex (0,2,8),true,(146697/500000)⟩,
   ⟨areaIndex (2,3,4),true,(8303/25000)⟩, ⟨areaIndex (1,2,4),true,(41383/100000)⟩, ⟨areaIndex (3,4,7),true,(3653/25000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,6), 8,2,9, true⟩,[0, 326, 7, 339, 303, 301],⟨areaIndex (2,8,9),false,(52329/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 320, 336, 337, 10, 334, 333],⟨areaIndex (3,4,7),true,(146121/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[344, 342, 0],⟨areaIndex (2,3,4),true,(332121/1000000)⟩⟩, .regular ⟨.polynomial 13,[324, 7, 365, 344, 6, 343, 306],⟨areaIndex (0,5,7),true,(263513/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[323, 8, 6, 344, 366, 343, 307],⟨areaIndex (0,7,8),true,(89889/500000)⟩⟩, .regular ⟨.polynomial 22,[1, 367, 326],⟨areaIndex (0,5,9),true,(449513/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[1, 368, 325],⟨areaIndex (0,8,9),true,(182889/500000)⟩⟩, .regular ⟨.polynomial 34,[4],⟨areaIndex (2,4,5),false,(667879/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(667879/1000000)⟩, ⟨areaIndex (0,8,9),true,(182889/500000)⟩, ⟨areaIndex (0,5,9),true,(449513/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(89889/500000)⟩, ⟨areaIndex (0,5,7),true,(263513/1000000)⟩, ⟨areaIndex (2,3,4),true,(332121/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(146121/1000000)⟩, ⟨areaIndex (2,8,9),false,(52329/125000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,5,9),true,(449513/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(182889/500000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,6,9),true,(179559/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(667879/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩]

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
  have hb25 := replayFast_sound hs hx hr hb24 steps24_checked
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  have hsub : exported.all (state25.contains) = true := by decide +kernel
  intro e he
  exact hb26 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmpmhmStage1
