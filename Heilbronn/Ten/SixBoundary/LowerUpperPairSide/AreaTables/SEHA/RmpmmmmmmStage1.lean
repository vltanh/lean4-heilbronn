module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmmmmmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmmmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((127881/1000000),(485699/1000000)), ((11467/100000),(266301/1000000)), ((122713/200000),(206201/250000)), ((799029/1000000),(907/1000)), ((11467/100000),(266301/1000000)), ((799029/1000000),(468097/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((644529/1000000),(213107/250000)), ((57027/125000),(650771/1000000)), ((174927/500000),(773/1250)), ((18017/40000),(357501/500000)), ((41749/50000),(1)), ((128111/1000000),(43653/200000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) false, Bracket.fact (4,7,9) false, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) false, Bracket.fact (5,7,9) false, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(56313759873/125000000000)⟩, ⟨areaIndex (4,5,9),false,(189818567159/500000000000)⟩, ⟨areaIndex (3,5,9),false,(19592664847/25000000000)⟩,
   ⟨areaIndex (3,4,5),false,(200971/1000000)⟩, ⟨areaIndex (2,5,9),false,(99139578623/200000000000)⟩, ⟨areaIndex (2,4,9),false,(19813052687/40000000000)⟩,
   ⟨areaIndex (2,3,9),false,(60197994143/200000000000)⟩, ⟨areaIndex (2,3,5),false,(91828158339/100000000000)⟩, ⟨areaIndex (2,3,4),false,(167786553/200000000)⟩,
   ⟨areaIndex (1,4,9),false,(88533/100000)⟩, ⟨areaIndex (1,3,9),false,(68957379837/100000000000)⟩, ⟨areaIndex (1,3,5),false,(46642316201/50000000000)⟩,
   ⟨areaIndex (1,3,4),false,(88533/100000)⟩, ⟨areaIndex (1,2,9),false,(15499739751/100000000000)⟩, ⟨areaIndex (1,2,3),false,(322045769/500000000)⟩,
   ⟨areaIndex (0,4,9),false,(8720926259/10000000000)⟩, ⟨areaIndex (0,3,5),false,(808313/1000000)⟩, ⟨areaIndex (0,3,4),false,(19878961471/25000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,4,8),true,(138341059473/1000000000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(14650249437/100000000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(799029/1000000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,5,9),true,(244253550051/500000000000)⟩, ⟨areaIndex (1,4,5),true,(11467/100000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(799029/1000000)⟩, ⟨areaIndex (1,3,4),true,(733699/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(2167765677/7812500000)⟩, ⟨areaIndex (0,4,9),true,(2875610661/6250000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(5875139463/12500000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(31333/100000)⟩,
   ⟨areaIndex (0,2,4),true,(74250439479/200000000000)⟩, ⟨areaIndex (0,2,3),true,(26983696131/50000000000)⟩, ⟨areaIndex (0,1,9),true,(2670111287/25000000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(11467/100000)⟩,
   ⟨areaIndex (0,1,3),true,(5121038529/25000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (56313759873/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (189818567159/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (19592664847/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (200971/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (99139578623/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (19813052687/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (60197994143/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (91828158339/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (167786553/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (88533/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (68957379837/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (46642316201/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (88533/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (15499739751/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (322045769/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (8720926259/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (808313/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (19878961471/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,8) true true
      [((-1),[4, 11]), ((1),[3, 4]), ((1),[11]), ((1),[10]), ((-1),[]), ((-1),[3, 10])] (138341059473/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (14650249437/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (799029/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (244253550051/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (11467/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (799029/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (733699/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (2167765677/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (2875610661/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,9) false true
      [((1),[13]), ((-1),[0]), ((-1),[3, 12]), ((1),[0, 12])] (5875139463/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (31333/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (74250439479/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (26983696131/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (2670111287/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (11467/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (5121038529/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (3,5,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,2,5,7,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨9,1,2,4,5⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨9,3,4,5,8⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 3 2 4 8 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 3 2 5 7 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 0 3 5 7 8 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 3 2 4 5 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 2 4 0 3 5 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 4 0 3 8 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 4 8 1 2 3 5

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 5 9 1 2 3 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 7 8 3 4 5 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 7 9 1 2 3 5

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,3,5,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,2,3,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,3,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (2,4,8,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,5,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (3,7,8,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (5,7,8,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def terms34 : SignedPoly := [((871889/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((871889/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-1),[(2,4,9),(4,5,9)]), ((1023/1000),[(2,4,9)]), ((-1023/1000),[(2,5,9)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms37 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((-1),[(4,5,9),(2,4,9)]), ((-71289/62500),[(4,5,9)]), ((71289/62500),[(2,4,5)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 4) (b := 5)
        (c := 0) (d := 2) (e := 9) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := box_seed hbox hs (0,2,5) true true
          [((-1),[2, 5]), ((1),[0, 2])] (3844966429/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
          (by
            norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
            all_goals ring)
          (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((219/500) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := box_seed hbox hs (0,2,9) true true
          [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (10691919733/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
          (by
            norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
            all_goals ring)
          (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((163/500) : ℝ)^2 ≤ sarea (W 0) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (219/500))
        (w := (163/500)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms41 : SignedPoly := [((-1),[(2,4,9),(4,5,9)]), ((71289/62500),[(2,4,9)]), ((-71289/62500),[(2,5,9)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 4) (b := 5)
        (c := 0) (d := 2) (e := 9) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := box_seed hbox hs (0,2,5) true true
          [((-1),[2, 5]), ((1),[0, 2])] (3844966429/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
          (by
            norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
            all_goals ring)
          (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((219/500) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := box_seed hbox hs (0,2,9) true true
          [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (10691919733/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
          (by
            norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
            all_goals ring)
          (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((163/500) : ℝ)^2 ≤ sarea (W 0) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (219/500))
        (w := (163/500)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms42 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation43 : Relation := .fan (0,3,5) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (0,5,7) 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (1,2,3) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (2,5,7) 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (3,8,9) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 1 5 0 2 3 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 2 4 0 5 7 8

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 2 4 3 5 7 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 2 8 3 4 5 9

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 3 5 1 2 4 9

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 4 8 2 3 5 9

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 4 9 0 1 3 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 5 7 0 2 4 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 7 8 2 3 4 5

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 8 9 0 2 4 5

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 8 9 2 3 4 5

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (1,3,4,7)

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (2,4,7,8)

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .fan (1,5,7) 8

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨8,4,5,7,9⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 4 9 1 2 3 5

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨8,3,4,5,9⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (4,5,8,9)

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 5 8 1 2 4 9

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 7 8 1 2 4 9

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .affine (1,2,4,9)

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 4 8 0 2 3 5

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .fan (0,3,4) 8

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .six 0 4 1 2 3 5

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .affine (0,3,4,8)

def clause79 : Clause := [(relation79.index facts true).getD []]

def terms80 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause80 : Clause := [(terms80.index facts).getD []]

theorem clause80_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause80).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms80 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms80,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   clause34_holds S hbox hs,
   clause35_holds S hbox hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hbox hs,
   clause41_holds S hbox hs,
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   clause80_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 32, 21],⟨areaIndex (2,8,9),false,(309327/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 26, 20],⟨areaIndex (3,5,7),false,(411707/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[47, 36, 46, 39, 16],⟨areaIndex (2,5,9),true,(31087/200000)⟩⟩, .regular ⟨.polynomial 3,[40, 35, 38, 36, 11],⟨areaIndex (2,5,8),true,(68649/500000)⟩⟩,
   .regular ⟨.polynomial 4,[61, 40, 56, 45, 18],⟨areaIndex (0,3,7),true,(43/400)⟩⟩, .regular ⟨.polynomial 5,[62, 33, 54, 48, 22],⟨areaIndex (1,3,8),true,(2429/20000)⟩⟩,
   .regular ⟨.polynomial 6,[49, 42, 47, 44, 20],⟨areaIndex (3,4,7),true,(3221/15625)⟩⟩, .regular ⟨.polynomial 7,[49, 43, 48, 44, 5],⟨areaIndex (1,2,3),true,(360983/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[50, 44, 49, 45, 22],⟨areaIndex (3,5,7),true,(115371/500000)⟩⟩, .regular ⟨.polynomial 8,[47, 36, 15, 12, 16],⟨areaIndex (3,4,9),true,(458623/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[46, 37, 44, 1, 17],⟨areaIndex (3,7,9),true,(46827/500000)⟩⟩, .regular ⟨.polynomial 10,[62, 32, 57, 43, 16],⟨areaIndex (0,4,8),true,(15609/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(15609/100000)⟩, ⟨areaIndex (3,7,9),true,(46827/500000)⟩, ⟨areaIndex (3,4,9),true,(458623/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(115371/500000)⟩, ⟨areaIndex (1,2,3),true,(360983/1000000)⟩, ⟨areaIndex (3,4,7),true,(3221/15625)⟩,
   ⟨areaIndex (1,3,8),true,(2429/20000)⟩, ⟨areaIndex (0,3,7),true,(43/400)⟩, ⟨areaIndex (2,5,8),true,(68649/500000)⟩,
   ⟨areaIndex (2,5,9),true,(31087/200000)⟩, ⟨areaIndex (3,5,7),false,(411707/1000000)⟩, ⟨areaIndex (2,8,9),false,(309327/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[50, 33, 44, 2, 17],⟨areaIndex (3,4,8),true,(21641/100000)⟩⟩, .regular ⟨.polynomial 12,[50, 36, 17, 16, 15],⟨areaIndex (2,4,5),true,(157339/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[51, 33, 11, 5, 16],⟨areaIndex (2,5,7),true,(165109/500000)⟩⟩, .regular ⟨.polynomial 14,[6, 33, 42, 35, 15],⟨areaIndex (3,5,8),true,(11931/62500)⟩⟩,
   .regular ⟨.polynomial 15,[60, 39, 55, 47, 25],⟨areaIndex (2,5,9),true,(91627/500000)⟩⟩, .regular ⟨.polynomial 16,[7, 35, 44, 38, 18],⟨areaIndex (3,8,9),true,(141179/500000)⟩⟩,
   .regular ⟨.polynomial 17,[50, 66, 39, 70, 49, 67, 35],⟨areaIndex (2,8,9),true,(150721/1000000)⟩⟩, .regular ⟨.polynomial 18,[4, 68, 39, 71, 15, 14, 35],⟨areaIndex (2,7,8),true,(14793/125000)⟩⟩,
   .regular ⟨.polynomial 19,[40, 68, 38, 15, 39, 69, 36],⟨areaIndex (7,8,9),true,(19709/200000)⟩⟩, .regular ⟨.polynomial 20,[7, 15, 45, 13, 53, 63, 33],⟨areaIndex (2,5,8),true,(143437/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[72, 54, 6, 73, 71, 8, 30],⟨areaIndex (0,5,8),true,(136653/1000000)⟩⟩, .regular ⟨.polynomial 22,[72, 54, 5, 74, 71, 55, 31],⟨areaIndex (0,8,9),true,(207983/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(207983/1000000)⟩, ⟨areaIndex (0,5,8),true,(136653/1000000)⟩, ⟨areaIndex (2,5,8),true,(143437/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(19709/200000)⟩, ⟨areaIndex (2,7,8),true,(14793/125000)⟩, ⟨areaIndex (2,8,9),true,(150721/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(141179/500000)⟩, ⟨areaIndex (2,5,9),true,(91627/500000)⟩, ⟨areaIndex (3,5,8),true,(11931/62500)⟩,
   ⟨areaIndex (2,5,7),true,(165109/500000)⟩, ⟨areaIndex (2,4,5),true,(157339/1000000)⟩, ⟨areaIndex (3,4,8),true,(21641/100000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[16, 48, 66, 56, 69, 11, 31],⟨areaIndex (1,4,8),true,(182873/1000000)⟩⟩, .regular ⟨.polynomial 24,[17, 44, 61, 64, 66, 8, 27],⟨areaIndex (1,2,7),true,(8329/40000)⟩⟩,
   .regular ⟨.polynomial 25,[55, 5, 49, 52, 16, 46, 28],⟨areaIndex (4,7,8),true,(3969/40000)⟩⟩, .regular ⟨.polynomial 26,[19, 46, 69, 57, 72, 16, 34],⟨areaIndex (1,7,9),true,(109449/500000)⟩⟩,
   .regular ⟨.polynomial 27,[77, 5, 12],⟨areaIndex (0,3,5),true,(420549/1000000)⟩⟩, .regular ⟨.polynomial 28,[3, 70, 65],⟨areaIndex (1,2,3),true,(15769/40000)⟩⟩,
   .regular ⟨.polynomial 29,[66, 10, 56],⟨areaIndex (2,3,8),true,(38043/125000)⟩⟩, .regular ⟨.polynomial 30,[63, 12, 52],⟨areaIndex (2,4,9),true,(336721/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 12, 52],⟨areaIndex (2,5,7),true,(354781/1000000)⟩⟩, .regular ⟨.polynomial 32,[59, 22, 12],⟨areaIndex (3,8,9),true,(285199/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[54, 52, 13],⟨areaIndex (5,7,9),true,(56909/200000)⟩⟩, .regular ⟨.polynomial 34,[58],⟨areaIndex (3,4,9),false,(592889/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(592889/1000000)⟩, ⟨areaIndex (5,7,9),true,(56909/200000)⟩, ⟨areaIndex (3,8,9),true,(285199/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(354781/1000000)⟩, ⟨areaIndex (2,4,9),true,(336721/1000000)⟩, ⟨areaIndex (2,3,8),true,(38043/125000)⟩,
   ⟨areaIndex (1,2,3),true,(15769/40000)⟩, ⟨areaIndex (0,3,5),true,(420549/1000000)⟩, ⟨areaIndex (1,7,9),true,(109449/500000)⟩,
   ⟨areaIndex (4,7,8),true,(3969/40000)⟩, ⟨areaIndex (1,2,7),true,(8329/40000)⟩, ⟨areaIndex (1,4,8),true,(182873/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[65],⟨areaIndex (3,5,9),false,(778889/1000000)⟩⟩, .regular ⟨.polynomial 35,[64],⟨areaIndex (3,4,5),false,(177889/1000000)⟩⟩,
   .support 36 ⟨areaIndex (2,4,9), areaIndex (4,5,9), areaIndex (2,5,9), (1023/1000)⟩ [6, 39] ⟨areaIndex (2,5,9),true,(211763/1000000)⟩, .regular ⟨.polynomial 37,[9],⟨areaIndex (1,2,5),true,(15769/40000)⟩⟩,
   .regular ⟨.polynomial 38,[69],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 39,[79],⟨areaIndex (2,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[59, 29, 30, 91, 99, 85],⟨areaIndex (1,3,8),true,(141561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[55, 30, 18, 0, 98, 14, 90],⟨areaIndex (0,5,8),true,(80329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[54, 33, 16, 85, 98, 93, 20],⟨areaIndex (0,7,8),true,(108507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[53, 32, 77, 14, 103, 102, 101],⟨areaIndex (0,1,8),true,(113259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[54, 33, 78, 15, 6, 88, 86],⟨areaIndex (1,5,8),true,(32831/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[55, 34, 79, 16, 5, 9],⟨areaIndex (4,5,8),false,(18079/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(18079/100000)⟩, ⟨areaIndex (1,5,8),true,(32831/125000)⟩, ⟨areaIndex (0,1,8),true,(113259/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(108507/1000000)⟩, ⟨areaIndex (0,5,8),true,(80329/500000)⟩, ⟨areaIndex (1,3,8),true,(141561/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(15769/40000)⟩,
   ⟨areaIndex (2,5,9),true,(211763/1000000)⟩, ⟨areaIndex (3,4,5),false,(177889/1000000)⟩, ⟨areaIndex (3,5,9),false,(778889/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[7, 39, 15, 84, 56, 34],⟨areaIndex (2,4,7),false,(261677/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[8, 40, 16, 85, 8],⟨areaIndex (2,5,7),false,(291629/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[9, 41, 17, 86, 84, 77],⟨areaIndex (3,7,9),true,(94819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,3,9, false⟩,[56, 72, 32, 83, 57, 15],⟨areaIndex (3,8,9),false,(213383/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,9, true⟩,[16, 74, 1, 45, 15, 53],⟨areaIndex (5,7,9),false,(444223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[16, 18, 2, 44, 110, 108, 106],⟨areaIndex (0,1,7),true,(137947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[17, 19, 3, 45, 24, 14, 98],⟨areaIndex (1,2,7),true,(119857/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, true⟩,[18, 20, 4, 46, 17, 19],⟨areaIndex (3,4,7),false,(162887/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[19, 74, 22, 40, 93, 17],⟨areaIndex (2,5,8),true,(29461/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[5, 36, 6, 83, 86, 81, 80],⟨areaIndex (4,5,7),true,(33383/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,3,4, true⟩,[59, 76, 79, 82, 20, 22],⟨areaIndex (3,4,8),false,(172993/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[6, 38, 77, 79, 50, 86],⟨areaIndex (3,5,8),true,(96799/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(96799/500000)⟩, ⟨areaIndex (3,4,8),false,(172993/500000)⟩, ⟨areaIndex (4,5,7),true,(33383/250000)⟩,
   ⟨areaIndex (2,5,8),true,(29461/200000)⟩, ⟨areaIndex (3,4,7),false,(162887/500000)⟩, ⟨areaIndex (1,2,7),true,(119857/500000)⟩,
   ⟨areaIndex (0,1,7),true,(137947/1000000)⟩, ⟨areaIndex (5,7,9),false,(444223/1000000)⟩, ⟨areaIndex (3,8,9),false,(213383/500000)⟩,
   ⟨areaIndex (3,7,9),true,(94819/1000000)⟩, ⟨areaIndex (2,5,7),false,(291629/500000)⟩, ⟨areaIndex (2,4,7),false,(261677/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.support 40 ⟨areaIndex (4,5,9), areaIndex (2,4,9), areaIndex (2,4,5), (71289/62500)⟩ [83, 65] ⟨areaIndex (2,4,5),true,(157841/1000000)⟩, .support 41 ⟨areaIndex (2,4,9), areaIndex (4,5,9), areaIndex (2,5,9), (71289/62500)⟩ [29, 62] ⟨areaIndex (2,5,9),true,(224649/1000000)⟩,
   .regular ⟨.polynomial 42,[88, 35],⟨areaIndex (2,3,4),true,(27963/40000)⟩⟩, .regular ⟨.polynomial 43,[112, 19, 3],⟨areaIndex (0,3,5),true,(55907/125000)⟩⟩,
   .regular ⟨.polynomial 44,[20, 19, 84],⟨areaIndex (0,5,7),true,(72433/200000)⟩⟩, .regular ⟨.polynomial 45,[10, 106, 101],⟨areaIndex (1,2,3),true,(212857/500000)⟩⟩,
   .regular ⟨.polynomial 46,[9, 46, 86],⟨areaIndex (2,5,7),true,(358649/1000000)⟩⟩, .regular ⟨.polynomial 47,[93, 16, 46],⟨areaIndex (3,8,9),true,(71591/250000)⟩⟩,
   .regular ⟨.polynomial 48,[2, 7, 28, 5, 27],⟨areaIndex (1,2,4),true,(23621/62500)⟩⟩, .regular ⟨.polynomial 6,[112, 105, 110, 6, 83],⟨areaIndex (3,4,7),true,(206877/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[7, 97, 76, 32, 29],⟨areaIndex (3,4,9),true,(475871/1000000)⟩⟩, .regular ⟨.polynomial 49,[8, 94, 76, 33, 35],⟨areaIndex (2,4,5),true,(2818/15625)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(2818/15625)⟩, ⟨areaIndex (3,4,9),true,(475871/1000000)⟩, ⟨areaIndex (3,4,7),true,(206877/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(23621/62500)⟩, ⟨areaIndex (3,8,9),true,(71591/250000)⟩, ⟨areaIndex (2,5,7),true,(358649/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(212857/500000)⟩, ⟨areaIndex (0,5,7),true,(72433/200000)⟩, ⟨areaIndex (0,3,5),true,(55907/125000)⟩,
   ⟨areaIndex (2,3,4),true,(27963/40000)⟩, ⟨areaIndex (2,5,9),true,(224649/1000000)⟩, ⟨areaIndex (2,4,5),true,(157841/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 11,[9, 93, 104, 1, 77],⟨areaIndex (3,4,8),true,(110301/500000)⟩⟩, .regular ⟨.polynomial 50,[128, 110, 9, 33, 84],⟨areaIndex (0,2,5),true,(268671/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[34, 101, 116, 12, 33],⟨areaIndex (1,5,9),true,(499551/1000000)⟩⟩, .regular ⟨.polynomial 52,[112, 93, 13, 15, 38],⟨areaIndex (2,5,8),true,(75621/500000)⟩⟩,
   .regular ⟨.polynomial 53,[45, 97, 108, 8, 17],⟨areaIndex (2,8,9),true,(7939/50000)⟩⟩, .regular ⟨.polynomial 18,[10, 126, 97, 129, 1, 72, 93],⟨areaIndex (2,7,8),true,(12347/100000)⟩⟩,
   .regular ⟨.polynomial 19,[98, 126, 96, 73, 43, 127, 94],⟨areaIndex (7,8,9),true,(99183/1000000)⟩⟩, .regular ⟨.polynomial 54,[131, 32, 48, 134, 128, 39, 90],⟨areaIndex (0,2,8),true,(221591/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[15, 112, 100, 131, 35, 8, 31],⟨areaIndex (0,5,8),true,(4193/25000)⟩⟩, .regular ⟨.polynomial 56,[72, 113, 101, 18, 107, 9, 32],⟨areaIndex (3,5,8),true,(197277/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[105, 51, 109, 114, 44, 81, 46],⟨areaIndex (2,5,8),true,(159267/1000000)⟩⟩, .regular ⟨.polynomial 58,[14, 110, 51, 125, 127, 112, 42],⟨areaIndex (1,4,9),true,(297677/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(297677/500000)⟩, ⟨areaIndex (2,5,8),true,(159267/1000000)⟩, ⟨areaIndex (3,5,8),true,(197277/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(4193/25000)⟩, ⟨areaIndex (0,2,8),true,(221591/1000000)⟩, ⟨areaIndex (7,8,9),true,(99183/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(12347/100000)⟩, ⟨areaIndex (2,8,9),true,(7939/50000)⟩, ⟨areaIndex (2,5,8),true,(75621/500000)⟩,
   ⟨areaIndex (1,5,9),true,(499551/1000000)⟩, ⟨areaIndex (0,2,5),true,(268671/1000000)⟩, ⟨areaIndex (3,4,8),true,(110301/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 23,[18, 108, 126, 116, 44, 11, 43],⟨areaIndex (1,4,8),true,(27683/125000)⟩⟩, .regular ⟨.polynomial 59,[122, 106, 112, 117, 91, 37, 26],⟨areaIndex (2,5,9),true,(244043/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[143, 107, 135, 2, 40, 15, 101],⟨areaIndex (1,3,8),true,(73567/500000)⟩⟩, .regular ⟨.polynomial 61,[138, 107, 119, 22, 7, 29, 37],⟨areaIndex (0,4,8),true,(83837/500000)⟩⟩,
   .regular ⟨.polynomial 24,[22, 53, 124, 13, 129, 2, 51],⟨areaIndex (1,2,7),true,(61077/250000)⟩⟩, .regular ⟨.polynomial 62,[26, 109, 118, 11, 17, 115, 48],⟨areaIndex (4,7,8),true,(6427/62500)⟩⟩,
   .regular ⟨.polynomial 26,[24, 55, 132, 120, 50, 39, 49],⟨areaIndex (1,7,9),true,(256697/1000000)⟩⟩, .regular ⟨.polynomial 63,[142, 109, 138, 14, 17, 112, 49],⟨areaIndex (0,8,9),true,(242743/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[29, 110, 129, 113, 54, 91, 40],⟨areaIndex (2,4,5),true,(98763/500000)⟩⟩, .regular ⟨.polynomial 27,[142, 12, 11],⟨areaIndex (0,3,5),true,(457997/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 135, 130],⟨areaIndex (1,2,3),true,(107577/250000)⟩⟩, .regular ⟨.polynomial 65,[138, 136, 39],⟨areaIndex (1,4,7),true,(20037/40000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(20037/40000)⟩, ⟨areaIndex (1,2,3),true,(107577/250000)⟩, ⟨areaIndex (0,3,5),true,(457997/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(98763/500000)⟩, ⟨areaIndex (0,8,9),true,(242743/1000000)⟩, ⟨areaIndex (1,7,9),true,(256697/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(6427/62500)⟩, ⟨areaIndex (1,2,7),true,(61077/250000)⟩, ⟨areaIndex (0,4,8),true,(83837/500000)⟩,
   ⟨areaIndex (1,3,8),true,(73567/500000)⟩, ⟨areaIndex (2,5,9),true,(244043/1000000)⟩, ⟨areaIndex (1,4,8),true,(27683/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 29,[132, 18, 122],⟨areaIndex (2,3,8),true,(30947/100000)⟩⟩, .regular ⟨.polynomial 66,[129, 19, 7],⟨areaIndex (2,4,7),true,(159651/500000)⟩⟩,
   .regular ⟨.polynomial 30,[130, 21, 119],⟨areaIndex (2,4,9),true,(17239/50000)⟩⟩, .regular ⟨.polynomial 31,[16, 21, 119],⟨areaIndex (2,5,7),true,(375737/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[126, 49, 21],⟨areaIndex (3,8,9),true,(143501/500000)⟩⟩, .regular ⟨.polynomial 33,[121, 119, 22],⟨areaIndex (5,7,9),true,(285183/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[7],⟨areaIndex (1,2,5),true,(107577/250000)⟩⟩, .regular ⟨.polynomial 39,[40],⟨areaIndex (2,4,5),false,(12037/40000)⟩⟩,
   .regular ⟨.polynomial 39,[11],⟨areaIndex (2,3,4),false,(401237/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[122, 32, 17, 154, 51, 146, 9],⟨areaIndex (1,7,8),true,(153179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[120, 142, 147, 17, 3, 65],⟨areaIndex (2,5,7),false,(291473/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[119, 34, 22, 20, 162, 13, 154],⟨areaIndex (0,5,8),true,(184303/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(184303/1000000)⟩, ⟨areaIndex (2,5,7),false,(291473/500000)⟩, ⟨areaIndex (1,7,8),true,(153179/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(401237/500000)⟩, ⟨areaIndex (2,4,5),false,(12037/40000)⟩, ⟨areaIndex (1,2,5),true,(107577/250000)⟩,
   ⟨areaIndex (5,7,9),true,(285183/1000000)⟩, ⟨areaIndex (3,8,9),true,(143501/500000)⟩, ⟨areaIndex (2,5,7),true,(375737/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(17239/50000)⟩, ⟨areaIndex (2,4,7),true,(159651/500000)⟩, ⟨areaIndex (2,3,8),true,(30947/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[118, 57, 17, 149, 62, 157, 16],⟨areaIndex (0,7,8),true,(5799/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[4, 39, 11, 145, 167, 166, 165],⟨areaIndex (0,1,7),true,(35003/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[5, 37, 142, 13, 168, 167, 166],⟨areaIndex (0,1,8),true,(57159/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[6, 38, 143, 14, 8, 153, 151],⟨areaIndex (1,5,8),true,(280751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, true⟩,[7, 39, 144, 15, 149, 19],⟨areaIndex (2,5,8),true,(6751/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[8, 40, 145, 16, 9, 75],⟨areaIndex (4,5,8),false,(21327/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[73, 105, 14, 150, 9, 21],⟨areaIndex (2,4,7),false,(123947/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[8, 135, 37, 2, 52, 144, 45],⟨areaIndex (3,4,8),true,(222659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[79, 14, 65, 107, 21, 13, 160],⟨areaIndex (1,2,7),true,(64391/250000)⟩⟩, .regular ⟨.polynomial 42,[143, 27],⟨areaIndex (2,3,4),true,(351341/500000)⟩⟩,
   .regular ⟨.polynomial 44,[10, 9, 138],⟨areaIndex (0,5,7),true,(393283/1000000)⟩⟩, .regular ⟨.polynomial 45,[2, 160, 155],⟨areaIndex (1,2,3),true,(110891/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(110891/250000)⟩, ⟨areaIndex (0,5,7),true,(393283/1000000)⟩, ⟨areaIndex (2,3,4),true,(351341/500000)⟩,
   ⟨areaIndex (1,2,7),true,(64391/250000)⟩, ⟨areaIndex (3,4,8),true,(222659/1000000)⟩, ⟨areaIndex (2,4,7),false,(123947/250000)⟩,
   ⟨areaIndex (4,5,8),false,(21327/125000)⟩, ⟨areaIndex (2,5,8),true,(6751/40000)⟩, ⟨areaIndex (1,5,8),true,(280751/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(57159/500000)⟩, ⟨areaIndex (0,1,7),true,(35003/250000)⟩, ⟨areaIndex (0,7,8),true,(5799/50000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 67,[8, 14, 140],⟨areaIndex (1,5,7),true,(52693/100000)⟩⟩, .regular ⟨.polynomial 46,[8, 43, 141],⟨areaIndex (2,5,7),true,(77049/200000)⟩⟩,
   .regular ⟨.polynomial 48,[2, 29, 19, 4, 81],⟨areaIndex (1,2,4),true,(107493/250000)⟩⟩, .regular ⟨.polynomial 6,[166, 159, 164, 5, 137],⟨areaIndex (3,4,7),true,(103699/500000)⟩⟩,
   .regular ⟨.polynomial 8,[6, 151, 130, 86, 83],⟨areaIndex (3,4,9),true,(478631/1000000)⟩⟩, .regular ⟨.polynomial 49,[21, 89, 130, 87, 7],⟨areaIndex (4,5,9),false,(189651/500000)⟩⟩,
   .regular ⟨.polynomial 51,[23, 153, 168, 40, 85],⟨areaIndex (1,5,9),true,(272123/500000)⟩⟩, .regular ⟨.polynomial 53,[30, 148, 159, 26, 68],⟨areaIndex (2,8,9),true,(160329/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[38, 146, 149, 148, 14],⟨areaIndex (7,8,9),true,(13343/125000)⟩⟩, .regular ⟨.polynomial 18,[7, 178, 149, 181, 16, 124, 145],⟨areaIndex (2,7,8),true,(128861/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[11, 162, 150, 181, 21, 37, 15],⟨areaIndex (0,5,8),true,(189619/1000000)⟩⟩, .regular ⟨.polynomial 56,[122, 163, 151, 13, 157, 38, 16],⟨areaIndex (3,5,8),true,(212143/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(212143/1000000)⟩, ⟨areaIndex (0,5,8),true,(189619/1000000)⟩, ⟨areaIndex (2,7,8),true,(128861/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(13343/125000)⟩, ⟨areaIndex (2,8,9),true,(160329/1000000)⟩, ⟨areaIndex (1,5,9),true,(272123/500000)⟩,
   ⟨areaIndex (4,5,9),false,(189651/500000)⟩, ⟨areaIndex (3,4,9),true,(478631/1000000)⟩, ⟨areaIndex (3,4,7),true,(103699/500000)⟩,
   ⟨areaIndex (1,2,4),true,(107493/250000)⟩, ⟨areaIndex (2,5,7),true,(77049/200000)⟩, ⟨areaIndex (1,5,7),true,(52693/100000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 58,[9, 159, 33, 174, 176, 161, 91],⟨areaIndex (1,4,9),true,(642269/1000000)⟩⟩, .regular ⟨.polynomial 23,[13, 157, 175, 165, 30, 17, 92],⟨areaIndex (1,4,8),true,(116523/500000)⟩⟩,
   .regular ⟨.polynomial 59,[171, 155, 161, 166, 140, 20, 75],⟨areaIndex (2,5,9),true,(126447/500000)⟩⟩, .regular ⟨.polynomial 60,[192, 156, 184, 2, 24, 10, 150],⟨areaIndex (1,3,8),true,(153077/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[16, 159, 178, 37, 33, 11, 95],⟨areaIndex (1,4,9),true,(667257/1000000)⟩⟩, .regular ⟨.polynomial 24,[17, 35, 173, 10, 178, 2, 100],⟨areaIndex (1,2,7),true,(128793/500000)⟩⟩,
   .regular ⟨.polynomial 62,[20, 158, 167, 8, 45, 164, 97],⟨areaIndex (4,7,8),true,(26379/250000)⟩⟩, .regular ⟨.polynomial 64,[21, 157, 176, 160, 101, 138, 87],⟨areaIndex (2,4,5),true,(198313/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[189, 9, 8],⟨areaIndex (0,3,5),true,(247381/500000)⟩⟩, .regular ⟨.polynomial 28,[3, 182, 177],⟨areaIndex (1,2,3),true,(221793/500000)⟩⟩,
   .regular ⟨.polynomial 29,[178, 12, 168],⟨areaIndex (2,3,8),true,(314861/1000000)⟩⟩, .regular ⟨.polynomial 66,[175, 13, 4],⟨areaIndex (2,4,7),true,(327377/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(327377/1000000)⟩, ⟨areaIndex (2,3,8),true,(314861/1000000)⟩, ⟨areaIndex (1,2,3),true,(221793/500000)⟩,
   ⟨areaIndex (0,3,5),true,(247381/500000)⟩, ⟨areaIndex (2,4,5),true,(198313/1000000)⟩, ⟨areaIndex (4,7,8),true,(26379/250000)⟩,
   ⟨areaIndex (1,2,7),true,(128793/500000)⟩, ⟨areaIndex (1,4,9),true,(667257/1000000)⟩, ⟨areaIndex (1,3,8),true,(153077/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(126447/500000)⟩, ⟨areaIndex (1,4,8),true,(116523/500000)⟩, ⟨areaIndex (1,4,9),true,(642269/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 30,[176, 16, 165],⟨areaIndex (2,4,9),true,(346329/1000000)⟩⟩, .regular ⟨.polynomial 31,[32, 15, 165],⟨areaIndex (2,5,7),true,(97659/250000)⟩⟩,
   .regular ⟨.polynomial 32,[172, 95, 17],⟨areaIndex (3,8,9),true,(294563/1000000)⟩⟩, .regular ⟨.polynomial 33,[167, 165, 18],⟨areaIndex (5,7,9),true,(36593/125000)⟩⟩,
   .regular ⟨.polynomial 37,[6],⟨areaIndex (1,2,5),true,(221793/500000)⟩⟩, .regular ⟨.polynomial 39,[31],⟨areaIndex (2,4,5),false,(148659/500000)⟩⟩,
   .regular ⟨.polynomial 39,[10],⟨areaIndex (2,3,4),false,(801687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[167, 19, 20, 200, 41, 192, 30],⟨areaIndex (1,7,8),true,(155263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[166, 188, 193, 14, 3, 111],⟨areaIndex (2,5,7),false,(581029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[165, 37, 19, 17, 208, 12, 200],⟨areaIndex (0,5,8),true,(49689/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[3, 30, 10, 190, 212, 211, 210],⟨areaIndex (0,1,7),true,(28237/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[4, 39, 187, 12, 213, 212, 211],⟨areaIndex (0,1,8),true,(22897/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(22897/200000)⟩, ⟨areaIndex (0,1,7),true,(28237/200000)⟩, ⟨areaIndex (0,5,8),true,(49689/250000)⟩,
   ⟨areaIndex (2,5,7),false,(581029/1000000)⟩, ⟨areaIndex (1,7,8),true,(155263/1000000)⟩, ⟨areaIndex (2,3,4),false,(801687/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(148659/500000)⟩, ⟨areaIndex (1,2,5),true,(221793/500000)⟩, ⟨areaIndex (5,7,9),true,(36593/125000)⟩,
   ⟨areaIndex (3,8,9),true,(294563/1000000)⟩, ⟨areaIndex (2,5,7),true,(97659/250000)⟩, ⟨areaIndex (2,4,9),true,(346329/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[5, 40, 188, 13, 7, 198, 196],⟨areaIndex (1,5,8),true,(285411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, true⟩,[6, 41, 189, 14, 194, 17],⟨areaIndex (2,5,8),true,(85289/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[7, 42, 190, 15, 8, 120],⟨areaIndex (4,5,8),false,(166693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[118, 150, 13, 195, 8, 19],⟨areaIndex (2,4,7),false,(495201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[7, 180, 30, 2, 42, 189, 36],⟨areaIndex (3,4,8),true,(224171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[124, 13, 110, 152, 19, 12, 205],⟨areaIndex (1,2,7),true,(133723/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,3,4, true⟩,[36, 180, 183, 186, 124, 126],⟨areaIndex (3,4,8),false,(43221/125000)⟩⟩, .regular ⟨.polynomial 42,[189, 24],⟨areaIndex (2,3,4),true,(352683/500000)⟩⟩,
   .regular ⟨.polynomial 45,[2, 205, 200],⟨areaIndex (1,2,3),true,(226723/500000)⟩⟩, .regular ⟨.polynomial 67,[8, 13, 185],⟨areaIndex (1,5,7),true,(266837/500000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 36, 186],⟨areaIndex (2,5,7),true,(392439/1000000)⟩⟩, .regular ⟨.polynomial 6,[210, 203, 208, 3, 181],⟨areaIndex (3,4,7),true,(41557/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(41557/200000)⟩, ⟨areaIndex (2,5,7),true,(392439/1000000)⟩, ⟨areaIndex (1,5,7),true,(266837/500000)⟩,
   ⟨areaIndex (1,2,3),true,(226723/500000)⟩, ⟨areaIndex (2,3,4),true,(352683/500000)⟩, ⟨areaIndex (3,4,8),false,(43221/125000)⟩,
   ⟨areaIndex (1,2,7),true,(133723/500000)⟩, ⟨areaIndex (3,4,8),true,(224171/1000000)⟩, ⟨areaIndex (2,4,7),false,(495201/1000000)⟩,
   ⟨areaIndex (4,5,8),false,(166693/1000000)⟩, ⟨areaIndex (2,5,8),true,(85289/500000)⟩, ⟨areaIndex (1,5,8),true,(285411/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 8,[4, 195, 174, 130, 127],⟨areaIndex (3,4,9),true,(120171/250000)⟩⟩, .regular ⟨.polynomial 49,[19, 133, 174, 131, 5],⟨areaIndex (4,5,9),false,(374827/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[21, 197, 212, 35, 129],⟨areaIndex (1,5,9),true,(562203/1000000)⟩⟩, .regular ⟨.polynomial 53,[28, 192, 203, 24, 8],⟨areaIndex (2,8,9),true,(81957/500000)⟩⟩,
   .regular ⟨.polynomial 70,[11, 190, 40, 193, 120],⟨areaIndex (4,5,8),true,(2377/25000)⟩⟩, .regular ⟨.polynomial 68,[34, 191, 194, 193, 14],⟨areaIndex (7,8,9),true,(55377/500000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 223, 194, 226, 16, 169, 190],⟨areaIndex (2,7,8),true,(129929/1000000)⟩⟩, .regular ⟨.polynomial 56,[166, 207, 195, 11, 201, 35, 15],⟨areaIndex (3,5,8),true,(213047/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 3, 218, 208, 27, 15, 135],⟨areaIndex (1,4,8),true,(119549/500000)⟩⟩, .regular ⟨.polynomial 59,[214, 198, 204, 209, 183, 18, 14],⟨areaIndex (2,5,9),true,(256469/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[235, 199, 227, 41, 22, 9, 193],⟨areaIndex (1,3,8),true,(78051/500000)⟩⟩, .regular ⟨.polynomial 69,[14, 202, 221, 34, 30, 10, 138],⟨areaIndex (1,4,9),true,(84959/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(84959/125000)⟩, ⟨areaIndex (1,3,8),true,(78051/500000)⟩, ⟨areaIndex (2,5,9),true,(256469/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(119549/500000)⟩, ⟨areaIndex (3,5,8),true,(213047/1000000)⟩, ⟨areaIndex (2,7,8),true,(129929/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(55377/500000)⟩, ⟨areaIndex (4,5,8),true,(2377/25000)⟩, ⟨areaIndex (2,8,9),true,(81957/500000)⟩,
   ⟨areaIndex (1,5,9),true,(562203/1000000)⟩, ⟨areaIndex (4,5,9),false,(374827/1000000)⟩, ⟨areaIndex (3,4,9),true,(120171/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 24,[15, 32, 216, 9, 221, 2, 143],⟨areaIndex (1,2,7),true,(16761/62500)⟩⟩, .regular ⟨.polynomial 62,[17, 201, 210, 6, 41, 207, 140],⟨areaIndex (4,7,8),true,(105981/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[18, 200, 219, 203, 144, 181, 130],⟨areaIndex (2,4,5),true,(198897/1000000)⟩⟩, .regular ⟨.polynomial 27,[232, 29, 7],⟨areaIndex (0,3,5),true,(504803/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 225, 220],⟨areaIndex (1,2,3),true,(14193/31250)⟩⟩, .regular ⟨.polynomial 29,[221, 10, 211],⟨areaIndex (2,3,8),true,(315929/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[218, 14, 207],⟨areaIndex (2,4,9),true,(174957/500000)⟩⟩, .regular ⟨.polynomial 31,[29, 12, 207],⟨areaIndex (2,5,7),true,(393507/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[214, 137, 14],⟨areaIndex (3,8,9),true,(298573/1000000)⟩⟩, .regular ⟨.polynomial 71,[16, 210, 207],⟨areaIndex (4,5,9),true,(7027/25000)⟩⟩,
   .regular ⟨.polynomial 33,[210, 208, 16],⟨areaIndex (5,7,9),true,(148377/500000)⟩⟩, .regular ⟨.polynomial 34,[1],⟨areaIndex (3,4,9),false,(590809/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(590809/1000000)⟩, ⟨areaIndex (5,7,9),true,(148377/500000)⟩, ⟨areaIndex (4,5,9),true,(7027/25000)⟩,
   ⟨areaIndex (3,8,9),true,(298573/1000000)⟩, ⟨areaIndex (2,5,7),true,(393507/1000000)⟩, ⟨areaIndex (2,4,9),true,(174957/500000)⟩,
   ⟨areaIndex (2,3,8),true,(315929/1000000)⟩, ⟨areaIndex (1,2,3),true,(14193/31250)⟩, ⟨areaIndex (0,3,5),true,(504803/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(198897/1000000)⟩, ⟨areaIndex (4,7,8),true,(105981/1000000)⟩, ⟨areaIndex (1,2,7),true,(16761/62500)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 37,[7],⟨areaIndex (1,2,5),true,(14193/31250)⟩⟩, .regular ⟨.polynomial 39,[29],⟨areaIndex (2,4,5),false,(147317/500000)⟩⟩,
   .regular ⟨.polynomial 39,[11],⟨areaIndex (2,3,4),false,(801103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[211, 19, 41, 244, 40, 236, 29],⟨areaIndex (1,7,8),true,(156401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[210, 232, 237, 15, 3, 155],⟨areaIndex (2,5,7),false,(1159/2000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[209, 36, 20, 18, 252, 13, 244],⟨areaIndex (0,5,8),true,(102107/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[3, 37, 230, 12, 256, 255, 254],⟨areaIndex (0,1,8),true,(114529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[4, 38, 231, 13, 6, 241, 239],⟨areaIndex (1,5,8),true,(1807/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, true⟩,[5, 39, 232, 14, 237, 17],⟨areaIndex (2,5,8),true,(171197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[6, 40, 233, 15, 7, 163],⟨areaIndex (4,5,8),false,(20611/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[161, 193, 14, 238, 260, 259, 257],⟨areaIndex (0,1,7),true,(141523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[162, 194, 15, 239, 8, 20],⟨areaIndex (2,4,7),false,(247383/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(247383/500000)⟩, ⟨areaIndex (0,1,7),true,(141523/1000000)⟩, ⟨areaIndex (4,5,8),false,(20611/125000)⟩,
   ⟨areaIndex (2,5,8),true,(171197/1000000)⟩, ⟨areaIndex (1,5,8),true,(1807/6250)⟩, ⟨areaIndex (0,1,8),true,(114529/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(102107/500000)⟩, ⟨areaIndex (2,5,7),false,(1159/2000)⟩, ⟨areaIndex (1,7,8),true,(156401/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(801103/1000000)⟩, ⟨areaIndex (2,4,5),false,(147317/500000)⟩, ⟨areaIndex (1,2,5),true,(14193/31250)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,3,9, false⟩,[209, 225, 32, 236, 210, 12],⟨areaIndex (3,8,9),false,(425467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[8, 225, 30, 4, 41, 234, 37],⟨areaIndex (3,4,8),true,(7037/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[169, 15, 155, 197, 21, 13, 250],⟨areaIndex (1,2,7),true,(137287/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,3,4, true⟩,[37, 225, 228, 34, 169, 15],⟨areaIndex (3,4,8),false,(34177/100000)⟩⟩,
   .regular ⟨.polynomial 42,[234, 26],⟨areaIndex (2,3,4),true,(705831/1000000)⟩⟩, .regular ⟨.polynomial 45,[2, 250, 245],⟨areaIndex (1,2,3),true,(230287/500000)⟩⟩,
   .regular ⟨.polynomial 67,[10, 14, 230],⟨areaIndex (1,5,7),true,(538521/1000000)⟩⟩, .regular ⟨.polynomial 48,[1, 28, 18, 2, 170],⟨areaIndex (1,2,4),true,(454441/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[255, 248, 253, 3, 226],⟨areaIndex (3,4,7),true,(51963/250000)⟩⟩, .regular ⟨.polynomial 8,[4, 240, 219, 175, 172],⟨areaIndex (3,4,9),true,(6013/12500)⟩⟩,
   .regular ⟨.polynomial 49,[20, 22, 219, 176, 5],⟨areaIndex (4,5,9),false,(371457/1000000)⟩⟩, .regular ⟨.polynomial 51,[22, 242, 257, 37, 174],⟨areaIndex (1,5,9),true,(114691/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(114691/200000)⟩, ⟨areaIndex (4,5,9),false,(371457/1000000)⟩, ⟨areaIndex (3,4,9),true,(6013/12500)⟩,
   ⟨areaIndex (3,4,7),true,(51963/250000)⟩, ⟨areaIndex (1,2,4),true,(454441/1000000)⟩, ⟨areaIndex (1,5,7),true,(538521/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(230287/500000)⟩, ⟨areaIndex (2,3,4),true,(705831/1000000)⟩, ⟨areaIndex (3,4,8),false,(34177/100000)⟩,
   ⟨areaIndex (1,2,7),true,(137287/500000)⟩, ⟨areaIndex (3,4,8),true,(7037/31250)⟩, ⟨areaIndex (3,8,9),false,(425467/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 53,[30, 237, 248, 27, 8],⟨areaIndex (2,8,9),true,(167213/1000000)⟩⟩, .regular ⟨.polynomial 70,[11, 235, 41, 238, 12],⟨areaIndex (4,5,8),true,(95789/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[36, 236, 239, 238, 16],⟨areaIndex (7,8,9),true,(112229/1000000)⟩⟩, .regular ⟨.polynomial 56,[210, 251, 239, 10, 245, 36, 15],⟨areaIndex (3,5,8),true,(213431/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[10, 2, 262, 252, 27, 14, 179],⟨areaIndex (1,4,8),true,(24333/100000)⟩⟩, .regular ⟨.polynomial 59,[258, 242, 248, 253, 227, 19, 13],⟨areaIndex (2,5,9),true,(130529/500000)⟩⟩,
   .regular ⟨.polynomial 60,[279, 243, 271, 42, 23, 8, 237],⟨areaIndex (1,3,8),true,(157497/1000000)⟩⟩, .regular ⟨.polynomial 69,[13, 33, 265, 36, 30, 9, 182],⟨areaIndex (1,4,9),true,(69187/100000)⟩⟩,
   .regular ⟨.polynomial 72,[12, 242, 37, 24, 268, 6, 233],⟨areaIndex (2,5,8),true,(172069/1000000)⟩⟩, .regular ⟨.polynomial 24,[15, 34, 261, 9, 266, 3, 188],⟨areaIndex (1,2,7),true,(137559/500000)⟩⟩,
   .regular ⟨.polynomial 73,[14, 7, 39, 30, 270, 44, 235],⟨areaIndex (2,7,8),true,(26111/200000)⟩⟩, .regular ⟨.polynomial 62,[18, 247, 256, 0, 44, 253, 186],⟨areaIndex (4,7,8),true,(106153/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(106153/1000000)⟩, ⟨areaIndex (2,7,8),true,(26111/200000)⟩, ⟨areaIndex (1,2,7),true,(137559/500000)⟩,
   ⟨areaIndex (2,5,8),true,(172069/1000000)⟩, ⟨areaIndex (1,4,9),true,(69187/100000)⟩, ⟨areaIndex (1,3,8),true,(157497/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(130529/500000)⟩, ⟨areaIndex (1,4,8),true,(24333/100000)⟩, ⟨areaIndex (3,5,8),true,(213431/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(112229/1000000)⟩, ⟨areaIndex (4,5,8),true,(95789/1000000)⟩, ⟨areaIndex (2,8,9),true,(167213/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 64,[19, 246, 265, 249, 190, 227, 23],⟨areaIndex (2,4,5),true,(99803/500000)⟩⟩, .regular ⟨.polynomial 27,[278, 31, 9],⟨areaIndex (0,3,5),true,(102129/200000)⟩⟩,
   .regular ⟨.polynomial 28,[4, 271, 266],⟨areaIndex (1,2,3),true,(230559/500000)⟩⟩, .regular ⟨.polynomial 74,[244, 240, 44],⟨areaIndex (1,2,4),false,(345207/500000)⟩⟩,
   .regular ⟨.polynomial 29,[268, 5, 258],⟨areaIndex (2,3,8),true,(63311/200000)⟩⟩, .regular ⟨.polynomial 30,[265, 16, 254],⟨areaIndex (2,4,9),true,(353213/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[9, 7, 254],⟨areaIndex (2,5,7),true,(49453/125000)⟩⟩, .regular ⟨.polynomial 32,[261, 184, 16],⟨areaIndex (3,8,9),true,(18753/62500)⟩⟩,
   .regular ⟨.polynomial 71,[18, 257, 254],⟨areaIndex (4,5,9),true,(281789/1000000)⟩⟩, .regular ⟨.polynomial 33,[257, 255, 18],⟨areaIndex (5,7,9),true,(298229/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[1],⟨areaIndex (3,4,9),false,(5901/10000)⟩⟩, .regular ⟨.polynomial 37,[8],⟨areaIndex (1,2,5),true,(230559/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(230559/500000)⟩, ⟨areaIndex (3,4,9),false,(5901/10000)⟩, ⟨areaIndex (5,7,9),true,(298229/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(281789/1000000)⟩, ⟨areaIndex (3,8,9),true,(18753/62500)⟩, ⟨areaIndex (2,5,7),true,(49453/125000)⟩,
   ⟨areaIndex (2,4,9),true,(353213/1000000)⟩, ⟨areaIndex (2,3,8),true,(63311/200000)⟩, ⟨areaIndex (1,2,4),false,(345207/500000)⟩,
   ⟨areaIndex (1,2,3),true,(230559/500000)⟩, ⟨areaIndex (0,3,5),true,(102129/200000)⟩, ⟨areaIndex (2,4,5),true,(99803/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 39,[31],⟨areaIndex (2,4,5),false,(294169/1000000)⟩⟩, .regular ⟨.polynomial 39,[12],⟨areaIndex (2,3,4),false,(400197/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[258, 22, 44, 291, 39, 283, 31],⟨areaIndex (1,7,8),true,(157071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[257, 279, 284, 17, 3, 202],⟨areaIndex (2,5,7),false,(289249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[256, 38, 23, 21, 299, 14, 291],⟨areaIndex (0,5,8),true,(51947/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[3, 39, 277, 12, 303, 302, 301],⟨areaIndex (0,1,8),true,(22913/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[4, 40, 278, 13, 6, 288, 286],⟨areaIndex (1,5,8),true,(291657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[5, 41, 279, 14, 6, 209],⟨areaIndex (4,5,8),false,(32863/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[207, 239, 13, 284, 306, 305, 303],⟨areaIndex (0,1,7),true,(17723/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[208, 240, 14, 285, 7, 20],⟨areaIndex (2,4,7),false,(494237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,3,9, false⟩,[255, 271, 33, 282, 256, 11],⟨areaIndex (3,8,9),false,(6641/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[7, 271, 24, 26, 42, 280, 38],⟨areaIndex (3,4,8),true,(225681/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(225681/1000000)⟩, ⟨areaIndex (3,8,9),false,(6641/15625)⟩, ⟨areaIndex (2,4,7),false,(494237/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(17723/125000)⟩, ⟨areaIndex (4,5,8),false,(32863/200000)⟩, ⟨areaIndex (1,5,8),true,(291657/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(22913/200000)⟩, ⟨areaIndex (0,5,8),true,(51947/250000)⟩, ⟨areaIndex (2,5,7),false,(289249/500000)⟩,
   ⟨areaIndex (1,7,8),true,(157071/1000000)⟩, ⟨areaIndex (2,3,4),false,(400197/500000)⟩, ⟨areaIndex (2,4,5),false,(294169/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[215, 14, 201, 243, 21, 12, 296],⟨areaIndex (1,2,7),true,(139381/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,3,4, true⟩,[38, 271, 274, 35, 215, 14],⟨areaIndex (3,4,8),false,(84789/250000)⟩⟩,
   .regular ⟨.polynomial 42,[280, 26],⟨areaIndex (2,3,4),true,(706003/1000000)⟩⟩, .regular ⟨.polynomial 45,[2, 296, 291],⟨areaIndex (1,2,3),true,(232381/500000)⟩⟩,
   .regular ⟨.polynomial 67,[9, 13, 276],⟨areaIndex (1,5,7),true,(16929/31250)⟩⟩, .regular ⟨.polynomial 48,[1, 28, 17, 2, 216],⟨areaIndex (1,2,4),true,(115303/250000)⟩⟩,
   .regular ⟨.polynomial 75,[18, 24, 302, 29, 26],⟨areaIndex (2,5,9),true,(262793/1000000)⟩⟩, .regular ⟨.polynomial 6,[302, 295, 300, 4, 273],⟨areaIndex (3,4,7),true,(207877/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 287, 266, 222, 219],⟨areaIndex (3,4,9),true,(120293/250000)⟩⟩, .regular ⟨.polynomial 49,[20, 22, 266, 223, 6],⟨areaIndex (4,5,9),false,(185341/500000)⟩⟩,
   .regular ⟨.polynomial 51,[22, 289, 304, 3, 221],⟨areaIndex (1,5,9),true,(292169/500000)⟩⟩, .regular ⟨.polynomial 53,[30, 284, 295, 27, 9],⟨areaIndex (2,8,9),true,(84539/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(84539/500000)⟩, ⟨areaIndex (1,5,9),true,(292169/500000)⟩, ⟨areaIndex (4,5,9),false,(185341/500000)⟩,
   ⟨areaIndex (3,4,9),true,(120293/250000)⟩, ⟨areaIndex (3,4,7),true,(207877/1000000)⟩, ⟨areaIndex (2,5,9),true,(262793/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(115303/250000)⟩, ⟨areaIndex (1,5,7),true,(16929/31250)⟩, ⟨areaIndex (1,2,3),true,(232381/500000)⟩,
   ⟨areaIndex (2,3,4),true,(706003/1000000)⟩, ⟨areaIndex (3,4,8),false,(84789/250000)⟩, ⟨areaIndex (1,2,7),true,(139381/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 70,[12, 282, 44, 285, 13],⟨areaIndex (4,5,8),true,(48041/500000)⟩⟩, .regular ⟨.polynomial 68,[37, 283, 286, 285, 17],⟨areaIndex (7,8,9),true,(112717/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[257, 298, 286, 11, 292, 37, 16],⟨areaIndex (3,5,8),true,(8553/40000)⟩⟩, .regular ⟨.polynomial 23,[11, 2, 309, 299, 27, 15, 226],⟨areaIndex (1,4,8),true,(245899/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[305, 289, 295, 300, 274, 20, 14],⟨areaIndex (2,5,9),true,(263579/1000000)⟩⟩, .regular ⟨.polynomial 60,[326, 290, 318, 45, 23, 8, 284],⟨areaIndex (1,3,8),true,(31767/200000)⟩⟩,
   .regular ⟨.polynomial 69,[14, 33, 312, 36, 30, 9, 229],⟨areaIndex (1,4,9),true,(350093/500000)⟩⟩, .regular ⟨.polynomial 72,[13, 289, 37, 24, 315, 6, 280],⟨areaIndex (2,5,8),true,(174901/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[16, 34, 308, 9, 313, 3, 235],⟨areaIndex (1,2,7),true,(139597/500000)⟩⟩, .regular ⟨.polynomial 73,[15, 7, 39, 30, 317, 45, 282],⟨areaIndex (2,7,8),true,(16567/125000)⟩⟩,
   .regular ⟨.polynomial 62,[19, 294, 303, 0, 45, 300, 233],⟨areaIndex (4,7,8),true,(106447/1000000)⟩⟩, .regular ⟨.polynomial 64,[20, 293, 312, 296, 237, 274, 24],⟨areaIndex (2,4,5),true,(49963/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(49963/250000)⟩, ⟨areaIndex (4,7,8),true,(106447/1000000)⟩, ⟨areaIndex (2,7,8),true,(16567/125000)⟩,
   ⟨areaIndex (1,2,7),true,(139597/500000)⟩, ⟨areaIndex (2,5,8),true,(174901/1000000)⟩, ⟨areaIndex (1,4,9),true,(350093/500000)⟩,
   ⟨areaIndex (1,3,8),true,(31767/200000)⟩, ⟨areaIndex (2,5,9),true,(263579/1000000)⟩, ⟨areaIndex (1,4,8),true,(245899/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(8553/40000)⟩, ⟨areaIndex (7,8,9),true,(112717/1000000)⟩, ⟨areaIndex (4,5,8),true,(48041/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 27,[325, 31, 9],⟨areaIndex (0,3,5),true,(514613/1000000)⟩⟩, .regular ⟨.polynomial 28,[4, 318, 313],⟨areaIndex (1,2,3),true,(232597/500000)⟩⟩,
   .regular ⟨.polynomial 74,[291, 287, 44],⟨areaIndex (1,2,4),false,(137423/200000)⟩⟩, .regular ⟨.polynomial 29,[315, 5, 305],⟨areaIndex (2,3,8),true,(39817/125000)⟩⟩,
   .regular ⟨.polynomial 30,[312, 16, 301],⟨areaIndex (2,4,9),true,(177539/500000)⟩⟩, .regular ⟨.polynomial 31,[9, 7, 301],⟨areaIndex (2,5,7),true,(400437/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[308, 231, 16],⟨areaIndex (3,8,9),true,(37567/125000)⟩⟩, .regular ⟨.polynomial 71,[18, 304, 301],⟨areaIndex (4,5,9),true,(141041/500000)⟩⟩,
   .regular ⟨.polynomial 33,[304, 302, 18],⟨areaIndex (5,7,9),true,(298717/1000000)⟩⟩, .regular ⟨.polynomial 34,[1],⟨areaIndex (3,4,9),false,(589807/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[8],⟨areaIndex (1,2,5),true,(232597/500000)⟩⟩, .regular ⟨.polynomial 39,[32],⟨areaIndex (2,4,5),false,(293997/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(293997/1000000)⟩, ⟨areaIndex (1,2,5),true,(232597/500000)⟩, ⟨areaIndex (3,4,9),false,(589807/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(298717/1000000)⟩, ⟨areaIndex (4,5,9),true,(141041/500000)⟩, ⟨areaIndex (3,8,9),true,(37567/125000)⟩,
   ⟨areaIndex (2,5,7),true,(400437/1000000)⟩, ⟨areaIndex (2,4,9),true,(177539/500000)⟩, ⟨areaIndex (2,3,8),true,(39817/125000)⟩,
   ⟨areaIndex (1,2,4),false,(137423/200000)⟩, ⟨areaIndex (1,2,3),true,(232597/500000)⟩, ⟨areaIndex (0,3,5),true,(514613/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 39,[12],⟨areaIndex (2,3,4),false,(200037/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[305, 22, 44, 338, 40, 330, 32],⟨areaIndex (1,7,8),true,(157533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[304, 326, 331, 17, 3, 249],⟨areaIndex (2,5,7),false,(577909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[303, 39, 23, 21, 346, 14, 338],⟨areaIndex (0,5,8),true,(105051/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[3, 40, 324, 12, 350, 349, 348],⟨areaIndex (0,1,8),true,(917/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[4, 41, 325, 13, 6, 335, 333],⟨areaIndex (1,5,8),true,(73269/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[5, 42, 326, 14, 6, 256],⟨areaIndex (4,5,8),false,(163463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[254, 286, 13, 331, 353, 352, 350],⟨areaIndex (0,1,7),true,(142377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[255, 287, 14, 332, 7, 20],⟨areaIndex (2,4,7),false,(247027/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,3,9, false⟩,[302, 318, 33, 329, 303, 11],⟨areaIndex (3,8,9),false,(424841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[7, 318, 24, 26, 43, 327, 38],⟨areaIndex (3,4,8),true,(113207/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[262, 14, 248, 290, 21, 12, 343],⟨areaIndex (1,2,7),true,(70263/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(70263/250000)⟩, ⟨areaIndex (3,4,8),true,(113207/500000)⟩, ⟨areaIndex (3,8,9),false,(424841/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(247027/500000)⟩, ⟨areaIndex (0,1,7),true,(142377/1000000)⟩, ⟨areaIndex (4,5,8),false,(163463/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(73269/250000)⟩, ⟨areaIndex (0,1,8),true,(917/8000)⟩, ⟨areaIndex (0,5,8),true,(105051/500000)⟩,
   ⟨areaIndex (2,5,7),false,(577909/1000000)⟩, ⟨areaIndex (1,7,8),true,(157533/1000000)⟩, ⟨areaIndex (2,3,4),false,(200037/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,3,4, true⟩,[38, 318, 321, 35, 262, 14],⟨areaIndex (3,4,8),false,(169243/500000)⟩⟩, .regular ⟨.polynomial 42,[327, 26],⟨areaIndex (2,3,4),true,(706297/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[2, 343, 338],⟨areaIndex (1,2,3),true,(116763/250000)⟩⟩, .regular ⟨.polynomial 67,[9, 13, 323],⟨areaIndex (1,5,7),true,(543609/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[1, 28, 17, 2, 263],⟨areaIndex (1,2,4),true,(232583/500000)⟩⟩, .regular ⟨.polynomial 75,[18, 24, 349, 29, 26],⟨areaIndex (2,5,9),true,(133723/500000)⟩⟩,
   .regular ⟨.polynomial 6,[349, 342, 347, 4, 320],⟨areaIndex (3,4,7),true,(2599/12500)⟩⟩, .regular ⟨.polynomial 8,[5, 334, 313, 269, 266],⟨areaIndex (3,4,9),true,(481397/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[20, 22, 313, 270, 6],⟨areaIndex (4,5,9),false,(185131/500000)⟩⟩, .regular ⟨.polynomial 51,[22, 336, 351, 3, 268],⟨areaIndex (1,5,9),true,(147889/250000)⟩⟩,
   .regular ⟨.polynomial 53,[30, 331, 342, 27, 9],⟨areaIndex (2,8,9),true,(170091/1000000)⟩⟩, .regular ⟨.polynomial 70,[12, 329, 44, 332, 13],⟨areaIndex (4,5,8),true,(9637/100000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(9637/100000)⟩, ⟨areaIndex (2,8,9),true,(170091/1000000)⟩, ⟨areaIndex (1,5,9),true,(147889/250000)⟩,
   ⟨areaIndex (4,5,9),false,(185131/500000)⟩, ⟨areaIndex (3,4,9),true,(481397/1000000)⟩, ⟨areaIndex (3,4,7),true,(2599/12500)⟩,
   ⟨areaIndex (2,5,9),true,(133723/500000)⟩, ⟨areaIndex (1,2,4),true,(232583/500000)⟩, ⟨areaIndex (1,5,7),true,(543609/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(116763/250000)⟩, ⟨areaIndex (2,3,4),true,(706297/1000000)⟩, ⟨areaIndex (3,4,8),false,(169243/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 68,[37, 330, 333, 332, 17],⟨areaIndex (7,8,9),true,(1773/15625)⟩⟩, .regular ⟨.polynomial 56,[304, 345, 333, 11, 339, 37, 16],⟨areaIndex (3,5,8),true,(107003/500000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 2, 356, 346, 27, 15, 273],⟨areaIndex (1,4,8),true,(774/3125)⟩⟩, .regular ⟨.polynomial 60,[372, 336, 364, 44, 22, 7, 330],⟨areaIndex (1,3,8),true,(31957/200000)⟩⟩,
   .regular ⟨.polynomial 69,[13, 32, 358, 35, 29, 8, 275],⟨areaIndex (1,4,9),true,(704969/1000000)⟩⟩, .regular ⟨.polynomial 72,[12, 335, 36, 23, 361, 5, 326],⟨areaIndex (2,5,8),true,(17653/100000)⟩⟩,
   .regular ⟨.polynomial 24,[15, 33, 354, 8, 359, 12, 281],⟨areaIndex (1,2,7),true,(281687/1000000)⟩⟩, .regular ⟨.polynomial 73,[14, 6, 38, 29, 363, 44, 328],⟨areaIndex (2,7,8),true,(133983/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[18, 340, 349, 0, 44, 346, 279],⟨areaIndex (4,7,8),true,(2133/20000)⟩⟩, .regular ⟨.polynomial 64,[19, 339, 358, 342, 283, 320, 23],⟨areaIndex (2,4,5),true,(100001/500000)⟩⟩,
   .regular ⟨.polynomial 27,[371, 30, 8],⟨areaIndex (0,3,5),true,(129277/250000)⟩⟩, .regular ⟨.polynomial 28,[4, 364, 359],⟨areaIndex (1,2,3),true,(467687/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(467687/1000000)⟩, ⟨areaIndex (0,3,5),true,(129277/250000)⟩, ⟨areaIndex (2,4,5),true,(100001/500000)⟩,
   ⟨areaIndex (4,7,8),true,(2133/20000)⟩, ⟨areaIndex (2,7,8),true,(133983/1000000)⟩, ⟨areaIndex (1,2,7),true,(281687/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(17653/100000)⟩, ⟨areaIndex (1,4,9),true,(704969/1000000)⟩, ⟨areaIndex (1,3,8),true,(31957/200000)⟩,
   ⟨areaIndex (1,4,8),true,(774/3125)⟩, ⟨areaIndex (3,5,8),true,(107003/500000)⟩, ⟨areaIndex (7,8,9),true,(1773/15625)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 74,[337, 333, 43],⟨areaIndex (1,2,4),false,(2741/4000)⟩⟩, .regular ⟨.polynomial 29,[361, 5, 351],⟨areaIndex (2,3,8),true,(319983/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[358, 15, 347],⟨areaIndex (2,4,9),true,(356091/1000000)⟩⟩, .regular ⟨.polynomial 31,[9, 7, 347],⟨areaIndex (2,5,7),true,(403513/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[354, 277, 15],⟨areaIndex (3,8,9),true,(301291/1000000)⟩⟩, .regular ⟨.polynomial 71,[17, 350, 347],⟨areaIndex (4,5,9),true,(28237/100000)⟩⟩,
   .regular ⟨.polynomial 33,[350, 348, 17],⟨areaIndex (5,7,9),true,(18717/62500)⟩⟩, .regular ⟨.polynomial 34,[1],⟨areaIndex (3,4,9),false,(589519/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[8],⟨areaIndex (1,2,5),true,(467687/1000000)⟩⟩, .regular ⟨.polynomial 39,[31],⟨areaIndex (2,4,5),false,(293703/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[12],⟨areaIndex (2,3,4),false,(399999/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[351, 21, 43, 384, 39, 376, 31],⟨areaIndex (1,7,8),true,(157917/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(157917/1000000)⟩, ⟨areaIndex (2,3,4),false,(399999/500000)⟩, ⟨areaIndex (2,4,5),false,(293703/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(467687/1000000)⟩, ⟨areaIndex (3,4,9),false,(589519/1000000)⟩, ⟨areaIndex (5,7,9),true,(18717/62500)⟩,
   ⟨areaIndex (4,5,9),true,(28237/100000)⟩, ⟨areaIndex (3,8,9),true,(301291/1000000)⟩, ⟨areaIndex (2,5,7),true,(403513/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(356091/1000000)⟩, ⟨areaIndex (2,3,8),true,(319983/1000000)⟩, ⟨areaIndex (1,2,4),false,(2741/4000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[350, 372, 377, 17, 3, 295],⟨areaIndex (2,5,7),false,(577549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[349, 38, 22, 21, 392, 14, 384],⟨areaIndex (0,5,8),true,(3307/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[3, 39, 370, 12, 5, 380, 378],⟨areaIndex (1,5,8),true,(294137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[4, 40, 371, 13, 5, 301],⟨areaIndex (4,5,8),false,(32553/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[299, 331, 12, 376, 398, 397, 395],⟨areaIndex (0,1,7),true,(35689/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[300, 332, 13, 377, 6, 19],⟨areaIndex (2,4,7),false,(246971/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[301, 28, 24, 16, 400, 399, 397],⟨areaIndex (0,1,8),true,(114767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,3,9, false⟩,[348, 364, 32, 375, 349, 11],⟨areaIndex (3,8,9),false,(212331/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[7, 364, 24, 26, 42, 373, 37],⟨areaIndex (3,4,8),true,(113441/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[308, 14, 294, 336, 21, 12, 389],⟨areaIndex (1,2,7),true,(141337/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,3,4, true⟩,[37, 364, 367, 34, 308, 14],⟨areaIndex (3,4,8),false,(338057/1000000)⟩⟩, .regular ⟨.polynomial 42,[373, 26],⟨areaIndex (2,3,4),true,(1413/2000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(1413/2000)⟩, ⟨areaIndex (3,4,8),false,(338057/1000000)⟩, ⟨areaIndex (1,2,7),true,(141337/500000)⟩,
   ⟨areaIndex (3,4,8),true,(113441/500000)⟩, ⟨areaIndex (3,8,9),false,(212331/500000)⟩, ⟨areaIndex (0,1,8),true,(114767/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(246971/500000)⟩, ⟨areaIndex (0,1,7),true,(35689/250000)⟩, ⟨areaIndex (4,5,8),false,(32553/200000)⟩,
   ⟨areaIndex (1,5,8),true,(294137/1000000)⟩, ⟨areaIndex (0,5,8),true,(3307/15625)⟩, ⟨areaIndex (2,5,7),false,(577549/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 45,[2, 389, 384],⟨areaIndex (1,2,3),true,(234337/500000)⟩⟩, .regular ⟨.polynomial 67,[10, 13, 369],⟨areaIndex (1,5,7),true,(272527/500000)⟩⟩,
   .regular ⟨.polynomial 48,[1, 28, 17, 2, 309],⟨areaIndex (1,2,4),true,(467647/1000000)⟩⟩, .regular ⟨.polynomial 75,[18, 24, 395, 29, 26],⟨areaIndex (2,5,9),true,(270177/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[395, 388, 393, 4, 366],⟨areaIndex (3,4,7),true,(207949/1000000)⟩⟩, .regular ⟨.polynomial 8,[5, 380, 359, 315, 312],⟨areaIndex (3,4,9),true,(30097/62500)⟩⟩,
   .regular ⟨.polynomial 49,[20, 22, 359, 316, 6],⟨areaIndex (4,5,9),false,(36979/100000)⟩⟩, .regular ⟨.polynomial 51,[22, 382, 397, 3, 314],⟨areaIndex (1,5,9),true,(595869/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[30, 377, 388, 27, 9],⟨areaIndex (2,8,9),true,(170913/1000000)⟩⟩, .regular ⟨.polynomial 70,[12, 375, 43, 378, 13],⟨areaIndex (4,5,8),true,(96553/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[37, 376, 379, 378, 18],⟨areaIndex (7,8,9),true,(4563/40000)⟩⟩, .regular ⟨.polynomial 56,[350, 391, 379, 11, 385, 37, 17],⟨areaIndex (3,5,8),true,(214121/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(214121/1000000)⟩, ⟨areaIndex (7,8,9),true,(4563/40000)⟩, ⟨areaIndex (4,5,8),true,(96553/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(170913/1000000)⟩, ⟨areaIndex (1,5,9),true,(595869/1000000)⟩, ⟨areaIndex (4,5,9),false,(36979/100000)⟩,
   ⟨areaIndex (3,4,9),true,(30097/62500)⟩, ⟨areaIndex (3,4,7),true,(207949/1000000)⟩, ⟨areaIndex (2,5,9),true,(270177/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(467647/1000000)⟩, ⟨areaIndex (1,5,7),true,(272527/500000)⟩, ⟨areaIndex (1,2,3),true,(234337/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 23,[11, 2, 402, 392, 27, 15, 319],⟨areaIndex (1,4,8),true,(24881/100000)⟩⟩, .regular ⟨.polynomial 60,[418, 382, 410, 44, 18, 7, 376],⟨areaIndex (1,3,8),true,(80197/500000)⟩⟩,
   .regular ⟨.polynomial 69,[13, 32, 404, 35, 29, 8, 321],⟨areaIndex (1,4,9),true,(353959/500000)⟩⟩, .regular ⟨.polynomial 72,[12, 381, 36, 24, 407, 5, 372],⟨areaIndex (2,5,8),true,(44393/250000)⟩⟩,
   .regular ⟨.polynomial 24,[15, 33, 400, 8, 405, 12, 327],⟨areaIndex (1,2,7),true,(56721/200000)⟩⟩, .regular ⟨.polynomial 73,[14, 6, 38, 29, 409, 44, 374],⟨areaIndex (2,7,8),true,(5399/40000)⟩⟩,
   .regular ⟨.polynomial 62,[18, 386, 395, 0, 44, 392, 325],⟨areaIndex (4,7,8),true,(26697/250000)⟩⟩, .regular ⟨.polynomial 64,[19, 385, 404, 388, 329, 366, 23],⟨areaIndex (2,4,5),true,(200131/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[417, 30, 8],⟨areaIndex (0,3,5),true,(518769/1000000)⟩⟩, .regular ⟨.polynomial 28,[4, 410, 405],⟨areaIndex (1,2,3),true,(93921/200000)⟩⟩,
   .regular ⟨.polynomial 74,[383, 379, 43],⟨areaIndex (1,2,4),false,(684237/1000000)⟩⟩, .regular ⟨.polynomial 29,[407, 5, 397],⟨areaIndex (2,3,8),true,(12839/40000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(12839/40000)⟩, ⟨areaIndex (1,2,4),false,(684237/1000000)⟩, ⟨areaIndex (1,2,3),true,(93921/200000)⟩,
   ⟨areaIndex (0,3,5),true,(518769/1000000)⟩, ⟨areaIndex (2,4,5),true,(200131/1000000)⟩, ⟨areaIndex (4,7,8),true,(26697/250000)⟩,
   ⟨areaIndex (2,7,8),true,(5399/40000)⟩, ⟨areaIndex (1,2,7),true,(56721/200000)⟩, ⟨areaIndex (2,5,8),true,(44393/250000)⟩,
   ⟨areaIndex (1,4,9),true,(353959/500000)⟩, ⟨areaIndex (1,3,8),true,(80197/500000)⟩, ⟨areaIndex (1,4,8),true,(24881/100000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 30,[404, 15, 393],⟨areaIndex (2,4,9),true,(356913/1000000)⟩⟩, .regular ⟨.polynomial 31,[9, 7, 393],⟨areaIndex (2,5,7),true,(405547/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[400, 323, 15],⟨areaIndex (3,8,9),true,(150947/500000)⟩⟩, .regular ⟨.polynomial 71,[17, 396, 393],⟨areaIndex (4,5,9),true,(282553/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[396, 394, 17],⟨areaIndex (5,7,9),true,(12003/40000)⟩⟩, .regular ⟨.polynomial 34,[1],⟨areaIndex (3,4,9),false,(73667/125000)⟩⟩,
   .regular ⟨.polynomial 37,[8],⟨areaIndex (1,2,5),true,(93921/200000)⟩⟩, .regular ⟨.polynomial 39,[31],⟨areaIndex (2,4,5),false,(587/2000)⟩⟩,
   .regular ⟨.polynomial 39,[12],⟨areaIndex (2,3,4),false,(799869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[397, 21, 43, 430, 40, 422, 31],⟨areaIndex (1,7,8),true,(158191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[396, 418, 423, 17, 3, 341],⟨areaIndex (2,5,7),false,(72159/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[395, 38, 22, 21, 438, 14, 430],⟨areaIndex (0,5,8),true,(13291/62500)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(13291/62500)⟩, ⟨areaIndex (2,5,7),false,(72159/125000)⟩, ⟨areaIndex (1,7,8),true,(158191/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(799869/1000000)⟩, ⟨areaIndex (2,4,5),false,(587/2000)⟩, ⟨areaIndex (1,2,5),true,(93921/200000)⟩,
   ⟨areaIndex (3,4,9),false,(73667/125000)⟩, ⟨areaIndex (5,7,9),true,(12003/40000)⟩, ⟨areaIndex (4,5,9),true,(282553/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(150947/500000)⟩, ⟨areaIndex (2,5,7),true,(405547/1000000)⟩, ⟨areaIndex (2,4,9),true,(356913/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[3, 39, 416, 12, 5, 426, 424],⟨areaIndex (1,5,8),true,(73729/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[4, 40, 417, 13, 5, 347],⟨areaIndex (4,5,8),false,(81141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[345, 377, 12, 422, 444, 443, 441],⟨areaIndex (0,1,7),true,(143007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[346, 378, 13, 423, 6, 19],⟨areaIndex (2,4,7),false,(246923/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[347, 28, 24, 16, 446, 445, 443],⟨areaIndex (0,1,8),true,(7181/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,3,9, false⟩,[394, 410, 32, 421, 395, 11],⟨areaIndex (3,8,9),false,(424547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[7, 410, 24, 26, 42, 419, 37],⟨areaIndex (3,4,8),true,(45439/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[354, 14, 340, 382, 21, 12, 435],⟨areaIndex (1,2,7),true,(283937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,3,4, true⟩,[37, 410, 413, 34, 354, 14],⟨areaIndex (3,4,8),false,(67529/200000)⟩⟩, .regular ⟨.polynomial 42,[419, 26],⟨areaIndex (2,3,4),true,(353319/500000)⟩⟩,
   .regular ⟨.polynomial 43,[443, 10, 34],⟨areaIndex (0,3,5),true,(519777/1000000)⟩⟩, .regular ⟨.polynomial 45,[3, 436, 431],⟨areaIndex (1,2,3),true,(469937/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(469937/1000000)⟩, ⟨areaIndex (0,3,5),true,(519777/1000000)⟩, ⟨areaIndex (2,3,4),true,(353319/500000)⟩,
   ⟨areaIndex (3,4,8),false,(67529/200000)⟩, ⟨areaIndex (1,2,7),true,(283937/1000000)⟩, ⟨areaIndex (3,4,8),true,(45439/200000)⟩,
   ⟨areaIndex (3,8,9),false,(424547/1000000)⟩, ⟨areaIndex (0,1,8),true,(7181/62500)⟩, ⟨areaIndex (2,4,7),false,(246923/500000)⟩,
   ⟨areaIndex (0,1,7),true,(143007/1000000)⟩, ⟨areaIndex (4,5,8),false,(81141/500000)⟩, ⟨areaIndex (1,5,8),true,(73729/250000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 67,[11, 14, 416],⟨areaIndex (1,5,7),true,(546107/1000000)⟩⟩, .regular ⟨.polynomial 48,[1, 29, 18, 3, 356],⟨areaIndex (1,2,4),true,(234779/500000)⟩⟩,
   .regular ⟨.polynomial 75,[19, 25, 442, 30, 27],⟨areaIndex (2,5,9),true,(272157/1000000)⟩⟩, .regular ⟨.polynomial 6,[442, 435, 440, 5, 413],⟨areaIndex (3,4,7),true,(207969/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[6, 427, 406, 362, 359],⟨areaIndex (3,4,9),true,(240829/500000)⟩⟩, .regular ⟨.polynomial 49,[21, 23, 406, 363, 7],⟨areaIndex (4,5,9),false,(369473/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[457, 439, 7, 23, 413],⟨areaIndex (0,2,5),true,(8533/25000)⟩⟩, .regular ⟨.polynomial 51,[24, 430, 445, 4, 362],⟨areaIndex (1,5,9),true,(599081/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[32, 425, 436, 29, 11],⟨areaIndex (2,8,9),true,(171561/1000000)⟩⟩, .regular ⟨.polynomial 70,[14, 423, 45, 426, 15],⟨areaIndex (4,5,8),true,(96673/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[39, 424, 427, 426, 20],⟨areaIndex (7,8,9),true,(114493/1000000)⟩⟩, .regular ⟨.polynomial 56,[398, 439, 427, 13, 433, 39, 19],⟨areaIndex (3,5,8),true,(214213/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(214213/1000000)⟩, ⟨areaIndex (7,8,9),true,(114493/1000000)⟩, ⟨areaIndex (4,5,8),true,(96673/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(171561/1000000)⟩, ⟨areaIndex (1,5,9),true,(599081/1000000)⟩, ⟨areaIndex (0,2,5),true,(8533/25000)⟩,
   ⟨areaIndex (4,5,9),false,(369473/1000000)⟩, ⟨areaIndex (3,4,9),true,(240829/500000)⟩, ⟨areaIndex (3,4,7),true,(207969/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(272157/1000000)⟩, ⟨areaIndex (1,2,4),true,(234779/500000)⟩, ⟨areaIndex (1,5,7),true,(546107/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 76,[460, 2, 13, 440, 5, 17, 367],⟨areaIndex (0,4,8),true,(98157/500000)⟩⟩, .regular ⟨.polynomial 23,[13, 3, 451, 441, 30, 18, 368],⟨areaIndex (1,4,8),true,(249649/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[467, 431, 459, 47, 21, 9, 425],⟨areaIndex (1,3,8),true,(160793/1000000)⟩⟩, .regular ⟨.polynomial 72,[13, 429, 38, 26, 455, 5, 420],⟨areaIndex (2,5,8),true,(44593/250000)⟩⟩,
   .regular ⟨.polynomial 24,[16, 35, 448, 8, 453, 13, 375],⟨areaIndex (1,2,7),true,(142537/500000)⟩⟩, .regular ⟨.polynomial 73,[15, 6, 40, 31, 457, 46, 422],⟨areaIndex (2,7,8),true,(27143/200000)⟩⟩,
   .regular ⟨.polynomial 62,[20, 434, 443, 0, 46, 440, 373],⟨areaIndex (4,7,8),true,(106891/1000000)⟩⟩, .regular ⟨.polynomial 64,[21, 433, 452, 436, 377, 414, 25],⟨areaIndex (2,4,5),true,(25027/125000)⟩⟩,
   .regular ⟨.polynomial 27,[465, 32, 8],⟨areaIndex (0,3,5),true,(519869/1000000)⟩⟩, .regular ⟨.polynomial 28,[4, 458, 453],⟨areaIndex (1,2,3),true,(235537/500000)⟩⟩,
   .regular ⟨.polynomial 74,[431, 427, 45],⟨areaIndex (1,2,4),false,(136683/200000)⟩⟩, .regular ⟨.polynomial 29,[455, 5, 445],⟨areaIndex (2,3,8),true,(64343/200000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(64343/200000)⟩, ⟨areaIndex (1,2,4),false,(136683/200000)⟩, ⟨areaIndex (1,2,3),true,(235537/500000)⟩,
   ⟨areaIndex (0,3,5),true,(519869/1000000)⟩, ⟨areaIndex (2,4,5),true,(25027/125000)⟩, ⟨areaIndex (4,7,8),true,(106891/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(27143/200000)⟩, ⟨areaIndex (1,2,7),true,(142537/500000)⟩, ⟨areaIndex (2,5,8),true,(44593/250000)⟩,
   ⟨areaIndex (1,3,8),true,(160793/1000000)⟩, ⟨areaIndex (1,4,8),true,(249649/1000000)⟩, ⟨areaIndex (0,4,8),true,(98157/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 30,[452, 15, 441],⟨areaIndex (2,4,9),true,(357561/1000000)⟩⟩, .regular ⟨.polynomial 31,[9, 7, 441],⟨areaIndex (2,5,7),true,(407087/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[448, 371, 15],⟨areaIndex (3,8,9),true,(37789/125000)⟩⟩, .regular ⟨.polynomial 71,[17, 444, 441],⟨areaIndex (4,5,9),true,(282673/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[444, 442, 17],⟨areaIndex (5,7,9),true,(300493/1000000)⟩⟩, .regular ⟨.polynomial 34,[1],⟨areaIndex (3,4,9),false,(18413/31250)⟩⟩,
   .regular ⟨.polynomial 37,[8],⟨areaIndex (1,2,5),true,(235537/500000)⟩⟩, .regular ⟨.polynomial 39,[33],⟨areaIndex (2,4,5),false,(146681/500000)⟩⟩,
   .regular ⟨.polynomial 39,[12],⟨areaIndex (2,3,4),false,(99973/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[445, 21, 45, 478, 42, 470, 32],⟨areaIndex (1,7,8),true,(9899/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[444, 466, 471, 17, 3, 389],⟨areaIndex (2,5,7),false,(28853/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[443, 40, 21, 20, 486, 14, 478],⟨areaIndex (0,5,8),true,(21337/100000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(21337/100000)⟩, ⟨areaIndex (2,5,7),false,(28853/50000)⟩, ⟨areaIndex (1,7,8),true,(9899/62500)⟩,
   ⟨areaIndex (2,3,4),false,(99973/125000)⟩, ⟨areaIndex (2,4,5),false,(146681/500000)⟩, ⟨areaIndex (1,2,5),true,(235537/500000)⟩,
   ⟨areaIndex (3,4,9),false,(18413/31250)⟩, ⟨areaIndex (5,7,9),true,(300493/1000000)⟩, ⟨areaIndex (4,5,9),true,(282673/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(37789/125000)⟩, ⟨areaIndex (2,5,7),true,(407087/1000000)⟩, ⟨areaIndex (2,4,9),true,(357561/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[3, 41, 464, 12, 4, 394],⟨areaIndex (4,5,8),false,(16193/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[392, 424, 11, 469, 4, 17],⟨areaIndex (2,4,7),false,(493783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[393, 26, 22, 14, 492, 491, 489],⟨areaIndex (0,1,8),true,(57497/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,3,9, false⟩,[440, 456, 30, 467, 441, 9],⟨areaIndex (3,8,9),false,(53059/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[5, 456, 22, 24, 42, 465, 36],⟨areaIndex (3,4,8),true,(28429/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,3,4, true⟩,[35, 455, 458, 31, 399, 11],⟨areaIndex (3,4,8),false,(33737/100000)⟩⟩,
   .regular ⟨.polynomial 42,[464, 23],⟨areaIndex (2,3,4),true,(706741/1000000)⟩⟩, .regular ⟨.polynomial 77,[488, 30, 2],⟨areaIndex (0,3,4),true,(258373/500000)⟩⟩,
   .regular ⟨.polynomial 43,[489, 8, 32],⟨areaIndex (0,3,5),true,(520583/1000000)⟩⟩, .regular ⟨.polynomial 48,[23, 25, 14, 2, 400],⟨areaIndex (1,2,4),true,(471051/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[15, 21, 486, 26, 23],⟨areaIndex (2,5,9),true,(27371/100000)⟩⟩, .regular ⟨.polynomial 49,[15, 17, 448, 405, 4],⟨areaIndex (4,5,9),false,(184627/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(184627/500000)⟩, ⟨areaIndex (2,5,9),true,(27371/100000)⟩, ⟨areaIndex (1,2,4),true,(471051/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(520583/1000000)⟩, ⟨areaIndex (0,3,4),true,(258373/500000)⟩, ⟨areaIndex (2,3,4),true,(706741/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(33737/100000)⟩, ⟨areaIndex (3,4,8),true,(28429/125000)⟩, ⟨areaIndex (3,8,9),false,(53059/125000)⟩,
   ⟨areaIndex (0,1,8),true,(57497/500000)⟩, ⟨areaIndex (2,4,7),false,(493783/1000000)⟩, ⟨areaIndex (4,5,8),false,(16193/100000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 50,[499, 481, 3, 17, 455],⟨areaIndex (0,2,5),true,(171273/500000)⟩⟩, .regular ⟨.polynomial 51,[18, 472, 487, 2, 404],⟨areaIndex (1,5,9),true,(601573/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[26, 467, 478, 23, 8],⟨areaIndex (2,8,9),true,(8601/50000)⟩⟩, .regular ⟨.polynomial 70,[10, 465, 39, 468, 11],⟨areaIndex (4,5,8),true,(48381/500000)⟩⟩,
   .regular ⟨.polynomial 68,[33, 466, 469, 468, 15],⟨areaIndex (7,8,9),true,(114801/1000000)⟩⟩, .regular ⟨.polynomial 78,[31, 496, 486, 505, 22, 9, 460],⟨areaIndex (0,2,4),true,(406133/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[441, 482, 470, 11, 476, 34, 16],⟨areaIndex (3,5,8),true,(53569/250000)⟩⟩, .regular ⟨.polynomial 76,[503, 3, 10, 483, 6, 14, 410],⟨areaIndex (0,4,8),true,(98423/500000)⟩⟩,
   .regular ⟨.polynomial 24,[34, 27, 488, 6, 493, 9, 415],⟨areaIndex (1,2,7),true,(35781/125000)⟩⟩, .regular ⟨.polynomial 73,[11, 4, 32, 23, 497, 38, 462],⟨areaIndex (2,7,8),true,(34069/250000)⟩⟩,
   .regular ⟨.polynomial 26,[36, 29, 496, 484, 27, 403, 413],⟨areaIndex (1,7,9),true,(71811/250000)⟩⟩, .regular ⟨.polynomial 63,[5, 473, 502, 8, 10, 476, 27],⟨areaIndex (0,8,9),true,(145937/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(145937/500000)⟩, ⟨areaIndex (1,7,9),true,(71811/250000)⟩, ⟨areaIndex (2,7,8),true,(34069/250000)⟩,
   ⟨areaIndex (1,2,7),true,(35781/125000)⟩, ⟨areaIndex (0,4,8),true,(98423/500000)⟩, ⟨areaIndex (3,5,8),true,(53569/250000)⟩,
   ⟨areaIndex (0,2,4),true,(406133/1000000)⟩, ⟨areaIndex (7,8,9),true,(114801/1000000)⟩, ⟨areaIndex (4,5,8),true,(48381/500000)⟩,
   ⟨areaIndex (2,8,9),true,(8601/50000)⟩, ⟨areaIndex (1,5,9),true,(601573/1000000)⟩, ⟨areaIndex (0,2,5),true,(171273/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 79,[505, 4, 19],⟨areaIndex (0,3,4),true,(258639/500000)⟩⟩, .regular ⟨.polynomial 27,[506, 25, 6],⟨areaIndex (0,3,5),true,(260323/500000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 499, 494],⟨areaIndex (1,2,3),true,(59031/125000)⟩⟩, .regular ⟨.polynomial 29,[495, 5, 485],⟨areaIndex (2,3,8),true,(80569/250000)⟩⟩,
   .regular ⟨.polynomial 30,[492, 13, 481],⟨areaIndex (2,4,9),true,(17901/50000)⟩⟩, .regular ⟨.polynomial 32,[487, 410, 12],⟨areaIndex (3,8,9),true,(15131/50000)⟩⟩,
   .regular ⟨.polynomial 71,[14, 483, 480],⟨areaIndex (4,5,9),true,(141381/500000)⟩⟩, .regular ⟨.polynomial 33,[483, 481, 14],⟨areaIndex (5,7,9),true,(300801/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[7],⟨areaIndex (0,1,3),false,(241361/500000)⟩⟩, .regular ⟨.polynomial 34,[2],⟨areaIndex (3,4,9),false,(589127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[476, 415, 11, 507, 31, 515, 10],⟨areaIndex (0,7,8),true,(24569/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,3,4, true⟩,[23, 485, 488, 19, 429, 1],⟨areaIndex (3,4,8),false,(42147/125000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(42147/125000)⟩, ⟨areaIndex (0,7,8),true,(24569/200000)⟩, ⟨areaIndex (3,4,9),false,(589127/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(241361/500000)⟩, ⟨areaIndex (5,7,9),true,(300801/1000000)⟩, ⟨areaIndex (4,5,9),true,(141381/500000)⟩,
   ⟨areaIndex (3,8,9),true,(15131/50000)⟩, ⟨areaIndex (2,4,9),true,(17901/50000)⟩, ⟨areaIndex (2,3,8),true,(80569/250000)⟩,
   ⟨areaIndex (1,2,3),true,(59031/125000)⟩, ⟨areaIndex (0,3,5),true,(260323/500000)⟩, ⟨areaIndex (0,3,4),true,(258639/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),false,(241361/500000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(260323/500000)⟩, ⟨areaIndex (0,3,5),false,(808313/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(24569/200000)⟩, ⟨areaIndex (1,2,3),true,(59031/125000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(706741/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(80569/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(17901/50000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),false,(42147/125000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,8,9),true,(15131/50000)⟩,
   ⟨areaIndex (4,5,9),true,(141381/500000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(300801/1000000)⟩]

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
  have hsub : exported.all (state38.contains) = true := by decide +kernel
  intro e he
  exact hb39 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmmmmStage1
