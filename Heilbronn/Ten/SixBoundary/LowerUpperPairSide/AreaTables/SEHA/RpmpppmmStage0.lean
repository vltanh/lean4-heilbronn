module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rpmpppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmpppmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((130519/1000000),(153/500)), ((167709/1000000),(576309/1000000)), ((174371/250000),(88023/100000)), ((1754/3125),(907/1000)), ((174371/250000),(88023/100000)), ((824519/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((87077/200000),(717339/1000000)), ((53967/125000),(192501/250000)), ((147811/1000000),(251263/500000)), ((474021/1000000),(822963/1000000)), ((843553/1000000),(1)), ((65261/500000),(132659/250000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) true, Bracket.fact (2,4,7) true, Bracket.fact (1,4,7) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (0,3,8) true, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(112961205547/250000000000)⟩, ⟨areaIndex (4,5,9),false,(78635797931/100000000000)⟩, ⟨areaIndex (3,5,9),false,(791027571/1000000000)⟩,
   ⟨areaIndex (2,5,9),false,(42039132489/62500000000)⟩, ⟨areaIndex (2,5,7),false,(34807529371/62500000000)⟩, ⟨areaIndex (2,4,5),false,(88023/100000)⟩,
   ⟨areaIndex (2,3,9),false,(29362127331/125000000000)⟩, ⟨areaIndex (2,3,5),false,(233783497/250000000)⟩, ⟨areaIndex (1,4,5),false,(88023/100000)⟩,
   ⟨areaIndex (1,3,5),false,(984403063/1000000000)⟩, ⟨areaIndex (0,5,7),false,(623712631059/1000000000000)⟩, ⟨areaIndex (0,4,9),false,(217369726887/250000000000)⟩,
   ⟨areaIndex (0,4,5),false,(76534326063/100000000000)⟩, ⟨areaIndex (0,3,9),false,(388239/500000)⟩, ⟨areaIndex (0,3,8),false,(628772785829/1000000000000)⟩,
   ⟨areaIndex (0,3,5),false,(869481/1000000)⟩, ⟨areaIndex (0,2,9),false,(12593283657/25000000000)⟩, ⟨areaIndex (0,2,5),false,(76534326063/100000000000)⟩,
   ⟨areaIndex (0,2,4),false,(88023/100000)⟩, ⟨areaIndex (0,2,3),false,(83501823/100000000)⟩, ⟨areaIndex (0,1,4),false,(334654413/500000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(22885027089/200000000000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(174371/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(11977/100000)⟩, ⟨areaIndex (1,5,9),true,(147784379467/500000000000)⟩,
   ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(148034653/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(4847/40000)⟩, ⟨areaIndex (0,5,9),true,(437398258007/1000000000000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(90414676549/250000000000)⟩,
   ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(5183310903/50000000000)⟩, ⟨areaIndex (0,2,5),true,(90414676549/250000000000)⟩,
   ⟨areaIndex (0,2,4),true,(174371/250000)⟩, ⟨areaIndex (0,2,3),true,(107741976331/250000000000)⟩, ⟨areaIndex (0,1,9),true,(55050098567/500000000000)⟩,
   ⟨areaIndex (0,1,7),true,(26835704167/250000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (112961205547/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (78635797931/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (791027571/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (42039132489/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (34807529371/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (88023/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (29362127331/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (233783497/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (88023/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (984403063/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (623712631059/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (217369726887/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (76534326063/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (388239/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,8) true false
      [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10])] (628772785829/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (869481/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (12593283657/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (76534326063/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (88023/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (83501823/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (334654413/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (22885027089/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (174371/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (11977/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (147784379467/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (148034653/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (4847/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false true
      [((-1),[5, 12]), ((1),[0, 12])] (437398258007/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,5) true true
      [((-1),[4, 5]), ((1),[0, 4])] (90414676549/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (5183310903/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (90414676549/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (174371/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (107741976331/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (55050098567/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (26835704167/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,4,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,5,9) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (3,5,9) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (4,5,9) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .fan (5,7,9) 8

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,0,3,5,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨3,0,5,7,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨3,0,5,7,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨3,5,7,8,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨4,0,1,2,7⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨4,0,1,5,7⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨5,0,2,7,8⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨5,0,3,7,9⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨5,1,4,7,8⟩

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨5,1,4,7,9⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨5,1,4,8,9⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨7,1,3,5,8⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨7,3,5,8,9⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨9,0,2,3,5⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 0 4 2 3 5 9

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 0 4 2 5 7 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 0 4 5 7 8 9

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 1 4 2 3 5 9

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 1 4 3 5 7 9

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 3 5 2 4 7 9

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 3 8 4 5 7 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 4 7 1 3 5 9

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 4 9 3 5 7 8

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 5 8 0 2 4 9

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 5 9 0 1 4 7

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 5 9 1 3 4 7

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 5 9 2 3 4 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 7 8 3 4 5 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (0,3,5,7)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,4,5,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (1,3,5,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (1,5,7,8)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (2,3,7,8)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (2,5,7,8)

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (3,7,8,9)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (5,7,8,9)

def clause58 : Clause := [(relation58.index facts true).getD []]

def terms59 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms60 : SignedPoly := [((434739/500000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause60 : Clause := [(terms60.index facts).getD []]

theorem clause60_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause60).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms60 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms60,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms61 : SignedPoly := [((434739/500000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms62 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms63 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms64 : SignedPoly := [((1),[(0,2,9),(0,2,8)]), ((-1156/625),[(0,2,9)]), ((-1156/625),[(2,8,9)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 9)
        (c := 3) (d := 8) (e := 0) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 8) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 8) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms65 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause65 : Clause := [(terms65.index facts).getD []]

theorem clause65_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause65).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms65 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms65,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms66 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause66 : Clause := [(terms66.index facts).getD []]

theorem clause66_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause66).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms66 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms66,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms67 : SignedPoly := [((-10137/20000),[]), ((1),[(4,5,9)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause67 : Clause := [(terms67.index facts).getD []]

theorem clause67_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause67).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms67 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms67,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation68 : Relation := .fan (2,3,5) 7

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨4,1,2,5,9⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨4,1,5,7,9⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 1 9 0 2 3 5

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (4,5,7,9)

def clause75 : Clause := [(relation75.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   clause59_holds S hbox hs,
   clause60_holds S hbox hs,
   clause61_holds S hbox hs,
   clause62_holds S hs,
   clause63_holds S hs,
   clause64_holds S hs,
   clause65_holds S hs,
   clause66_holds S hs,
   clause67_holds S hs,
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[66, 55, 46],⟨areaIndex (0,1,4),true,(146671/500000)⟩⟩, .regular ⟨.polynomial 1,[9, 47, 27],⟨areaIndex (1,5,7),false,(134561/200000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 30, 24],⟨areaIndex (3,5,7),false,(104757/250000)⟩⟩, .regular ⟨.polynomial 3,[5, 30, 24],⟨areaIndex (3,5,8),false,(104757/250000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 35, 25],⟨areaIndex (3,8,9),false,(151257/250000)⟩⟩, .regular ⟨.polynomial 4,[6, 30, 26],⟨areaIndex (4,8,9),false,(300179/500000)⟩⟩,
   .regular ⟨.polynomial 5,[6, 29, 27],⟨areaIndex (7,8,9),false,(53169/200000)⟩⟩, .regular ⟨.polynomial 6,[56, 52, 55, 53, 15],⟨areaIndex (1,3,7),true,(24049/200000)⟩⟩,
   .regular ⟨.polynomial 7,[75, 48, 70, 59, 26],⟨areaIndex (1,2,5),true,(123479/1000000)⟩⟩, .regular ⟨.polynomial 8,[76, 48, 72, 59, 25],⟨areaIndex (1,2,4),true,(7297/50000)⟩⟩,
   .regular ⟨.polynomial 9,[72, 51, 71, 52, 29],⟨areaIndex (2,5,9),true,(63219/500000)⟩⟩, .regular ⟨.polynomial 10,[2, 52, 61, 53, 14],⟨areaIndex (1,2,3),true,(113027/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(113027/1000000)⟩, ⟨areaIndex (2,5,9),true,(63219/500000)⟩, ⟨areaIndex (1,2,4),true,(7297/50000)⟩,
   ⟨areaIndex (1,2,5),true,(123479/1000000)⟩, ⟨areaIndex (1,3,7),true,(24049/200000)⟩, ⟨areaIndex (7,8,9),false,(53169/200000)⟩,
   ⟨areaIndex (4,8,9),false,(300179/500000)⟩, ⟨areaIndex (3,8,9),false,(151257/250000)⟩, ⟨areaIndex (3,5,8),false,(104757/250000)⟩,
   ⟨areaIndex (3,5,7),false,(104757/250000)⟩, ⟨areaIndex (1,5,7),false,(134561/200000)⟩, ⟨areaIndex (0,1,4),true,(146671/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[76, 42, 71, 53, 19],⟨areaIndex (0,3,9),true,(388857/1000000)⟩⟩, .regular ⟨.polynomial 12,[72, 42, 71, 44, 27],⟨areaIndex (3,5,7),true,(58201/500000)⟩⟩,
   .regular ⟨.polynomial 13,[72, 44, 1, 0, 29],⟨areaIndex (3,7,9),true,(7893/62500)⟩⟩, .regular ⟨.polynomial 14,[3, 45, 63, 56, 22],⟨areaIndex (1,3,9),true,(1529/10000)⟩⟩,
   .regular ⟨.polynomial 15,[47, 1, 46, 45, 11],⟨areaIndex (3,5,7),true,(15761/125000)⟩⟩, .regular ⟨.polynomial 16,[80, 63, 72, 7, 37],⟨areaIndex (2,4,7),true,(117193/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[74, 64, 73, 65, 38],⟨areaIndex (4,5,7),true,(146683/1000000)⟩⟩, .regular ⟨.polynomial 18,[81, 42, 72, 56, 23],⟨areaIndex (0,5,8),true,(106983/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[79, 43, 0, 3, 30],⟨areaIndex (3,5,8),true,(125107/1000000)⟩⟩, .regular ⟨.polynomial 20,[80, 43, 73, 4, 23],⟨areaIndex (0,5,7),true,(157249/500000)⟩⟩,
   .regular ⟨.polynomial 21,[0, 43, 74, 45, 22],⟨areaIndex (0,5,8),true,(154757/1000000)⟩⟩, .regular ⟨.polynomial 22,[71, 44, 67, 2, 25],⟨areaIndex (1,5,8),true,(128339/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(128339/1000000)⟩, ⟨areaIndex (0,5,8),true,(154757/1000000)⟩, ⟨areaIndex (0,5,7),true,(157249/500000)⟩,
   ⟨areaIndex (3,5,8),true,(125107/1000000)⟩, ⟨areaIndex (0,5,8),true,(106983/1000000)⟩, ⟨areaIndex (4,5,7),true,(146683/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(117193/1000000)⟩, ⟨areaIndex (3,5,7),true,(15761/125000)⟩, ⟨areaIndex (1,3,9),true,(1529/10000)⟩,
   ⟨areaIndex (3,7,9),true,(7893/62500)⟩, ⟨areaIndex (3,5,7),true,(58201/500000)⟩, ⟨areaIndex (0,3,9),true,(388857/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[71, 47, 0, 5, 22],⟨areaIndex (4,5,8),true,(123909/1000000)⟩⟩, .regular ⟨.polynomial 24,[72, 47, 69, 6, 26],⟨areaIndex (1,5,7),true,(60273/200000)⟩⟩,
   .regular ⟨.polynomial 25,[73, 47, 70, 1, 27],⟨areaIndex (1,5,8),true,(2573/20000)⟩⟩, .regular ⟨.polynomial 26,[69, 50, 64, 10, 31],⟨areaIndex (3,5,8),true,(68473/500000)⟩⟩,
   .regular ⟨.polynomial 27,[70, 49, 17, 0, 30],⟨areaIndex (2,5,8),true,(51741/500000)⟩⟩, .regular ⟨.polynomial 28,[69, 52, 0, 10, 33],⟨areaIndex (4,5,8),true,(143727/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[70, 51, 19, 0, 31],⟨areaIndex (2,5,8),true,(52799/500000)⟩⟩, .regular ⟨.polynomial 30,[14, 52, 61, 54, 31],⟨areaIndex (3,5,8),true,(21099/125000)⟩⟩,
   .regular ⟨.polynomial 31,[13, 53, 56, 55, 32],⟨areaIndex (4,5,8),true,(173031/1000000)⟩⟩, .regular ⟨.polynomial 32,[25, 56, 7, 62, 30],⟨areaIndex (1,7,8),true,(93573/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[63, 56, 19, 57, 27],⟨areaIndex (3,5,7),true,(141781/1000000)⟩⟩, .regular ⟨.polynomial 34,[92, 58, 12, 64, 31],⟨areaIndex (0,7,8),true,(24067/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(24067/250000)⟩, ⟨areaIndex (3,5,7),true,(141781/1000000)⟩, ⟨areaIndex (1,7,8),true,(93573/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(173031/1000000)⟩, ⟨areaIndex (3,5,8),true,(21099/125000)⟩, ⟨areaIndex (2,5,8),true,(52799/500000)⟩,
   ⟨areaIndex (4,5,8),true,(143727/1000000)⟩, ⟨areaIndex (2,5,8),true,(51741/500000)⟩, ⟨areaIndex (3,5,8),true,(68473/500000)⟩,
   ⟨areaIndex (1,5,8),true,(2573/20000)⟩, ⟨areaIndex (1,5,7),true,(60273/200000)⟩, ⟨areaIndex (4,5,8),true,(123909/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[97, 66, 88, 77, 49],⟨areaIndex (2,5,9),true,(72521/500000)⟩⟩, .regular ⟨.polynomial 36,[78, 61, 0, 69, 39],⟨areaIndex (2,4,9),true,(24661/250000)⟩⟩,
   .regular ⟨.polynomial 37,[68, 101, 1, 98, 79, 94, 45],⟨areaIndex (0,4,9),true,(596871/1000000)⟩⟩, .regular ⟨.polynomial 38,[77, 93, 62, 102, 8, 94, 51],⟨areaIndex (2,7,8),true,(4109/31250)⟩⟩,
   .regular ⟨.polynomial 39,[63, 1, 61, 95, 62, 94, 52],⟨areaIndex (7,8,9),true,(117731/1000000)⟩⟩, .regular ⟨.polynomial 40,[71, 31, 4, 90, 82, 88, 48],⟨areaIndex (1,4,9),true,(200287/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[7, 0, 64, 91, 72, 88, 50],⟨areaIndex (3,7,9),true,(76253/500000)⟩⟩, .regular ⟨.polynomial 42,[25, 73, 79, 78, 5, 8, 50],⟨areaIndex (4,7,9),true,(55589/500000)⟩⟩,
   .regular ⟨.polynomial 43,[66, 77, 0, 12, 68, 73, 39],⟨areaIndex (4,5,7),true,(90289/500000)⟩⟩, .regular ⟨.polynomial 44,[75, 91, 89, 79, 29, 0, 54],⟨areaIndex (4,7,9),true,(24307/200000)⟩⟩,
   .regular ⟨.polynomial 45,[69, 78, 75, 70, 14, 0, 40],⟨areaIndex (3,5,7),true,(78041/500000)⟩⟩, .regular ⟨.polynomial 46,[110, 68, 9, 24, 108, 14, 58],⟨areaIndex (2,5,8),true,(11279/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(11279/100000)⟩, ⟨areaIndex (3,5,7),true,(78041/500000)⟩, ⟨areaIndex (4,7,9),true,(24307/200000)⟩,
   ⟨areaIndex (4,5,7),true,(90289/500000)⟩, ⟨areaIndex (4,7,9),true,(55589/500000)⟩, ⟨areaIndex (3,7,9),true,(76253/500000)⟩,
   ⟨areaIndex (1,4,9),true,(200287/1000000)⟩, ⟨areaIndex (7,8,9),true,(117731/1000000)⟩, ⟨areaIndex (2,7,8),true,(4109/31250)⟩,
   ⟨areaIndex (0,4,9),true,(596871/1000000)⟩, ⟨areaIndex (2,4,9),true,(24661/250000)⟩, ⟨areaIndex (2,5,9),true,(72521/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 47,[47, 70, 94, 100, 103, 92, 49],⟨areaIndex (0,1,7),true,(190763/1000000)⟩⟩, .regular ⟨.polynomial 48,[98, 71, 83, 93, 95, 79, 50],⟨areaIndex (1,3,7),true,(33911/200000)⟩⟩,
   .regular ⟨.polynomial 49,[93, 72, 84, 13, 32, 80, 51],⟨areaIndex (2,3,7),true,(40769/250000)⟩⟩, .regular ⟨.polynomial 50,[86, 10, 75, 80, 83, 74, 53],⟨areaIndex (4,7,8),true,(106367/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[67, 110, 5],⟨areaIndex (0,5,7),false,(620399/1000000)⟩⟩, .regular ⟨.polynomial 52,[107, 30, 20],⟨areaIndex (0,4,5),true,(105197/250000)⟩⟩,
   .regular ⟨.polynomial 53,[63, 27, 22],⟨areaIndex (1,3,8),false,(343481/500000)⟩⟩, .regular ⟨.polynomial 54,[28, 21, 78],⟨areaIndex (1,5,7),true,(315223/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[5, 16, 85],⟨areaIndex (2,3,8),true,(96891/250000)⟩⟩, .regular ⟨.polynomial 56,[9, 17, 80],⟨areaIndex (2,5,7),true,(168639/500000)⟩⟩,
   .regular ⟨.polynomial 57,[87, 15, 17],⟨areaIndex (3,8,9),true,(363237/1000000)⟩⟩, .regular ⟨.polynomial 58,[82, 80, 18],⟨areaIndex (5,7,9),true,(303731/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(303731/1000000)⟩, ⟨areaIndex (3,8,9),true,(363237/1000000)⟩, ⟨areaIndex (2,5,7),true,(168639/500000)⟩,
   ⟨areaIndex (2,3,8),true,(96891/250000)⟩, ⟨areaIndex (1,5,7),true,(315223/1000000)⟩, ⟨areaIndex (1,3,8),false,(343481/500000)⟩,
   ⟨areaIndex (0,4,5),true,(105197/250000)⟩, ⟨areaIndex (0,5,7),false,(620399/1000000)⟩, ⟨areaIndex (4,7,8),true,(106367/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(40769/250000)⟩, ⟨areaIndex (1,3,7),true,(33911/200000)⟩, ⟨areaIndex (0,1,7),true,(190763/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 59,[84],⟨areaIndex (2,5,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 60,[93],⟨areaIndex (4,5,9),false,(388239/500000)⟩⟩,
   .regular ⟨.polynomial 61,[97],⟨areaIndex (3,5,9),false,(388239/500000)⟩⟩, .regular ⟨.polynomial 62,[9],⟨areaIndex (0,2,5),true,(105197/250000)⟩⟩,
   .regular ⟨.polynomial 63,[99],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,0,2, true⟩,[85, 111, 120, 16, 132, 83],⟨areaIndex (0,2,7),false,(311347/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[13, 89, 30, 43, 126, 101, 100],⟨areaIndex (3,4,8),true,(60441/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[12, 96, 33, 17, 114, 102, 34],⟨areaIndex (4,5,7),true,(38823/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[76, 0, 12, 114, 76],⟨areaIndex (1,5,7),false,(118623/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[77, 1, 13, 115, 57, 112, 111],⟨areaIndex (2,3,7),true,(22103/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,0,2, true⟩,[1, 93, 36, 43, 137, 87, 4],⟨areaIndex (0,2,8),false,(119963/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[6, 39, 23, 14, 6],⟨areaIndex (2,3,8),false,(312709/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(312709/500000)⟩, ⟨areaIndex (0,2,8),false,(119963/200000)⟩, ⟨areaIndex (2,3,7),true,(22103/125000)⟩,
   ⟨areaIndex (1,5,7),false,(118623/200000)⟩, ⟨areaIndex (4,5,7),true,(38823/200000)⟩, ⟨areaIndex (3,4,8),true,(60441/500000)⟩,
   ⟨areaIndex (0,2,7),false,(311347/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(105197/250000)⟩,
   ⟨areaIndex (3,5,9),false,(388239/500000)⟩, ⟨areaIndex (4,5,9),false,(388239/500000)⟩, ⟨areaIndex (2,5,9),false,(153/500)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[0, 101, 32, 2, 112, 107, 39],⟨areaIndex (4,5,7),true,(102757/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[78, 0, 15, 55, 114, 105, 103],⟨areaIndex (3,7,9),true,(21627/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[11, 14, 0, 27, 11],⟨areaIndex (3,5,7),false,(299731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,9, true⟩,[12, 96, 16, 43, 81, 14],⟨areaIndex (2,8,9),false,(115483/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[13, 97, 17, 44, 13],⟨areaIndex (3,8,9),false,(257343/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,9, true⟩,[0, 36, 3, 106, 83, 1],⟨areaIndex (2,7,9),false,(47783/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[1, 37, 4, 107, 46, 108],⟨areaIndex (3,5,7),true,(182141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[2, 38, 5, 108, 114, 46, 103],⟨areaIndex (4,5,7),true,(228499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,5,9, true⟩,[18, 20, 34, 0, 18],⟨areaIndex (5,7,9),false,(106611/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,2,9, true⟩,[0, 40, 102, 104, 20, 3],⟨areaIndex (2,8,9),false,(214217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[1, 41, 103, 105, 3, 112],⟨areaIndex (3,5,8),true,(191071/1000000)⟩⟩, .support 64 ⟨areaIndex (0,2,9), areaIndex (0,2,8), areaIndex (2,8,9), (1156/625)⟩ [1, 12] ⟨areaIndex (0,2,9),false,(79257/250000)⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,9),false,(79257/250000)⟩, ⟨areaIndex (3,5,8),true,(191071/1000000)⟩, ⟨areaIndex (2,8,9),false,(214217/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(106611/250000)⟩, ⟨areaIndex (4,5,7),true,(228499/1000000)⟩, ⟨areaIndex (3,5,7),true,(182141/1000000)⟩,
   ⟨areaIndex (2,7,9),false,(47783/250000)⟩, ⟨areaIndex (3,8,9),false,(257343/500000)⟩, ⟨areaIndex (2,8,9),false,(115483/500000)⟩,
   ⟨areaIndex (3,5,7),false,(299731/1000000)⟩, ⟨areaIndex (3,7,9),true,(21627/125000)⟩, ⟨areaIndex (4,5,7),true,(102757/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 65,[32, 107],⟨areaIndex (1,4,5),true,(706217/1000000)⟩⟩, .regular ⟨.polynomial 66,[33, 108],⟨areaIndex (2,4,5),true,(706217/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[34, 109],⟨areaIndex (4,5,9),true,(706217/1000000)⟩⟩, .regular ⟨.polynomial 68,[17, 29, 8],⟨areaIndex (2,3,5),true,(696243/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[25, 9, 14],⟨areaIndex (5,7,9),false,(421321/1000000)⟩⟩, .regular ⟨.polynomial 3,[26, 6, 110],⟨areaIndex (3,8,9),false,(492407/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[157, 53, 26, 140, 6],⟨areaIndex (1,2,5),true,(33197/200000)⟩⟩, .regular ⟨.polynomial 70,[0, 53, 141, 5, 30],⟨areaIndex (1,2,4),true,(134071/500000)⟩⟩,
   .regular ⟨.polynomial 15,[9, 18, 122, 121, 2],⟨areaIndex (3,5,7),true,(19821/100000)⟩⟩, .regular ⟨.polynomial 71,[1, 6, 8, 55, 98],⟨areaIndex (1,4,9),true,(11771/40000)⟩⟩,
   .regular ⟨.polynomial 72,[140, 7, 0, 14, 102],⟨areaIndex (4,7,9),true,(30201/200000)⟩⟩, .regular ⟨.polynomial 30,[2, 116, 125, 118, 6],⟨areaIndex (3,5,8),true,(196941/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(196941/1000000)⟩, ⟨areaIndex (4,7,9),true,(30201/200000)⟩, ⟨areaIndex (1,4,9),true,(11771/40000)⟩,
   ⟨areaIndex (3,5,7),true,(19821/100000)⟩, ⟨areaIndex (1,2,4),true,(134071/500000)⟩, ⟨areaIndex (1,2,5),true,(33197/200000)⟩,
   ⟨areaIndex (3,8,9),false,(492407/1000000)⟩, ⟨areaIndex (5,7,9),false,(421321/1000000)⟩, ⟨areaIndex (2,3,5),true,(696243/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(706217/1000000)⟩, ⟨areaIndex (2,4,5),true,(706217/1000000)⟩, ⟨areaIndex (1,4,5),true,(706217/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 33,[125, 36, 22, 119, 21],⟨areaIndex (7,8,9),true,(36981/250000)⟩⟩, .regular ⟨.polynomial 73,[147, 127, 141, 138, 36],⟨areaIndex (1,3,9),true,(300751/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[10, 163, 157, 148, 34, 0, 117],⟨areaIndex (1,5,9),true,(80163/250000)⟩⟩, .regular ⟨.polynomial 43,[39, 32, 4, 3, 12, 128, 9],⟨areaIndex (4,5,7),true,(13417/50000)⟩⟩,
   .regular ⟨.polynomial 44,[130, 146, 1, 134, 2, 0, 109],⟨areaIndex (4,7,9),true,(177839/1000000)⟩⟩, .regular ⟨.polynomial 75,[1, 39, 0],⟨areaIndex (5,7,9),false,(330299/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[0, 123, 5],⟨areaIndex (5,7,8),false,(143/1600)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,7,8),false,(143/1600)⟩, ⟨areaIndex (5,7,9),false,(330299/1000000)⟩, ⟨areaIndex (4,7,9),true,(177839/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(13417/50000)⟩, ⟨areaIndex (1,5,9),true,(80163/250000)⟩, ⟨areaIndex (1,3,9),true,(300751/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(36981/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 126) (u := 0)
    (index := areaIndex (5,7,8)) (low := (93/1000))
    (high := (143/1600)) hb9
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmpppmmStage0
