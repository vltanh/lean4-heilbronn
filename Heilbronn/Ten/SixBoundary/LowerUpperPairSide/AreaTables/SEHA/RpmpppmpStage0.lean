module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rpmpppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmpppmpStage0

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
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) true, Bracket.fact (1,3,7) true,
   Bracket.fact (0,3,8) true, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(791027571/1000000000)⟩, ⟨areaIndex (2,5,9),false,(42039132489/62500000000)⟩, ⟨areaIndex (2,5,7),false,(34807529371/62500000000)⟩,
   ⟨areaIndex (2,4,5),false,(88023/100000)⟩, ⟨areaIndex (2,3,5),false,(233783497/250000000)⟩, ⟨areaIndex (2,3,4),false,(75629/250000)⟩,
   ⟨areaIndex (1,4,8),false,(678613737923/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(88023/100000)⟩, ⟨areaIndex (1,3,8),false,(737329702433/1000000000000)⟩,
   ⟨areaIndex (0,4,5),false,(76534326063/100000000000)⟩, ⟨areaIndex (0,3,8),false,(628772785829/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(869481/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(12593283657/25000000000)⟩, ⟨areaIndex (0,2,4),false,(88023/100000)⟩, ⟨areaIndex (0,1,4),false,(334654413/500000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(20460867511/62500000000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(174371/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(11977/100000)⟩, ⟨areaIndex (1,8,9),true,(2726191457/20000000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(148034653/1000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(4847/40000)⟩, ⟨areaIndex (0,5,9),true,(437398258007/1000000000000)⟩,
   ⟨areaIndex (0,4,9),true,(381258319083/1000000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(90414676549/250000000000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(5183310903/50000000000)⟩,
   ⟨areaIndex (0,2,5),true,(90414676549/250000000000)⟩, ⟨areaIndex (0,2,4),true,(174371/250000)⟩, ⟨areaIndex (0,2,3),true,(107741976331/250000000000)⟩,
   ⟨areaIndex (0,1,9),true,(55050098567/500000000000)⟩, ⟨areaIndex (0,1,7),true,(26835704167/250000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(202761496549/1000000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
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
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (233783497/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (75629/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,8) true false
      [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1])] (678613737923/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (737329702433/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (88023/100000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (20460867511/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (1,8,9) false true
      [((1),[10, 13]), ((-1),[1, 13]), ((-1),[11, 12]), ((1),[1, 11])] (2726191457/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (381258319083/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (202761496549/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,5,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,5,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,1,2,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,1,5,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 3 1 5 8 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 4 2 5 7 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 4 2 5 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 4 2 3 5 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 4 2 3 5 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 4 3 5 7 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 5 0 1 4 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 5 1 3 4 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 5 9 0 3 7 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 7 8 2 3 4 5

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,1,4,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,3,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (1,3,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (1,4,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (1,5,8,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,3,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (2,4,5,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,4,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (2,5,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (2,5,8,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (3,5,7,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (4,5,7,9)

def clause35 : Clause := [(relation35.index facts false).getD []]

def terms36 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((434739/500000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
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

def terms39 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation40 : Relation := .fan (2,5,9) 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (3,5,9) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (3,8,9) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (4,5,9) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨5,1,2,4,8⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 0 3 2 5 8 9

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 2 5 0 3 8 9

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 2 5 1 3 8 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 4 7 2 3 5 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 5 9 1 4 7 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,3,5,7)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (0,4,5,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (1,5,7,8)

def clause56 : Clause := [(relation56.index facts false).getD []]

def terms57 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation58 : Relation := .fan (0,5,9) 8

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 3 8 2 4 5 7

def clause61 : Clause := [(relation61.index facts false).getD []]

def terms62 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms63 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation64 : Relation := .affine (0,5,8,9)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 5 9 0 1 4 7

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 5 9 1 3 4 7

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 5 9 2 4 7 8

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .fan (2,3,8) 7

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (2,3,5,8)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .fan (2,3,5) 8

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (0,5,7,8)

def clause73 : Clause := [(relation73.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   clause36_holds S hbox hs,
   clause37_holds S hbox hs,
   clause38_holds S hs,
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   clause57_holds S hs,
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   clause62_holds S hs,
   clause63_holds S hs,
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[61, 50, 41],⟨areaIndex (0,1,4),true,(146671/500000)⟩⟩, .regular ⟨.polynomial 1,[40, 38, 17],⟨areaIndex (1,5,9),true,(322309/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[66, 35, 59, 48, 15],⟨areaIndex (1,2,5),true,(123479/1000000)⟩⟩, .regular ⟨.polynomial 3,[67, 35, 61, 48, 15],⟨areaIndex (1,2,4),true,(7297/50000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 38, 49, 39, 5],⟨areaIndex (1,2,3),true,(113027/1000000)⟩⟩, .regular ⟨.polynomial 5,[41, 34, 39, 38, 9],⟨areaIndex (2,4,9),true,(105099/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[65, 32, 61, 40, 11],⟨areaIndex (0,3,9),true,(218259/1000000)⟩⟩, .regular ⟨.polynomial 7,[61, 30, 60, 32, 17],⟨areaIndex (3,5,7),true,(58201/500000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 32, 51, 42, 12],⟨areaIndex (1,3,9),true,(5137/50000)⟩⟩, .regular ⟨.polynomial 9,[67, 50, 59, 5, 23],⟨areaIndex (2,4,7),true,(117193/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[61, 51, 60, 52, 24],⟨areaIndex (4,5,7),true,(146683/1000000)⟩⟩, .regular ⟨.polynomial 11,[68, 27, 58, 41, 12],⟨areaIndex (0,5,8),true,(1381/12500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(1381/12500)⟩, ⟨areaIndex (4,5,7),true,(146683/1000000)⟩, ⟨areaIndex (2,4,7),true,(117193/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(5137/50000)⟩, ⟨areaIndex (3,5,7),true,(58201/500000)⟩, ⟨areaIndex (0,3,9),true,(218259/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(105099/1000000)⟩, ⟨areaIndex (1,2,3),true,(113027/1000000)⟩, ⟨areaIndex (1,2,4),true,(7297/50000)⟩,
   ⟨areaIndex (1,2,5),true,(123479/1000000)⟩, ⟨areaIndex (1,5,9),true,(322309/1000000)⟩, ⟨areaIndex (0,1,4),true,(146671/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[47, 30, 42, 4, 14],⟨areaIndex (3,5,8),true,(4229/31250)⟩⟩, .regular ⟨.polynomial 13,[46, 29, 43, 33, 14],⟨areaIndex (4,5,8),true,(1417/10000)⟩⟩,
   .regular ⟨.polynomial 14,[53, 7, 30, 77, 12, 66, 25],⟨areaIndex (1,8,9),true,(29691/200000)⟩⟩, .regular ⟨.polynomial 15,[46, 64, 33, 73, 45, 65, 24],⟨areaIndex (2,7,8),true,(129957/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[46, 64, 32, 74, 45, 65, 25],⟨areaIndex (2,8,9),true,(20623/125000)⟩⟩, .regular ⟨.polynomial 17,[52, 58, 9, 13, 48, 61, 24],⟨areaIndex (2,3,7),true,(17443/125000)⟩⟩,
   .regular ⟨.polynomial 18,[42, 14, 47, 62, 52, 60, 22],⟨areaIndex (1,4,9),true,(156727/1000000)⟩⟩, .regular ⟨.polynomial 19,[37, 63, 42, 61, 6, 60, 25],⟨areaIndex (3,5,7),true,(133941/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[19, 51, 61, 77, 70, 17, 23],⟨areaIndex (0,1,7),true,(28847/200000)⟩⟩, .regular ⟨.polynomial 21,[65, 52, 48, 18, 62, 56, 24],⟨areaIndex (1,3,7),true,(133291/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[75, 38, 45, 69, 74, 39, 22],⟨areaIndex (0,7,8),true,(95159/1000000)⟩⟩, .regular ⟨.polynomial 23,[59, 41, 51, 7, 56, 46, 27],⟨areaIndex (4,7,8),true,(94201/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(94201/1000000)⟩, ⟨areaIndex (0,7,8),true,(95159/1000000)⟩, ⟨areaIndex (1,3,7),true,(133291/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(28847/200000)⟩, ⟨areaIndex (3,5,7),true,(133941/1000000)⟩, ⟨areaIndex (1,4,9),true,(156727/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(17443/125000)⟩, ⟨areaIndex (2,8,9),true,(20623/125000)⟩, ⟨areaIndex (2,7,8),true,(129957/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(29691/200000)⟩, ⟨areaIndex (4,5,8),true,(1417/10000)⟩, ⟨areaIndex (3,5,8),true,(4229/31250)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[3, 74, 65],⟨areaIndex (0,1,4),true,(66047/200000)⟩⟩, .regular ⟨.polynomial 25,[78, 2, 48],⟨areaIndex (0,3,8),true,(281159/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 64, 49],⟨areaIndex (1,3,8),true,(319291/1000000)⟩⟩, .regular ⟨.polynomial 27,[68, 65, 3],⟨areaIndex (1,4,8),true,(280201/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[67, 13, 44],⟨areaIndex (1,5,9),true,(66891/200000)⟩⟩, .regular ⟨.polynomial 29,[11, 13, 52],⟨areaIndex (2,3,8),true,(362501/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[33, 60, 16],⟨areaIndex (2,4,8),false,(64553/100000)⟩⟩, .regular ⟨.polynomial 31,[21, 15, 7],⟨areaIndex (2,4,8),true,(341351/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[62, 16, 50],⟨areaIndex (2,5,7),true,(315957/1000000)⟩⟩, .regular ⟨.polynomial 33,[63, 16, 49],⟨areaIndex (2,5,9),true,(43873/125000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 56, 51],⟨areaIndex (3,5,9),true,(319941/1000000)⟩⟩, .regular ⟨.polynomial 35,[24, 54, 52],⟨areaIndex (4,5,9),true,(332683/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(332683/1000000)⟩, ⟨areaIndex (3,5,9),true,(319941/1000000)⟩, ⟨areaIndex (2,5,9),true,(43873/125000)⟩,
   ⟨areaIndex (2,5,7),true,(315957/1000000)⟩, ⟨areaIndex (2,4,8),true,(341351/1000000)⟩, ⟨areaIndex (2,4,8),false,(64553/100000)⟩,
   ⟨areaIndex (2,3,8),true,(362501/1000000)⟩, ⟨areaIndex (1,5,9),true,(66891/200000)⟩, ⟨areaIndex (1,4,8),true,(280201/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(319291/1000000)⟩, ⟨areaIndex (0,3,8),true,(281159/1000000)⟩, ⟨areaIndex (0,1,4),true,(66047/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[0],⟨areaIndex (2,5,9),false,(667317/1000000)⟩⟩, .regular ⟨.polynomial 36,[3],⟨areaIndex (4,5,9),false,(81127/125000)⟩⟩,
   .regular ⟨.polynomial 37,[66],⟨areaIndex (3,5,9),false,(388239/500000)⟩⟩, .regular ⟨.polynomial 38,[67],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[51, 27, 28, 14, 100, 31, 11],⟨areaIndex (1,8,9),true,(178813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[52, 28, 29, 15, 97, 75, 7],⟨areaIndex (2,8,9),true,(89041/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[50, 65, 80, 20, 84, 70, 28],⟨areaIndex (4,5,7),true,(22201/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[50, 0, 83, 84, 38, 79, 78],⟨areaIndex (2,3,7),true,(88273/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[4, 31, 74, 14, 4],⟨areaIndex (2,3,8),false,(42417/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[0, 68, 29, 1, 78, 73, 31],⟨areaIndex (4,5,7),true,(94251/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[49, 0, 13, 36, 110, 21, 108],⟨areaIndex (0,1,7),true,(35631/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[50, 33, 77, 15, 44, 89],⟨areaIndex (1,5,8),true,(93201/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(93201/1000000)⟩, ⟨areaIndex (0,1,7),true,(35631/200000)⟩, ⟨areaIndex (4,5,7),true,(94251/500000)⟩,
   ⟨areaIndex (2,3,8),false,(42417/62500)⟩, ⟨areaIndex (2,3,7),true,(88273/500000)⟩, ⟨areaIndex (4,5,7),true,(22201/125000)⟩,
   ⟨areaIndex (2,8,9),true,(89041/500000)⟩, ⟨areaIndex (1,8,9),true,(178813/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (3,5,9),false,(388239/500000)⟩, ⟨areaIndex (4,5,9),false,(81127/125000)⟩, ⟨areaIndex (2,5,9),false,(667317/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[17, 24, 32, 38, 82, 74, 69],⟨areaIndex (3,7,9),true,(126767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[51, 67, 33, 79, 82, 3],⟨areaIndex (4,5,8),true,(2959/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,4, true⟩,[13, 66, 8, 80, 46, 57, 31],⟨areaIndex (1,4,8),false,(118541/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[14, 67, 9, 81, 11, 85],⟨areaIndex (2,3,8),false,(641233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[15, 68, 10, 82, 55, 46],⟨areaIndex (2,4,8),false,(620239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[16, 69, 11, 83, 88, 18],⟨areaIndex (3,5,8),true,(70653/500000)⟩⟩,
   .regular ⟨.polynomial 39,[30, 72],⟨areaIndex (1,4,5),true,(694051/1000000)⟩⟩, .regular ⟨.polynomial 0,[8, 105, 96],⟨areaIndex (0,1,4),true,(72831/200000)⟩⟩,
   .regular ⟨.polynomial 1,[8, 15, 72],⟨areaIndex (1,5,9),true,(182507/500000)⟩⟩, .regular ⟨.polynomial 40,[87, 15, 73],⟨areaIndex (2,5,9),true,(182041/500000)⟩⟩,
   .regular ⟨.polynomial 41,[38, 9, 75],⟨areaIndex (3,5,9),true,(88427/250000)⟩⟩, .regular ⟨.polynomial 42,[82, 10, 74],⟨areaIndex (3,8,9),true,(312767/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(312767/1000000)⟩, ⟨areaIndex (3,5,9),true,(88427/250000)⟩, ⟨areaIndex (2,5,9),true,(182041/500000)⟩,
   ⟨areaIndex (1,5,9),true,(182507/500000)⟩, ⟨areaIndex (0,1,4),true,(72831/200000)⟩, ⟨areaIndex (1,4,5),true,(694051/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(70653/500000)⟩, ⟨areaIndex (2,4,8),false,(620239/1000000)⟩, ⟨areaIndex (2,3,8),false,(641233/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(118541/200000)⟩, ⟨areaIndex (4,5,8),true,(2959/20000)⟩, ⟨areaIndex (3,7,9),true,(126767/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 43,[14, 79, 77],⟨areaIndex (4,5,9),true,(187251/500000)⟩⟩, .regular ⟨.polynomial 3,[125, 55, 119, 106, 73],⟨areaIndex (1,2,4),true,(74087/500000)⟩⟩,
   .regular ⟨.polynomial 44,[126, 4, 119, 107, 74],⟨areaIndex (1,2,5),true,(133987/1000000)⟩⟩, .regular ⟨.polynomial 4,[0, 97, 108, 98, 26],⟨areaIndex (1,2,3),true,(115391/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[100, 6, 98, 97, 24],⟨areaIndex (2,4,9),true,(59797/500000)⟩⟩, .regular ⟨.polynomial 45,[124, 5, 39, 99, 13],⟨areaIndex (0,3,9),true,(50197/200000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 7, 109, 100, 26],⟨areaIndex (1,3,9),true,(116159/1000000)⟩⟩, .regular ⟨.polynomial 9,[125, 108, 117, 5, 81],⟨areaIndex (2,4,7),true,(117503/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[125, 14, 122, 98, 28],⟨areaIndex (0,5,8),true,(7969/62500)⟩⟩, .regular ⟨.polynomial 47,[6, 19, 14, 99, 72],⟨areaIndex (1,5,8),true,(1917/20000)⟩⟩,
   .regular ⟨.polynomial 48,[105, 86, 100, 11, 33],⟨areaIndex (3,5,8),true,(36503/250000)⟩⟩, .regular ⟨.polynomial 13,[104, 87, 101, 10, 34],⟨areaIndex (4,5,8),true,(37349/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(37349/250000)⟩, ⟨areaIndex (3,5,8),true,(36503/250000)⟩, ⟨areaIndex (1,5,8),true,(1917/20000)⟩,
   ⟨areaIndex (0,5,8),true,(7969/62500)⟩, ⟨areaIndex (2,4,7),true,(117503/1000000)⟩, ⟨areaIndex (1,3,9),true,(116159/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(50197/200000)⟩, ⟨areaIndex (2,4,9),true,(59797/500000)⟩, ⟨areaIndex (1,2,3),true,(115391/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(133987/1000000)⟩, ⟨areaIndex (1,2,4),true,(74087/500000)⟩, ⟨areaIndex (4,5,9),true,(187251/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 49,[102, 6, 88, 131, 14, 46, 83],⟨areaIndex (2,8,9),true,(190673/1000000)⟩⟩, .regular ⟨.polynomial 15,[40, 122, 91, 131, 103, 123, 82],⟨areaIndex (2,7,8),true,(8403/62500)⟩⟩,
   .regular ⟨.polynomial 18,[15, 12, 16, 118, 108, 19, 34],⟨areaIndex (1,4,9),true,(47093/250000)⟩⟩, .regular ⟨.polynomial 19,[93, 119, 98, 20, 4, 116, 24],⟨areaIndex (3,5,7),true,(969/6250)⟩⟩,
   .regular ⟨.polynomial 20,[20, 43, 117, 133, 126, 13, 79],⟨areaIndex (0,1,7),true,(183079/1000000)⟩⟩, .regular ⟨.polynomial 50,[51, 19, 17, 134, 11, 107, 37],⟨areaIndex (0,8,9),true,(263309/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[122, 45, 105, 15, 119, 113, 81],⟨areaIndex (1,3,7),true,(140617/1000000)⟩⟩, .regular ⟨.polynomial 51,[52, 21, 19, 16, 12, 109, 39],⟨areaIndex (1,8,9),true,(186281/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[21, 12, 22, 107, 114, 34, 40],⟨areaIndex (4,7,9),true,(51241/500000)⟩⟩, .regular ⟨.polynomial 22,[134, 97, 104, 128, 55, 98, 42],⟨areaIndex (0,7,8),true,(97201/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[123, 98, 58, 25, 54, 99, 44],⟨areaIndex (1,7,8),true,(106457/1000000)⟩⟩, .regular ⟨.polynomial 23,[119, 101, 111, 9, 116, 106, 43],⟨areaIndex (4,7,8),true,(97583/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(97583/1000000)⟩, ⟨areaIndex (1,7,8),true,(106457/1000000)⟩, ⟨areaIndex (0,7,8),true,(97201/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(51241/500000)⟩, ⟨areaIndex (1,8,9),true,(186281/1000000)⟩, ⟨areaIndex (1,3,7),true,(140617/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(263309/1000000)⟩, ⟨areaIndex (0,1,7),true,(183079/1000000)⟩, ⟨areaIndex (3,5,7),true,(969/6250)⟩,
   ⟨areaIndex (1,4,9),true,(47093/250000)⟩, ⟨areaIndex (2,7,8),true,(8403/62500)⟩, ⟨areaIndex (2,8,9),true,(190673/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 24,[7, 134, 125],⟨areaIndex (0,1,4),true,(369079/1000000)⟩⟩, .regular ⟨.polynomial 54,[96, 138, 9],⟨areaIndex (0,5,7),false,(621441/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[139, 4, 109],⟨areaIndex (0,3,8),true,(283201/1000000)⟩⟩, .regular ⟨.polynomial 55,[136, 18, 15],⟨areaIndex (0,4,5),true,(3699/10000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 5, 111],⟨areaIndex (1,3,8),true,(170037/500000)⟩⟩, .regular ⟨.polynomial 27,[130, 6, 5],⟨areaIndex (1,4,8),true,(3713/12500)⟩⟩,
   .regular ⟨.polynomial 56,[20, 7, 108],⟨areaIndex (1,5,7),true,(295307/1000000)⟩⟩, .regular ⟨.polynomial 28,[21, 11, 107],⟨areaIndex (1,5,9),true,(375131/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[48, 18, 115],⟨areaIndex (2,3,8),true,(201997/500000)⟩⟩, .regular ⟨.polynomial 31,[25, 19, 9],⟨areaIndex (2,4,8),true,(174767/500000)⟩⟩,
   .regular ⟨.polynomial 32,[124, 20, 112],⟨areaIndex (2,5,7),true,(5007/15625)⟩⟩, .regular ⟨.polynomial 33,[125, 22, 111],⟨areaIndex (2,5,9),true,(376673/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(376673/1000000)⟩, ⟨areaIndex (2,5,7),true,(5007/15625)⟩, ⟨areaIndex (2,4,8),true,(174767/500000)⟩,
   ⟨areaIndex (2,3,8),true,(201997/500000)⟩, ⟨areaIndex (1,5,9),true,(375131/1000000)⟩, ⟨areaIndex (1,5,7),true,(295307/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(3713/12500)⟩, ⟨areaIndex (1,3,8),true,(170037/500000)⟩, ⟨areaIndex (0,4,5),true,(3699/10000)⟩,
   ⟨areaIndex (0,3,8),true,(283201/1000000)⟩, ⟨areaIndex (0,5,7),false,(621441/1000000)⟩, ⟨areaIndex (0,1,4),true,(369079/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 34,[20, 47, 113],⟨areaIndex (3,5,9),true,(374807/1000000)⟩⟩, .regular ⟨.polynomial 35,[51, 16, 114],⟨areaIndex (4,5,9),true,(23999/62500)⟩⟩,
   .regular ⟨.polynomial 36,[0],⟨areaIndex (2,5,9),false,(38501/62500)⟩⟩, .regular ⟨.polynomial 36,[3],⟨areaIndex (4,5,9),false,(623327/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[12],⟨areaIndex (0,2,5),true,(3699/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[112, 30, 32, 14, 161, 34, 9],⟨areaIndex (1,8,9),true,(3083/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[16, 120, 20, 33, 157, 130, 129],⟨areaIndex (3,4,8),true,(24167/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[110, 57, 12, 144, 39, 139, 138],⟨areaIndex (2,3,7),true,(22249/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[111, 32, 34, 14, 149, 39, 8],⟨areaIndex (2,8,9),true,(191623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[65, 34, 135, 12, 4, 159],⟨areaIndex (0,5,8),true,(130707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[54, 129, 32, 2, 139, 134, 34],⟨areaIndex (4,5,7),true,(49081/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[110, 0, 12, 39, 171, 22, 169],⟨areaIndex (0,1,7),true,(96753/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(96753/500000)⟩, ⟨areaIndex (4,5,7),true,(49081/250000)⟩, ⟨areaIndex (0,5,8),true,(130707/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(191623/1000000)⟩, ⟨areaIndex (2,3,7),true,(22249/125000)⟩, ⟨areaIndex (3,4,8),true,(24167/200000)⟩,
   ⟨areaIndex (1,8,9),true,(3083/15625)⟩, ⟨areaIndex (0,2,5),true,(3699/10000)⟩, ⟨areaIndex (4,5,9),false,(623327/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(38501/62500)⟩, ⟨areaIndex (4,5,9),true,(23999/62500)⟩, ⟨areaIndex (3,5,9),true,(374807/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[111, 36, 138, 14, 45, 53],⟨areaIndex (1,5,8),true,(9607/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[56, 25, 35, 41, 143, 135, 49],⟨areaIndex (3,7,9),true,(67317/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,4, true⟩,[11, 126, 5, 140, 48, 117, 35],⟨areaIndex (1,4,8),false,(112729/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[12, 127, 6, 141, 71, 145],⟨areaIndex (2,3,8),false,(619101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[13, 128, 7, 142, 115, 47],⟨areaIndex (2,4,8),false,(596399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[14, 129, 8, 143, 148, 16],⟨areaIndex (3,5,8),true,(161357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[15, 130, 9, 144, 147, 16],⟨areaIndex (4,5,8),true,(163269/1000000)⟩⟩, .regular ⟨.polynomial 39,[31, 133],⟨areaIndex (1,4,5),true,(697433/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[8, 166, 157],⟨areaIndex (0,1,4),true,(189753/500000)⟩⟩, .regular ⟨.polynomial 58,[11, 39, 133],⟨areaIndex (0,5,9),true,(60877/125000)⟩⟩,
   .regular ⟨.polynomial 1,[9, 16, 134],⟨areaIndex (1,5,9),true,(193191/500000)⟩⟩, .regular ⟨.polynomial 40,[149, 14, 135],⟨areaIndex (2,5,9),true,(377623/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(377623/1000000)⟩, ⟨areaIndex (1,5,9),true,(193191/500000)⟩, ⟨areaIndex (0,5,9),true,(60877/125000)⟩,
   ⟨areaIndex (0,1,4),true,(189753/500000)⟩, ⟨areaIndex (1,4,5),true,(697433/1000000)⟩, ⟨areaIndex (4,5,8),true,(163269/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(161357/1000000)⟩, ⟨areaIndex (2,4,8),false,(596399/1000000)⟩, ⟨areaIndex (2,3,8),false,(619101/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(112729/200000)⟩, ⟨areaIndex (3,7,9),true,(67317/500000)⟩, ⟨areaIndex (1,5,8),true,(9607/100000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 41,[44, 10, 137],⟨areaIndex (3,5,9),true,(191337/500000)⟩⟩, .regular ⟨.polynomial 42,[144, 11, 136],⟨areaIndex (3,8,9),true,(160317/500000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 41, 139],⟨areaIndex (4,5,9),true,(195903/500000)⟩⟩, .regular ⟨.polynomial 3,[187, 58, 181, 168, 135],⟨areaIndex (1,2,4),true,(3017/20000)⟩⟩,
   .regular ⟨.polynomial 44,[188, 4, 23, 169, 136],⟨areaIndex (1,2,5),true,(138009/1000000)⟩⟩, .regular ⟨.polynomial 4,[0, 159, 170, 160, 26],⟨areaIndex (1,2,3),true,(15701/125000)⟩⟩,
   .regular ⟨.polynomial 5,[162, 6, 160, 159, 86],⟨areaIndex (2,4,9),true,(60691/500000)⟩⟩, .regular ⟨.polynomial 45,[186, 5, 40, 161, 15],⟨areaIndex (0,3,9),true,(265741/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 7, 171, 162, 88],⟨areaIndex (1,3,9),true,(24831/200000)⟩⟩, .regular ⟨.polynomial 9,[187, 170, 179, 5, 143],⟨areaIndex (2,4,7),true,(943/8000)⟩⟩,
   .regular ⟨.polynomial 59,[163, 156, 3, 158, 30],⟨areaIndex (2,3,4),true,(61087/500000)⟩⟩, .regular ⟨.polynomial 46,[30, 17, 185, 161, 91],⟨areaIndex (0,5,8),true,(27393/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(27393/200000)⟩, ⟨areaIndex (2,3,4),true,(61087/500000)⟩, ⟨areaIndex (2,4,7),true,(943/8000)⟩,
   ⟨areaIndex (1,3,9),true,(24831/200000)⟩, ⟨areaIndex (0,3,9),true,(265741/1000000)⟩, ⟨areaIndex (2,4,9),true,(60691/500000)⟩,
   ⟨areaIndex (1,2,3),true,(15701/125000)⟩, ⟨areaIndex (1,2,5),true,(138009/1000000)⟩, ⟨areaIndex (1,2,4),true,(3017/20000)⟩,
   ⟨areaIndex (4,5,9),true,(195903/500000)⟩, ⟨areaIndex (3,8,9),true,(160317/500000)⟩, ⟨areaIndex (3,5,9),true,(191337/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 47,[7, 17, 16, 162, 135],⟨areaIndex (1,5,8),true,(19857/200000)⟩⟩, .regular ⟨.polynomial 60,[93, 33, 13, 161, 166],⟨areaIndex (3,5,9),false,(760217/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[169, 150, 164, 13, 35],⟨areaIndex (3,5,8),true,(32509/200000)⟩⟩, .regular ⟨.polynomial 13,[168, 151, 165, 12, 36],⟨areaIndex (4,5,8),true,(3289/20000)⟩⟩,
   .regular ⟨.polynomial 49,[166, 8, 152, 195, 16, 49, 147],⟨areaIndex (2,8,9),true,(49379/250000)⟩⟩, .regular ⟨.polynomial 15,[42, 186, 155, 195, 167, 187, 146],⟨areaIndex (2,7,8),true,(134993/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[17, 14, 18, 182, 172, 22, 98],⟨areaIndex (1,4,9),true,(19679/100000)⟩⟩, .regular ⟨.polynomial 19,[157, 183, 162, 23, 4, 180, 28],⟨areaIndex (3,5,7),true,(166319/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[53, 20, 18, 39, 12, 170, 100],⟨areaIndex (0,8,9),true,(3449/12500)⟩⟩, .regular ⟨.polynomial 21,[185, 46, 168, 16, 182, 176, 144],⟨areaIndex (1,3,7),true,(141797/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[53, 22, 20, 17, 13, 172, 102],⟨areaIndex (1,8,9),true,(40621/200000)⟩⟩, .regular ⟨.polynomial 61,[176, 166, 48, 40, 13, 8, 31],⟨areaIndex (4,5,7),true,(198267/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(198267/1000000)⟩, ⟨areaIndex (1,8,9),true,(40621/200000)⟩, ⟨areaIndex (1,3,7),true,(141797/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(3449/12500)⟩, ⟨areaIndex (3,5,7),true,(166319/1000000)⟩, ⟨areaIndex (1,4,9),true,(19679/100000)⟩,
   ⟨areaIndex (2,7,8),true,(134993/1000000)⟩, ⟨areaIndex (2,8,9),true,(49379/250000)⟩, ⟨areaIndex (4,5,8),true,(3289/20000)⟩,
   ⟨areaIndex (3,5,8),true,(32509/200000)⟩, ⟨areaIndex (3,5,9),false,(760217/1000000)⟩, ⟨areaIndex (1,5,8),true,(19857/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 52,[23, 14, 24, 171, 178, 0, 104],⟨areaIndex (4,7,9),true,(54391/500000)⟩⟩, .regular ⟨.polynomial 22,[198, 161, 168, 27, 58, 162, 11],⟨areaIndex (0,7,8),true,(66/625)⟩⟩,
   .regular ⟨.polynomial 53,[187, 162, 62, 27, 56, 163, 46],⟨areaIndex (1,7,8),true,(59341/500000)⟩⟩, .regular ⟨.polynomial 23,[16, 165, 175, 9, 180, 170, 107],⟨areaIndex (4,7,8),true,(19577/200000)⟩⟩,
   .regular ⟨.polynomial 25,[201, 2, 171],⟨areaIndex (0,3,8),true,(729/2500)⟩⟩, .regular ⟨.polynomial 55,[198, 17, 13],⟨areaIndex (0,4,5),true,(78883/200000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 3, 173],⟨areaIndex (1,3,8),true,(353479/1000000)⟩⟩, .regular ⟨.polynomial 27,[192, 4, 3],⟨areaIndex (1,4,8),true,(309567/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[19, 5, 170],⟨areaIndex (1,5,7),true,(310967/1000000)⟩⟩, .regular ⟨.polynomial 28,[20, 10, 169],⟨areaIndex (1,5,9),true,(39539/100000)⟩⟩,
   .regular ⟨.polynomial 29,[50, 16, 177],⟨areaIndex (2,3,8),true,(81197/200000)⟩⟩, .regular ⟨.polynomial 31,[25, 17, 7],⟨areaIndex (2,4,8),true,(350753/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(350753/1000000)⟩, ⟨areaIndex (2,3,8),true,(81197/200000)⟩, ⟨areaIndex (1,5,9),true,(39539/100000)⟩,
   ⟨areaIndex (1,5,7),true,(310967/1000000)⟩, ⟨areaIndex (1,4,8),true,(309567/1000000)⟩, ⟨areaIndex (1,3,8),true,(353479/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(78883/200000)⟩, ⟨areaIndex (0,3,8),true,(729/2500)⟩, ⟨areaIndex (4,7,8),true,(19577/200000)⟩,
   ⟨areaIndex (1,7,8),true,(59341/500000)⟩, ⟨areaIndex (0,7,8),true,(66/625)⟩, ⟨areaIndex (4,7,9),true,(54391/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 32,[186, 18, 174],⟨areaIndex (2,5,7),true,(320993/1000000)⟩⟩, .regular ⟨.polynomial 33,[187, 20, 173],⟨areaIndex (2,5,9),true,(95879/250000)⟩⟩,
   .regular ⟨.polynomial 34,[18, 48, 175],⟨areaIndex (3,5,9),true,(393953/1000000)⟩⟩, .regular ⟨.polynomial 35,[15, 14, 176],⟨areaIndex (4,5,9),true,(400049/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[0],⟨areaIndex (2,5,9),false,(599951/1000000)⟩⟩, .regular ⟨.polynomial 36,[3],⟨areaIndex (4,5,9),false,(154121/250000)⟩⟩,
   .regular ⟨.polynomial 57,[12],⟨areaIndex (0,2,5),true,(78883/200000)⟩⟩, .regular ⟨.polynomial 62,[32],⟨areaIndex (2,4,5),false,(438913/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[175, 29, 32, 15, 224, 35, 10],⟨areaIndex (1,8,9),true,(25999/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[172, 21, 12, 206, 39, 34, 200],⟨areaIndex (2,3,7),true,(183363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[173, 30, 33, 14, 211, 39, 8],⟨areaIndex (2,8,9),true,(49593/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[127, 32, 197, 12, 4, 221],⟨areaIndex (0,5,8),true,(141843/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(141843/1000000)⟩, ⟨areaIndex (2,8,9),true,(49593/250000)⟩, ⟨areaIndex (2,3,7),true,(183363/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(25999/125000)⟩, ⟨areaIndex (2,4,5),false,(438913/500000)⟩, ⟨areaIndex (0,2,5),true,(78883/200000)⟩,
   ⟨areaIndex (4,5,9),false,(154121/250000)⟩, ⟨areaIndex (2,5,9),false,(599951/1000000)⟩, ⟨areaIndex (4,5,9),true,(400049/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(393953/1000000)⟩, ⟨areaIndex (2,5,9),true,(95879/250000)⟩, ⟨areaIndex (2,5,7),true,(320993/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[56, 191, 30, 2, 201, 196, 32],⟨areaIndex (4,5,7),true,(102483/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[5, 0, 12, 39, 233, 52, 231],⟨areaIndex (0,1,7),true,(98883/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[6, 34, 200, 14, 45, 54],⟨areaIndex (1,5,8),true,(49871/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[58, 23, 33, 41, 205, 197, 49],⟨areaIndex (3,7,9),true,(13799/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,4, true⟩,[11, 188, 5, 202, 48, 179, 33],⟨areaIndex (1,4,8),false,(69181/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[12, 189, 6, 203, 133, 207],⟨areaIndex (2,3,8),false,(611391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[13, 190, 7, 204, 10, 47],⟨areaIndex (2,4,8),false,(293431/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[14, 191, 8, 205, 210, 16],⟨areaIndex (3,5,8),true,(84323/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[15, 192, 9, 206, 209, 16],⟨areaIndex (4,5,8),true,(170131/1000000)⟩⟩, .regular ⟨.polynomial 39,[29, 195],⟨areaIndex (1,4,5),true,(139547/200000)⟩⟩,
   .regular ⟨.polynomial 63,[30, 196],⟨areaIndex (2,4,5),true,(139547/200000)⟩⟩, .regular ⟨.polynomial 0,[9, 229, 220],⟨areaIndex (0,1,4),true,(191883/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(191883/500000)⟩, ⟨areaIndex (2,4,5),true,(139547/200000)⟩, ⟨areaIndex (1,4,5),true,(139547/200000)⟩,
   ⟨areaIndex (4,5,8),true,(170131/1000000)⟩, ⟨areaIndex (3,5,8),true,(84323/500000)⟩, ⟨areaIndex (2,4,8),false,(293431/500000)⟩,
   ⟨areaIndex (2,3,8),false,(611391/1000000)⟩, ⟨areaIndex (1,4,8),false,(69181/125000)⟩, ⟨areaIndex (3,7,9),true,(13799/100000)⟩,
   ⟨areaIndex (1,5,8),true,(49871/500000)⟩, ⟨areaIndex (0,1,7),true,(98883/500000)⟩, ⟨areaIndex (4,5,7),true,(102483/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 58,[12, 39, 196],⟨areaIndex (0,5,9),true,(510763/1000000)⟩⟩, .regular ⟨.polynomial 1,[10, 16, 197],⟨areaIndex (1,5,9),true,(200367/500000)⟩⟩,
   .regular ⟨.polynomial 40,[212, 15, 198],⟨areaIndex (2,5,9),true,(96093/250000)⟩⟩, .regular ⟨.polynomial 41,[43, 11, 200],⟨areaIndex (3,5,9),true,(397309/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[207, 12, 199],⟨areaIndex (3,8,9),true,(32399/100000)⟩⟩, .regular ⟨.polynomial 43,[16, 40, 202],⟨areaIndex (4,5,9),true,(101687/250000)⟩⟩,
   .regular ⟨.polynomial 3,[250, 59, 244, 231, 198],⟨areaIndex (1,2,4),true,(7559/50000)⟩⟩, .regular ⟨.polynomial 44,[251, 4, 24, 232, 199],⟨areaIndex (1,2,5),true,(143781/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 222, 233, 223, 27],⟨areaIndex (1,2,3),true,(64933/500000)⟩⟩, .regular ⟨.polynomial 5,[58, 6, 223, 10, 149],⟨areaIndex (2,4,9),true,(61659/500000)⟩⟩,
   .regular ⟨.polynomial 45,[249, 5, 41, 224, 16],⟨areaIndex (0,3,9),true,(54547/200000)⟩⟩, .regular ⟨.polynomial 8,[2, 7, 234, 225, 151],⟨areaIndex (1,3,9),true,(128047/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(128047/1000000)⟩, ⟨areaIndex (0,3,9),true,(54547/200000)⟩, ⟨areaIndex (2,4,9),true,(61659/500000)⟩,
   ⟨areaIndex (1,2,3),true,(64933/500000)⟩, ⟨areaIndex (1,2,5),true,(143781/1000000)⟩, ⟨areaIndex (1,2,4),true,(7559/50000)⟩,
   ⟨areaIndex (4,5,9),true,(101687/250000)⟩, ⟨areaIndex (3,8,9),true,(32399/100000)⟩, ⟨areaIndex (3,5,9),true,(397309/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(96093/250000)⟩, ⟨areaIndex (1,5,9),true,(200367/500000)⟩, ⟨areaIndex (0,5,9),true,(510763/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 9,[250, 233, 242, 5, 206],⟨areaIndex (2,4,7),true,(117921/1000000)⟩⟩, .regular ⟨.polynomial 59,[14, 219, 3, 221, 31],⟨areaIndex (2,3,4),true,(6193/50000)⟩⟩,
   .regular ⟨.polynomial 46,[31, 18, 248, 224, 154],⟨areaIndex (0,5,8),true,(9031/62500)⟩⟩, .regular ⟨.polynomial 47,[7, 18, 17, 225, 31],⟨areaIndex (1,5,8),true,(50893/500000)⟩⟩,
   .regular ⟨.polynomial 60,[156, 34, 13, 224, 17],⟨areaIndex (3,5,9),false,(187537/250000)⟩⟩, .regular ⟨.polynomial 48,[232, 213, 227, 13, 36],⟨areaIndex (3,5,8),true,(84583/500000)⟩⟩,
   .regular ⟨.polynomial 13,[19, 214, 228, 12, 37],⟨areaIndex (4,5,8),true,(21401/125000)⟩⟩, .regular ⟨.polynomial 49,[229, 8, 215, 258, 16, 50, 210],⟨areaIndex (2,8,9),true,(12761/62500)⟩⟩,
   .regular ⟨.polynomial 15,[43, 249, 218, 258, 230, 250, 209],⟨areaIndex (2,7,8),true,(6753/50000)⟩⟩, .regular ⟨.polynomial 18,[17, 14, 18, 245, 235, 23, 161],⟨areaIndex (1,4,9),true,(200501/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[220, 246, 225, 24, 4, 243, 29],⟨areaIndex (3,5,7),true,(170547/1000000)⟩⟩, .regular ⟨.polynomial 50,[54, 20, 18, 40, 12, 233, 163],⟨areaIndex (0,8,9),true,(292429/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(292429/1000000)⟩, ⟨areaIndex (3,5,7),true,(170547/1000000)⟩, ⟨areaIndex (1,4,9),true,(200501/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(6753/50000)⟩, ⟨areaIndex (2,8,9),true,(12761/62500)⟩, ⟨areaIndex (4,5,8),true,(21401/125000)⟩,
   ⟨areaIndex (3,5,8),true,(84583/500000)⟩, ⟨areaIndex (3,5,9),false,(187537/250000)⟩, ⟨areaIndex (1,5,8),true,(50893/500000)⟩,
   ⟨areaIndex (0,5,8),true,(9031/62500)⟩, ⟨areaIndex (2,3,4),true,(6193/50000)⟩, ⟨areaIndex (2,4,7),true,(117921/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 21,[248, 47, 231, 16, 245, 239, 40],⟨areaIndex (1,3,7),true,(142889/1000000)⟩⟩, .regular ⟨.polynomial 51,[54, 22, 20, 17, 13, 235, 165],⟨areaIndex (1,8,9),true,(13393/62500)⟩⟩,
   .regular ⟨.polynomial 52,[22, 13, 23, 233, 240, 37, 166],⟨areaIndex (4,7,9),true,(112083/1000000)⟩⟩, .regular ⟨.polynomial 22,[260, 223, 230, 26, 58, 224, 10],⟨areaIndex (0,7,8),true,(111003/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[249, 224, 60, 26, 56, 225, 46],⟨areaIndex (1,7,8),true,(124357/1000000)⟩⟩, .regular ⟨.polynomial 23,[15, 227, 237, 8, 30, 232, 169],⟨areaIndex (4,7,8),true,(98091/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[263, 2, 233],⟨areaIndex (0,3,8),true,(297003/1000000)⟩⟩, .regular ⟨.polynomial 55,[260, 16, 12],⟨areaIndex (0,4,5),true,(6386/15625)⟩⟩,
   .regular ⟨.polynomial 64,[17, 8, 228],⟨areaIndex (0,5,9),true,(21197/40000)⟩⟩, .regular ⟨.polynomial 26,[8, 4, 236],⟨areaIndex (1,3,8),true,(180123/500000)⟩⟩,
   .regular ⟨.polynomial 27,[255, 5, 4],⟨areaIndex (1,4,8),true,(39431/125000)⟩⟩, .regular ⟨.polynomial 56,[19, 6, 233],⟨areaIndex (1,5,7),true,(319143/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(319143/1000000)⟩, ⟨areaIndex (1,4,8),true,(39431/125000)⟩, ⟨areaIndex (1,3,8),true,(180123/500000)⟩,
   ⟨areaIndex (0,5,9),true,(21197/40000)⟩, ⟨areaIndex (0,4,5),true,(6386/15625)⟩, ⟨areaIndex (0,3,8),true,(297003/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(98091/1000000)⟩, ⟨areaIndex (1,7,8),true,(124357/1000000)⟩, ⟨areaIndex (0,7,8),true,(111003/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(112083/1000000)⟩, ⟨areaIndex (1,8,9),true,(13393/62500)⟩, ⟨areaIndex (1,3,7),true,(142889/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 28,[20, 10, 232],⟨areaIndex (1,5,9),true,(204537/500000)⟩⟩, .regular ⟨.polynomial 31,[24, 16, 7],⟨areaIndex (2,4,8),true,(10971/31250)⟩⟩,
   .regular ⟨.polynomial 32,[248, 17, 236],⟨areaIndex (2,5,7),true,(16053/50000)⟩⟩, .regular ⟨.polynomial 33,[249, 19, 235],⟨areaIndex (2,5,9),true,(12193/31250)⟩⟩,
   .regular ⟨.polynomial 34,[17, 48, 237],⟨areaIndex (3,5,9),true,(401537/1000000)⟩⟩, .regular ⟨.polynomial 35,[52, 14, 238],⟨areaIndex (4,5,9),true,(410049/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[0],⟨areaIndex (2,5,9),false,(589951/1000000)⟩⟩, .regular ⟨.polynomial 36,[3],⟨areaIndex (4,5,9),false,(19057/31250)⟩⟩,
   .regular ⟨.polynomial 57,[12],⟨areaIndex (0,2,5),true,(6386/15625)⟩⟩, .regular ⟨.polynomial 62,[31],⟨areaIndex (2,4,5),false,(43807/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[237, 28, 31, 15, 286, 34, 9],⟨areaIndex (1,8,9),true,(26901/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[234, 58, 11, 268, 38, 33, 262],⟨areaIndex (2,3,7),true,(23187/125000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(23187/125000)⟩, ⟨areaIndex (1,8,9),true,(26901/125000)⟩, ⟨areaIndex (2,4,5),false,(43807/50000)⟩,
   ⟨areaIndex (0,2,5),true,(6386/15625)⟩, ⟨areaIndex (4,5,9),false,(19057/31250)⟩, ⟨areaIndex (2,5,9),false,(589951/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(410049/1000000)⟩, ⟨areaIndex (3,5,9),true,(401537/1000000)⟩, ⟨areaIndex (2,5,9),true,(12193/31250)⟩,
   ⟨areaIndex (2,5,7),true,(16053/50000)⟩, ⟨areaIndex (2,4,8),true,(10971/31250)⟩, ⟨areaIndex (1,5,9),true,(204537/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[54, 251, 27, 0, 49, 256, 29],⟨areaIndex (4,5,7),true,(41743/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[3, 0, 10, 36, 293, 49, 291],⟨areaIndex (0,1,7),true,(3991/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[4, 31, 260, 12, 42, 52],⟨areaIndex (1,5,8),true,(102159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[56, 21, 30, 38, 265, 257, 46],⟨areaIndex (3,7,9),true,(139413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[9, 248, 32, 262, 7, 19],⟨areaIndex (0,5,8),true,(29593/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,4, true⟩,[10, 249, 33, 263, 46, 240, 31],⟨areaIndex (1,4,8),false,(68409/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[11, 250, 34, 264, 194, 268],⟨areaIndex (2,3,8),false,(606381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[12, 251, 35, 265, 9, 45],⟨areaIndex (2,4,8),false,(580471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[13, 252, 36, 266, 271, 15],⟨areaIndex (3,5,8),true,(1727/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[14, 253, 37, 267, 58, 15],⟨areaIndex (4,5,8),true,(174631/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[28, 256],⟨areaIndex (1,4,5),true,(697941/1000000)⟩⟩, .regular ⟨.polynomial 63,[29, 257],⟨areaIndex (2,4,5),true,(697941/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(697941/1000000)⟩, ⟨areaIndex (1,4,5),true,(697941/1000000)⟩, ⟨areaIndex (4,5,8),true,(174631/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(1727/10000)⟩, ⟨areaIndex (2,4,8),false,(580471/1000000)⟩, ⟨areaIndex (2,3,8),false,(606381/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(68409/125000)⟩, ⟨areaIndex (0,5,8),true,(29593/200000)⟩, ⟨areaIndex (3,7,9),true,(139413/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(102159/1000000)⟩, ⟨areaIndex (0,1,7),true,(3991/20000)⟩, ⟨areaIndex (4,5,7),true,(41743/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 0,[10, 290, 281],⟨areaIndex (0,1,4),true,(7711/20000)⟩⟩, .regular ⟨.polynomial 58,[8, 37, 257],⟨areaIndex (0,5,9),true,(266697/500000)⟩⟩,
   .regular ⟨.polynomial 1,[11, 15, 258],⟨areaIndex (1,5,9),true,(410367/1000000)⟩⟩, .regular ⟨.polynomial 41,[40, 11, 260],⟨areaIndex (3,5,9),true,(5037/12500)⟩⟩,
   .regular ⟨.polynomial 42,[267, 12, 259],⟨areaIndex (3,8,9),true,(325413/1000000)⟩⟩, .regular ⟨.polynomial 43,[16, 38, 262],⟨areaIndex (4,5,9),true,(206899/500000)⟩⟩,
   .regular ⟨.polynomial 3,[310, 56, 304, 291, 258],⟨areaIndex (1,2,4),true,(75769/500000)⟩⟩, .regular ⟨.polynomial 44,[311, 27, 22, 292, 259],⟨areaIndex (1,2,5),true,(147491/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 282, 293, 283, 25],⟨areaIndex (1,2,3),true,(33163/250000)⟩⟩, .regular ⟨.polynomial 5,[55, 29, 283, 9, 209],⟨areaIndex (2,4,9),true,(62423/500000)⟩⟩,
   .regular ⟨.polynomial 45,[309, 5, 39, 284, 15],⟨areaIndex (0,3,9),true,(69207/250000)⟩⟩, .regular ⟨.polynomial 8,[2, 7, 294, 285, 211],⟨areaIndex (1,3,9),true,(65047/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(65047/500000)⟩, ⟨areaIndex (0,3,9),true,(69207/250000)⟩, ⟨areaIndex (2,4,9),true,(62423/500000)⟩,
   ⟨areaIndex (1,2,3),true,(33163/250000)⟩, ⟨areaIndex (1,2,5),true,(147491/1000000)⟩, ⟨areaIndex (1,2,4),true,(75769/500000)⟩,
   ⟨areaIndex (4,5,9),true,(206899/500000)⟩, ⟨areaIndex (3,8,9),true,(325413/1000000)⟩, ⟨areaIndex (3,5,9),true,(5037/12500)⟩,
   ⟨areaIndex (1,5,9),true,(410367/1000000)⟩, ⟨areaIndex (0,5,9),true,(266697/500000)⟩, ⟨areaIndex (0,1,4),true,(7711/20000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 9,[310, 293, 302, 5, 266],⟨areaIndex (2,4,7),true,(117971/1000000)⟩⟩, .regular ⟨.polynomial 59,[13, 279, 3, 281, 29],⟨areaIndex (2,3,4),true,(125477/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[29, 17, 308, 284, 214],⟨areaIndex (0,5,8),true,(7449/50000)⟩⟩, .regular ⟨.polynomial 47,[7, 17, 16, 285, 29],⟨areaIndex (1,5,8),true,(51741/500000)⟩⟩,
   .regular ⟨.polynomial 60,[216, 32, 36, 284, 16],⟨areaIndex (3,5,9),false,(740499/1000000)⟩⟩, .regular ⟨.polynomial 48,[292, 273, 287, 13, 34],⟨areaIndex (3,5,8),true,(6917/40000)⟩⟩,
   .regular ⟨.polynomial 13,[18, 274, 288, 12, 35],⟨areaIndex (4,5,8),true,(87627/500000)⟩⟩, .regular ⟨.polynomial 49,[289, 8, 275, 318, 39, 48, 270],⟨areaIndex (2,8,9),true,(26123/125000)⟩⟩,
   .regular ⟨.polynomial 15,[41, 309, 278, 318, 290, 310, 269],⟨areaIndex (2,7,8),true,(33767/250000)⟩⟩, .regular ⟨.polynomial 18,[17, 14, 41, 305, 295, 22, 221],⟨areaIndex (1,4,9),true,(20257/100000)⟩⟩,
   .regular ⟨.polynomial 19,[280, 306, 285, 23, 4, 303, 28],⟨areaIndex (3,5,7),true,(34629/200000)⟩⟩, .regular ⟨.polynomial 50,[52, 43, 18, 38, 12, 293, 223],⟨areaIndex (0,8,9),true,(60557/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(60557/200000)⟩, ⟨areaIndex (3,5,7),true,(34629/200000)⟩, ⟨areaIndex (1,4,9),true,(20257/100000)⟩,
   ⟨areaIndex (2,7,8),true,(33767/250000)⟩, ⟨areaIndex (2,8,9),true,(26123/125000)⟩, ⟨areaIndex (4,5,8),true,(87627/500000)⟩,
   ⟨areaIndex (3,5,8),true,(6917/40000)⟩, ⟨areaIndex (3,5,9),false,(740499/1000000)⟩, ⟨areaIndex (1,5,8),true,(51741/500000)⟩,
   ⟨areaIndex (0,5,8),true,(7449/50000)⟩, ⟨areaIndex (2,3,4),true,(125477/1000000)⟩, ⟨areaIndex (2,4,7),true,(117971/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 51,[50, 44, 19, 16, 12, 294, 224],⟨areaIndex (1,8,9),true,(221227/1000000)⟩⟩, .regular ⟨.polynomial 52,[21, 12, 45, 292, 299, 36, 225],⟨areaIndex (4,7,9),true,(113819/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[25, 283, 307, 24, 316, 23, 42],⟨areaIndex (0,1,7),true,(202723/1000000)⟩⟩, .regular ⟨.polynomial 22,[320, 283, 290, 25, 56, 284, 10],⟨areaIndex (0,7,8),true,(11597/100000)⟩⟩,
   .regular ⟨.polynomial 66,[312, 285, 295, 25, 309, 24, 44],⟨areaIndex (1,3,7),true,(14661/100000)⟩⟩, .regular ⟨.polynomial 53,[310, 285, 59, 26, 54, 286, 45],⟨areaIndex (1,7,8),true,(128297/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[16, 288, 298, 9, 30, 293, 230],⟨areaIndex (4,7,8),true,(98279/1000000)⟩⟩, .regular ⟨.polynomial 24,[4, 321, 312],⟨areaIndex (0,1,4),true,(388723/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[325, 4, 295],⟨areaIndex (0,3,8),true,(30197/100000)⟩⟩, .regular ⟨.polynomial 55,[322, 18, 14],⟨areaIndex (0,4,5),true,(208617/500000)⟩⟩,
   .regular ⟨.polynomial 64,[19, 10, 290],⟨areaIndex (0,5,9),true,(108953/200000)⟩⟩, .regular ⟨.polynomial 26,[6, 5, 298],⟨areaIndex (1,3,8),true,(367907/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(367907/1000000)⟩, ⟨areaIndex (0,5,9),true,(108953/200000)⟩, ⟨areaIndex (0,4,5),true,(208617/500000)⟩,
   ⟨areaIndex (0,3,8),true,(30197/100000)⟩, ⟨areaIndex (0,1,4),true,(388723/1000000)⟩, ⟨areaIndex (4,7,8),true,(98279/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(128297/1000000)⟩, ⟨areaIndex (1,3,7),true,(14661/100000)⟩, ⟨areaIndex (0,7,8),true,(11597/100000)⟩,
   ⟨areaIndex (0,1,7),true,(202723/1000000)⟩, ⟨areaIndex (4,7,9),true,(113819/1000000)⟩, ⟨areaIndex (1,8,9),true,(221227/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 27,[317, 6, 5],⟨areaIndex (1,4,8),true,(39947/125000)⟩⟩, .regular ⟨.polynomial 56,[21, 7, 295],⟨areaIndex (1,5,7),true,(324779/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[25, 17, 7],⟨areaIndex (2,4,8),true,(175659/500000)⟩⟩, .regular ⟨.polynomial 33,[309, 19, 295],⟨areaIndex (2,5,9),true,(49373/125000)⟩⟩,
   .regular ⟨.polynomial 35,[51, 14, 297],⟨areaIndex (4,5,9),true,(207767/500000)⟩⟩, .regular ⟨.polynomial 36,[0],⟨areaIndex (2,5,9),false,(292233/500000)⟩⟩,
   .regular ⟨.polynomial 36,[2],⟨areaIndex (4,5,9),false,(75627/125000)⟩⟩, .regular ⟨.polynomial 57,[9],⟨areaIndex (0,2,5),true,(208617/500000)⟩⟩,
   .regular ⟨.polynomial 62,[30],⟨areaIndex (2,4,5),false,(874523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[292, 56, 7, 326, 36, 31, 320],⟨areaIndex (2,3,7),true,(37449/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[51, 309, 25, 0, 46, 314, 27],⟨areaIndex (4,5,7),true,(105589/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[2, 28, 317, 8, 39, 48],⟨areaIndex (1,5,8),true,(51889/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(51889/500000)⟩, ⟨areaIndex (4,5,7),true,(105589/500000)⟩, ⟨areaIndex (2,3,7),true,(37449/200000)⟩,
   ⟨areaIndex (2,4,5),false,(874523/1000000)⟩, ⟨areaIndex (0,2,5),true,(208617/500000)⟩, ⟨areaIndex (4,5,9),false,(75627/125000)⟩,
   ⟨areaIndex (2,5,9),false,(292233/500000)⟩, ⟨areaIndex (4,5,9),true,(207767/500000)⟩, ⟨areaIndex (2,5,9),true,(49373/125000)⟩,
   ⟨areaIndex (2,4,8),true,(175659/500000)⟩, ⟨areaIndex (1,5,7),true,(324779/1000000)⟩, ⟨areaIndex (1,4,8),true,(39947/125000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[52, 17, 27, 35, 322, 314, 43],⟨areaIndex (3,7,9),true,(70117/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[7, 305, 29, 319, 5, 14],⟨areaIndex (0,5,8),true,(9567/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,4, true⟩,[8, 306, 30, 320, 43, 297, 28],⟨areaIndex (1,4,8),false,(543761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[9, 307, 31, 321, 251, 325],⟨areaIndex (2,3,8),false,(603559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[10, 308, 32, 322, 7, 42],⟨areaIndex (2,4,8),false,(576351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[11, 309, 33, 323, 53, 12],⟨areaIndex (4,5,8),true,(7087/40000)⟩⟩,
   .regular ⟨.polynomial 39,[23, 312],⟨areaIndex (1,4,5),true,(698129/1000000)⟩⟩, .regular ⟨.polynomial 63,[24, 313],⟨areaIndex (2,4,5),true,(698129/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[6, 32, 312],⟨areaIndex (0,5,9),true,(548857/1000000)⟩⟩, .regular ⟨.polynomial 1,[9, 32, 313],⟨areaIndex (1,5,9),true,(83601/200000)⟩⟩,
   .regular ⟨.polynomial 41,[35, 9, 315],⟨areaIndex (3,5,9),true,(406379/1000000)⟩⟩, .regular ⟨.polynomial 42,[322, 10, 314],⟨areaIndex (3,8,9),true,(163117/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(163117/500000)⟩, ⟨areaIndex (3,5,9),true,(406379/1000000)⟩, ⟨areaIndex (1,5,9),true,(83601/200000)⟩,
   ⟨areaIndex (0,5,9),true,(548857/1000000)⟩, ⟨areaIndex (2,4,5),true,(698129/1000000)⟩, ⟨areaIndex (1,4,5),true,(698129/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(7087/40000)⟩, ⟨areaIndex (2,4,8),false,(576351/1000000)⟩, ⟨areaIndex (2,3,8),false,(603559/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(543761/1000000)⟩, ⟨areaIndex (0,5,8),true,(9567/62500)⟩, ⟨areaIndex (3,7,9),true,(70117/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 43,[13, 34, 317],⟨areaIndex (4,5,9),true,(417997/1000000)⟩⟩, .regular ⟨.polynomial 3,[365, 51, 359, 346, 313],⟨areaIndex (1,2,4),true,(7591/50000)⟩⟩,
   .regular ⟨.polynomial 44,[366, 22, 18, 347, 314],⟨areaIndex (1,2,5),true,(149953/1000000)⟩⟩, .regular ⟨.polynomial 4,[0, 337, 348, 338, 21],⟨areaIndex (1,2,3),true,(134289/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[50, 24, 338, 8, 264],⟨areaIndex (2,4,9),true,(63113/500000)⟩⟩, .regular ⟨.polynomial 45,[364, 5, 32, 339, 13],⟨areaIndex (0,3,9),true,(139737/500000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 7, 349, 340, 266],⟨areaIndex (1,3,9),true,(131327/1000000)⟩⟩, .regular ⟨.polynomial 9,[365, 348, 357, 5, 321],⟨areaIndex (2,4,7),true,(11801/100000)⟩⟩,
   .regular ⟨.polynomial 59,[12, 334, 3, 336, 25],⟨areaIndex (2,3,4),true,(25343/200000)⟩⟩, .regular ⟨.polynomial 11,[25, 325, 12, 339, 27],⟨areaIndex (0,5,8),true,(38431/250000)⟩⟩,
   .regular ⟨.polynomial 47,[7, 16, 15, 340, 25],⟨areaIndex (1,5,8),true,(104621/1000000)⟩⟩, .regular ⟨.polynomial 60,[271, 28, 31, 339, 15],⟨areaIndex (3,5,9),false,(183353/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(183353/250000)⟩, ⟨areaIndex (1,5,8),true,(104621/1000000)⟩, ⟨areaIndex (0,5,8),true,(38431/250000)⟩,
   ⟨areaIndex (2,3,4),true,(25343/200000)⟩, ⟨areaIndex (2,4,7),true,(11801/100000)⟩, ⟨areaIndex (1,3,9),true,(131327/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(139737/500000)⟩, ⟨areaIndex (2,4,9),true,(63113/500000)⟩, ⟨areaIndex (1,2,3),true,(134289/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(149953/1000000)⟩, ⟨areaIndex (1,2,4),true,(7591/50000)⟩, ⟨areaIndex (4,5,9),true,(417997/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 48,[347, 328, 342, 13, 30],⟨areaIndex (3,5,8),true,(175091/1000000)⟩⟩, .regular ⟨.polynomial 13,[17, 329, 343, 12, 31],⟨areaIndex (4,5,8),true,(177597/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[344, 8, 330, 373, 34, 41, 325],⟨areaIndex (2,8,9),true,(106583/500000)⟩⟩, .regular ⟨.polynomial 18,[16, 13, 35, 359, 349, 20, 275],⟨areaIndex (1,4,9),true,(25509/125000)⟩⟩,
   .regular ⟨.polynomial 19,[334, 360, 339, 21, 3, 357, 25],⟨areaIndex (3,5,7),true,(87333/500000)⟩⟩, .regular ⟨.polynomial 50,[44, 37, 17, 33, 11, 347, 277],⟨areaIndex (0,8,9),true,(310231/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[42, 38, 18, 15, 11, 348, 278],⟨areaIndex (1,8,9),true,(227619/1000000)⟩⟩, .regular ⟨.polynomial 52,[20, 11, 39, 346, 353, 32, 279],⟨areaIndex (4,7,9),true,(115027/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[48, 337, 361, 23, 370, 22, 37],⟨areaIndex (0,1,7),true,(208373/1000000)⟩⟩, .regular ⟨.polynomial 22,[374, 337, 344, 24, 48, 338, 9],⟨areaIndex (0,7,8),true,(119681/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[366, 339, 349, 24, 363, 23, 39],⟨areaIndex (1,3,7),true,(5979/40000)⟩⟩, .regular ⟨.polynomial 53,[364, 339, 52, 25, 46, 340, 40],⟨areaIndex (1,7,8),true,(131319/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(131319/1000000)⟩, ⟨areaIndex (1,3,7),true,(5979/40000)⟩, ⟨areaIndex (0,7,8),true,(119681/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(208373/1000000)⟩, ⟨areaIndex (4,7,9),true,(115027/1000000)⟩, ⟨areaIndex (1,8,9),true,(227619/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(310231/1000000)⟩, ⟨areaIndex (3,5,7),true,(87333/500000)⟩, ⟨areaIndex (1,4,9),true,(25509/125000)⟩,
   ⟨areaIndex (2,8,9),true,(106583/500000)⟩, ⟨areaIndex (4,5,8),true,(177597/1000000)⟩, ⟨areaIndex (3,5,8),true,(175091/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 67,[16, 340, 53, 44, 45, 341, 41],⟨areaIndex (2,7,8),true,(8519/62500)⟩⟩, .regular ⟨.polynomial 23,[16, 343, 353, 0, 29, 348, 285],⟨areaIndex (4,7,8),true,(12319/125000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 376, 367],⟨areaIndex (0,1,4),true,(394373/1000000)⟩⟩, .regular ⟨.polynomial 25,[380, 5, 350],⟨areaIndex (0,3,8),true,(305681/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[377, 18, 14],⟨areaIndex (0,4,5),true,(424321/1000000)⟩⟩, .regular ⟨.polynomial 64,[19, 11, 345],⟨areaIndex (0,5,9),true,(111391/200000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 6, 353],⟨areaIndex (1,3,8),true,(186897/500000)⟩⟩, .regular ⟨.polynomial 27,[372, 7, 5],⟨areaIndex (1,4,8),true,(322871/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[21, 8, 350],⟨areaIndex (1,5,7),true,(16447/50000)⟩⟩, .regular ⟨.polynomial 31,[25, 8, 7],⟨areaIndex (2,4,8),true,(176433/500000)⟩⟩,
   .regular ⟨.polynomial 33,[364, 19, 350],⟨areaIndex (2,5,9),true,(199583/500000)⟩⟩, .regular ⟨.polynomial 35,[48, 15, 352],⟨areaIndex (4,5,9),true,(83841/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(83841/200000)⟩, ⟨areaIndex (2,5,9),true,(199583/500000)⟩, ⟨areaIndex (2,4,8),true,(176433/500000)⟩,
   ⟨areaIndex (1,5,7),true,(16447/50000)⟩, ⟨areaIndex (1,4,8),true,(322871/1000000)⟩, ⟨areaIndex (1,3,8),true,(186897/500000)⟩,
   ⟨areaIndex (0,5,9),true,(111391/200000)⟩, ⟨areaIndex (0,4,5),true,(424321/1000000)⟩, ⟨areaIndex (0,3,8),true,(305681/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(394373/1000000)⟩, ⟨areaIndex (4,7,8),true,(12319/125000)⟩, ⟨areaIndex (2,7,8),true,(8519/62500)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 36,[0],⟨areaIndex (2,5,9),false,(116159/200000)⟩⟩, .regular ⟨.polynomial 36,[2],⟨areaIndex (4,5,9),false,(300417/500000)⟩⟩,
   .regular ⟨.polynomial 57,[9],⟨areaIndex (0,2,5),true,(424321/1000000)⟩⟩, .regular ⟨.polynomial 62,[30],⟨areaIndex (2,4,5),false,(174657/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[347, 53, 7, 381, 36, 31, 375],⟨areaIndex (2,3,7),true,(47117/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[49, 364, 16, 0, 45, 369, 27],⟨areaIndex (4,5,7),true,(106329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[2, 28, 372, 8, 39, 47],⟨areaIndex (1,5,8),true,(52421/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[50, 17, 18, 35, 377, 369, 43],⟨areaIndex (3,7,9),true,(28151/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[7, 360, 29, 374, 5, 14],⟨areaIndex (0,5,8),true,(157127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,4, true⟩,[8, 361, 30, 375, 43, 352, 29],⟨areaIndex (1,4,8),false,(541349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[9, 362, 31, 376, 306, 380],⟨areaIndex (2,3,8),false,(601641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[10, 363, 32, 377, 7, 42],⟨areaIndex (2,4,8),false,(573403/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(573403/1000000)⟩, ⟨areaIndex (2,3,8),false,(601641/1000000)⟩, ⟨areaIndex (1,4,8),false,(541349/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(157127/1000000)⟩, ⟨areaIndex (3,7,9),true,(28151/200000)⟩, ⟨areaIndex (1,5,8),true,(52421/500000)⟩,
   ⟨areaIndex (4,5,7),true,(106329/500000)⟩, ⟨areaIndex (2,3,7),true,(47117/250000)⟩, ⟨areaIndex (2,4,5),false,(174657/200000)⟩,
   ⟨areaIndex (0,2,5),true,(424321/1000000)⟩, ⟨areaIndex (4,5,9),false,(300417/500000)⟩, ⟨areaIndex (2,5,9),false,(116159/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[11, 364, 33, 378, 52, 12],⟨areaIndex (4,5,8),true,(178913/1000000)⟩⟩, .regular ⟨.polynomial 39,[23, 367],⟨areaIndex (1,4,5),true,(349201/500000)⟩⟩,
   .regular ⟨.polynomial 63,[24, 368],⟨areaIndex (2,4,5),true,(349201/500000)⟩⟩, .regular ⟨.polynomial 58,[6, 33, 367],⟨areaIndex (0,5,9),true,(280179/500000)⟩⟩,
   .regular ⟨.polynomial 1,[9, 33, 368],⟨areaIndex (1,5,9),true,(425461/1000000)⟩⟩, .regular ⟨.polynomial 41,[36, 9, 370],⟨areaIndex (3,5,9),true,(408421/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[377, 10, 369],⟨areaIndex (3,8,9),true,(65351/200000)⟩⟩, .regular ⟨.polynomial 43,[13, 35, 372],⟨areaIndex (4,5,9),true,(84137/200000)⟩⟩,
   .regular ⟨.polynomial 3,[420, 51, 414, 401, 368],⟨areaIndex (1,2,4),true,(6083/40000)⟩⟩, .regular ⟨.polynomial 44,[421, 22, 18, 402, 369],⟨areaIndex (1,2,5),true,(152033/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 392, 403, 393, 21],⟨areaIndex (1,2,3),true,(135471/1000000)⟩⟩, .regular ⟨.polynomial 5,[50, 24, 393, 8, 319],⟨areaIndex (2,4,9),true,(127377/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(127377/1000000)⟩, ⟨areaIndex (1,2,3),true,(135471/1000000)⟩, ⟨areaIndex (1,2,5),true,(152033/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(6083/40000)⟩, ⟨areaIndex (4,5,9),true,(84137/200000)⟩, ⟨areaIndex (3,8,9),true,(65351/200000)⟩,
   ⟨areaIndex (3,5,9),true,(408421/1000000)⟩, ⟨areaIndex (1,5,9),true,(425461/1000000)⟩, ⟨areaIndex (0,5,9),true,(280179/500000)⟩,
   ⟨areaIndex (2,4,5),true,(349201/500000)⟩, ⟨areaIndex (1,4,5),true,(349201/500000)⟩, ⟨areaIndex (4,5,8),true,(178913/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 45,[419, 5, 32, 394, 13],⟨areaIndex (0,3,9),true,(8791/31250)⟩⟩, .regular ⟨.polynomial 9,[419, 402, 411, 4, 375],⟨areaIndex (2,4,7),true,(23609/200000)⟩⟩,
   .regular ⟨.polynomial 59,[11, 388, 2, 390, 24],⟨areaIndex (2,3,4),true,(63909/500000)⟩⟩, .regular ⟨.polynomial 11,[24, 379, 11, 393, 26],⟨areaIndex (0,5,8),true,(19709/125000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 15, 14, 394, 24],⟨areaIndex (1,5,8),true,(105523/1000000)⟩⟩, .regular ⟨.polynomial 60,[325, 27, 30, 393, 14],⟨areaIndex (3,5,9),false,(363569/500000)⟩⟩,
   .regular ⟨.polynomial 48,[401, 382, 396, 12, 29],⟨areaIndex (3,5,8),true,(7061/40000)⟩⟩, .regular ⟨.polynomial 13,[16, 383, 397, 11, 30],⟨areaIndex (4,5,8),true,(89597/500000)⟩⟩,
   .regular ⟨.polynomial 68,[413, 14, 15, 402, 31],⟨areaIndex (1,3,9),true,(5341/40000)⟩⟩, .regular ⟨.polynomial 49,[399, 8, 385, 428, 34, 41, 380],⟨areaIndex (2,8,9),true,(216519/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[16, 13, 35, 414, 404, 20, 330],⟨areaIndex (1,4,9),true,(205239/1000000)⟩⟩, .regular ⟨.polynomial 19,[389, 415, 394, 21, 4, 412, 25],⟨areaIndex (3,5,7),true,(175737/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(175737/1000000)⟩, ⟨areaIndex (1,4,9),true,(205239/1000000)⟩, ⟨areaIndex (2,8,9),true,(216519/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(5341/40000)⟩, ⟨areaIndex (4,5,8),true,(89597/500000)⟩, ⟨areaIndex (3,5,8),true,(7061/40000)⟩,
   ⟨areaIndex (3,5,9),false,(363569/500000)⟩, ⟨areaIndex (1,5,8),true,(105523/1000000)⟩, ⟨areaIndex (0,5,8),true,(19709/125000)⟩,
   ⟨areaIndex (2,3,4),true,(63909/500000)⟩, ⟨areaIndex (2,4,7),true,(23609/200000)⟩, ⟨areaIndex (0,3,9),true,(8791/31250)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 50,[44, 37, 17, 33, 11, 402, 332],⟨areaIndex (0,8,9),true,(158119/500000)⟩⟩, .regular ⟨.polynomial 51,[42, 38, 18, 15, 4, 403, 333],⟨areaIndex (1,8,9),true,(232967/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[20, 12, 39, 401, 408, 32, 334],⟨areaIndex (4,7,9),true,(115889/1000000)⟩⟩, .regular ⟨.polynomial 65,[48, 392, 416, 23, 425, 22, 37],⟨areaIndex (0,1,7),true,(3338/15625)⟩⟩,
   .regular ⟨.polynomial 22,[429, 392, 399, 24, 48, 393, 10],⟨areaIndex (0,7,8),true,(122659/1000000)⟩⟩, .regular ⟨.polynomial 66,[421, 394, 404, 24, 418, 23, 39],⟨areaIndex (1,3,7),true,(30397/200000)⟩⟩,
   .regular ⟨.polynomial 53,[419, 394, 52, 25, 46, 395, 40],⟨areaIndex (1,7,8),true,(33539/250000)⟩⟩, .regular ⟨.polynomial 67,[17, 395, 53, 44, 45, 396, 41],⟨areaIndex (2,7,8),true,(138363/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[17, 398, 408, 0, 29, 403, 340],⟨areaIndex (4,7,8),true,(12363/125000)⟩⟩, .regular ⟨.polynomial 24,[5, 431, 422],⟨areaIndex (0,1,4),true,(24977/62500)⟩⟩,
   .regular ⟨.polynomial 25,[435, 5, 405],⟨areaIndex (0,3,8),true,(308659/1000000)⟩⟩, .regular ⟨.polynomial 55,[432, 19, 15],⟨areaIndex (0,4,5),true,(214933/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(214933/500000)⟩, ⟨areaIndex (0,3,8),true,(308659/1000000)⟩, ⟨areaIndex (0,1,4),true,(24977/62500)⟩,
   ⟨areaIndex (4,7,8),true,(12363/125000)⟩, ⟨areaIndex (2,7,8),true,(138363/1000000)⟩, ⟨areaIndex (1,7,8),true,(33539/250000)⟩,
   ⟨areaIndex (1,3,7),true,(30397/200000)⟩, ⟨areaIndex (0,7,8),true,(122659/1000000)⟩, ⟨areaIndex (0,1,7),true,(3338/15625)⟩,
   ⟨areaIndex (4,7,9),true,(115889/1000000)⟩, ⟨areaIndex (1,8,9),true,(232967/1000000)⟩, ⟨areaIndex (0,8,9),true,(158119/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 64,[20, 11, 400],⟨areaIndex (0,5,9),true,(56691/100000)⟩⟩, .regular ⟨.polynomial 26,[7, 6, 408],⟨areaIndex (1,3,8),true,(379141/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[427, 7, 5],⟨areaIndex (1,4,8),true,(16303/50000)⟩⟩, .regular ⟨.polynomial 56,[22, 8, 405],⟨areaIndex (1,5,7),true,(332679/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[26, 8, 7],⟨areaIndex (2,4,8),true,(22207/62500)⟩⟩, .regular ⟨.polynomial 33,[419, 19, 405],⟨areaIndex (2,5,9),true,(402519/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[48, 15, 407],⟨areaIndex (4,5,9),true,(421547/1000000)⟩⟩, .regular ⟨.polynomial 36,[0],⟨areaIndex (2,5,9),false,(578453/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[2],⟨areaIndex (4,5,9),false,(597481/1000000)⟩⟩, .regular ⟨.polynomial 57,[9],⟨areaIndex (0,2,5),true,(214933/500000)⟩⟩,
   .regular ⟨.polynomial 62,[31],⟨areaIndex (2,4,5),false,(436091/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[402, 53, 7, 436, 36, 32, 430],⟨areaIndex (2,3,7),true,(94743/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(94743/500000)⟩, ⟨areaIndex (2,4,5),false,(436091/500000)⟩, ⟨areaIndex (0,2,5),true,(214933/500000)⟩,
   ⟨areaIndex (4,5,9),false,(597481/1000000)⟩, ⟨areaIndex (2,5,9),false,(578453/1000000)⟩, ⟨areaIndex (4,5,9),true,(421547/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(402519/1000000)⟩, ⟨areaIndex (2,4,8),true,(22207/62500)⟩, ⟨areaIndex (1,5,7),true,(332679/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(16303/50000)⟩, ⟨areaIndex (1,3,8),true,(379141/1000000)⟩, ⟨areaIndex (0,5,9),true,(56691/100000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[49, 419, 16, 0, 45, 424, 28],⟨areaIndex (4,5,7),true,(6679/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[2, 29, 427, 8, 39, 47],⟨areaIndex (1,5,8),true,(21141/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[50, 17, 18, 36, 432, 424, 43],⟨areaIndex (3,7,9),true,(70561/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[7, 415, 29, 429, 5, 14],⟨areaIndex (0,5,8),true,(32051/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,4, true⟩,[8, 416, 30, 430, 43, 407, 29],⟨areaIndex (1,4,8),false,(134937/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[9, 417, 31, 431, 361, 435],⟨areaIndex (2,3,8),false,(120081/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[10, 418, 32, 432, 7, 42],⟨areaIndex (2,4,8),false,(71407/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[11, 419, 33, 433, 52, 12],⟨areaIndex (4,5,8),true,(90029/500000)⟩⟩,
   .regular ⟨.polynomial 39,[23, 422],⟨areaIndex (1,4,5),true,(349377/500000)⟩⟩, .regular ⟨.polynomial 63,[24, 423],⟨areaIndex (2,4,5),true,(349377/500000)⟩⟩,
   .regular ⟨.polynomial 58,[6, 33, 422],⟨areaIndex (0,5,9),true,(569493/1000000)⟩⟩, .regular ⟨.polynomial 1,[9, 33, 423],⟨areaIndex (1,5,9),true,(53959/125000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(53959/125000)⟩, ⟨areaIndex (0,5,9),true,(569493/1000000)⟩, ⟨areaIndex (2,4,5),true,(349377/500000)⟩,
   ⟨areaIndex (1,4,5),true,(349377/500000)⟩, ⟨areaIndex (4,5,8),true,(90029/500000)⟩, ⟨areaIndex (2,4,8),false,(71407/125000)⟩,
   ⟨areaIndex (2,3,8),false,(120081/200000)⟩, ⟨areaIndex (1,4,8),false,(134937/250000)⟩, ⟨areaIndex (0,5,8),true,(32051/200000)⟩,
   ⟨areaIndex (3,7,9),true,(70561/500000)⟩, ⟨areaIndex (1,5,8),true,(21141/200000)⟩, ⟨areaIndex (4,5,7),true,(6679/31250)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 41,[36, 9, 425],⟨areaIndex (3,5,9),true,(409859/1000000)⟩⟩, .regular ⟨.polynomial 42,[432, 10, 424],⟨areaIndex (3,8,9),true,(163561/500000)⟩⟩,
   .regular ⟨.polynomial 43,[13, 35, 427],⟨areaIndex (4,5,9),true,(422617/1000000)⟩⟩, .regular ⟨.polynomial 3,[475, 51, 469, 456, 423],⟨areaIndex (1,2,4),true,(152287/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[476, 22, 18, 457, 424],⟨areaIndex (1,2,5),true,(38419/250000)⟩⟩, .regular ⟨.polynomial 4,[0, 447, 458, 448, 21],⟨areaIndex (1,2,3),true,(136283/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[51, 24, 448, 8, 374],⟨areaIndex (2,4,9),true,(128371/1000000)⟩⟩, .regular ⟨.polynomial 45,[474, 5, 32, 449, 13],⟨areaIndex (0,3,9),true,(35327/125000)⟩⟩,
   .regular ⟨.polynomial 9,[474, 457, 466, 4, 430],⟨areaIndex (2,4,7),true,(4723/40000)⟩⟩, .regular ⟨.polynomial 59,[11, 443, 2, 445, 24],⟨areaIndex (2,3,4),true,(16093/125000)⟩⟩,
   .regular ⟨.polynomial 11,[24, 434, 11, 448, 26],⟨areaIndex (0,5,8),true,(16067/100000)⟩⟩, .regular ⟨.polynomial 47,[6, 15, 14, 449, 24],⟨areaIndex (1,5,8),true,(106233/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(106233/1000000)⟩, ⟨areaIndex (0,5,8),true,(16067/100000)⟩, ⟨areaIndex (2,3,4),true,(16093/125000)⟩,
   ⟨areaIndex (2,4,7),true,(4723/40000)⟩, ⟨areaIndex (0,3,9),true,(35327/125000)⟩, ⟨areaIndex (2,4,9),true,(128371/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(136283/1000000)⟩, ⟨areaIndex (1,2,5),true,(38419/250000)⟩, ⟨areaIndex (1,2,4),true,(152287/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(422617/1000000)⟩, ⟨areaIndex (3,8,9),true,(163561/500000)⟩, ⟨areaIndex (3,5,9),true,(409859/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 60,[380, 27, 30, 448, 14],⟨areaIndex (3,5,9),false,(721973/1000000)⟩⟩, .regular ⟨.polynomial 48,[456, 437, 451, 12, 29],⟨areaIndex (3,5,8),true,(177471/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[16, 438, 452, 11, 30],⟨areaIndex (4,5,8),true,(90143/500000)⟩⟩, .regular ⟨.polynomial 68,[468, 14, 15, 457, 31],⟨areaIndex (1,3,9),true,(2114/15625)⟩⟩,
   .regular ⟨.polynomial 49,[454, 8, 440, 483, 34, 41, 435],⟨areaIndex (2,8,9),true,(13701/62500)⟩⟩, .regular ⟨.polynomial 18,[16, 13, 35, 469, 459, 20, 385],⟨areaIndex (1,4,9),true,(206159/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[444, 470, 449, 21, 4, 467, 25],⟨areaIndex (3,5,7),true,(88241/500000)⟩⟩, .regular ⟨.polynomial 50,[44, 37, 17, 33, 11, 457, 387],⟨areaIndex (0,8,9),true,(64199/200000)⟩⟩,
   .regular ⟨.polynomial 51,[42, 38, 18, 15, 4, 458, 388],⟨areaIndex (1,8,9),true,(237557/1000000)⟩⟩, .regular ⟨.polynomial 52,[20, 12, 39, 456, 463, 32, 389],⟨areaIndex (4,7,9),true,(116543/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[48, 447, 471, 23, 480, 22, 37],⟨areaIndex (0,1,7),true,(109019/500000)⟩⟩, .regular ⟨.polynomial 22,[484, 447, 454, 24, 48, 448, 10],⟨areaIndex (0,7,8),true,(125097/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(125097/1000000)⟩, ⟨areaIndex (0,1,7),true,(109019/500000)⟩, ⟨areaIndex (4,7,9),true,(116543/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(237557/1000000)⟩, ⟨areaIndex (0,8,9),true,(64199/200000)⟩, ⟨areaIndex (3,5,7),true,(88241/500000)⟩,
   ⟨areaIndex (1,4,9),true,(206159/1000000)⟩, ⟨areaIndex (2,8,9),true,(13701/62500)⟩, ⟨areaIndex (1,3,9),true,(2114/15625)⟩,
   ⟨areaIndex (4,5,8),true,(90143/500000)⟩, ⟨areaIndex (3,5,8),true,(177471/1000000)⟩, ⟨areaIndex (3,5,9),false,(721973/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 66,[476, 449, 459, 24, 473, 23, 39],⟨areaIndex (1,3,7),true,(154029/1000000)⟩⟩, .regular ⟨.polynomial 53,[474, 449, 52, 25, 46, 450, 40],⟨areaIndex (1,7,8),true,(34171/250000)⟩⟩,
   .regular ⟨.polynomial 67,[17, 450, 53, 44, 45, 451, 41],⟨areaIndex (2,7,8),true,(28063/200000)⟩⟩, .regular ⟨.polynomial 23,[17, 453, 463, 0, 29, 458, 395],⟨areaIndex (4,7,8),true,(19847/200000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 486, 477],⟨areaIndex (0,1,4),true,(202019/500000)⟩⟩, .regular ⟨.polynomial 25,[490, 5, 460],⟨areaIndex (0,3,8),true,(311097/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[487, 19, 15],⟨areaIndex (0,4,5),true,(108489/250000)⟩⟩, .regular ⟨.polynomial 64,[20, 11, 455],⟨areaIndex (0,5,9),true,(114933/200000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 6, 463],⟨areaIndex (1,3,8),true,(383713/1000000)⟩⟩, .regular ⟨.polynomial 27,[482, 7, 5],⟨areaIndex (1,4,8),true,(328919/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[22, 8, 460],⟨areaIndex (1,5,7),true,(335917/1000000)⟩⟩, .regular ⟨.polynomial 31,[26, 8, 7],⟨areaIndex (2,4,8),true,(2861/8000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(2861/8000)⟩, ⟨areaIndex (1,5,7),true,(335917/1000000)⟩, ⟨areaIndex (1,4,8),true,(328919/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(383713/1000000)⟩, ⟨areaIndex (0,5,9),true,(114933/200000)⟩, ⟨areaIndex (0,4,5),true,(108489/250000)⟩,
   ⟨areaIndex (0,3,8),true,(311097/1000000)⟩, ⟨areaIndex (0,1,4),true,(202019/500000)⟩, ⟨areaIndex (4,7,8),true,(19847/200000)⟩,
   ⟨areaIndex (2,7,8),true,(28063/200000)⟩, ⟨areaIndex (1,7,8),true,(34171/250000)⟩, ⟨areaIndex (1,3,7),true,(154029/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 33,[474, 19, 460],⟨areaIndex (2,5,9),true,(12663/31250)⟩⟩, .regular ⟨.polynomial 35,[48, 15, 462],⟨areaIndex (4,5,9),true,(423271/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[0],⟨areaIndex (2,5,9),false,(576729/1000000)⟩⟩, .regular ⟨.polynomial 36,[2],⟨areaIndex (4,5,9),false,(18587/31250)⟩⟩,
   .regular ⟨.polynomial 57,[9],⟨areaIndex (0,2,5),true,(108489/250000)⟩⟩, .regular ⟨.polynomial 62,[31],⟨areaIndex (2,4,5),false,(108907/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[457, 53, 7, 491, 36, 32, 485],⟨areaIndex (2,3,7),true,(23787/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[49, 474, 16, 0, 45, 479, 28],⟨areaIndex (4,5,7),true,(214493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[2, 29, 482, 8, 39, 47],⟨areaIndex (1,5,8),true,(53193/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[50, 17, 18, 36, 487, 479, 43],⟨areaIndex (3,7,9),true,(141391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[7, 470, 29, 484, 5, 14],⟨areaIndex (0,5,8),true,(40661/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,4, true⟩,[8, 471, 30, 485, 43, 462, 29],⟨areaIndex (1,4,8),false,(134637/250000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(134637/250000)⟩, ⟨areaIndex (0,5,8),true,(40661/250000)⟩, ⟨areaIndex (3,7,9),true,(141391/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(53193/500000)⟩, ⟨areaIndex (4,5,7),true,(214493/1000000)⟩, ⟨areaIndex (2,3,7),true,(23787/125000)⟩,
   ⟨areaIndex (2,4,5),false,(108907/125000)⟩, ⟨areaIndex (0,2,5),true,(108489/250000)⟩, ⟨areaIndex (4,5,9),false,(18587/31250)⟩,
   ⟨areaIndex (2,5,9),false,(576729/1000000)⟩, ⟨areaIndex (4,5,9),true,(423271/1000000)⟩, ⟨areaIndex (2,5,9),true,(12663/31250)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[9, 472, 31, 486, 416, 490],⟨areaIndex (2,3,8),false,(599489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[10, 473, 32, 487, 7, 42],⟨areaIndex (2,4,8),false,(569569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[11, 474, 33, 488, 11],⟨areaIndex (2,8,9),false,(390729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[12, 475, 34, 489, 53, 13],⟨areaIndex (4,5,8),true,(180931/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[24, 478],⟨areaIndex (1,4,5),true,(139817/200000)⟩⟩, .regular ⟨.polynomial 63,[25, 479],⟨areaIndex (2,4,5),true,(139817/200000)⟩⟩,
   .regular ⟨.polynomial 58,[7, 34, 478],⟨areaIndex (0,5,9),true,(576639/1000000)⟩⟩, .regular ⟨.polynomial 1,[10, 34, 479],⟨areaIndex (1,5,9),true,(436943/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[13, 29, 487],⟨areaIndex (2,3,8),true,(423611/1000000)⟩⟩, .regular ⟨.polynomial 41,[38, 11, 482],⟨areaIndex (3,5,9),true,(410873/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[489, 12, 481],⟨areaIndex (3,8,9),true,(327391/1000000)⟩⟩, .regular ⟨.polynomial 43,[15, 37, 484],⟨areaIndex (4,5,9),true,(106009/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(106009/250000)⟩, ⟨areaIndex (3,8,9),true,(327391/1000000)⟩, ⟨areaIndex (3,5,9),true,(410873/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(423611/1000000)⟩, ⟨areaIndex (1,5,9),true,(436943/1000000)⟩, ⟨areaIndex (0,5,9),true,(576639/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(139817/200000)⟩, ⟨areaIndex (1,4,5),true,(139817/200000)⟩, ⟨areaIndex (4,5,8),true,(180931/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(390729/1000000)⟩, ⟨areaIndex (2,4,8),false,(569569/1000000)⟩, ⟨areaIndex (2,3,8),false,(599489/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 3,[532, 53, 526, 513, 480],⟨areaIndex (1,2,4),true,(152471/1000000)⟩⟩, .regular ⟨.polynomial 44,[533, 24, 20, 514, 481],⟨areaIndex (1,2,5),true,(154929/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 504, 515, 505, 23],⟨areaIndex (1,2,3),true,(136893/1000000)⟩⟩, .regular ⟨.polynomial 5,[53, 26, 505, 9, 431],⟨areaIndex (2,4,9),true,(129199/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[531, 5, 34, 506, 15],⟨areaIndex (0,3,9),true,(283619/1000000)⟩⟩, .regular ⟨.polynomial 9,[531, 514, 523, 4, 487],⟨areaIndex (2,4,7),true,(1181/10000)⟩⟩,
   .regular ⟨.polynomial 59,[12, 500, 2, 502, 26],⟨areaIndex (2,3,4),true,(129509/1000000)⟩⟩, .regular ⟨.polynomial 11,[26, 491, 12, 505, 28],⟨areaIndex (0,5,8),true,(81481/500000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 16, 15, 506, 26],⟨areaIndex (1,5,8),true,(21359/200000)⟩⟩, .regular ⟨.polynomial 60,[437, 29, 32, 505, 15],⟨areaIndex (3,5,9),false,(717773/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[16, 494, 508, 10, 31],⟨areaIndex (4,5,8),true,(45277/250000)⟩⟩, .regular ⟨.polynomial 70,[14, 495, 509, 12, 20],⟨areaIndex (3,5,8),true,(143/800)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(143/800)⟩, ⟨areaIndex (4,5,8),true,(45277/250000)⟩, ⟨areaIndex (3,5,9),false,(717773/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(21359/200000)⟩, ⟨areaIndex (0,5,8),true,(81481/500000)⟩, ⟨areaIndex (2,3,4),true,(129509/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(1181/10000)⟩, ⟨areaIndex (0,3,9),true,(283619/1000000)⟩, ⟨areaIndex (2,4,9),true,(129199/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(136893/1000000)⟩, ⟨areaIndex (1,2,5),true,(154929/1000000)⟩, ⟨areaIndex (1,2,4),true,(152471/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 68,[525, 14, 16, 514, 33],⟨areaIndex (1,3,9),true,(136713/1000000)⟩⟩, .regular ⟨.polynomial 49,[511, 8, 497, 540, 36, 43, 492],⟨areaIndex (2,8,9),true,(221417/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[16, 13, 37, 526, 516, 21, 442],⟨areaIndex (1,4,9),true,(206887/1000000)⟩⟩, .regular ⟨.polynomial 19,[501, 527, 506, 22, 3, 524, 27],⟨areaIndex (3,5,7),true,(177153/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[46, 39, 17, 35, 11, 514, 444],⟨areaIndex (0,8,9),true,(324709/1000000)⟩⟩, .regular ⟨.polynomial 51,[44, 40, 18, 15, 4, 515, 445],⟨areaIndex (1,8,9),true,(24137/100000)⟩⟩,
   .regular ⟨.polynomial 52,[20, 12, 41, 513, 520, 34, 446],⟨areaIndex (4,7,9),true,(117041/1000000)⟩⟩, .regular ⟨.polynomial 65,[50, 504, 528, 24, 537, 23, 39],⟨areaIndex (0,1,7),true,(110829/500000)⟩⟩,
   .regular ⟨.polynomial 22,[541, 504, 511, 25, 50, 505, 10],⟨areaIndex (0,7,8),true,(127071/1000000)⟩⟩, .regular ⟨.polynomial 53,[530, 505, 53, 25, 47, 506, 41],⟨areaIndex (1,7,8),true,(138871/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[16, 506, 54, 45, 46, 507, 42],⟨areaIndex (2,7,8),true,(141991/1000000)⟩⟩, .regular ⟨.polynomial 23,[16, 509, 519, 0, 29, 514, 451],⟨areaIndex (4,7,8),true,(99519/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(99519/1000000)⟩, ⟨areaIndex (2,7,8),true,(141991/1000000)⟩, ⟨areaIndex (1,7,8),true,(138871/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(127071/1000000)⟩, ⟨areaIndex (0,1,7),true,(110829/500000)⟩, ⟨areaIndex (4,7,9),true,(117041/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(24137/100000)⟩, ⟨areaIndex (0,8,9),true,(324709/1000000)⟩, ⟨areaIndex (3,5,7),true,(177153/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(206887/1000000)⟩, ⟨areaIndex (2,8,9),true,(221417/1000000)⟩, ⟨areaIndex (1,3,9),true,(136713/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 24,[4, 542, 533],⟨areaIndex (0,1,4),true,(203829/500000)⟩⟩, .regular ⟨.polynomial 25,[546, 4, 516],⟨areaIndex (0,3,8),true,(313071/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[543, 18, 15],⟨areaIndex (0,4,5),true,(43707/100000)⟩⟩, .regular ⟨.polynomial 64,[19, 10, 511],⟨areaIndex (0,5,9),true,(580671/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[537, 6, 4],⟨areaIndex (1,4,8),true,(33139/100000)⟩⟩, .regular ⟨.polynomial 56,[20, 7, 515],⟨areaIndex (1,5,7),true,(169333/500000)⟩⟩,
   .regular ⟨.polynomial 71,[33, 528, 18],⟨areaIndex (2,3,5),true,(695361/1000000)⟩⟩, .regular ⟨.polynomial 29,[48, 8, 522],⟨areaIndex (2,3,8),true,(425287/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[26, 9, 8],⟨areaIndex (2,4,8),true,(35961/100000)⟩⟩, .regular ⟨.polynomial 33,[531, 19, 517],⟨areaIndex (2,5,9),true,(407417/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[18, 48, 519],⟨areaIndex (3,5,9),true,(51443/125000)⟩⟩, .regular ⟨.polynomial 35,[51, 16, 520],⟨areaIndex (4,5,9),true,(212267/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(212267/500000)⟩, ⟨areaIndex (3,5,9),true,(51443/125000)⟩, ⟨areaIndex (2,5,9),true,(407417/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(35961/100000)⟩, ⟨areaIndex (2,3,8),true,(425287/1000000)⟩, ⟨areaIndex (2,3,5),true,(695361/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(169333/500000)⟩, ⟨areaIndex (1,4,8),true,(33139/100000)⟩, ⟨areaIndex (0,5,9),true,(580671/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(43707/100000)⟩, ⟨areaIndex (0,3,8),true,(313071/1000000)⟩, ⟨areaIndex (0,1,4),true,(203829/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 36,[0],⟨areaIndex (2,5,9),false,(287733/500000)⟩⟩, .regular ⟨.polynomial 36,[3],⟨areaIndex (4,5,9),false,(592583/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[11],⟨areaIndex (0,2,5),true,(43707/100000)⟩⟩, .regular ⟨.polynomial 62,[32],⟨areaIndex (2,4,5),false,(870491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[515, 56, 10, 549, 37, 33, 9],⟨areaIndex (2,3,7),true,(47773/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[52, 532, 18, 0, 47, 537, 30],⟨areaIndex (4,5,7),true,(53777/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[2, 31, 540, 9, 40, 49],⟨areaIndex (1,5,8),true,(106921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[53, 19, 20, 37, 545, 537, 44],⟨areaIndex (3,7,9),true,(177/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[7, 528, 30, 542, 5, 16],⟨areaIndex (0,5,8),true,(6579/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,4, true⟩,[8, 529, 31, 543, 44, 520, 30],⟨areaIndex (1,4,8),false,(537651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[9, 530, 32, 544, 474, 548],⟨areaIndex (2,3,8),false,(299407/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[10, 531, 33, 545, 10],⟨areaIndex (2,8,9),false,(194733/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(194733/500000)⟩, ⟨areaIndex (2,3,8),false,(299407/500000)⟩, ⟨areaIndex (1,4,8),false,(537651/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(6579/40000)⟩, ⟨areaIndex (3,7,9),true,(177/1250)⟩, ⟨areaIndex (1,5,8),true,(106921/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(53777/250000)⟩, ⟨areaIndex (2,3,7),true,(47773/250000)⟩, ⟨areaIndex (2,4,5),false,(870491/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(43707/100000)⟩, ⟨areaIndex (4,5,9),false,(592583/1000000)⟩, ⟨areaIndex (2,5,9),false,(287733/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[11, 532, 34, 546, 17, 13],⟨areaIndex (3,5,8),true,(44721/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[12, 533, 35, 547, 55, 13],⟨areaIndex (4,5,8),true,(36317/200000)⟩⟩,
   .regular ⟨.polynomial 39,[26, 536],⟨areaIndex (1,4,5),true,(699369/1000000)⟩⟩, .regular ⟨.polynomial 63,[27, 537],⟨areaIndex (2,4,5),true,(699369/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[7, 35, 536],⟨areaIndex (0,5,9),true,(72773/125000)⟩⟩, .regular ⟨.polynomial 1,[10, 35, 537],⟨areaIndex (1,5,9),true,(441291/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[22, 552, 5],⟨areaIndex (2,3,5),true,(697171/1000000)⟩⟩, .regular ⟨.polynomial 69,[14, 32, 546],⟨areaIndex (2,3,8),true,(426083/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[40, 12, 541],⟨areaIndex (3,5,9),true,(411753/1000000)⟩⟩, .regular ⟨.polynomial 42,[548, 13, 540],⟨areaIndex (3,8,9),true,(819/2500)⟩⟩,
   .regular ⟨.polynomial 43,[16, 39, 543],⟨areaIndex (4,5,9),true,(425149/1000000)⟩⟩, .regular ⟨.polynomial 3,[591, 55, 585, 572, 539],⟨areaIndex (1,2,4),true,(9539/62500)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(9539/62500)⟩, ⟨areaIndex (4,5,9),true,(425149/1000000)⟩, ⟨areaIndex (3,8,9),true,(819/2500)⟩,
   ⟨areaIndex (3,5,9),true,(411753/1000000)⟩, ⟨areaIndex (2,3,8),true,(426083/1000000)⟩, ⟨areaIndex (2,3,5),true,(697171/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(441291/1000000)⟩, ⟨areaIndex (0,5,9),true,(72773/125000)⟩, ⟨areaIndex (2,4,5),true,(699369/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(699369/1000000)⟩, ⟨areaIndex (4,5,8),true,(36317/200000)⟩, ⟨areaIndex (3,5,8),true,(44721/250000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 44,[592, 26, 21, 573, 540],⟨areaIndex (1,2,5),true,(155911/1000000)⟩⟩, .regular ⟨.polynomial 4,[0, 563, 574, 6, 24],⟨areaIndex (1,2,3),true,(27573/200000)⟩⟩,
   .regular ⟨.polynomial 5,[55, 28, 564, 10, 490],⟨areaIndex (2,4,9),true,(32471/250000)⟩⟩, .regular ⟨.polynomial 45,[590, 5, 37, 565, 16],⟨areaIndex (0,3,9),true,(71099/250000)⟩⟩,
   .regular ⟨.polynomial 9,[590, 573, 582, 4, 546],⟨areaIndex (2,4,7),true,(118121/1000000)⟩⟩, .regular ⟨.polynomial 59,[13, 559, 2, 561, 27],⟨areaIndex (2,3,4),true,(65071/500000)⟩⟩,
   .regular ⟨.polynomial 11,[27, 550, 13, 564, 29],⟨areaIndex (0,5,8),true,(164719/1000000)⟩⟩, .regular ⟨.polynomial 47,[6, 17, 16, 565, 27],⟨areaIndex (1,5,8),true,(107241/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[496, 30, 34, 564, 16],⟨areaIndex (3,5,9),false,(357167/500000)⟩⟩, .regular ⟨.polynomial 13,[17, 553, 567, 10, 32],⟨areaIndex (4,5,8),true,(181731/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[14, 554, 568, 12, 22],⟨areaIndex (3,5,8),true,(17997/100000)⟩⟩, .regular ⟨.polynomial 49,[569, 7, 555, 598, 37, 45, 550],⟨areaIndex (2,8,9),true,(55803/250000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(55803/250000)⟩, ⟨areaIndex (3,5,8),true,(17997/100000)⟩, ⟨areaIndex (4,5,8),true,(181731/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(357167/500000)⟩, ⟨areaIndex (1,5,8),true,(107241/1000000)⟩, ⟨areaIndex (0,5,8),true,(164719/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(65071/500000)⟩, ⟨areaIndex (2,4,7),true,(118121/1000000)⟩, ⟨areaIndex (0,3,9),true,(71099/250000)⟩,
   ⟨areaIndex (2,4,9),true,(32471/250000)⟩, ⟨areaIndex (1,2,3),true,(27573/200000)⟩, ⟨areaIndex (1,2,5),true,(155911/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 19,[558, 584, 563, 21, 1, 581, 26],⟨areaIndex (3,5,7),true,(177709/1000000)⟩⟩, .regular ⟨.polynomial 50,[47, 39, 15, 34, 9, 571, 501],⟨areaIndex (0,8,9),true,(65531/200000)⟩⟩,
   .regular ⟨.polynomial 52,[17, 9, 40, 569, 576, 32, 502],⟨areaIndex (4,7,9),true,(58727/500000)⟩⟩, .regular ⟨.polynomial 65,[50, 560, 584, 22, 593, 21, 37],⟨areaIndex (0,1,7),true,(112301/500000)⟩⟩,
   .regular ⟨.polynomial 22,[597, 560, 567, 23, 50, 561, 7],⟨areaIndex (0,7,8),true,(64331/500000)⟩⟩, .regular ⟨.polynomial 53,[586, 561, 53, 23, 48, 562, 39],⟨areaIndex (1,7,8),true,(70357/500000)⟩⟩,
   .regular ⟨.polynomial 67,[13, 562, 54, 44, 45, 563, 40],⟨areaIndex (2,7,8),true,(143397/1000000)⟩⟩, .regular ⟨.polynomial 23,[13, 565, 575, 0, 27, 570, 507],⟨areaIndex (4,7,8),true,(99757/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[4, 598, 589],⟨areaIndex (0,1,4),true,(205301/500000)⟩⟩, .regular ⟨.polynomial 25,[602, 4, 572],⟨areaIndex (0,3,8),true,(157331/500000)⟩⟩,
   .regular ⟨.polynomial 55,[599, 15, 12],⟨areaIndex (0,4,5),true,(8789/20000)⟩⟩, .regular ⟨.polynomial 73,[16, 6, 569],⟨areaIndex (0,5,7),true,(386381/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(386381/1000000)⟩, ⟨areaIndex (0,4,5),true,(8789/20000)⟩, ⟨areaIndex (0,3,8),true,(157331/500000)⟩,
   ⟨areaIndex (0,1,4),true,(205301/500000)⟩, ⟨areaIndex (4,7,8),true,(99757/1000000)⟩, ⟨areaIndex (2,7,8),true,(143397/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(70357/500000)⟩, ⟨areaIndex (0,7,8),true,(64331/500000)⟩, ⟨areaIndex (0,1,7),true,(112301/500000)⟩,
   ⟨areaIndex (4,7,9),true,(58727/500000)⟩, ⟨areaIndex (0,8,9),true,(65531/200000)⟩, ⟨areaIndex (3,5,7),true,(177709/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 64,[17, 10, 568],⟨areaIndex (0,5,9),true,(292687/500000)⟩⟩, .regular ⟨.polynomial 27,[594, 7, 5],⟨areaIndex (1,4,8),true,(333471/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[18, 8, 572],⟨areaIndex (1,5,7),true,(68191/200000)⟩⟩, .regular ⟨.polynomial 71,[31, 585, 16],⟨areaIndex (2,3,5),true,(699053/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[586, 9, 574],⟨areaIndex (2,5,7),true,(329397/1000000)⟩⟩, .regular ⟨.polynomial 33,[587, 17, 573],⟨areaIndex (2,5,9),true,(102303/250000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 46, 575],⟨areaIndex (3,5,9),true,(412309/1000000)⟩⟩, .regular ⟨.polynomial 35,[49, 16, 576],⟨areaIndex (4,5,9),true,(212781/500000)⟩⟩,
   .regular ⟨.polynomial 36,[0],⟨areaIndex (2,5,9),false,(287219/500000)⟩⟩, .regular ⟨.polynomial 36,[3],⟨areaIndex (4,5,9),false,(147697/250000)⟩⟩,
   .regular ⟨.polynomial 57,[11],⟨areaIndex (0,2,5),true,(8789/20000)⟩⟩, .regular ⟨.polynomial 38,[7],⟨areaIndex (3,4,5),false,(300947/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(300947/1000000)⟩, ⟨areaIndex (0,2,5),true,(8789/20000)⟩, ⟨areaIndex (4,5,9),false,(147697/250000)⟩,
   ⟨areaIndex (2,5,9),false,(287219/500000)⟩, ⟨areaIndex (4,5,9),true,(212781/500000)⟩, ⟨areaIndex (3,5,9),true,(412309/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(102303/250000)⟩, ⟨areaIndex (2,5,7),true,(329397/1000000)⟩, ⟨areaIndex (2,3,5),true,(699053/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(68191/200000)⟩, ⟨areaIndex (1,4,8),true,(333471/1000000)⟩, ⟨areaIndex (0,5,9),true,(292687/500000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[571, 54, 9, 605, 34, 30, 8],⟨areaIndex (2,3,7),true,(192137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[50, 588, 18, 0, 45, 593, 27],⟨areaIndex (4,5,7),true,(215643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[5, 582, 26, 596, 3, 13],⟨areaIndex (0,5,8),true,(41479/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[6, 583, 27, 597, 47, 7],⟨areaIndex (4,5,8),true,(182123/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(182123/1000000)⟩, ⟨areaIndex (0,5,8),true,(41479/250000)⟩, ⟨areaIndex (4,5,7),true,(215643/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(192137/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(205301/500000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,5),false,(869481/1000000)⟩, ⟨areaIndex (0,3,8),true,(157331/500000)⟩, ⟨areaIndex (0,5,7),true,(386381/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(41479/250000)⟩, ⟨areaIndex (0,7,8),true,(64331/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(699369/1000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(333471/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(699053/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(329397/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(102303/250000)⟩, ⟨areaIndex (3,4,5),false,(300947/1000000)⟩, ⟨areaIndex (3,5,9),true,(412309/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(819/2500)⟩, ⟨areaIndex (4,5,7),true,(215643/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(182123/1000000)⟩, ⟨areaIndex (4,5,9),false,(147697/250000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hsub : exported.all (state47.contains) = true := by decide +kernel
  intro e he
  exact hb48 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmpppmpStage0
