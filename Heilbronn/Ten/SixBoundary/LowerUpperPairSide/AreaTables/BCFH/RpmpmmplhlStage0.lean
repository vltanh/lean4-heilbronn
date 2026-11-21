module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rpmpmmpLHL-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmplhlStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((30143/250000),(140267/400000)), ((52871/500000),(501883/1000000)), ((590903/1000000),(871889/1000000)), ((415981/1000000),(423227/500000)), ((590903/1000000),(871889/1000000)), ((539809/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((176439/500000),(87743/125000)), ((317701/1000000),(163309/250000)), ((845329/2000000),(678563/1000000)), ((650411/1000000),(907/1000)), ((759019/1000000),(1)), ((30143/250000),(840139/2000000))]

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
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) true, Bracket.fact (3,5,8) false,
   Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (0,8,9) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(594888992811/1000000000000)⟩, ⟨areaIndex (3,4,5),false,(142038817773/250000000000)⟩, ⟨areaIndex (2,4,8),false,(898449/2000000)⟩,
   ⟨areaIndex (2,4,5),false,(871889/1000000)⟩, ⟨areaIndex (2,3,5),false,(454634603981/500000000000)⟩, ⟨areaIndex (2,3,4),false,(409097/1000000)⟩,
   ⟨areaIndex (1,5,9),false,(938676989069/1000000000000)⟩, ⟨areaIndex (1,3,4),false,(692440242059/1000000000000)⟩, ⟨areaIndex (1,2,4),false,(766147/1000000)⟩,
   ⟨areaIndex (0,5,9),false,(219857/250000)⟩, ⟨areaIndex (0,4,5),false,(191690899873/250000000000)⟩, ⟨areaIndex (0,3,8),false,(1323138205439/2000000000000)⟩,
   ⟨areaIndex (0,3,5),false,(219857/250000)⟩, ⟨areaIndex (0,3,4),false,(704869935673/1000000000000)⟩, ⟨areaIndex (0,2,8),false,(47968351283/62500000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(107961182227/250000000000)⟩, ⟨areaIndex (2,3,4),true,(128111/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(479706755529/2000000000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(1301336147737/4000000000000)⟩, ⟨areaIndex (0,2,4),true,(590903/1000000)⟩, ⟨areaIndex (0,2,3),true,(295130064327/1000000000000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(6686733727/62500000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(41059708023/250000000000)⟩, ⟨areaIndex (0,1,3),true,(75904569239/500000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (594888992811/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (142038817773/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) true false
      [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2])] (898449/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (871889/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (454634603981/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (409097/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (938676989069/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (692440242059/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (766147/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (219857/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (191690899873/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,8) true false
      [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10])] (1323138205439/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (219857/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (704869935673/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (47968351283/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (107961182227/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (128111/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (479706755529/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (1301336147737/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (590903/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (295130064327/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (6686733727/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (41059708023/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (75904569239/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,2,3,4,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,1,2,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 3 1 2 7 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 3 1 4 5 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 4 2 5 7 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 7 9 2 3 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (0,3,4,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,4,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,2,4,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,4,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,5,7,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (4,5,7,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def terms19 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[(0,4,5),(4,5,7)]), ((-1023/1000),[(0,4,5)]), ((-1023/1000),[(0,5,7)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms22 : SignedPoly := [((1),[(1,2,4),(1,3,4)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,3)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms23 : SignedPoly := [((1),[(4,5,7),(3,4,5)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(3,5,7)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def relation27 : Relation := .fan (0,3,4) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,3,5) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,3,8) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,4,5) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (1,2,4) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (1,2,8) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (1,3,4) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (2,5,9) 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 0 7 2 3 4 9

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 5 7 2 3 4 9

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (0,3,5,7)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (1,4,9) 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 2 5 0 3 7 9

def clause45 : Clause := [(relation45.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   clause19_holds S hbox hs,
   clause20_holds S hbox hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[38, 37, 17],⟨areaIndex (1,4,5),true,(425853/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 31, 18],⟨areaIndex (2,5,8),false,(685889/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[58, 50, 57, 52, 15],⟨areaIndex (0,2,7),true,(58451/500000)⟩⟩, .regular ⟨.polynomial 3,[34, 29, 33, 32, 1],⟨areaIndex (2,4,7),true,(106709/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[60, 25, 56, 36, 9],⟨areaIndex (0,3,9),true,(32629/250000)⟩⟩, .regular ⟨.polynomial 5,[38, 26, 37, 29, 10],⟨areaIndex (3,5,9),true,(40399/250000)⟩⟩,
   .regular ⟨.polynomial 6,[67, 2, 61, 45, 14],⟨areaIndex (0,4,7),true,(47301/500000)⟩⟩, .regular ⟨.polynomial 7,[62, 24, 54, 38, 17],⟨areaIndex (2,4,8),true,(38961/250000)⟩⟩,
   .regular ⟨.polynomial 8,[62, 25, 55, 36, 10],⟨areaIndex (0,5,8),true,(125111/1000000)⟩⟩, .regular ⟨.polynomial 9,[35, 71, 45, 65, 53, 59, 20],⟨areaIndex (1,2,7),true,(3189/31250)⟩⟩,
   .regular ⟨.polynomial 10,[9, 60, 28, 72, 49, 61, 23],⟨areaIndex (1,5,7),true,(76543/500000)⟩⟩, .regular ⟨.polynomial 11,[40, 49, 37, 10, 39, 50, 19],⟨areaIndex (5,7,8),true,(6053/62500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(6053/62500)⟩, ⟨areaIndex (1,5,7),true,(76543/500000)⟩, ⟨areaIndex (1,2,7),true,(3189/31250)⟩,
   ⟨areaIndex (0,5,8),true,(125111/1000000)⟩, ⟨areaIndex (2,4,8),true,(38961/250000)⟩, ⟨areaIndex (0,4,7),true,(47301/500000)⟩,
   ⟨areaIndex (3,5,9),true,(40399/250000)⟩, ⟨areaIndex (0,3,9),true,(32629/250000)⟩, ⟨areaIndex (2,4,7),true,(106709/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(58451/500000)⟩, ⟨areaIndex (2,5,8),false,(685889/1000000)⟩, ⟨areaIndex (1,4,5),true,(425853/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[46, 27, 36, 37, 43, 31, 16],⟨areaIndex (4,7,9),true,(112621/1000000)⟩⟩, .regular ⟨.polynomial 13,[63, 6, 36],⟨areaIndex (0,3,4),true,(140301/500000)⟩⟩,
   .regular ⟨.polynomial 14,[61, 5, 31],⟨areaIndex (0,4,5),true,(311111/1000000)⟩⟩, .regular ⟨.polynomial 15,[5, 54, 11],⟨areaIndex (1,2,4),true,(301757/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[55, 51, 3],⟨areaIndex (1,4,9),true,(298621/1000000)⟩⟩, .regular ⟨.polynomial 17,[46, 43, 5],⟨areaIndex (2,5,8),true,(8839/31250)⟩⟩,
   .regular ⟨.polynomial 18,[35, 34, 6],⟨areaIndex (4,5,7),true,(8839/31250)⟩⟩, .regular ⟨.polynomial 19,[50],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 20,[47],⟨areaIndex (4,5,9),false,(721/1000)⟩⟩, .support 21 ⟨areaIndex (0,4,5), areaIndex (4,5,7), areaIndex (0,5,7), (1023/1000)⟩ [6, 21] ⟨areaIndex (0,5,7),true,(26039/200000)⟩,
   .support 22 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [6, 29] ⟨areaIndex (1,2,3),true,(48753/500000)⟩, .support 23 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [4, 24] ⟨areaIndex (3,5,7),true,(125759/1000000)⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(125759/1000000)⟩, ⟨areaIndex (1,2,3),true,(48753/500000)⟩, ⟨areaIndex (0,5,7),true,(26039/200000)⟩,
   ⟨areaIndex (4,5,9),false,(721/1000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (4,5,7),true,(8839/31250)⟩,
   ⟨areaIndex (2,5,8),true,(8839/31250)⟩, ⟨areaIndex (1,4,9),true,(298621/1000000)⟩, ⟨areaIndex (1,2,4),true,(301757/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(311111/1000000)⟩, ⟨areaIndex (0,3,4),true,(140301/500000)⟩, ⟨areaIndex (4,7,9),true,(112621/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[9],⟨areaIndex (0,2,5),true,(311111/1000000)⟩⟩, .regular ⟨.polynomial 25,[49],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 26,[57],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[41, 53, 73, 24, 13, 61, 49],⟨areaIndex (3,4,7),true,(59993/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,2, false⟩,[41, 0, 21, 78, 84, 83],⟨areaIndex (0,2,7),true,(117573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[42, 1, 22, 79, 92, 6, 13],⟨areaIndex (1,2,7),true,(121147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[43, 2, 23, 80, 87, 70, 13],⟨areaIndex (1,7,9),true,(120129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[43, 7, 9, 81, 84, 63, 58],⟨areaIndex (2,7,9),true,(112669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[42, 49, 23, 79, 91, 71, 21],⟨areaIndex (1,7,8),true,(100287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[43, 50, 24, 80, 8, 36],⟨areaIndex (2,5,8),false,(311327/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[44, 51, 25, 81, 29, 55, 28],⟨areaIndex (3,8,9),true,(10587/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[44, 50, 80, 13, 84, 55, 0],⟨areaIndex (3,7,8),true,(57287/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(57287/500000)⟩, ⟨areaIndex (3,8,9),true,(10587/100000)⟩, ⟨areaIndex (2,5,8),false,(311327/500000)⟩,
   ⟨areaIndex (1,7,8),true,(100287/1000000)⟩, ⟨areaIndex (2,7,9),true,(112669/1000000)⟩, ⟨areaIndex (1,7,9),true,(120129/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(121147/1000000)⟩, ⟨areaIndex (0,2,7),true,(117573/1000000)⟩, ⟨areaIndex (3,4,7),true,(59993/500000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(311111/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,0,5, true⟩,[44, 32, 75, 6, 96, 11, 21],⟨areaIndex (0,5,7),true,(38491/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[45, 33, 76, 7, 95, 91, 84],⟨areaIndex (0,7,8),true,(2463/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[44, 53, 7, 27, 80, 62, 59],⟨areaIndex (3,4,7),true,(135231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[42, 20, 68, 35, 102, 100, 99],⟨areaIndex (0,1,7),true,(50299/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[43, 57, 22, 32, 103, 101, 100],⟨areaIndex (0,1,8),true,(11611/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[44, 58, 23, 33, 16, 26],⟨areaIndex (0,5,8),true,(134111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 30, 68, 71, 73, 34],⟨areaIndex (2,4,7),true,(126933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[9, 31, 69, 72, 75, 37, 8],⟨areaIndex (3,7,9),true,(105167/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[94, 37, 5],⟨areaIndex (0,3,4),true,(322833/1000000)⟩⟩, .regular ⟨.polynomial 28,[95, 8, 21],⟨areaIndex (0,3,5),true,(372723/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[96, 8, 10],⟨areaIndex (0,3,8),true,(82681/250000)⟩⟩, .regular ⟨.polynomial 30,[94, 5, 64],⟨areaIndex (0,4,5),true,(320111/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(320111/1000000)⟩, ⟨areaIndex (0,3,8),true,(82681/250000)⟩, ⟨areaIndex (0,3,5),true,(372723/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(322833/1000000)⟩, ⟨areaIndex (3,7,9),true,(105167/1000000)⟩, ⟨areaIndex (2,4,7),true,(126933/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(134111/1000000)⟩, ⟨areaIndex (0,1,8),true,(11611/100000)⟩, ⟨areaIndex (0,1,7),true,(50299/500000)⟩,
   ⟨areaIndex (3,4,7),true,(135231/1000000)⟩, ⟨areaIndex (0,7,8),true,(2463/20000)⟩, ⟨areaIndex (0,5,7),true,(38491/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[18, 87, 5],⟨areaIndex (1,2,4),true,(8527/25000)⟩⟩, .regular ⟨.polynomial 32,[19, 16, 75],⟨areaIndex (1,2,8),true,(157217/500000)⟩⟩,
   .regular ⟨.polynomial 33,[91, 89, 11],⟨areaIndex (1,3,4),true,(321231/1000000)⟩⟩, .regular ⟨.polynomial 34,[80, 19, 66],⟨areaIndex (2,5,9),true,(298669/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[3, 84, 95, 86, 32],⟨areaIndex (1,2,3),true,(142597/1000000)⟩⟩, .regular ⟨.polynomial 36,[87, 1, 85, 84, 27],⟨areaIndex (2,4,9),true,(71293/500000)⟩⟩,
   .regular ⟨.polynomial 4,[110, 75, 9, 86, 27],⟨areaIndex (0,3,9),true,(46953/250000)⟩⟩, .regular ⟨.polynomial 37,[2, 76, 4, 87, 28],⟨areaIndex (1,3,9),true,(140967/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[89, 77, 88, 80, 29],⟨areaIndex (3,5,9),true,(216041/1000000)⟩⟩, .regular ⟨.polynomial 6,[118, 14, 112, 96, 65],⟨areaIndex (0,4,7),true,(49469/500000)⟩⟩,
   .regular ⟨.polynomial 38,[89, 79, 4, 82, 37],⟨areaIndex (2,3,4),true,(36173/250000)⟩⟩, .regular ⟨.polynomial 39,[34, 76, 11, 41, 62],⟨areaIndex (0,5,8),true,(137031/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(137031/1000000)⟩, ⟨areaIndex (2,3,4),true,(36173/250000)⟩, ⟨areaIndex (0,4,7),true,(49469/500000)⟩,
   ⟨areaIndex (3,5,9),true,(216041/1000000)⟩, ⟨areaIndex (1,3,9),true,(140967/1000000)⟩, ⟨areaIndex (0,3,9),true,(46953/250000)⟩,
   ⟨areaIndex (2,4,9),true,(71293/500000)⟩, ⟨areaIndex (1,2,3),true,(142597/1000000)⟩, ⟨areaIndex (2,5,9),true,(298669/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(321231/1000000)⟩, ⟨areaIndex (1,2,8),true,(157217/500000)⟩, ⟨areaIndex (1,2,4),true,(8527/25000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 10,[59, 110, 41, 122, 99, 14, 73],⟨areaIndex (1,5,7),true,(166281/1000000)⟩⟩, .regular ⟨.polynomial 40,[82, 32, 7, 111, 93, 3, 34],⟨areaIndex (0,7,9),true,(109137/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[91, 100, 88, 61, 44, 101, 70],⟨areaIndex (5,7,8),true,(19463/200000)⟩⟩, .regular ⟨.polynomial 41,[4, 78, 84, 92, 95, 44, 43],⟨areaIndex (3,5,7),true,(158203/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[5, 79, 88, 32, 95, 20, 38],⟨areaIndex (4,7,9),true,(16349/100000)⟩⟩, .regular ⟨.polynomial 13,[115, 7, 26],⟨areaIndex (0,3,4),true,(327169/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[116, 29, 2],⟨areaIndex (0,3,5),true,(405167/1000000)⟩⟩, .regular ⟨.polynomial 14,[114, 7, 84],⟨areaIndex (0,4,5),true,(323031/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[107, 37, 3],⟨areaIndex (1,4,9),true,(376619/1000000)⟩⟩, .regular ⟨.polynomial 17,[98, 95, 6],⟨areaIndex (2,5,8),true,(56663/200000)⟩⟩,
   .regular ⟨.polynomial 18,[87, 86, 7],⟨areaIndex (4,5,7),true,(56663/200000)⟩⟩, .regular ⟨.polynomial 20,[19],⟨areaIndex (4,5,9),false,(701331/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(701331/1000000)⟩, ⟨areaIndex (4,5,7),true,(56663/200000)⟩, ⟨areaIndex (2,5,8),true,(56663/200000)⟩,
   ⟨areaIndex (1,4,9),true,(376619/1000000)⟩, ⟨areaIndex (0,4,5),true,(323031/1000000)⟩, ⟨areaIndex (0,3,5),true,(405167/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(327169/1000000)⟩, ⟨areaIndex (4,7,9),true,(16349/100000)⟩, ⟨areaIndex (3,5,7),true,(158203/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(19463/200000)⟩, ⟨areaIndex (0,7,9),true,(109137/1000000)⟩, ⟨areaIndex (1,5,7),true,(166281/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 24,[4],⟨areaIndex (0,2,5),true,(323031/1000000)⟩⟩, .regular ⟨.polynomial 26,[14],⟨areaIndex (2,4,5),false,(213827/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[87, 35, 16, 124, 131, 18, 5],⟨areaIndex (1,7,9),true,(137153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[87, 11, 38, 125, 128, 107, 23],⟨areaIndex (2,7,9),true,(114749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[87, 40, 38, 126, 139, 23, 26],⟨areaIndex (1,2,7),true,(1667/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[87, 94, 17, 124, 37, 116, 16],⟨areaIndex (1,7,8),true,(102809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[88, 95, 18, 125, 23, 99, 21],⟨areaIndex (3,8,9),true,(119423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[88, 94, 17, 42, 13, 103, 100],⟨areaIndex (3,4,7),true,(70423/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[89, 95, 18, 43, 33, 100, 1],⟨areaIndex (3,7,8),true,(24553/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[88, 1, 120, 122, 141, 14, 13],⟨areaIndex (0,5,7),true,(165821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[89, 2, 121, 123, 41, 35, 129],⟨areaIndex (0,7,8),true,(32407/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[89, 98, 8, 22, 32, 107, 104],⟨areaIndex (3,4,7),true,(142789/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(142789/1000000)⟩, ⟨areaIndex (0,7,8),true,(32407/250000)⟩, ⟨areaIndex (0,5,7),true,(165821/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(24553/200000)⟩, ⟨areaIndex (3,4,7),true,(70423/500000)⟩, ⟨areaIndex (3,8,9),true,(119423/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(102809/1000000)⟩, ⟨areaIndex (1,2,7),true,(1667/12500)⟩, ⟨areaIndex (2,7,9),true,(114749/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(137153/1000000)⟩, ⟨areaIndex (2,4,5),false,(213827/250000)⟩, ⟨areaIndex (0,2,5),true,(323031/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[10, 13, 113, 41, 147, 145, 144],⟨areaIndex (0,1,7),true,(20149/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[11, 102, 15, 77, 148, 146, 145],⟨areaIndex (0,1,8),true,(116597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[12, 103, 16, 78, 13, 18],⟨areaIndex (0,5,8),true,(1137/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[13, 104, 17, 79, 13],⟨areaIndex (2,5,8),false,(9476/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[0, 25, 114, 117, 119, 80],⟨areaIndex (2,4,7),true,(130321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[1, 26, 115, 118, 121, 32, 10],⟨areaIndex (3,7,9),true,(115919/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[140, 32, 6],⟨areaIndex (0,3,4),true,(334727/1000000)⟩⟩, .regular ⟨.polynomial 28,[141, 9, 27],⟨areaIndex (0,3,5),true,(6516/15625)⟩⟩,
   .regular ⟨.polynomial 29,[142, 9, 11],⟨areaIndex (0,3,8),true,(345393/1000000)⟩⟩, .regular ⟨.polynomial 30,[140, 6, 110],⟨areaIndex (0,4,5),true,(21/64)⟩⟩,
   .regular ⟨.polynomial 31,[17, 133, 5],⟨areaIndex (1,2,4),true,(356681/1000000)⟩⟩, .regular ⟨.polynomial 32,[18, 17, 121],⟨areaIndex (1,2,8),true,(329169/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(329169/1000000)⟩, ⟨areaIndex (1,2,4),true,(356681/1000000)⟩, ⟨areaIndex (0,4,5),true,(21/64)⟩,
   ⟨areaIndex (0,3,8),true,(345393/1000000)⟩, ⟨areaIndex (0,3,5),true,(6516/15625)⟩, ⟨areaIndex (0,3,4),true,(334727/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(115919/1000000)⟩, ⟨areaIndex (2,4,7),true,(130321/1000000)⟩, ⟨areaIndex (2,5,8),false,(9476/15625)⟩,
   ⟨areaIndex (0,5,8),true,(1137/8000)⟩, ⟨areaIndex (0,1,8),true,(116597/1000000)⟩, ⟨areaIndex (0,1,7),true,(20149/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 33,[137, 135, 12],⟨areaIndex (1,3,4),true,(328789/1000000)⟩⟩, .regular ⟨.polynomial 43,[136, 22, 32],⟨areaIndex (1,4,9),true,(393643/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[127, 22, 113],⟨areaIndex (2,5,9),true,(300749/1000000)⟩⟩, .regular ⟨.polynomial 35,[4, 131, 142, 40, 79],⟨areaIndex (1,2,3),true,(76189/500000)⟩⟩,
   .regular ⟨.polynomial 36,[41, 1, 132, 131, 74],⟨areaIndex (2,4,9),true,(9367/62500)⟩⟩, .regular ⟨.polynomial 4,[157, 122, 10, 133, 74],⟨areaIndex (0,3,9),true,(191427/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[163, 13, 157, 141, 110],⟨areaIndex (0,4,7),true,(6229/62500)⟩⟩, .regular ⟨.polynomial 38,[134, 124, 2, 127, 31],⟨areaIndex (2,3,4),true,(151649/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[31, 121, 10, 34, 30],⟨areaIndex (0,5,8),true,(143813/1000000)⟩⟩, .regular ⟨.polynomial 44,[148, 126, 7, 137, 85],⟨areaIndex (1,3,9),true,(147901/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[105, 156, 35, 168, 145, 14, 119],⟨areaIndex (1,5,7),true,(86113/500000)⟩⟩, .regular ⟨.polynomial 11,[136, 145, 133, 106, 37, 146, 115],⟨areaIndex (5,7,8),true,(24343/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(24343/250000)⟩, ⟨areaIndex (1,5,7),true,(86113/500000)⟩, ⟨areaIndex (1,3,9),true,(147901/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(143813/1000000)⟩, ⟨areaIndex (2,3,4),true,(151649/1000000)⟩, ⟨areaIndex (0,4,7),true,(6229/62500)⟩,
   ⟨areaIndex (0,3,9),true,(191427/1000000)⟩, ⟨areaIndex (2,4,9),true,(9367/62500)⟩, ⟨areaIndex (1,2,3),true,(76189/500000)⟩,
   ⟨areaIndex (2,5,9),true,(300749/1000000)⟩, ⟨areaIndex (1,4,9),true,(393643/1000000)⟩, ⟨areaIndex (1,3,4),true,(328789/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 45,[158, 9, 18, 35, 6, 137, 82],⟨areaIndex (0,7,9),true,(115419/1000000)⟩⟩, .regular ⟨.polynomial 41,[5, 124, 130, 138, 141, 38, 89],⟨areaIndex (3,5,7),true,(160459/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 125, 134, 34, 141, 20, 84],⟨areaIndex (4,7,9),true,(87771/500000)⟩⟩, .regular ⟨.polynomial 13,[161, 8, 27],⟨areaIndex (0,3,4),true,(335453/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[162, 30, 2],⟨areaIndex (0,3,5),true,(5241/12500)⟩⟩, .regular ⟨.polynomial 14,[160, 8, 130],⟨areaIndex (0,4,5),true,(329813/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[153, 39, 3],⟨areaIndex (1,4,9),true,(81139/200000)⟩⟩, .regular ⟨.polynomial 17,[144, 141, 7],⟨areaIndex (2,5,8),true,(70843/250000)⟩⟩,
   .regular ⟨.polynomial 18,[133, 132, 8],⟨areaIndex (4,5,7),true,(70843/250000)⟩⟩, .regular ⟨.polynomial 20,[18],⟨areaIndex (4,5,9),false,(699251/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (0,2,5),true,(329813/1000000)⟩⟩, .regular ⟨.polynomial 26,[15],⟨areaIndex (2,4,5),false,(848351/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(848351/1000000)⟩, ⟨areaIndex (0,2,5),true,(329813/1000000)⟩, ⟨areaIndex (4,5,9),false,(699251/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(70843/250000)⟩, ⟨areaIndex (2,5,8),true,(70843/250000)⟩, ⟨areaIndex (1,4,9),true,(81139/200000)⟩,
   ⟨areaIndex (0,4,5),true,(329813/1000000)⟩, ⟨areaIndex (0,3,5),true,(5241/12500)⟩, ⟨areaIndex (0,3,4),true,(335453/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(87771/500000)⟩, ⟨areaIndex (3,5,7),true,(160459/1000000)⟩, ⟨areaIndex (0,7,9),true,(115419/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[133, 36, 17, 170, 177, 14, 5],⟨areaIndex (1,7,9),true,(142019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[133, 11, 39, 171, 174, 153, 22],⟨areaIndex (2,7,9),true,(114969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[133, 41, 39, 172, 185, 22, 26],⟨areaIndex (1,2,7),true,(137833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[133, 140, 18, 170, 38, 162, 16],⟨areaIndex (1,7,8),true,(25887/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[134, 141, 19, 171, 22, 145, 67],⟨areaIndex (3,8,9),true,(119861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[134, 140, 16, 43, 13, 149, 146],⟨areaIndex (3,4,7),true,(2861/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[135, 141, 17, 44, 33, 146, 1],⟨areaIndex (3,7,8),true,(24951/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[134, 1, 166, 168, 187, 14, 13],⟨areaIndex (0,5,7),true,(168627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[135, 2, 167, 169, 42, 35, 175],⟨areaIndex (0,7,8),true,(131773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[135, 144, 8, 22, 32, 153, 150],⟨areaIndex (3,4,7),true,(72251/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[10, 13, 159, 41, 193, 191, 190],⟨areaIndex (0,1,7),true,(100809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[11, 148, 15, 123, 194, 192, 191],⟨areaIndex (0,1,8),true,(23359/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(23359/200000)⟩, ⟨areaIndex (0,1,7),true,(100809/1000000)⟩, ⟨areaIndex (3,4,7),true,(72251/500000)⟩,
   ⟨areaIndex (0,7,8),true,(131773/1000000)⟩, ⟨areaIndex (0,5,7),true,(168627/1000000)⟩, ⟨areaIndex (3,7,8),true,(24951/200000)⟩,
   ⟨areaIndex (3,4,7),true,(2861/20000)⟩, ⟨areaIndex (3,8,9),true,(119861/1000000)⟩, ⟨areaIndex (1,7,8),true,(25887/250000)⟩,
   ⟨areaIndex (1,2,7),true,(137833/1000000)⟩, ⟨areaIndex (2,7,9),true,(114969/1000000)⟩, ⟨areaIndex (1,7,9),true,(142019/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[12, 149, 16, 124, 13, 18],⟨areaIndex (0,5,8),true,(146321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[13, 150, 17, 125, 13],⟨areaIndex (2,5,8),false,(599507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[0, 26, 160, 163, 165, 126],⟨areaIndex (2,4,7),true,(65917/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[1, 27, 161, 164, 167, 78, 10],⟨areaIndex (3,7,9),true,(116253/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[186, 33, 6],⟨areaIndex (0,3,4),true,(168583/500000)⟩⟩, .regular ⟨.polynomial 28,[187, 9, 27],⟨areaIndex (0,3,5),true,(211043/500000)⟩⟩,
   .regular ⟨.polynomial 29,[188, 9, 11],⟨areaIndex (0,3,8),true,(43691/125000)⟩⟩, .regular ⟨.polynomial 30,[186, 6, 156],⟨areaIndex (0,4,5),true,(332321/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[17, 179, 5],⟨areaIndex (1,2,4),true,(362667/1000000)⟩⟩, .regular ⟨.polynomial 32,[18, 17, 167],⟨areaIndex (1,2,8),true,(334381/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[183, 181, 12],⟨areaIndex (1,3,4),true,(165251/500000)⟩⟩, .regular ⟨.polynomial 43,[182, 22, 32],⟨areaIndex (1,4,9),true,(410561/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(410561/1000000)⟩, ⟨areaIndex (1,3,4),true,(165251/500000)⟩, ⟨areaIndex (1,2,8),true,(334381/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(362667/1000000)⟩, ⟨areaIndex (0,4,5),true,(332321/1000000)⟩, ⟨areaIndex (0,3,8),true,(43691/125000)⟩,
   ⟨areaIndex (0,3,5),true,(211043/500000)⟩, ⟨areaIndex (0,3,4),true,(168583/500000)⟩, ⟨areaIndex (3,7,9),true,(116253/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(65917/500000)⟩, ⟨areaIndex (2,5,8),false,(599507/1000000)⟩, ⟨areaIndex (0,5,8),true,(146321/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 34,[173, 22, 159],⟨areaIndex (2,5,9),true,(300969/1000000)⟩⟩, .regular ⟨.polynomial 35,[4, 177, 188, 41, 125],⟨areaIndex (1,2,3),true,(156311/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[42, 1, 178, 177, 120],⟨areaIndex (2,4,9),true,(7641/50000)⟩⟩, .regular ⟨.polynomial 4,[203, 168, 10, 179, 120],⟨areaIndex (0,3,9),true,(24021/125000)⟩⟩,
   .regular ⟨.polynomial 6,[209, 13, 203, 187, 156],⟨areaIndex (0,4,7),true,(24997/250000)⟩⟩, .regular ⟨.polynomial 38,[180, 170, 2, 173, 31],⟨areaIndex (2,3,4),true,(38319/250000)⟩⟩,
   .regular ⟨.polynomial 39,[31, 167, 10, 34, 30],⟨areaIndex (0,5,8),true,(147159/1000000)⟩⟩, .regular ⟨.polynomial 44,[194, 172, 7, 183, 131],⟨areaIndex (1,3,9),true,(153043/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[151, 202, 35, 214, 191, 14, 165],⟨areaIndex (1,5,7),true,(86453/500000)⟩⟩, .regular ⟨.polynomial 11,[182, 191, 179, 152, 37, 192, 161],⟨areaIndex (5,7,8),true,(97379/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[204, 9, 18, 35, 6, 183, 128],⟨areaIndex (0,7,9),true,(116787/1000000)⟩⟩, .regular ⟨.polynomial 41,[5, 170, 176, 184, 187, 38, 135],⟨areaIndex (3,5,7),true,(160971/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(160971/1000000)⟩, ⟨areaIndex (0,7,9),true,(116787/1000000)⟩, ⟨areaIndex (5,7,8),true,(97379/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(86453/500000)⟩, ⟨areaIndex (1,3,9),true,(153043/1000000)⟩, ⟨areaIndex (0,5,8),true,(147159/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(38319/250000)⟩, ⟨areaIndex (0,4,7),true,(24997/250000)⟩, ⟨areaIndex (0,3,9),true,(24021/125000)⟩,
   ⟨areaIndex (2,4,9),true,(7641/50000)⟩, ⟨areaIndex (1,2,3),true,(156311/1000000)⟩, ⟨areaIndex (2,5,9),true,(300969/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 12,[6, 171, 180, 34, 187, 20, 130],⟨areaIndex (4,7,9),true,(88079/500000)⟩⟩, .regular ⟨.polynomial 42,[207, 29, 1],⟨areaIndex (0,3,5),true,(211299/500000)⟩⟩,
   .regular ⟨.polynomial 14,[205, 7, 175],⟨areaIndex (0,4,5),true,(333159/1000000)⟩⟩, .regular ⟨.polynomial 16,[198, 38, 2],⟨areaIndex (1,4,9),true,(411177/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[189, 186, 6],⟨areaIndex (2,5,8),true,(283379/1000000)⟩⟩, .regular ⟨.polynomial 18,[178, 177, 7],⟨areaIndex (4,5,7),true,(283379/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[17],⟨areaIndex (4,5,9),false,(699031/1000000)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (0,2,5),true,(333159/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[14],⟨areaIndex (2,4,5),false,(211681/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[178, 35, 16, 215, 222, 13, 5],⟨areaIndex (1,7,9),true,(143497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[178, 10, 38, 216, 219, 198, 21],⟨areaIndex (2,7,9),true,(7187/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[178, 40, 38, 217, 230, 21, 25],⟨areaIndex (1,2,7),true,(69771/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(69771/500000)⟩, ⟨areaIndex (2,7,9),true,(7187/62500)⟩, ⟨areaIndex (1,7,9),true,(143497/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(211681/250000)⟩, ⟨areaIndex (0,2,5),true,(333159/1000000)⟩, ⟨areaIndex (4,5,9),false,(699031/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(283379/1000000)⟩, ⟨areaIndex (2,5,8),true,(283379/1000000)⟩, ⟨areaIndex (1,4,9),true,(411177/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(333159/1000000)⟩, ⟨areaIndex (0,3,5),true,(211299/500000)⟩, ⟨areaIndex (4,7,9),true,(88079/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[178, 185, 17, 215, 37, 207, 15],⟨areaIndex (1,7,8),true,(51819/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[179, 186, 18, 216, 21, 190, 112],⟨areaIndex (3,8,9),true,(119951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[179, 185, 15, 42, 31, 190, 0],⟨areaIndex (3,7,8),true,(25059/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[178, 41, 210, 212, 231, 13, 12],⟨areaIndex (0,5,7),true,(84761/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[179, 42, 211, 213, 40, 33, 219],⟨areaIndex (0,7,8),true,(132419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[179, 188, 7, 20, 30, 197, 194],⟨areaIndex (3,4,7),true,(36241/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[9, 12, 203, 39, 237, 235, 234],⟨areaIndex (0,1,7),true,(12603/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[10, 192, 14, 167, 238, 236, 235],⟨areaIndex (0,1,8),true,(116841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[11, 193, 15, 168, 12, 17],⟨areaIndex (0,5,8),true,(148093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[12, 194, 16, 169, 12],⟨areaIndex (2,5,8),false,(14947/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[0, 24, 204, 207, 209, 170],⟨areaIndex (2,4,7),true,(4131/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[1, 25, 205, 208, 211, 122, 9],⟨areaIndex (3,7,9),true,(116331/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(116331/1000000)⟩, ⟨areaIndex (2,4,7),true,(4131/31250)⟩, ⟨areaIndex (2,5,8),false,(14947/25000)⟩,
   ⟨areaIndex (0,5,8),true,(148093/1000000)⟩, ⟨areaIndex (0,1,8),true,(116841/1000000)⟩, ⟨areaIndex (0,1,7),true,(12603/125000)⟩,
   ⟨areaIndex (3,4,7),true,(36241/250000)⟩, ⟨areaIndex (0,7,8),true,(132419/1000000)⟩, ⟨areaIndex (0,5,7),true,(84761/500000)⟩,
   ⟨areaIndex (3,7,8),true,(25059/200000)⟩, ⟨areaIndex (3,8,9),true,(119951/1000000)⟩, ⟨areaIndex (1,7,8),true,(51819/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 27,[230, 31, 6],⟨areaIndex (0,3,4),true,(10561/31250)⟩⟩, .regular ⟨.polynomial 28,[231, 9, 25],⟨areaIndex (0,3,5),true,(423493/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[232, 9, 11],⟨areaIndex (0,3,8),true,(175357/500000)⟩⟩, .regular ⟨.polynomial 30,[230, 6, 200],⟨areaIndex (0,4,5),true,(334093/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[16, 223, 5],⟨areaIndex (1,2,4),true,(182367/500000)⟩⟩, .regular ⟨.polynomial 32,[17, 16, 211],⟨areaIndex (1,2,8),true,(16809/50000)⟩⟩,
   .regular ⟨.polynomial 33,[227, 225, 12],⟨areaIndex (1,3,4),true,(82741/250000)⟩⟩, .regular ⟨.polynomial 43,[226, 21, 30],⟨areaIndex (1,4,9),true,(82531/200000)⟩⟩,
   .regular ⟨.polynomial 34,[217, 21, 203],⟨areaIndex (2,5,9),true,(4703/15625)⟩⟩, .regular ⟨.polynomial 35,[4, 221, 232, 39, 169],⟨areaIndex (1,2,3),true,(78717/500000)⟩⟩,
   .regular ⟨.polynomial 36,[40, 1, 222, 221, 164],⟨areaIndex (2,4,9),true,(4797/31250)⟩⟩, .regular ⟨.polynomial 4,[247, 212, 10, 223, 164],⟨areaIndex (0,3,9),true,(192407/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(192407/1000000)⟩, ⟨areaIndex (2,4,9),true,(4797/31250)⟩, ⟨areaIndex (1,2,3),true,(78717/500000)⟩,
   ⟨areaIndex (2,5,9),true,(4703/15625)⟩, ⟨areaIndex (1,4,9),true,(82531/200000)⟩, ⟨areaIndex (1,3,4),true,(82741/250000)⟩,
   ⟨areaIndex (1,2,8),true,(16809/50000)⟩, ⟨areaIndex (1,2,4),true,(182367/500000)⟩, ⟨areaIndex (0,4,5),true,(334093/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(175357/500000)⟩, ⟨areaIndex (0,3,5),true,(423493/1000000)⟩, ⟨areaIndex (0,3,4),true,(10561/31250)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 6,[253, 13, 247, 231, 200],⟨areaIndex (0,4,7),true,(20013/200000)⟩⟩, .regular ⟨.polynomial 38,[224, 214, 2, 217, 30],⟨areaIndex (2,3,4),true,(153597/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[30, 211, 10, 33, 29],⟨areaIndex (0,5,8),true,(29681/200000)⟩⟩, .regular ⟨.polynomial 44,[238, 216, 7, 227, 175],⟨areaIndex (1,3,9),true,(153679/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[195, 246, 34, 258, 235, 14, 209],⟨areaIndex (1,5,7),true,(173093/1000000)⟩⟩, .regular ⟨.polynomial 11,[226, 235, 223, 196, 36, 236, 205],⟨areaIndex (5,7,8),true,(4869/50000)⟩⟩,
   .regular ⟨.polynomial 45,[248, 9, 18, 34, 6, 227, 172],⟨areaIndex (0,7,9),true,(29349/250000)⟩⟩, .regular ⟨.polynomial 41,[5, 214, 220, 228, 231, 37, 179],⟨areaIndex (3,5,7),true,(161071/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 215, 224, 33, 231, 20, 174],⟨areaIndex (4,7,9),true,(44071/250000)⟩⟩, .regular ⟨.polynomial 42,[251, 29, 1],⟨areaIndex (0,3,5),true,(423593/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[249, 7, 219],⟨areaIndex (0,4,5),true,(66881/200000)⟩⟩, .regular ⟨.polynomial 16,[242, 37, 2],⟨areaIndex (1,4,9),true,(412781/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(412781/1000000)⟩, ⟨areaIndex (0,4,5),true,(66881/200000)⟩, ⟨areaIndex (0,3,5),true,(423593/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(44071/250000)⟩, ⟨areaIndex (3,5,7),true,(161071/1000000)⟩, ⟨areaIndex (0,7,9),true,(29349/250000)⟩,
   ⟨areaIndex (5,7,8),true,(4869/50000)⟩, ⟨areaIndex (1,5,7),true,(173093/1000000)⟩, ⟨areaIndex (1,3,9),true,(153679/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(29681/200000)⟩, ⟨areaIndex (2,3,4),true,(153597/1000000)⟩, ⟨areaIndex (0,4,7),true,(20013/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 17,[233, 230, 6],⟨areaIndex (2,5,8),true,(14169/50000)⟩⟩, .regular ⟨.polynomial 18,[222, 221, 7],⟨areaIndex (4,5,7),true,(14169/50000)⟩⟩,
   .regular ⟨.polynomial 20,[17],⟨areaIndex (4,5,9),false,(10922/15625)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (0,2,5),true,(66881/200000)⟩⟩,
   .regular ⟨.polynomial 26,[14],⟨areaIndex (2,4,5),false,(846403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[222, 35, 16, 259, 266, 13, 5],⟨areaIndex (1,7,9),true,(28761/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[222, 10, 38, 260, 263, 242, 21],⟨areaIndex (2,7,9),true,(22999/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[222, 40, 38, 261, 274, 21, 25],⟨areaIndex (1,2,7),true,(70041/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[222, 229, 17, 259, 37, 251, 15],⟨areaIndex (1,7,8),true,(103663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[223, 230, 18, 260, 21, 234, 156],⟨areaIndex (3,8,9),true,(5999/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[223, 229, 15, 42, 31, 234, 0],⟨areaIndex (3,7,8),true,(62727/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[222, 41, 254, 256, 275, 13, 12],⟨areaIndex (0,5,7),true,(169823/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(169823/1000000)⟩, ⟨areaIndex (3,7,8),true,(62727/500000)⟩, ⟨areaIndex (3,8,9),true,(5999/50000)⟩,
   ⟨areaIndex (1,7,8),true,(103663/1000000)⟩, ⟨areaIndex (1,2,7),true,(70041/500000)⟩, ⟨areaIndex (2,7,9),true,(22999/200000)⟩,
   ⟨areaIndex (1,7,9),true,(28761/200000)⟩, ⟨areaIndex (2,4,5),false,(846403/1000000)⟩, ⟨areaIndex (0,2,5),true,(66881/200000)⟩,
   ⟨areaIndex (4,5,9),false,(10922/15625)⟩, ⟨areaIndex (4,5,7),true,(14169/50000)⟩, ⟨areaIndex (2,5,8),true,(14169/50000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[223, 42, 255, 257, 40, 33, 263],⟨areaIndex (0,7,8),true,(33151/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[223, 232, 7, 20, 30, 241, 238],⟨areaIndex (3,4,7),true,(145071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[9, 12, 247, 39, 281, 279, 278],⟨areaIndex (0,1,7),true,(100827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[10, 236, 14, 211, 282, 280, 279],⟨areaIndex (0,1,8),true,(116851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[11, 237, 15, 212, 12, 17],⟨areaIndex (0,5,8),true,(148703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[12, 238, 16, 213, 12],⟨areaIndex (2,5,8),false,(597559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[0, 24, 248, 251, 253, 214],⟨areaIndex (2,4,7),true,(132263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[1, 25, 249, 252, 255, 166, 9],⟨areaIndex (3,7,9),true,(29087/250000)⟩⟩,
   .regular ⟨.polynomial 27,[274, 31, 6],⟨areaIndex (0,3,4),true,(42267/125000)⟩⟩, .regular ⟨.polynomial 28,[275, 9, 25],⟨areaIndex (0,3,5),true,(211947/500000)⟩⟩,
   .regular ⟨.polynomial 29,[276, 9, 11],⟨areaIndex (0,3,8),true,(175529/500000)⟩⟩, .regular ⟨.polynomial 30,[274, 6, 244],⟨areaIndex (0,4,5),true,(334703/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(334703/1000000)⟩, ⟨areaIndex (0,3,8),true,(175529/500000)⟩, ⟨areaIndex (0,3,5),true,(211947/500000)⟩,
   ⟨areaIndex (0,3,4),true,(42267/125000)⟩, ⟨areaIndex (3,7,9),true,(29087/250000)⟩, ⟨areaIndex (2,4,7),true,(132263/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(597559/1000000)⟩, ⟨areaIndex (0,5,8),true,(148703/1000000)⟩, ⟨areaIndex (0,1,8),true,(116851/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(100827/1000000)⟩, ⟨areaIndex (3,4,7),true,(145071/1000000)⟩, ⟨areaIndex (0,7,8),true,(33151/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 31,[16, 267, 5],⟨areaIndex (1,2,4),true,(73069/200000)⟩⟩, .regular ⟨.polynomial 32,[17, 16, 255],⟨areaIndex (1,2,8),true,(67349/200000)⟩⟩,
   .regular ⟨.polynomial 33,[271, 269, 12],⟨areaIndex (1,3,4),true,(331071/1000000)⟩⟩, .regular ⟨.polynomial 43,[270, 21, 30],⟨areaIndex (1,4,9),true,(413089/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[261, 21, 247],⟨areaIndex (2,5,9),true,(60199/200000)⟩⟩, .regular ⟨.polynomial 35,[4, 265, 276, 39, 213],⟨areaIndex (1,2,3),true,(157717/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[40, 1, 266, 265, 208],⟨areaIndex (2,4,9),true,(153639/1000000)⟩⟩, .regular ⟨.polynomial 4,[291, 256, 10, 267, 208],⟨areaIndex (0,3,9),true,(192463/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[297, 13, 291, 275, 244],⟨areaIndex (0,4,7),true,(1251/12500)⟩⟩, .regular ⟨.polynomial 38,[268, 258, 2, 261, 30],⟨areaIndex (2,3,4),true,(19207/125000)⟩⟩,
   .regular ⟨.polynomial 39,[30, 255, 10, 33, 29],⟨areaIndex (0,5,8),true,(148803/1000000)⟩⟩, .regular ⟨.polynomial 44,[282, 260, 7, 271, 219],⟨areaIndex (1,3,9),true,(153811/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(153811/1000000)⟩, ⟨areaIndex (0,5,8),true,(148803/1000000)⟩, ⟨areaIndex (2,3,4),true,(19207/125000)⟩,
   ⟨areaIndex (0,4,7),true,(1251/12500)⟩, ⟨areaIndex (0,3,9),true,(192463/1000000)⟩, ⟨areaIndex (2,4,9),true,(153639/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(157717/1000000)⟩, ⟨areaIndex (2,5,9),true,(60199/200000)⟩, ⟨areaIndex (1,4,9),true,(413089/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(331071/1000000)⟩, ⟨areaIndex (1,2,8),true,(67349/200000)⟩, ⟨areaIndex (1,2,4),true,(73069/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 10,[239, 290, 34, 302, 279, 14, 253],⟨areaIndex (1,5,7),true,(173147/1000000)⟩⟩, .regular ⟨.polynomial 45,[291, 8, 17, 33, 5, 270, 215],⟨areaIndex (0,7,9),true,(29403/250000)⟩⟩,
   .regular ⟨.polynomial 41,[4, 257, 263, 271, 274, 36, 222],⟨areaIndex (3,5,7),true,(161089/1000000)⟩⟩, .regular ⟨.polynomial 12,[5, 258, 267, 32, 274, 19, 217],⟨areaIndex (4,7,9),true,(176309/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[294, 28, 1],⟨areaIndex (0,3,5),true,(52989/125000)⟩⟩, .regular ⟨.polynomial 14,[292, 6, 262],⟨areaIndex (0,4,5),true,(334803/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[285, 36, 2],⟨areaIndex (1,4,9),true,(206557/500000)⟩⟩, .regular ⟨.polynomial 20,[14],⟨areaIndex (4,5,9),false,(139801/200000)⟩⟩,
   .regular ⟨.polynomial 24,[2],⟨areaIndex (0,2,5),true,(334803/1000000)⟩⟩, .regular ⟨.polynomial 26,[11],⟨areaIndex (2,4,5),false,(105793/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[263, 32, 13, 300, 307, 10, 3],⟨areaIndex (1,7,9),true,(143869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[262, 36, 34, 301, 314, 17, 21],⟨areaIndex (1,2,7),true,(35059/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(35059/250000)⟩, ⟨areaIndex (1,7,9),true,(143869/1000000)⟩, ⟨areaIndex (2,4,5),false,(105793/125000)⟩,
   ⟨areaIndex (0,2,5),true,(334803/1000000)⟩, ⟨areaIndex (4,5,9),false,(139801/200000)⟩, ⟨areaIndex (1,4,9),true,(206557/500000)⟩,
   ⟨areaIndex (0,4,5),true,(334803/1000000)⟩, ⟨areaIndex (0,3,5),true,(52989/125000)⟩, ⟨areaIndex (4,7,9),true,(176309/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(161089/1000000)⟩, ⟨areaIndex (0,7,9),true,(29403/250000)⟩, ⟨areaIndex (1,5,7),true,(173147/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[262, 269, 13, 299, 33, 291, 11],⟨areaIndex (1,7,8),true,(10367/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[263, 270, 14, 300, 17, 274, 196],⟨areaIndex (3,8,9),true,(119987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[263, 269, 12, 38, 27, 274, 0],⟨areaIndex (3,7,8),true,(125501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[262, 37, 294, 296, 315, 10, 9],⟨areaIndex (0,5,7),true,(169919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[263, 38, 295, 297, 36, 29, 303],⟨areaIndex (0,7,8),true,(8291/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[263, 272, 6, 16, 26, 281, 278],⟨areaIndex (3,4,7),true,(72547/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[8, 52, 287, 35, 321, 319, 318],⟨areaIndex (0,1,7),true,(25207/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[9, 276, 54, 251, 322, 320, 319],⟨areaIndex (0,1,8),true,(29213/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[10, 277, 55, 252, 11, 14],⟨areaIndex (0,5,8),true,(148891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[11, 278, 56, 253, 11],⟨areaIndex (2,5,8),false,(239/400)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[0, 64, 288, 291, 293, 254],⟨areaIndex (2,4,7),true,(33069/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[1, 65, 289, 292, 295, 206, 9],⟨areaIndex (3,7,9),true,(116351/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(116351/1000000)⟩, ⟨areaIndex (2,4,7),true,(33069/250000)⟩, ⟨areaIndex (2,5,8),false,(239/400)⟩,
   ⟨areaIndex (0,5,8),true,(148891/1000000)⟩, ⟨areaIndex (0,1,8),true,(29213/250000)⟩, ⟨areaIndex (0,1,7),true,(25207/250000)⟩,
   ⟨areaIndex (3,4,7),true,(72547/500000)⟩, ⟨areaIndex (0,7,8),true,(8291/62500)⟩, ⟨areaIndex (0,5,7),true,(169919/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(125501/1000000)⟩, ⟨areaIndex (3,8,9),true,(119987/1000000)⟩, ⟨areaIndex (1,7,8),true,(10367/100000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 27,[314, 27, 6],⟨areaIndex (0,3,4),true,(169087/500000)⟩⟩, .regular ⟨.polynomial 28,[315, 9, 22],⟨areaIndex (0,3,5),true,(53001/125000)⟩⟩,
   .regular ⟨.polynomial 29,[316, 9, 11],⟨areaIndex (0,3,8),true,(351157/1000000)⟩⟩, .regular ⟨.polynomial 30,[314, 6, 284],⟨areaIndex (0,4,5),true,(334891/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[16, 307, 5],⟨areaIndex (1,2,4),true,(45689/125000)⟩⟩, .regular ⟨.polynomial 32,[17, 16, 295],⟨areaIndex (1,2,8),true,(168453/500000)⟩⟩,
   .regular ⟨.polynomial 33,[311, 309, 12],⟨areaIndex (1,3,4),true,(165547/500000)⟩⟩, .regular ⟨.polynomial 43,[310, 20, 27],⟨areaIndex (1,4,9),true,(206589/500000)⟩⟩,
   .regular ⟨.polynomial 35,[3, 304, 315, 34, 252],⟨areaIndex (1,2,3),true,(78893/500000)⟩⟩, .regular ⟨.polynomial 36,[35, 40, 305, 304, 247],⟨areaIndex (2,4,9),true,(153663/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[330, 295, 9, 306, 247],⟨areaIndex (0,3,9),true,(96237/500000)⟩⟩, .regular ⟨.polynomial 6,[336, 12, 330, 314, 283],⟨areaIndex (0,4,7),true,(100083/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(100083/1000000)⟩, ⟨areaIndex (0,3,9),true,(96237/500000)⟩, ⟨areaIndex (2,4,9),true,(153663/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(78893/500000)⟩, ⟨areaIndex (1,4,9),true,(206589/500000)⟩, ⟨areaIndex (1,3,4),true,(165547/500000)⟩,
   ⟨areaIndex (1,2,8),true,(168453/500000)⟩, ⟨areaIndex (1,2,4),true,(45689/125000)⟩, ⟨areaIndex (0,4,5),true,(334891/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(351157/1000000)⟩, ⟨areaIndex (0,3,5),true,(53001/125000)⟩, ⟨areaIndex (0,3,4),true,(169087/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 38,[307, 297, 2, 300, 28],⟨areaIndex (2,3,4),true,(76833/500000)⟩⟩, .regular ⟨.polynomial 39,[28, 294, 9, 72, 27],⟨areaIndex (0,5,8),true,(3723/25000)⟩⟩,
   .regular ⟨.polynomial 44,[321, 299, 6, 310, 258],⟨areaIndex (1,3,9),true,(76919/500000)⟩⟩, .regular ⟨.polynomial 10,[278, 329, 73, 341, 318, 13, 292],⟨areaIndex (1,5,7),true,(86581/500000)⟩⟩,
   .regular ⟨.polynomial 45,[330, 47, 16, 31, 5, 309, 254],⟨areaIndex (0,7,9),true,(1471/12500)⟩⟩, .regular ⟨.polynomial 41,[4, 296, 302, 310, 313, 75, 261],⟨areaIndex (3,5,7),true,(40273/250000)⟩⟩,
   .regular ⟨.polynomial 12,[5, 297, 306, 71, 313, 18, 256],⟨areaIndex (4,7,9),true,(176313/1000000)⟩⟩, .regular ⟨.polynomial 42,[333, 27, 1],⟨areaIndex (0,3,5),true,(424011/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[331, 6, 301],⟨areaIndex (0,4,5),true,(8373/25000)⟩⟩, .regular ⟨.polynomial 16,[324, 34, 2],⟨areaIndex (1,4,9),true,(206591/500000)⟩⟩,
   .regular ⟨.polynomial 24,[1],⟨areaIndex (0,2,5),true,(8373/25000)⟩⟩, .regular ⟨.polynomial 26,[10],⟨areaIndex (2,4,5),false,(423167/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(423167/500000)⟩, ⟨areaIndex (0,2,5),true,(8373/25000)⟩, ⟨areaIndex (1,4,9),true,(206591/500000)⟩,
   ⟨areaIndex (0,4,5),true,(8373/25000)⟩, ⟨areaIndex (0,3,5),true,(424011/1000000)⟩, ⟨areaIndex (4,7,9),true,(176313/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(40273/250000)⟩, ⟨areaIndex (0,7,9),true,(1471/12500)⟩, ⟨areaIndex (1,5,7),true,(86581/500000)⟩,
   ⟨areaIndex (1,3,9),true,(76919/500000)⟩, ⟨areaIndex (0,5,8),true,(3723/25000)⟩, ⟨areaIndex (2,3,4),true,(76833/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[301, 30, 12, 338, 345, 9, 2],⟨areaIndex (1,7,9),true,(71941/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[300, 34, 32, 339, 352, 16, 19],⟨areaIndex (1,2,7),true,(140277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[300, 307, 12, 337, 31, 329, 10],⟨areaIndex (1,7,8),true,(12959/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[301, 308, 13, 338, 16, 312, 234],⟨areaIndex (3,8,9),true,(29997/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[301, 307, 11, 36, 25, 312, 0],⟨areaIndex (3,7,8),true,(62757/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[300, 35, 332, 334, 353, 9, 8],⟨areaIndex (0,5,7),true,(42487/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[301, 36, 333, 335, 34, 27, 341],⟨areaIndex (0,7,8),true,(13267/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[301, 310, 6, 15, 24, 319, 316],⟨areaIndex (3,4,7),true,(145099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[8, 313, 91, 288, 359, 357, 356],⟨areaIndex (0,1,8),true,(116853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[9, 314, 92, 289, 10, 12],⟨areaIndex (0,5,8),true,(9309/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[10, 315, 93, 290, 10],⟨areaIndex (2,5,8),false,(59749/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[0, 101, 325, 328, 330, 291],⟨areaIndex (2,4,7),true,(132279/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(132279/1000000)⟩, ⟨areaIndex (2,5,8),false,(59749/100000)⟩, ⟨areaIndex (0,5,8),true,(9309/62500)⟩,
   ⟨areaIndex (0,1,8),true,(116853/1000000)⟩, ⟨areaIndex (3,4,7),true,(145099/1000000)⟩, ⟨areaIndex (0,7,8),true,(13267/100000)⟩,
   ⟨areaIndex (0,5,7),true,(42487/250000)⟩, ⟨areaIndex (3,7,8),true,(62757/500000)⟩, ⟨areaIndex (3,8,9),true,(29997/250000)⟩,
   ⟨areaIndex (1,7,8),true,(12959/125000)⟩, ⟨areaIndex (1,2,7),true,(140277/1000000)⟩, ⟨areaIndex (1,7,9),true,(71941/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[1, 102, 326, 329, 332, 243, 8],⟨areaIndex (3,7,9),true,(1818/15625)⟩⟩, .regular ⟨.polynomial 27,[351, 25, 5],⟨areaIndex (0,3,4),true,(169091/500000)⟩⟩,
   .regular ⟨.polynomial 28,[352, 8, 20],⟨areaIndex (0,3,5),true,(10601/25000)⟩⟩, .regular ⟨.polynomial 29,[353, 8, 10],⟨areaIndex (0,3,8),true,(21949/62500)⟩⟩,
   .regular ⟨.polynomial 30,[351, 6, 321],⟨areaIndex (0,4,5),true,(10467/31250)⟩⟩, .regular ⟨.polynomial 31,[15, 344, 5],⟨areaIndex (1,2,4),true,(91389/250000)⟩⟩,
   .regular ⟨.polynomial 32,[16, 15, 332],⟨areaIndex (1,2,8),true,(336949/1000000)⟩⟩, .regular ⟨.polynomial 33,[348, 346, 11],⟨areaIndex (1,3,4),true,(331099/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[347, 19, 25],⟨areaIndex (1,4,9),true,(82639/200000)⟩⟩, .regular ⟨.polynomial 35,[3, 341, 352, 32, 289],⟨areaIndex (1,2,3),true,(78901/500000)⟩⟩,
   .regular ⟨.polynomial 36,[33, 77, 342, 341, 284],⟨areaIndex (2,4,9),true,(38417/250000)⟩⟩, .regular ⟨.polynomial 4,[367, 332, 9, 343, 284],⟨areaIndex (0,3,9),true,(192477/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(192477/1000000)⟩, ⟨areaIndex (2,4,9),true,(38417/250000)⟩, ⟨areaIndex (1,2,3),true,(78901/500000)⟩,
   ⟨areaIndex (1,4,9),true,(82639/200000)⟩, ⟨areaIndex (1,3,4),true,(331099/1000000)⟩, ⟨areaIndex (1,2,8),true,(336949/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(91389/250000)⟩, ⟨areaIndex (0,4,5),true,(10467/31250)⟩, ⟨areaIndex (0,3,8),true,(21949/62500)⟩,
   ⟨areaIndex (0,3,5),true,(10601/25000)⟩, ⟨areaIndex (0,3,4),true,(169091/500000)⟩, ⟨areaIndex (3,7,9),true,(1818/15625)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 6,[373, 12, 367, 351, 320],⟨areaIndex (0,4,7),true,(25021/250000)⟩⟩, .regular ⟨.polynomial 38,[344, 334, 2, 337, 65],⟨areaIndex (2,3,4),true,(38417/250000)⟩⟩,
   .regular ⟨.polynomial 39,[27, 331, 9, 109, 26],⟨areaIndex (0,5,8),true,(148953/1000000)⟩⟩, .regular ⟨.polynomial 44,[358, 336, 6, 347, 295],⟨areaIndex (1,3,9),true,(153843/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[315, 366, 110, 378, 355, 13, 329],⟨areaIndex (1,5,7),true,(86583/500000)⟩⟩, .regular ⟨.polynomial 45,[367, 84, 16, 30, 5, 346, 291],⟨areaIndex (0,7,9),true,(117699/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[4, 333, 339, 347, 350, 112, 298],⟨areaIndex (3,5,7),true,(161093/1000000)⟩⟩, .regular ⟨.polynomial 12,[5, 334, 343, 108, 350, 18, 293],⟨areaIndex (4,7,9),true,(88157/500000)⟩⟩,
   .regular ⟨.polynomial 42,[370, 26, 1],⟨areaIndex (0,3,5),true,(424041/1000000)⟩⟩, .regular ⟨.polynomial 14,[368, 6, 338],⟨areaIndex (0,4,5),true,(334953/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[361, 33, 2],⟨areaIndex (1,4,9),true,(103299/250000)⟩⟩, .regular ⟨.polynomial 19,[12],⟨areaIndex (2,4,5),false,(211583/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(211583/250000)⟩, ⟨areaIndex (1,4,9),true,(103299/250000)⟩, ⟨areaIndex (0,4,5),true,(334953/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(424041/1000000)⟩, ⟨areaIndex (4,7,9),true,(88157/500000)⟩, ⟨areaIndex (3,5,7),true,(161093/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(117699/1000000)⟩, ⟨areaIndex (1,5,7),true,(86583/500000)⟩, ⟨areaIndex (1,3,9),true,(153843/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(148953/1000000)⟩, ⟨areaIndex (2,3,4),true,(38417/250000)⟩, ⟨areaIndex (0,4,7),true,(25021/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 24,[2],⟨areaIndex (0,2,5),true,(334953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[338, 29, 12, 375, 382, 9, 2],⟨areaIndex (1,7,9),true,(28777/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[337, 33, 31, 376, 389, 16, 19],⟨areaIndex (1,2,7),true,(2192/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[336, 342, 9, 33, 23, 347, 35],⟨areaIndex (3,7,8),true,(62759/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[335, 32, 367, 369, 388, 7, 6],⟨areaIndex (0,5,7),true,(169957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[336, 33, 368, 370, 32, 25, 376],⟨areaIndex (0,7,8),true,(66337/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[336, 345, 4, 13, 22, 354, 351],⟨areaIndex (3,4,7),true,(1451/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[7, 348, 126, 323, 6, 9],⟨areaIndex (0,5,8),true,(148959/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[382, 3, 13],⟨areaIndex (0,3,5),true,(8481/20000)⟩⟩, .regular ⟨.polynomial 30,[380, 1, 350],⟨areaIndex (0,4,5),true,(334959/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 373, 34],⟨areaIndex (1,2,4),true,(365567/1000000)⟩⟩, .regular ⟨.polynomial 32,[8, 44, 361],⟨areaIndex (1,2,8),true,(1053/3125)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(1053/3125)⟩, ⟨areaIndex (1,2,4),true,(365567/1000000)⟩, ⟨areaIndex (0,4,5),true,(334959/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(8481/20000)⟩, ⟨areaIndex (0,5,8),true,(148959/1000000)⟩, ⟨areaIndex (3,4,7),true,(1451/10000)⟩,
   ⟨areaIndex (0,7,8),true,(66337/500000)⟩, ⟨areaIndex (0,5,7),true,(169957/1000000)⟩, ⟨areaIndex (3,7,8),true,(62759/500000)⟩,
   ⟨areaIndex (1,2,7),true,(2192/15625)⟩, ⟨areaIndex (1,7,9),true,(28777/200000)⟩, ⟨areaIndex (0,2,5),true,(334953/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 35,[1, 368, 379, 22, 316],⟨areaIndex (1,2,3),true,(78903/500000)⟩⟩, .regular ⟨.polynomial 39,[12, 354, 3, 132, 13],⟨areaIndex (0,5,8),true,(74481/500000)⟩⟩,
   .regular ⟨.polynomial 14,[385, 0, 355],⟨areaIndex (0,4,5),true,(167481/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[350, 11, 9, 389, 402, 2, 3],⟨areaIndex (1,2,7),true,(140291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[347, 9, 379, 381, 400, 7, 1],⟨areaIndex (0,5,7),true,(169959/1000000)⟩⟩, .regular ⟨.polynomial 28,[391, 0, 22],⟨areaIndex (0,3,5),true,(106013/250000)⟩⟩,
   .regular ⟨.polynomial 32,[2, 51, 368],⟨areaIndex (1,2,8),true,(336963/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(336963/1000000)⟩, ⟨areaIndex (0,3,5),true,(106013/250000)⟩, ⟨areaIndex (0,5,7),true,(169959/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(140291/1000000)⟩, ⟨areaIndex (0,4,5),true,(167481/500000)⟩, ⟨areaIndex (0,5,8),true,(74481/500000)⟩,
   ⟨areaIndex (1,2,3),true,(78903/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(106013/250000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (1,2,4),false,(766147/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(336963/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(12959/125000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state28.contains) = true := by decide +kernel
  intro e he
  exact hb29 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmplhlStage0
