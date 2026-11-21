module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLLLHHHp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplllhhhpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((937383/4000000),(697543/2000000)), ((123163/1000000),(16637/62500)), ((1388479/2000000),(440717/500000)), ((679837/1000000),(907/1000)), ((123163/1000000),(16637/62500)), ((160893/200000),(197881/200000)), ((216163/1000000),(118603/250000)), ((208117/1000000),(268817/500000)), ((495189/1000000),(720093/1000000)), ((49381/200000),(255701/500000)), ((280501/500000),(352143/500000)), ((149153/250000),(847499/1000000)), ((167623/200000),(1)), ((122647/1000000),(680741/2000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (0,3,6) true,
   Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (1,8,9) false, Bracket.fact (0,2,6) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,4,6) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,4,6) false, Bracket.fact (1,5,6) false,
   Bracket.fact (1,7,9) false, Bracket.fact (2,4,6) true, Bracket.fact (2,4,8) false,
   Bracket.fact (2,6,8) false, Bracket.fact (3,5,6) true, Bracket.fact (4,6,7) true,
   Bracket.fact (4,6,8) true, Bracket.fact (4,6,9) true, Bracket.fact (5,6,8) true,
   Bracket.fact (5,8,9) false, Bracket.fact (6,7,8) true, Bracket.fact (6,8,9) false,
   Bracket.fact (5,6,9) true, Bracket.fact (0,6,9) false, Bracket.fact (4,7,9) true,
   Bracket.fact (2,6,7) false, Bracket.fact (5,6,7) true, Bracket.fact (0,6,8) false,
   Bracket.fact (1,6,8) false, Bracket.fact (0,6,7) false, Bracket.fact (1,6,7) false,
   Bracket.fact (3,6,7) true, Bracket.fact (3,6,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(988066525347/2000000000000)⟩, ⟨areaIndex (2,3,6),false,(166786477461/250000000000)⟩, ⟨areaIndex (1,4,8),false,(581123/1000000)⟩,
   ⟨areaIndex (1,3,6),false,(54987054159/125000000000)⟩, ⟨areaIndex (1,3,5),false,(195851150597/200000000000)⟩, ⟨areaIndex (1,3,4),false,(876837/1000000)⟩,
   ⟨areaIndex (1,2,5),false,(150047423751/200000000000)⟩, ⟨areaIndex (1,2,3),false,(687751797/1000000000)⟩, ⟨areaIndex (0,4,8),false,(1978487083867/4000000000000)⟩,
   ⟨areaIndex (0,3,6),false,(165591619941/800000000000)⟩, ⟨areaIndex (0,3,5),false,(3020237/4000000)⟩, ⟨areaIndex (0,3,4),false,(568628968941/800000000000)⟩,
   ⟨areaIndex (0,2,5),false,(1331069789929/2000000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩,
   ⟨areaIndex (3,6,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,6),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,6),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(279/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(123163/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(45863/62500)⟩, ⟨areaIndex (1,2,7),true,(8454965439/80000000000)⟩,
   ⟨areaIndex (1,2,4),true,(171219/400000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,8),true,(1470888695371/4000000000000)⟩,
   ⟨areaIndex (0,2,4),true,(1980257169921/4000000000000)⟩, ⟨areaIndex (0,2,3),true,(869797396247/1600000000000)⟩, ⟨areaIndex (0,1,8),true,(704344930361/4000000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(123163/1000000)⟩, ⟨areaIndex (0,1,3),true,(231371031059/800000000000)⟩,
   ⟨areaIndex (0,1,2),true,(160497779877/1600000000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,8) false false
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (988066525347/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,6) true false
      [((1),[7]), ((-1),[2, 7]), ((-1),[3, 6]), ((1),[2, 3])] (166786477461/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,8) false false
      [((-1),[4, 11]), ((1),[1, 11]), ((1),[10]), ((-1),[1])] (581123/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,6) true false
      [((1),[7]), ((-1),[1, 7]), ((-1),[3, 6]), ((1),[1, 3])] (54987054159/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (195851150597/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (876837/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (150047423751/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (687751797/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,8) false false
      [((-1),[4, 11]), ((1),[0, 4]), ((1),[10]), ((-1),[0, 10])] (1978487083867/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,6) true false
      [((1),[7]), ((-1),[0]), ((-1),[3, 6]), ((1),[0, 6])] (165591619941/800000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (3020237/4000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (568628968941/800000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (1331069789929/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (123163/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (45863/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,7) true true
      [((-1),[2, 9]), ((1),[1, 9])] (8454965439/80000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (171219/400000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (1470888695371/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (1980257169921/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (869797396247/1600000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (704344930361/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (123163/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (231371031059/800000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true true
      [((1),[0, 1]), ((-1),[0, 2])] (160497779877/1600000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,2,8) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,3,4,6,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,4,6⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,6,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,0,2,6,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,0,4,5,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨3,0,4,6,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨3,1,4,6,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨4,0,1,3,6⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨6,0,3,4,8⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 3 1 4 5 6

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 3 2 4 5 6

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 8 1 2 4 6

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 3 2 4 7 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 4 0 2 6 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 1 4 0 3 5 6

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 1 4 0 3 6 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 2 7 0 3 4 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 4 6 0 1 3 5

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,3,4,6)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,4,6,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,2,3,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,2,4,6)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,4,7,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (3,4,6,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def terms31 : SignedPoly := [((1),[(0,3,5),(0,3,4)]), ((-897/1000),[(0,3,5)]), ((897/1000),[(0,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.domain.quad_support hs (a := 0) (b := 3) (c := 4) (d := 5) (sg := true) (ps := [6, 8]) (i := 2) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms32 : SignedPoly := [((1),[(0,3,4),(0,3,5)]), ((-897/1000),[(0,3,4)]), ((897/1000),[(3,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.quad_support hs (a := 3) (b := 0) (c := 5) (d := 4) (sg := false) (ps := [6, 8]) (i := 2) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   clause31_holds S hs,
   clause32_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 38, 35],⟨areaIndex (3,4,6),false,(524787/1000000)⟩⟩, .regular ⟨.polynomial 1,[33, 28, 22],⟨areaIndex (1,2,8),true,(291687/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[42, 36, 39, 37, 10],⟨areaIndex (0,3,6),true,(147973/1000000)⟩⟩, .regular ⟨.polynomial 3,[45, 24, 44, 28, 3],⟨areaIndex (0,2,7),true,(10151/62500)⟩⟩,
   .regular ⟨.polynomial 4,[37, 25, 2, 29, 4],⟨areaIndex (1,2,7),true,(135487/1000000)⟩⟩, .regular ⟨.polynomial 5,[52, 24, 2, 36, 16],⟨areaIndex (1,3,6),true,(16643/62500)⟩⟩,
   .regular ⟨.polynomial 6,[53, 24, 43, 37, 17],⟨areaIndex (1,3,8),true,(133853/1000000)⟩⟩, .regular ⟨.polynomial 7,[54, 22, 4, 0, 10],⟨areaIndex (0,3,8),true,(106169/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[51, 26, 0, 34, 19],⟨areaIndex (2,3,8),true,(174789/1000000)⟩⟩, .regular ⟨.polynomial 9,[52, 24, 6, 0, 10],⟨areaIndex (0,3,8),true,(114549/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[50, 26, 0, 30, 20],⟨areaIndex (3,4,8),true,(24897/250000)⟩⟩, .regular ⟨.polynomial 11,[51, 26, 8, 0, 10],⟨areaIndex (0,3,8),true,(151067/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(151067/1000000)⟩, ⟨areaIndex (3,4,8),true,(24897/250000)⟩, ⟨areaIndex (0,3,8),true,(114549/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(174789/1000000)⟩, ⟨areaIndex (0,3,8),true,(106169/1000000)⟩, ⟨areaIndex (1,3,8),true,(133853/1000000)⟩,
   ⟨areaIndex (1,3,6),true,(16643/62500)⟩, ⟨areaIndex (1,2,7),true,(135487/1000000)⟩, ⟨areaIndex (0,2,7),true,(10151/62500)⟩,
   ⟨areaIndex (0,3,6),true,(147973/1000000)⟩, ⟨areaIndex (1,2,8),true,(291687/1000000)⟩, ⟨areaIndex (3,4,6),false,(524787/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[43, 27, 6, 1, 11],⟨areaIndex (1,3,8),true,(90287/500000)⟩⟩, .regular ⟨.polynomial 13,[59, 32, 53, 41, 18],⟨areaIndex (0,4,6),true,(28199/250000)⟩⟩,
   .regular ⟨.polynomial 14,[56, 34, 50, 40, 25],⟨areaIndex (2,4,5),true,(77789/500000)⟩⟩, .regular ⟨.polynomial 15,[1, 30, 49, 34, 24],⟨areaIndex (4,6,8),true,(176033/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[45, 13, 30, 63, 44, 55, 27],⟨areaIndex (1,5,6),true,(30857/200000)⟩⟩, .regular ⟨.polynomial 17,[2, 14, 31, 60, 40, 57, 27],⟨areaIndex (2,4,6),true,(91463/500000)⟩⟩,
   .regular ⟨.polynomial 18,[51, 52, 0, 62, 46, 59, 26],⟨areaIndex (1,2,6),true,(26843/125000)⟩⟩, .regular ⟨.polynomial 19,[44, 6, 40, 50, 43, 49, 26],⟨areaIndex (4,7,8),true,(40343/250000)⟩⟩,
   .regular ⟨.polynomial 20,[42, 66, 54, 53, 61, 48, 22],⟨areaIndex (0,2,6),true,(93241/500000)⟩⟩, .regular ⟨.polynomial 21,[60, 49, 38, 67, 18, 50, 26],⟨areaIndex (0,5,6),true,(133581/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[37, 68, 56, 53, 10, 50, 24],⟨areaIndex (0,3,6),true,(161321/1000000)⟩⟩, .regular ⟨.polynomial 22,[38, 69, 57, 54, 11, 51, 32],⟨areaIndex (1,4,8),true,(452909/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(452909/1000000)⟩, ⟨areaIndex (0,3,6),true,(161321/1000000)⟩, ⟨areaIndex (0,5,6),true,(133581/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(93241/500000)⟩, ⟨areaIndex (4,7,8),true,(40343/250000)⟩, ⟨areaIndex (1,2,6),true,(26843/125000)⟩,
   ⟨areaIndex (2,4,6),true,(91463/500000)⟩, ⟨areaIndex (1,5,6),true,(30857/200000)⟩, ⟨areaIndex (4,6,8),true,(176033/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(77789/500000)⟩, ⟨areaIndex (0,4,6),true,(28199/250000)⟩, ⟨areaIndex (1,3,8),true,(90287/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[64, 45, 13, 20, 12, 49, 32],⟨areaIndex (2,3,7),true,(23949/125000)⟩⟩, .regular ⟨.polynomial 24,[72, 39, 64, 53, 70, 44, 29],⟨areaIndex (0,4,6),true,(1873/15625)⟩⟩,
   .regular ⟨.polynomial 25,[37, 3, 0],⟨areaIndex (3,4,6),false,(214797/500000)⟩⟩, .regular ⟨.polynomial 26,[1, 61, 11],⟨areaIndex (0,4,8),true,(77781/200000)⟩⟩,
   .regular ⟨.polynomial 27,[23, 58, 3],⟨areaIndex (1,2,3),true,(420079/1000000)⟩⟩, .regular ⟨.polynomial 28,[10, 57, 11],⟨areaIndex (1,2,4),true,(49067/100000)⟩⟩,
   .regular ⟨.polynomial 29,[55, 51, 10],⟨areaIndex (2,4,8),true,(86843/250000)⟩⟩, .regular ⟨.polynomial 30,[20, 46, 15],⟨areaIndex (3,4,6),true,(368621/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 47, 16],⟨areaIndex (3,4,8),false,(160561/1000000)⟩⟩, .support 31 ⟨areaIndex (0,3,5), areaIndex (0,3,4), areaIndex (0,4,5), (897/1000)⟩ [72, 44] ⟨areaIndex (0,4,5),true,(144071/1000000)⟩,
   .support 32 ⟨areaIndex (0,3,4), areaIndex (0,3,5), areaIndex (3,4,5), (897/1000)⟩ [74, 44] ⟨areaIndex (3,4,5),true,(54909/500000)⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[47, 58, 13, 14, 7, 4, 48],⟨areaIndex (4,6,8),true,(46351/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(46351/250000)⟩, ⟨areaIndex (3,4,5),true,(54909/500000)⟩, ⟨areaIndex (0,4,5),true,(144071/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(160561/1000000)⟩, ⟨areaIndex (3,4,6),true,(368621/1000000)⟩, ⟨areaIndex (2,4,8),true,(86843/250000)⟩,
   ⟨areaIndex (1,2,4),true,(49067/100000)⟩, ⟨areaIndex (1,2,3),true,(420079/1000000)⟩, ⟨areaIndex (0,4,8),true,(77781/200000)⟩,
   ⟨areaIndex (3,4,6),false,(214797/500000)⟩, ⟨areaIndex (0,4,6),true,(1873/15625)⟩, ⟨areaIndex (2,3,7),true,(23949/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,0,5, true⟩,[47, 25, 8, 24, 75, 2],⟨areaIndex (0,5,8),true,(20517/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[48, 26, 9, 25, 85, 8, 7],⟨areaIndex (1,2,8),true,(89559/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[49, 27, 10, 26, 85, 69],⟨areaIndex (1,3,8),true,(196481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,4, false⟩,[49, 55, 2, 27, 50, 5],⟨areaIndex (0,4,8),false,(226103/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[50, 56, 3, 28, 80, 5],⟨areaIndex (3,4,8),true,(107451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,1,2, false⟩,[1, 5, 75, 15, 89, 11, 3],⟨areaIndex (1,2,6),true,(248963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,1,3, false⟩,[2, 6, 76, 16, 89, 73, 3],⟨areaIndex (1,3,6),true,(345007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,3,4, true⟩,[3, 7, 77, 17, 54, 10],⟨areaIndex (3,4,6),false,(6543/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,8, true⟩,[50, 67, 27, 2, 20, 13, 57],⟨areaIndex (4,6,8),true,(7597/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,0,4, true⟩,[50, 13, 73, 2, 91, 85],⟨areaIndex (0,4,6),true,(25077/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,0,6, false⟩,[2, 1, 61, 5, 55, 0],⟨areaIndex (0,6,8),false,(4003/50000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,6,8),false,(4003/50000)⟩, ⟨areaIndex (0,4,6),true,(25077/200000)⟩, ⟨areaIndex (4,6,8),true,(7597/40000)⟩,
   ⟨areaIndex (3,4,6),false,(6543/15625)⟩, ⟨areaIndex (1,3,6),true,(345007/1000000)⟩, ⟨areaIndex (1,2,6),true,(248963/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(107451/1000000)⟩, ⟨areaIndex (0,4,8),false,(226103/500000)⟩, ⟨areaIndex (1,3,8),true,(196481/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(89559/250000)⟩, ⟨areaIndex (0,5,8),true,(20517/50000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replay_sound hs hx hr hb0 steps0_checked
  have hb2 := replay_sound hs hx hr hb1 steps1_checked
  have hb3 := replay_sound hs hx hr hb2 steps2_checked
  have hb4 := replay_sound hs hx hr hb3 steps3_checked
  exact false_of_endpoints (l := 81) (u := 0)
    (index := areaIndex (0,6,8)) (low := (93/1000))
    (high := (4003/50000)) hb4
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplllhhhpStage0
