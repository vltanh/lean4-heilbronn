module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmmmmpmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmmpmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((202391/1000000),(134151/200000)), ((58861/500000),(144489/500000)), ((236217/500000),(881577/1000000)), ((348561/500000),(907/1000)), ((58861/500000),(144489/500000)), ((348561/500000),(9923/10000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((18607/50000),(80619/100000)), ((7609/62500),(54473/100000)), ((532513/1000000),(441481/500000)), ((46163/125000),(786351/1000000)), ((645421/1000000),(1)), ((7609/62500),(354073/500000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,7,9) true, Bracket.fact (4,8,9) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,2,7) true, Bracket.fact (4,7,9) true,
   Bracket.fact (5,7,9) true, Bracket.fact (2,4,8) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(8155015887/10000000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,4,9),false,(48672117747/62500000000)⟩,
   ⟨areaIndex (2,3,4),false,(106161223/125000000)⟩, ⟨areaIndex (1,4,9),false,(441139/500000)⟩, ⟨areaIndex (1,4,5),false,(144489/500000)⟩,
   ⟨areaIndex (1,3,5),false,(4911291567/5000000000)⟩, ⟨areaIndex (1,3,4),false,(441139/500000)⟩, ⟨areaIndex (1,2,9),false,(54092086283/100000000000)⟩,
   ⟨areaIndex (1,2,4),false,(152771/200000)⟩, ⟨areaIndex (1,2,3),false,(138563297/200000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,3),false,(175804631673/200000000000)⟩, ⟨areaIndex (0,1,4),false,(144489/500000)⟩, ⟨areaIndex (0,1,3),false,(73902460761/100000000000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(150566603/1250000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(138247168791/500000000000)⟩, ⟨areaIndex (1,4,5),true,(58861/500000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(348561/500000)⟩, ⟨areaIndex (1,3,4),true,(355511/500000)⟩, ⟨areaIndex (1,2,9),true,(279/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(5733/31250)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(26097539239/100000000000)⟩, ⟨areaIndex (0,2,4),true,(5862728811/25000000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,8),true,(127425170769/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(58861/500000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (8155015887/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (48672117747/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (106161223/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (441139/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (144489/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (4911291567/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (441139/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (54092086283/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (152771/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (138563297/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (175804631673/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (144489/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (73902460761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (150566603/1250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (138247168791/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (58861/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (348561/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (355511/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (5733/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (26097539239/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (5862728811/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (127425170769/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (58861/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,3) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 2 1 3 7 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 3 2 4 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 1 3 2 5 7 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 7 0 2 3 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 8 2 3 4 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 4 0 1 3 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 7 1 3 4 5

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 7 1 3 4 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 9 1 3 4 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 7 9 0 1 2 3

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 7 9 1 2 3 4

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 8 9 0 2 3 4

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 8 9 1 3 4 5

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,1,3,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,3,8,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,2,3,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,3,4,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,4,7,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,4,7,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,5,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (3,4,8,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def terms34 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation40 : Relation := .fan (1,2,3) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,2,8) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,3,4) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (2,4,8) 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (2,5,8) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (3,4,9) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨3,1,4,7,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 1 5 0 2 3 4

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 2 4 1 3 7 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 4 8 1 2 3 5

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 8 9 1 2 3 4

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (0,2,7,8)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (1,2,7,8)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (1,2,7,9)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .fan (2,4,9) 7

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨2,4,7,8,9⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨4,2,5,8,9⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 1 3 4 5 8 9

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 2 5 1 3 7 8

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 4 7 1 2 3 5

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (0,2,3,8)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (3,5,8,9)

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .fan (2,3,5) 7

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (0,2,3,7)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (2,3,5,7)

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (3,4,7,8)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .plucker ⟨3,0,5,7,8⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .fan (0,2,3) 7

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .fan (0,2,8) 7

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .fan (0,3,7) 8

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .plucker ⟨7,0,2,3,8⟩

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .six 8 9 2 3 4 5

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .plucker ⟨7,1,3,4,9⟩

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .plucker ⟨8,0,2,3,7⟩

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .six 3 7 4 5 8 9

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .six 7 9 1 2 3 5

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .affine (0,1,2,3)

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .fan (1,2,9) 7

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .fan (3,5,9) 8

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .plucker ⟨3,0,7,8,9⟩

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .plucker ⟨7,1,3,5,9⟩

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .plucker ⟨7,2,5,8,9⟩

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .six 0 3 1 2 4 8

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .six 0 3 1 2 4 9

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .six 0 3 1 2 5 8

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .six 0 3 5 7 8 9

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .six 1 7 2 3 4 9

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .six 1 9 2 4 7 8

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .six 3 5 0 2 4 8

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .six 3 5 0 2 4 9

def clause106 : Clause := [(relation106.index facts false).getD []]

def relation107 : Relation := .six 3 7 0 4 8 9

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .six 3 8 0 1 4 5

def clause108 : Clause := [(relation108.index facts false).getD []]

def relation109 : Relation := .six 4 9 0 2 3 5

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .six 4 9 0 3 7 8

def clause110 : Clause := [(relation110.index facts true).getD []]

def relation111 : Relation := .six 5 7 1 4 8 9

def clause111 : Clause := [(relation111.index facts true).getD []]

def relation112 : Relation := .affine (0,3,7,9)

def clause112 : Clause := [(relation112.index facts false).getD []]

def relation113 : Relation := .affine (1,3,4,8)

def clause113 : Clause := [(relation113.index facts true).getD []]

def relation114 : Relation := .affine (1,3,5,8)

def clause114 : Clause := [(relation114.index facts true).getD []]

def relation115 : Relation := .affine (3,5,7,8)

def clause115 : Clause := [(relation115.index facts true).getD []]

def relation116 : Relation := .fan (0,3,9) 8

def clause116 : Clause := [(relation116.index facts false).getD []]

def relation117 : Relation := .fan (3,5,7) 8

def clause117 : Clause := [(relation117.index facts true).getD []]

def relation118 : Relation := .plucker ⟨0,3,7,8,9⟩

def clause118 : Clause := [(relation118.index facts false).getD []]

def relation119 : Relation := .plucker ⟨1,0,2,3,7⟩

def clause119 : Clause := [(relation119.index facts false).getD []]

def relation120 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause120 : Clause := [(relation120.index facts true).getD []]

def relation121 : Relation := .plucker ⟨3,0,2,4,7⟩

def clause121 : Clause := [(relation121.index facts true).getD []]

def relation122 : Relation := .plucker ⟨4,0,1,2,3⟩

def clause122 : Clause := [(relation122.index facts false).getD []]

def relation123 : Relation := .plucker ⟨4,0,1,2,5⟩

def clause123 : Clause := [(relation123.index facts true).getD []]

def relation124 : Relation := .plucker ⟨4,1,2,3,7⟩

def clause124 : Clause := [(relation124.index facts true).getD []]

def relation125 : Relation := .plucker ⟨4,1,7,8,9⟩

def clause125 : Clause := [(relation125.index facts true).getD []]

def relation126 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause126 : Clause := [(relation126.index facts false).getD []]

def relation127 : Relation := .plucker ⟨5,0,1,4,7⟩

def clause127 : Clause := [(relation127.index facts true).getD []]

def relation128 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause128 : Clause := [(relation128.index facts true).getD []]

def relation129 : Relation := .plucker ⟨5,0,3,4,7⟩

def clause129 : Clause := [(relation129.index facts false).getD []]

def relation130 : Relation := .plucker ⟨7,0,1,3,9⟩

def clause130 : Clause := [(relation130.index facts true).getD []]

def relation131 : Relation := .plucker ⟨7,0,2,3,5⟩

def clause131 : Clause := [(relation131.index facts true).getD []]

def relation132 : Relation := .plucker ⟨7,0,2,4,5⟩

def clause132 : Clause := [(relation132.index facts false).getD []]

def relation133 : Relation := .plucker ⟨7,0,2,4,8⟩

def clause133 : Clause := [(relation133.index facts false).getD []]

def relation134 : Relation := .plucker ⟨7,0,2,5,8⟩

def clause134 : Clause := [(relation134.index facts false).getD []]

def relation135 : Relation := .plucker ⟨7,0,3,4,5⟩

def clause135 : Clause := [(relation135.index facts true).getD []]

def relation136 : Relation := .plucker ⟨7,0,3,4,8⟩

def clause136 : Clause := [(relation136.index facts false).getD []]

def relation137 : Relation := .plucker ⟨7,0,3,5,8⟩

def clause137 : Clause := [(relation137.index facts false).getD []]

def relation138 : Relation := .plucker ⟨7,0,4,5,8⟩

def clause138 : Clause := [(relation138.index facts true).getD []]

def relation139 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause139 : Clause := [(relation139.index facts true).getD []]

def relation140 : Relation := .plucker ⟨7,1,3,5,8⟩

def clause140 : Clause := [(relation140.index facts false).getD []]

def relation141 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause141 : Clause := [(relation141.index facts false).getD []]

def relation142 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause142 : Clause := [(relation142.index facts true).getD []]

def relation143 : Relation := .plucker ⟨7,2,3,8,9⟩

def clause143 : Clause := [(relation143.index facts false).getD []]

def relation144 : Relation := .plucker ⟨7,2,4,5,8⟩

def clause144 : Clause := [(relation144.index facts false).getD []]

def relation145 : Relation := .plucker ⟨7,4,5,8,9⟩

def clause145 : Clause := [(relation145.index facts true).getD []]

def relation146 : Relation := .plucker ⟨8,0,1,3,7⟩

def clause146 : Clause := [(relation146.index facts false).getD []]

def relation147 : Relation := .plucker ⟨8,0,1,5,7⟩

def clause147 : Clause := [(relation147.index facts false).getD []]

def relation148 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause148 : Clause := [(relation148.index facts true).getD []]

def relation149 : Relation := .plucker ⟨8,0,4,5,7⟩

def clause149 : Clause := [(relation149.index facts false).getD []]

def relation150 : Relation := .plucker ⟨8,0,4,7,9⟩

def clause150 : Clause := [(relation150.index facts true).getD []]

def relation151 : Relation := .plucker ⟨8,1,4,5,7⟩

def clause151 : Clause := [(relation151.index facts false).getD []]

def relation152 : Relation := .plucker ⟨8,1,4,7,9⟩

def clause152 : Clause := [(relation152.index facts true).getD []]

def relation153 : Relation := .plucker ⟨8,3,4,5,7⟩

def clause153 : Clause := [(relation153.index facts true).getD []]

def relation154 : Relation := .plucker ⟨8,3,4,7,9⟩

def clause154 : Clause := [(relation154.index facts false).getD []]

def relation155 : Relation := .plucker ⟨9,0,2,3,7⟩

def clause155 : Clause := [(relation155.index facts true).getD []]

def relation156 : Relation := .plucker ⟨9,0,2,3,8⟩

def clause156 : Clause := [(relation156.index facts false).getD []]

def relation157 : Relation := .plucker ⟨9,0,3,7,8⟩

def clause157 : Clause := [(relation157.index facts true).getD []]

def relation158 : Relation := .plucker ⟨9,1,2,7,8⟩

def clause158 : Clause := [(relation158.index facts false).getD []]

def relation159 : Relation := .plucker ⟨9,2,3,7,8⟩

def clause159 : Clause := [(relation159.index facts false).getD []]

def relation160 : Relation := .plucker ⟨9,2,4,7,8⟩

def clause160 : Clause := [(relation160.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130, clause131, clause132, clause133, clause134, clause135, clause136, clause137, clause138, clause139, clause140, clause141, clause142, clause143, clause144, clause145, clause146, clause147, clause148, clause149, clause150, clause151, clause152, clause153, clause154, clause155, clause156, clause157, clause158, clause159, clause160]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation124 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation125 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation126 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation127 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation128 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation129 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation130 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation131 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation132 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation133 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation134 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation135 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation136 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation137 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation138 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation139 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation140 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation141 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation142 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation143 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation144 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation145 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation146 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation147 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation148 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation149 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation150 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation151 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation152 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation153 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation154 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation155 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation156 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation157 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation158 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation159 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation160 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[48, 44, 35],⟨areaIndex (0,1,3),true,(12537/40000)⟩⟩, .regular ⟨.polynomial 1,[8, 36, 20],⟨areaIndex (1,4,8),false,(348139/500000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 31, 21],⟨areaIndex (2,4,8),false,(66329/100000)⟩⟩, .regular ⟨.polynomial 3,[55, 45, 53, 49, 16],⟨areaIndex (0,2,5),true,(527/5000)⟩⟩,
   .regular ⟨.polynomial 4,[56, 32, 51, 42, 15],⟨areaIndex (1,2,3),true,(145731/500000)⟩⟩, .regular ⟨.polynomial 5,[52, 31, 51, 35, 8],⟨areaIndex (0,2,7),true,(50837/500000)⟩⟩,
   .regular ⟨.polynomial 6,[47, 34, 44, 37, 16],⟨areaIndex (2,4,9),true,(152051/500000)⟩⟩, .regular ⟨.polynomial 7,[38, 29, 36, 33, 4],⟨areaIndex (2,3,7),true,(22069/200000)⟩⟩,
   .regular ⟨.polynomial 8,[53, 43, 52, 45, 22],⟨areaIndex (3,4,8),true,(122317/1000000)⟩⟩, .regular ⟨.polynomial 9,[4, 27, 46, 37, 12],⟨areaIndex (1,3,9),true,(173607/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[61, 30, 52, 47, 15],⟨areaIndex (0,3,4),true,(266709/1000000)⟩⟩, .regular ⟨.polynomial 11,[52, 2, 48, 36, 14],⟨areaIndex (1,4,8),true,(259999/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(259999/1000000)⟩, ⟨areaIndex (0,3,4),true,(266709/1000000)⟩, ⟨areaIndex (1,3,9),true,(173607/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(122317/1000000)⟩, ⟨areaIndex (2,3,7),true,(22069/200000)⟩, ⟨areaIndex (2,4,9),true,(152051/500000)⟩,
   ⟨areaIndex (0,2,7),true,(50837/500000)⟩, ⟨areaIndex (1,2,3),true,(145731/500000)⟩, ⟨areaIndex (0,2,5),true,(527/5000)⟩,
   ⟨areaIndex (2,4,8),false,(66329/100000)⟩, ⟨areaIndex (1,4,8),false,(348139/500000)⟩, ⟨areaIndex (0,1,3),true,(12537/40000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[62, 32, 54, 48, 17],⟨areaIndex (0,3,5),true,(6357/25000)⟩⟩, .regular ⟨.polynomial 13,[30, 65, 45, 60, 3, 7, 24],⟨areaIndex (1,3,7),true,(8181/62500)⟩⟩,
   .regular ⟨.polynomial 14,[40, 49, 36, 51, 39, 0, 24],⟨areaIndex (4,7,8),true,(160639/1000000)⟩⟩, .regular ⟨.polynomial 15,[39, 50, 37, 51, 38, 1, 25],⟨areaIndex (5,7,8),true,(79387/500000)⟩⟩,
   .regular ⟨.polynomial 16,[63, 48, 44, 65, 59, 56, 27],⟨areaIndex (1,3,7),true,(2857/20000)⟩⟩, .regular ⟨.polynomial 17,[35, 56, 10, 52, 45, 5, 20],⟨areaIndex (1,8,9),true,(6137/40000)⟩⟩,
   .regular ⟨.polynomial 18,[17, 43, 53, 64, 62, 59, 21],⟨areaIndex (0,1,8),true,(148731/1000000)⟩⟩, .regular ⟨.polynomial 19,[39, 59, 53, 11, 55, 45, 26],⟨areaIndex (2,5,7),true,(98009/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[57, 42, 11, 60, 55, 46, 18],⟨areaIndex (2,3,7),true,(7733/62500)⟩⟩, .regular ⟨.polynomial 21,[12, 59, 9, 49, 56, 14, 28],⟨areaIndex (2,8,9),true,(98141/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[74, 39, 69, 54, 21, 43, 32],⟨areaIndex (0,7,9),true,(29543/200000)⟩⟩, .regular ⟨.polynomial 23,[54, 55, 60, 44, 64, 40, 33],⟨areaIndex (4,7,9),true,(53307/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(53307/250000)⟩, ⟨areaIndex (0,7,9),true,(29543/200000)⟩, ⟨areaIndex (2,8,9),true,(98141/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(7733/62500)⟩, ⟨areaIndex (2,5,7),true,(98009/1000000)⟩, ⟨areaIndex (0,1,8),true,(148731/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(6137/40000)⟩, ⟨areaIndex (1,3,7),true,(2857/20000)⟩, ⟨areaIndex (5,7,8),true,(79387/500000)⟩,
   ⟨areaIndex (4,7,8),true,(160639/1000000)⟩, ⟨areaIndex (1,3,7),true,(8181/62500)⟩, ⟨areaIndex (0,3,5),true,(6357/25000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[71, 39, 13, 2, 70, 40, 27],⟨areaIndex (0,8,9),true,(66247/500000)⟩⟩, .regular ⟨.polynomial 25,[45, 7, 59, 41, 61, 40, 32],⟨areaIndex (5,8,9),true,(6379/62500)⟩⟩,
   .regular ⟨.polynomial 26,[7, 70, 61],⟨areaIndex (0,1,3),true,(334731/1000000)⟩⟩, .regular ⟨.polynomial 27,[71, 2, 43],⟨areaIndex (0,3,9),true,(159247/500000)⟩⟩,
   .regular ⟨.polynomial 28,[68, 11, 7],⟨areaIndex (1,2,3),true,(179789/500000)⟩⟩, .regular ⟨.polynomial 29,[32, 8, 55],⟨areaIndex (3,4,7),false,(316281/500000)⟩⟩,
   .regular ⟨.polynomial 30,[56, 52, 15],⟨areaIndex (2,4,8),true,(346639/1000000)⟩⟩, .regular ⟨.polynomial 31,[57, 52, 7],⟨areaIndex (2,4,9),true,(99807/250000)⟩⟩,
   .regular ⟨.polynomial 32,[12, 54, 16],⟨areaIndex (2,5,8),true,(349783/1000000)⟩⟩, .regular ⟨.polynomial 33,[24, 49, 48],⟨areaIndex (3,4,9),true,(308317/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[5],⟨areaIndex (1,2,5),true,(179789/500000)⟩⟩, .regular ⟨.polynomial 35,[55],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(179789/500000)⟩, ⟨areaIndex (3,4,9),true,(308317/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(349783/1000000)⟩, ⟨areaIndex (2,4,9),true,(99807/250000)⟩, ⟨areaIndex (2,4,8),true,(346639/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(316281/500000)⟩, ⟨areaIndex (1,2,3),true,(179789/500000)⟩, ⟨areaIndex (0,3,9),true,(159247/500000)⟩,
   ⟨areaIndex (0,1,3),true,(334731/1000000)⟩, ⟨areaIndex (5,8,9),true,(6379/62500)⟩, ⟨areaIndex (0,8,9),true,(66247/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[67],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,4, false⟩,[51, 72, 81, 18, 88, 44],⟨areaIndex (1,4,8),false,(64541/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[52, 73, 82, 19, 85, 9],⟨areaIndex (2,3,8),true,(132583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[53, 74, 83, 20, 85, 80, 42],⟨areaIndex (2,4,8),false,(582941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[54, 75, 84, 21, 36, 5, 4],⟨areaIndex (2,5,8),false,(62021/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[55, 76, 85, 22, 30, 78],⟨areaIndex (3,4,8),true,(123039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[56, 77, 86, 23, 29, 78],⟨areaIndex (3,5,8),true,(4789/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[57, 78, 87, 24, 85, 77, 63],⟨areaIndex (4,5,8),true,(96111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[54, 23, 27, 84, 95, 90, 33],⟨areaIndex (0,4,7),true,(161801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[53, 66, 77, 85, 18, 92, 17],⟨areaIndex (0,3,7),true,(77169/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[54, 67, 78, 86, 83, 77, 12],⟨areaIndex (3,4,7),true,(443863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[55, 68, 79, 87, 82, 8, 63],⟨areaIndex (3,7,8),true,(19961/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(19961/200000)⟩, ⟨areaIndex (3,4,7),true,(443863/1000000)⟩, ⟨areaIndex (0,3,7),true,(77169/200000)⟩,
   ⟨areaIndex (0,4,7),true,(161801/1000000)⟩, ⟨areaIndex (4,5,8),true,(96111/1000000)⟩, ⟨areaIndex (3,5,8),true,(4789/40000)⟩,
   ⟨areaIndex (3,4,8),true,(123039/1000000)⟩, ⟨areaIndex (2,5,8),false,(62021/100000)⟩, ⟨areaIndex (2,4,8),false,(582941/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(132583/1000000)⟩, ⟨areaIndex (1,4,8),false,(64541/100000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,4,8, true⟩,[56, 69, 80, 88, 36, 17, 63],⟨areaIndex (4,7,8),true,(165319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[57, 70, 81, 89, 82, 16, 23],⟨areaIndex (5,7,8),true,(174643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[57, 8, 38, 85, 88, 78, 18],⟨areaIndex (2,8,9),true,(151217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[54, 4, 77, 30, 16, 87, 85],⟨areaIndex (1,5,7),true,(307569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[55, 10, 21, 13, 104, 25, 103],⟨areaIndex (0,1,8),true,(97761/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[56, 11, 22, 14, 18, 89, 87],⟨areaIndex (1,5,8),true,(389243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[14, 5, 76, 80, 85, 15],⟨areaIndex (2,3,7),true,(131869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[15, 6, 77, 81, 83, 21, 71],⟨areaIndex (3,7,9),true,(2547/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[15, 6, 78, 36, 21, 95],⟨areaIndex (1,2,7),true,(98007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[27, 8, 9, 15, 88, 2],⟨areaIndex (2,3,8),true,(33787/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[59, 73, 74, 16, 12, 13, 35],⟨areaIndex (0,7,8),true,(181513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,7, false⟩,[59, 33, 75, 16, 42, 7, 91],⟨areaIndex (1,7,8),true,(30927/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(30927/250000)⟩, ⟨areaIndex (0,7,8),true,(181513/1000000)⟩, ⟨areaIndex (2,3,8),true,(33787/250000)⟩,
   ⟨areaIndex (1,2,7),true,(98007/1000000)⟩, ⟨areaIndex (3,7,9),true,(2547/20000)⟩, ⟨areaIndex (2,3,7),true,(131869/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(389243/1000000)⟩, ⟨areaIndex (0,1,8),true,(97761/500000)⟩, ⟨areaIndex (1,5,7),true,(307569/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(151217/1000000)⟩, ⟨areaIndex (5,7,8),true,(174643/1000000)⟩, ⟨areaIndex (4,7,8),true,(165319/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[82, 12],⟨areaIndex (0,2,3),true,(139931/200000)⟩⟩, .regular ⟨.polynomial 38,[83, 13],⟨areaIndex (2,3,4),true,(139931/200000)⟩⟩,
   .regular ⟨.polynomial 39,[84, 14],⟨areaIndex (2,3,5),true,(139931/200000)⟩⟩, .regular ⟨.polynomial 0,[10, 107, 98],⟨areaIndex (0,1,3),true,(190761/500000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 47, 9],⟨areaIndex (1,2,3),true,(186363/500000)⟩⟩, .regular ⟨.polynomial 41,[8, 5, 87],⟨areaIndex (1,2,8),true,(62943/200000)⟩⟩,
   .regular ⟨.polynomial 42,[69, 11, 92],⟨areaIndex (3,4,7),false,(624421/1000000)⟩⟩, .regular ⟨.polynomial 43,[93, 89, 18],⟨areaIndex (2,4,8),true,(351319/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[48, 90, 18],⟨areaIndex (2,5,8),true,(91413/250000)⟩⟩, .regular ⟨.polynomial 45,[27, 85, 84],⟨areaIndex (3,4,9),true,(309039/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[9, 96, 116, 15, 73],⟨areaIndex (0,2,7),true,(56513/500000)⟩⟩, .regular ⟨.polynomial 46,[6, 98, 36, 9, 35],⟨areaIndex (1,2,4),true,(81719/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(81719/250000)⟩, ⟨areaIndex (0,2,7),true,(56513/500000)⟩, ⟨areaIndex (3,4,9),true,(309039/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(91413/250000)⟩, ⟨areaIndex (2,4,8),true,(351319/1000000)⟩, ⟨areaIndex (3,4,7),false,(624421/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(62943/200000)⟩, ⟨areaIndex (1,2,3),true,(186363/500000)⟩, ⟨areaIndex (0,1,3),true,(190761/500000)⟩,
   ⟨areaIndex (2,3,5),true,(139931/200000)⟩, ⟨areaIndex (2,3,4),true,(139931/200000)⟩, ⟨areaIndex (0,2,3),true,(139931/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 47,[37, 94, 6, 52, 31],⟨areaIndex (1,2,7),true,(103651/1000000)⟩⟩, .regular ⟨.polynomial 7,[11, 95, 15, 99, 33],⟨areaIndex (2,3,7),true,(133181/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[111, 18, 57, 4, 7],⟨areaIndex (1,3,9),true,(215711/1000000)⟩⟩, .regular ⟨.polynomial 49,[121, 95, 117, 13, 38],⟨areaIndex (0,3,4),true,(35489/125000)⟩⟩,
   .regular ⟨.polynomial 50,[4, 96, 110, 14, 83],⟨areaIndex (2,4,5),true,(12781/100000)⟩⟩, .regular ⟨.polynomial 51,[127, 14, 64, 42, 83],⟨areaIndex (0,2,5),true,(4979/31250)⟩⟩,
   .regular ⟨.polynomial 52,[0, 98, 120, 15, 41],⟨areaIndex (0,3,5),true,(261063/1000000)⟩⟩, .regular ⟨.polynomial 13,[23, 131, 111, 18, 4, 8, 90],⟨areaIndex (1,3,7),true,(72977/500000)⟩⟩,
   .regular ⟨.polynomial 14,[106, 115, 102, 117, 12, 0, 90],⟨areaIndex (4,7,8),true,(181939/1000000)⟩⟩, .regular ⟨.polynomial 15,[61, 116, 103, 117, 12, 1, 91],⟨areaIndex (5,7,8),true,(36753/200000)⟩⟩,
   .regular ⟨.polynomial 53,[21, 116, 20, 132, 6, 47, 88],⟨areaIndex (0,2,4),true,(63507/250000)⟩⟩, .regular ⟨.polynomial 18,[19, 15, 118, 0, 127, 11, 86],⟨areaIndex (0,1,8),true,(27679/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(27679/125000)⟩, ⟨areaIndex (0,2,4),true,(63507/250000)⟩, ⟨areaIndex (5,7,8),true,(36753/200000)⟩,
   ⟨areaIndex (4,7,8),true,(181939/1000000)⟩, ⟨areaIndex (1,3,7),true,(72977/500000)⟩, ⟨areaIndex (0,3,5),true,(261063/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(4979/31250)⟩, ⟨areaIndex (2,4,5),true,(12781/100000)⟩, ⟨areaIndex (0,3,4),true,(35489/125000)⟩,
   ⟨areaIndex (1,3,9),true,(215711/1000000)⟩, ⟨areaIndex (2,3,7),true,(133181/1000000)⟩, ⟨areaIndex (1,2,7),true,(103651/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 54,[28, 12, 116, 22, 9, 110, 86],⟨areaIndex (1,3,7),true,(10173/62500)⟩⟩, .regular ⟨.polynomial 19,[105, 12, 119, 11, 121, 111, 92],⟨areaIndex (2,5,7),true,(51089/500000)⟩⟩,
   .regular ⟨.polynomial 20,[123, 108, 44, 13, 121, 112, 48],⟨areaIndex (2,3,7),true,(67807/500000)⟩⟩, .regular ⟨.polynomial 55,[22, 43, 123, 19, 52, 45, 51],⟨areaIndex (1,4,8),true,(358299/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[26, 120, 125, 109, 16, 32, 98],⟨areaIndex (4,7,9),true,(124723/500000)⟩⟩, .regular ⟨.polynomial 24,[28, 104, 13, 38, 6, 105, 92],⟨areaIndex (0,8,9),true,(77491/500000)⟩⟩,
   .regular ⟨.polynomial 56,[25, 105, 127, 39, 18, 106, 93],⟨areaIndex (1,8,9),true,(101603/500000)⟩⟩, .regular ⟨.polynomial 25,[111, 0, 125, 107, 127, 106, 98],⟨areaIndex (5,8,9),true,(107311/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 136, 127],⟨areaIndex (0,1,3),true,(50929/125000)⟩⟩, .regular ⟨.polynomial 57,[22, 34, 115],⟨areaIndex (0,2,8),true,(387539/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[21, 9, 7],⟨areaIndex (1,2,3),true,(402033/1000000)⟩⟩, .regular ⟨.polynomial 58,[22, 35, 117],⟨areaIndex (1,2,8),true,(320359/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(320359/1000000)⟩, ⟨areaIndex (1,2,3),true,(402033/1000000)⟩, ⟨areaIndex (0,2,8),true,(387539/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(50929/125000)⟩, ⟨areaIndex (5,8,9),true,(107311/1000000)⟩, ⟨areaIndex (1,8,9),true,(101603/500000)⟩,
   ⟨areaIndex (0,8,9),true,(77491/500000)⟩, ⟨areaIndex (4,7,9),true,(124723/500000)⟩, ⟨areaIndex (1,4,8),true,(358299/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(67807/500000)⟩, ⟨areaIndex (2,5,7),true,(51089/500000)⟩, ⟨areaIndex (1,3,7),true,(10173/62500)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 59,[23, 128, 117],⟨areaIndex (1,2,9),true,(289651/1000000)⟩⟩, .regular ⟨.polynomial 29,[100, 10, 123],⟨areaIndex (3,4,7),false,(155169/250000)⟩⟩,
   .regular ⟨.polynomial 30,[124, 120, 17],⟨areaIndex (2,4,8),true,(367939/1000000)⟩⟩, .regular ⟨.polynomial 31,[125, 120, 10],⟨areaIndex (2,4,9),true,(217723/500000)⟩⟩,
   .regular ⟨.polynomial 32,[14, 122, 18],⟨areaIndex (2,5,8),true,(378943/1000000)⟩⟩, .regular ⟨.polynomial 34,[6],⟨areaIndex (1,2,5),true,(402033/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[40],⟨areaIndex (2,4,5),false,(60069/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[117, 138, 147, 19, 42, 8],⟨areaIndex (2,3,8),true,(69319/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[118, 139, 148, 20, 21, 32, 107],⟨areaIndex (2,4,8),false,(562437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[119, 140, 149, 21, 27, 3, 69],⟨areaIndex (2,5,8),false,(608081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[120, 141, 150, 22, 30, 143],⟨areaIndex (3,4,8),true,(31301/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[121, 142, 151, 23, 28, 143],⟨areaIndex (3,5,8),true,(120579/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(120579/1000000)⟩, ⟨areaIndex (3,4,8),true,(31301/250000)⟩, ⟨areaIndex (2,5,8),false,(608081/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(562437/1000000)⟩, ⟨areaIndex (2,3,8),true,(69319/500000)⟩, ⟨areaIndex (2,4,5),false,(60069/200000)⟩,
   ⟨areaIndex (1,2,5),true,(402033/1000000)⟩, ⟨areaIndex (2,5,8),true,(378943/1000000)⟩, ⟨areaIndex (2,4,9),true,(217723/500000)⟩,
   ⟨areaIndex (2,4,8),true,(367939/1000000)⟩, ⟨areaIndex (3,4,7),false,(155169/250000)⟩, ⟨areaIndex (1,2,9),true,(289651/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[120, 21, 62, 37, 150, 31, 128],⟨areaIndex (4,5,7),true,(108279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[121, 5, 153, 15, 151, 32, 129],⟨areaIndex (4,5,8),true,(48341/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[118, 131, 142, 37, 26, 16, 20],⟨areaIndex (0,7,8),true,(206389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[119, 132, 143, 38, 148, 49, 41],⟨areaIndex (3,4,7),true,(445309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[120, 133, 144, 39, 147, 8, 128],⟨areaIndex (3,7,8),true,(50423/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, true⟩,[121, 134, 145, 40, 25, 14, 128],⟨areaIndex (4,7,8),true,(92941/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[122, 135, 146, 41, 60, 13, 22],⟨areaIndex (5,7,8),true,(50621/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[122, 8, 27, 150, 18, 143, 15],⟨areaIndex (2,8,9),true,(157003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[119, 4, 142, 29, 14, 152, 150],⟨areaIndex (1,5,7),true,(330241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[120, 10, 18, 13, 169, 24, 168],⟨areaIndex (0,1,8),true,(233257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, false⟩,[121, 11, 19, 14, 130, 42],⟨areaIndex (0,3,8),false,(154183/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[122, 12, 20, 15, 17, 155, 153],⟨areaIndex (1,5,8),true,(410649/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(410649/1000000)⟩, ⟨areaIndex (0,3,8),false,(154183/500000)⟩, ⟨areaIndex (0,1,8),true,(233257/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(330241/1000000)⟩, ⟨areaIndex (2,8,9),true,(157003/1000000)⟩, ⟨areaIndex (5,7,8),true,(50621/250000)⟩,
   ⟨areaIndex (4,7,8),true,(92941/500000)⟩, ⟨areaIndex (3,7,8),true,(50423/500000)⟩, ⟨areaIndex (3,4,7),true,(445309/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(206389/1000000)⟩, ⟨areaIndex (4,5,8),true,(48341/500000)⟩, ⟨areaIndex (4,5,7),true,(108279/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,0,3, false⟩,[15, 6, 142, 146, 132, 44, 1],⟨areaIndex (0,3,7),false,(592371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[16, 7, 143, 147, 59, 17],⟨areaIndex (2,3,7),true,(138613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,9, false⟩,[17, 8, 144, 148, 22, 6],⟨areaIndex (2,7,9),true,(48981/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[18, 9, 145, 149, 151, 53, 139],⟨areaIndex (3,7,9),true,(64361/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[18, 9, 146, 38, 22, 28],⟨areaIndex (1,2,7),true,(57659/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,3, false⟩,[27, 11, 12, 18, 49, 4],⟨areaIndex (0,3,8),false,(27259/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[28, 12, 13, 19, 64, 4],⟨areaIndex (2,3,8),true,(141639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,7, false⟩,[127, 35, 143, 19, 42, 10, 159],⟨areaIndex (1,7,8),true,(25847/200000)⟩⟩,
   .regular ⟨.polynomial 37,[150, 15],⟨areaIndex (0,2,3),true,(87587/125000)⟩⟩, .regular ⟨.polynomial 38,[151, 16],⟨areaIndex (2,3,4),true,(87587/125000)⟩⟩,
   .regular ⟨.polynomial 39,[152, 17],⟨areaIndex (2,3,5),true,(87587/125000)⟩⟩, .regular ⟨.polynomial 0,[13, 175, 166],⟨areaIndex (0,1,3),true,(419257/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(419257/1000000)⟩, ⟨areaIndex (2,3,5),true,(87587/125000)⟩, ⟨areaIndex (2,3,4),true,(87587/125000)⟩,
   ⟨areaIndex (0,2,3),true,(87587/125000)⟩, ⟨areaIndex (1,7,8),true,(25847/200000)⟩, ⟨areaIndex (2,3,8),true,(141639/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(27259/100000)⟩, ⟨areaIndex (1,2,7),true,(57659/500000)⟩, ⟨areaIndex (3,7,9),true,(64361/500000)⟩,
   ⟨areaIndex (2,7,9),true,(48981/500000)⟩, ⟨areaIndex (2,3,7),true,(138613/1000000)⟩, ⟨areaIndex (0,3,7),false,(592371/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 40,[7, 47, 10],⟨areaIndex (1,2,3),true,(416699/1000000)⟩⟩, .regular ⟨.polynomial 41,[8, 5, 155],⟨areaIndex (1,2,8),true,(337553/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[137, 12, 160],⟨areaIndex (3,4,7),false,(617677/1000000)⟩⟩, .regular ⟨.polynomial 43,[161, 157, 21],⟨areaIndex (2,4,8),true,(185941/500000)⟩⟩,
   .regular ⟨.polynomial 60,[162, 13, 47],⟨areaIndex (2,4,9),true,(55051/125000)⟩⟩, .regular ⟨.polynomial 44,[51, 159, 22],⟨areaIndex (2,5,8),true,(198831/500000)⟩⟩,
   .regular ⟨.polynomial 45,[31, 154, 153],⟨areaIndex (3,4,9),true,(77801/250000)⟩⟩, .regular ⟨.polynomial 5,[10, 165, 56, 17, 142],⟨areaIndex (0,2,7),true,(29547/250000)⟩⟩,
   .regular ⟨.polynomial 46,[7, 63, 38, 10, 104],⟨areaIndex (1,2,4),true,(184653/500000)⟩⟩, .regular ⟨.polynomial 47,[39, 163, 7, 55, 35],⟨areaIndex (1,2,7),true,(118207/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[12, 164, 15, 168, 37],⟨areaIndex (2,3,7),true,(139281/1000000)⟩⟩, .regular ⟨.polynomial 61,[169, 27, 6, 165, 38],⟨areaIndex (2,7,9),true,(98783/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(98783/1000000)⟩, ⟨areaIndex (2,3,7),true,(139281/1000000)⟩, ⟨areaIndex (1,2,7),true,(118207/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(184653/500000)⟩, ⟨areaIndex (0,2,7),true,(29547/250000)⟩, ⟨areaIndex (3,4,9),true,(77801/250000)⟩,
   ⟨areaIndex (2,5,8),true,(198831/500000)⟩, ⟨areaIndex (2,4,9),true,(55051/125000)⟩, ⟨areaIndex (2,4,8),true,(185941/500000)⟩,
   ⟨areaIndex (3,4,7),false,(617677/1000000)⟩, ⟨areaIndex (1,2,8),true,(337553/1000000)⟩, ⟨areaIndex (1,2,3),true,(416699/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 9,[11, 5, 181, 172, 147],⟨areaIndex (1,3,9),true,(230549/1000000)⟩⟩, .regular ⟨.polynomial 62,[15, 32, 2, 38, 10],⟨areaIndex (2,3,8),true,(17829/125000)⟩⟩,
   .regular ⟨.polynomial 49,[63, 166, 188, 16, 43],⟨areaIndex (0,3,4),true,(36953/125000)⟩⟩, .regular ⟨.polynomial 50,[6, 167, 181, 17, 154],⟨areaIndex (2,4,5),true,(132421/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[0, 163, 11, 38, 43],⟨areaIndex (4,5,9),true,(97601/1000000)⟩⟩, .regular ⟨.polynomial 51,[199, 18, 70, 47, 155],⟨areaIndex (0,2,5),true,(173193/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[0, 170, 192, 19, 47],⟨areaIndex (0,3,5),true,(135297/500000)⟩⟩, .regular ⟨.polynomial 14,[177, 186, 173, 188, 15, 66, 161],⟨areaIndex (4,7,8),true,(6103/31250)⟩⟩,
   .regular ⟨.polynomial 64,[42, 7, 167, 188, 3, 187, 159],⟨areaIndex (5,8,9),true,(54517/500000)⟩⟩, .regular ⟨.polynomial 53,[24, 187, 23, 203, 6, 51, 159],⟨areaIndex (0,2,4),true,(67829/250000)⟩⟩,
   .regular ⟨.polynomial 18,[22, 18, 189, 0, 198, 13, 157],⟨areaIndex (0,1,8),true,(253731/1000000)⟩⟩, .regular ⟨.polynomial 54,[31, 14, 187, 25, 10, 181, 157],⟨areaIndex (1,3,7),true,(86127/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(86127/500000)⟩, ⟨areaIndex (0,1,8),true,(253731/1000000)⟩, ⟨areaIndex (0,2,4),true,(67829/250000)⟩,
   ⟨areaIndex (5,8,9),true,(54517/500000)⟩, ⟨areaIndex (4,7,8),true,(6103/31250)⟩, ⟨areaIndex (0,3,5),true,(135297/500000)⟩,
   ⟨areaIndex (0,2,5),true,(173193/1000000)⟩, ⟨areaIndex (4,5,9),true,(97601/1000000)⟩, ⟨areaIndex (2,4,5),true,(132421/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(36953/125000)⟩, ⟨areaIndex (2,3,8),true,(17829/125000)⟩, ⟨areaIndex (1,3,9),true,(230549/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 65,[0, 18, 43, 54, 191, 70, 120],⟨areaIndex (1,7,8),true,(130699/1000000)⟩⟩, .regular ⟨.polynomial 19,[177, 15, 191, 14, 193, 183, 164],⟨areaIndex (2,5,7),true,(104527/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[25, 49, 194, 184, 56, 46, 122],⟨areaIndex (1,4,7),true,(318611/1000000)⟩⟩, .regular ⟨.polynomial 55,[26, 49, 195, 23, 57, 52, 123],⟨areaIndex (1,4,8),true,(24109/62500)⟩⟩,
   .regular ⟨.polynomial 23,[30, 192, 197, 16, 19, 36, 170],⟨areaIndex (4,7,9),true,(264051/1000000)⟩⟩, .regular ⟨.polynomial 24,[32, 176, 14, 45, 7, 177, 164],⟨areaIndex (0,8,9),true,(2517/15625)⟩⟩,
   .regular ⟨.polynomial 26,[7, 206, 197],⟨areaIndex (0,1,3),true,(439731/1000000)⟩⟩, .regular ⟨.polynomial 67,[175, 207, 17],⟨areaIndex (0,2,8),false,(10053/15625)⟩⟩,
   .regular ⟨.polynomial 57,[24, 53, 186],⟨areaIndex (0,2,8),true,(417577/1000000)⟩⟩, .regular ⟨.polynomial 27,[209, 3, 181],⟨areaIndex (0,3,9),true,(21693/62500)⟩⟩,
   .regular ⟨.polynomial 28,[24, 10, 23],⟨areaIndex (1,2,3),true,(214871/500000)⟩⟩, .regular ⟨.polynomial 58,[25, 10, 189],⟨areaIndex (1,2,8),true,(170953/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(170953/500000)⟩, ⟨areaIndex (1,2,3),true,(214871/500000)⟩, ⟨areaIndex (0,3,9),true,(21693/62500)⟩,
   ⟨areaIndex (0,2,8),true,(417577/1000000)⟩, ⟨areaIndex (0,2,8),false,(10053/15625)⟩, ⟨areaIndex (0,1,3),true,(439731/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(2517/15625)⟩, ⟨areaIndex (4,7,9),true,(264051/1000000)⟩, ⟨areaIndex (1,4,8),true,(24109/62500)⟩,
   ⟨areaIndex (1,4,7),true,(318611/1000000)⟩, ⟨areaIndex (2,5,7),true,(104527/1000000)⟩, ⟨areaIndex (1,7,8),true,(130699/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 59,[26, 200, 24],⟨areaIndex (1,2,9),true,(30999/100000)⟩⟩, .regular ⟨.polynomial 29,[172, 26, 195],⟨areaIndex (3,4,7),false,(617009/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[196, 192, 18],⟨areaIndex (2,4,8),true,(23831/62500)⟩⟩, .regular ⟨.polynomial 31,[197, 27, 10],⟨areaIndex (2,4,9),true,(227917/500000)⟩⟩,
   .regular ⟨.polynomial 32,[14, 194, 57],⟨areaIndex (2,5,8),true,(400011/1000000)⟩⟩, .regular ⟨.polynomial 68,[65, 189, 20],⟨areaIndex (3,5,9),true,(322613/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[7],⟨areaIndex (1,2,5),true,(214871/500000)⟩⟩, .regular ⟨.polynomial 36,[45],⟨areaIndex (2,4,5),false,(37413/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[190, 211, 220, 21, 22, 35, 179],⟨areaIndex (2,4,8),false,(277461/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[191, 212, 221, 22, 27, 2, 141],⟨areaIndex (2,5,8),false,(12057/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[192, 213, 222, 23, 31, 215],⟨areaIndex (3,4,8),true,(126677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[193, 214, 223, 24, 28, 215],⟨areaIndex (3,5,8),true,(60889/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(60889/500000)⟩, ⟨areaIndex (3,4,8),true,(126677/1000000)⟩, ⟨areaIndex (2,5,8),false,(12057/20000)⟩,
   ⟨areaIndex (2,4,8),false,(277461/500000)⟩, ⟨areaIndex (2,4,5),false,(37413/125000)⟩, ⟨areaIndex (1,2,5),true,(214871/500000)⟩,
   ⟨areaIndex (3,5,9),true,(322613/1000000)⟩, ⟨areaIndex (2,5,8),true,(400011/1000000)⟩, ⟨areaIndex (2,4,9),true,(227917/500000)⟩,
   ⟨areaIndex (2,4,8),true,(23831/62500)⟩, ⟨areaIndex (3,4,7),false,(617009/1000000)⟩, ⟨areaIndex (1,2,9),true,(30999/100000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[192, 34, 224, 15, 222, 32, 200],⟨areaIndex (4,5,8),true,(9717/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[17, 203, 70, 41, 15, 209, 197],⟨areaIndex (3,7,9),true,(129727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[190, 38, 214, 40, 19, 53, 16],⟨areaIndex (0,3,7),true,(424801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[191, 39, 215, 41, 28, 18, 21],⟨areaIndex (0,7,8),true,(27763/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[192, 40, 216, 42, 220, 53, 10],⟨areaIndex (3,5,7),true,(456009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[193, 41, 217, 43, 220, 39, 201],⟨areaIndex (3,7,8),true,(101533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, true⟩,[194, 42, 218, 44, 26, 15, 201],⟨areaIndex (4,7,8),true,(196027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[195, 43, 219, 45, 67, 14, 34],⟨areaIndex (5,7,8),true,(107071/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[195, 9, 28, 223, 19, 216, 16],⟨areaIndex (2,8,9),true,(162401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[192, 10, 18, 43, 14, 225, 223],⟨areaIndex (1,5,8),true,(106097/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,5, true⟩,[193, 11, 19, 44, 154, 210],⟨areaIndex (3,5,8),false,(82963/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,3, false⟩,[14, 4, 213, 217, 203, 44, 65],⟨areaIndex (0,3,7),false,(58053/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(58053/100000)⟩, ⟨areaIndex (3,5,8),false,(82963/250000)⟩, ⟨areaIndex (1,5,8),true,(106097/250000)⟩,
   ⟨areaIndex (2,8,9),true,(162401/1000000)⟩, ⟨areaIndex (5,7,8),true,(107071/500000)⟩, ⟨areaIndex (4,7,8),true,(196027/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(101533/1000000)⟩, ⟨areaIndex (3,5,7),true,(456009/1000000)⟩, ⟨areaIndex (0,7,8),true,(27763/125000)⟩,
   ⟨areaIndex (0,3,7),true,(424801/1000000)⟩, ⟨areaIndex (3,7,9),true,(129727/1000000)⟩, ⟨areaIndex (4,5,8),true,(9717/100000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[15, 5, 214, 218, 62, 46],⟨areaIndex (2,3,7),true,(70667/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,9, false⟩,[16, 6, 215, 219, 21, 4],⟨areaIndex (2,7,9),true,(10361/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[17, 7, 216, 220, 158, 214, 3],⟨areaIndex (3,5,7),false,(32151/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[17, 7, 217, 37, 20, 27],⟨areaIndex (1,2,7),true,(125577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,3, false⟩,[26, 9, 10, 17, 49, 4],⟨areaIndex (0,3,8),false,(62979/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[27, 10, 11, 18, 67, 4],⟨areaIndex (2,3,8),true,(144321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,3,5, true⟩,[28, 11, 12, 19, 218, 3],⟨areaIndex (3,5,8),false,(317613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, false⟩,[200, 214, 215, 20, 43, 40, 231],⟨areaIndex (1,7,8),true,(133853/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[222, 14],⟨areaIndex (0,2,3),true,(701383/1000000)⟩⟩, .regular ⟨.polynomial 38,[223, 15],⟨areaIndex (2,3,4),true,(701383/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 46, 9],⟨areaIndex (1,2,3),true,(87833/200000)⟩⟩, .regular ⟨.polynomial 41,[7, 3, 225],⟨areaIndex (1,2,8),true,(35243/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(35243/100000)⟩, ⟨areaIndex (1,2,3),true,(87833/200000)⟩, ⟨areaIndex (2,3,4),true,(701383/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(701383/1000000)⟩, ⟨areaIndex (1,7,8),true,(133853/1000000)⟩, ⟨areaIndex (3,5,8),false,(317613/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(144321/1000000)⟩, ⟨areaIndex (0,3,8),false,(62979/250000)⟩, ⟨areaIndex (1,2,7),true,(125577/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(32151/50000)⟩, ⟨areaIndex (2,7,9),true,(10361/100000)⟩, ⟨areaIndex (2,3,7),true,(70667/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 69,[11, 46, 19],⟨areaIndex (2,3,5),true,(70187/100000)⟩⟩, .regular ⟨.polynomial 43,[231, 227, 18],⟨areaIndex (2,4,8),true,(382027/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[232, 12, 45],⟨areaIndex (2,4,9),true,(460661/1000000)⟩⟩, .regular ⟨.polynomial 44,[49, 229, 19],⟨areaIndex (2,5,8),true,(411669/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[29, 224, 223],⟨areaIndex (3,4,9),true,(312677/1000000)⟩⟩, .regular ⟨.polynomial 5,[8, 235, 55, 16, 212],⟨areaIndex (0,2,7),true,(60977/500000)⟩⟩,
   .regular ⟨.polynomial 46,[7, 62, 35, 8, 174],⟨areaIndex (1,2,4),true,(396437/1000000)⟩⟩, .regular ⟨.polynomial 47,[36, 233, 7, 53, 33],⟨areaIndex (1,2,7),true,(63701/500000)⟩⟩,
   .regular ⟨.polynomial 7,[10, 234, 14, 238, 35],⟨areaIndex (2,3,7),true,(35433/250000)⟩⟩, .regular ⟨.polynomial 61,[239, 24, 6, 235, 36],⟨areaIndex (2,7,9),true,(104419/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[13, 28, 258, 1, 22],⟨areaIndex (2,3,8),true,(1163/8000)⟩⟩, .regular ⟨.polynomial 9,[12, 6, 252, 243, 218],⟨areaIndex (1,3,9),true,(239543/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(239543/1000000)⟩, ⟨areaIndex (2,3,8),true,(1163/8000)⟩, ⟨areaIndex (2,7,9),true,(104419/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(35433/250000)⟩, ⟨areaIndex (1,2,7),true,(63701/500000)⟩, ⟨areaIndex (1,2,4),true,(396437/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(60977/500000)⟩, ⟨areaIndex (3,4,9),true,(312677/1000000)⟩, ⟨areaIndex (2,5,8),true,(411669/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(460661/1000000)⟩, ⟨areaIndex (2,4,8),true,(382027/1000000)⟩, ⟨areaIndex (2,3,5),true,(70187/100000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 49,[62, 236, 258, 14, 40],⟨areaIndex (0,3,4),true,(302237/1000000)⟩⟩, .regular ⟨.polynomial 50,[6, 237, 251, 15, 224],⟨areaIndex (2,4,5),true,(135373/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[0, 233, 11, 37, 41],⟨areaIndex (4,5,9),true,(103351/1000000)⟩⟩, .regular ⟨.polynomial 51,[269, 14, 68, 44, 225],⟨areaIndex (0,2,5),true,(92419/500000)⟩⟩,
   .regular ⟨.polynomial 52,[0, 240, 262, 15, 44],⟨areaIndex (0,3,5),true,(137759/500000)⟩⟩, .regular ⟨.polynomial 14,[247, 256, 243, 258, 15, 65, 231],⟨areaIndex (4,7,8),true,(20291/100000)⟩⟩,
   .regular ⟨.polynomial 64,[41, 6, 237, 258, 3, 257, 229],⟨areaIndex (5,8,9),true,(110759/1000000)⟩⟩, .regular ⟨.polynomial 53,[22, 257, 21, 273, 6, 48, 229],⟨areaIndex (0,2,4),true,(35337/125000)⟩⟩,
   .regular ⟨.polynomial 18,[61, 18, 259, 0, 268, 13, 227],⟨areaIndex (0,1,8),true,(136083/500000)⟩⟩, .regular ⟨.polynomial 54,[43, 14, 257, 23, 9, 251, 227],⟨areaIndex (1,3,7),true,(89203/500000)⟩⟩,
   .regular ⟨.polynomial 65,[0, 18, 40, 51, 261, 68, 190],⟨areaIndex (1,7,8),true,(139799/1000000)⟩⟩, .regular ⟨.polynomial 19,[247, 15, 261, 14, 263, 253, 234],⟨areaIndex (2,5,7),true,(105823/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(105823/1000000)⟩, ⟨areaIndex (1,7,8),true,(139799/1000000)⟩, ⟨areaIndex (1,3,7),true,(89203/500000)⟩,
   ⟨areaIndex (0,1,8),true,(136083/500000)⟩, ⟨areaIndex (0,2,4),true,(35337/125000)⟩, ⟨areaIndex (5,8,9),true,(110759/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(20291/100000)⟩, ⟨areaIndex (0,3,5),true,(137759/500000)⟩, ⟨areaIndex (0,2,5),true,(92419/500000)⟩,
   ⟨areaIndex (4,5,9),true,(103351/1000000)⟩, ⟨areaIndex (2,4,5),true,(135373/1000000)⟩, ⟨areaIndex (0,3,4),true,(302237/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 55,[25, 47, 264, 22, 53, 49, 192],⟨areaIndex (1,4,8),true,(50087/125000)⟩⟩, .regular ⟨.polynomial 23,[27, 261, 266, 15, 18, 47, 239],⟨areaIndex (4,7,9),true,(275543/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[29, 245, 13, 41, 6, 246, 233],⟨areaIndex (0,8,9),true,(165553/1000000)⟩⟩, .regular ⟨.polynomial 26,[6, 275, 266],⟨areaIndex (0,1,3),true,(229083/500000)⟩⟩,
   .regular ⟨.polynomial 71,[244, 49, 19],⟨areaIndex (0,2,7),false,(312491/1000000)⟩⟩, .regular ⟨.polynomial 67,[245, 277, 18],⟨areaIndex (0,2,8),false,(640649/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[24, 50, 256],⟨areaIndex (0,2,8),true,(218529/500000)⟩⟩, .regular ⟨.polynomial 27,[279, 4, 251],⟨areaIndex (0,3,9),true,(351553/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[24, 10, 23],⟨areaIndex (1,2,3),true,(22377/50000)⟩⟩, .regular ⟨.polynomial 58,[25, 10, 259],⟨areaIndex (1,2,8),true,(360201/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[26, 270, 24],⟨areaIndex (1,2,9),true,(324821/1000000)⟩⟩, .regular ⟨.polynomial 29,[242, 26, 265],⟨areaIndex (3,4,7),false,(307279/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(307279/500000)⟩, ⟨areaIndex (1,2,9),true,(324821/1000000)⟩, ⟨areaIndex (1,2,8),true,(360201/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(22377/50000)⟩, ⟨areaIndex (0,3,9),true,(351553/1000000)⟩, ⟨areaIndex (0,2,8),true,(218529/500000)⟩,
   ⟨areaIndex (0,2,8),false,(640649/1000000)⟩, ⟨areaIndex (0,2,7),false,(312491/1000000)⟩, ⟨areaIndex (0,1,3),true,(229083/500000)⟩,
   ⟨areaIndex (0,8,9),true,(165553/1000000)⟩, ⟨areaIndex (4,7,9),true,(275543/1000000)⟩, ⟨areaIndex (1,4,8),true,(50087/125000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 72,[27, 12, 55],⟨areaIndex (2,3,5),true,(175891/250000)⟩⟩, .regular ⟨.polynomial 30,[267, 263, 19],⟨areaIndex (2,4,8),true,(38891/100000)⟩⟩,
   .regular ⟨.polynomial 31,[268, 28, 12],⟨areaIndex (2,4,9),true,(236481/500000)⟩⟩, .regular ⟨.polynomial 32,[15, 265, 55],⟨areaIndex (2,5,8),true,(82593/200000)⟩⟩,
   .regular ⟨.polynomial 73,[4, 58, 22],⟨areaIndex (3,4,8),false,(62023/200000)⟩⟩, .regular ⟨.polynomial 68,[65, 261, 22],⟨areaIndex (3,5,9),true,(325537/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[9],⟨areaIndex (1,2,5),true,(22377/50000)⟩⟩, .regular ⟨.polynomial 36,[45],⟨areaIndex (2,4,5),false,(298617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[262, 283, 292, 23, 24, 37, 251],⟨areaIndex (2,4,8),false,(22003/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[263, 284, 293, 24, 29, 2, 213],⟨areaIndex (2,5,8),false,(119829/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[264, 285, 294, 25, 33, 287],⟨areaIndex (3,4,8),true,(12751/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[265, 286, 295, 26, 30, 287],⟨areaIndex (3,5,8),true,(61199/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(61199/500000)⟩, ⟨areaIndex (3,4,8),true,(12751/100000)⟩, ⟨areaIndex (2,5,8),false,(119829/200000)⟩,
   ⟨areaIndex (2,4,8),false,(22003/40000)⟩, ⟨areaIndex (2,4,5),false,(298617/1000000)⟩, ⟨areaIndex (1,2,5),true,(22377/50000)⟩,
   ⟨areaIndex (3,5,9),true,(325537/1000000)⟩, ⟨areaIndex (3,4,8),false,(62023/200000)⟩, ⟨areaIndex (2,5,8),true,(82593/200000)⟩,
   ⟨areaIndex (2,4,9),true,(236481/500000)⟩, ⟨areaIndex (2,4,8),true,(38891/100000)⟩, ⟨areaIndex (2,3,5),true,(175891/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[264, 37, 296, 17, 294, 34, 272],⟨areaIndex (4,5,8),true,(97483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[19, 275, 69, 43, 17, 281, 269],⟨areaIndex (3,7,9),true,(32633/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,2, true⟩,[62, 68, 70, 298, 266, 21],⟨areaIndex (0,2,8),false,(19829/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[263, 41, 287, 43, 23, 54, 19],⟨areaIndex (0,3,7),true,(432279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[264, 42, 288, 44, 31, 21, 25],⟨areaIndex (0,7,8),true,(232813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[265, 43, 289, 45, 294, 55, 48],⟨areaIndex (3,4,7),true,(456403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[266, 44, 290, 46, 294, 17, 12],⟨areaIndex (3,5,7),true,(462261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[267, 45, 291, 47, 294, 44, 275],⟨areaIndex (3,7,8),true,(25501/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, true⟩,[268, 46, 292, 48, 31, 18, 275],⟨areaIndex (4,7,8),true,(25409/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[269, 47, 293, 49, 71, 17, 38],⟨areaIndex (5,7,8),true,(223259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[269, 11, 33, 297, 23, 290, 19],⟨areaIndex (2,8,9),true,(33311/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[266, 12, 21, 48, 16, 299, 297],⟨areaIndex (1,5,8),true,(432561/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(432561/1000000)⟩, ⟨areaIndex (2,8,9),true,(33311/200000)⟩, ⟨areaIndex (5,7,8),true,(223259/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(25409/125000)⟩, ⟨areaIndex (3,7,8),true,(25501/250000)⟩, ⟨areaIndex (3,5,7),true,(462261/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(456403/1000000)⟩, ⟨areaIndex (0,7,8),true,(232813/1000000)⟩, ⟨areaIndex (0,3,7),true,(432279/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(19829/31250)⟩, ⟨areaIndex (3,7,9),true,(32633/250000)⟩, ⟨areaIndex (4,5,8),true,(97483/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,0,3, false⟩,[15, 3, 286, 290, 276, 47, 67],⟨areaIndex (0,3,7),false,(573287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[16, 4, 287, 291, 63, 50],⟨areaIndex (2,3,7),true,(143159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,9, false⟩,[17, 5, 288, 292, 23, 3],⟨areaIndex (2,7,9),true,(108121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,4, true⟩,[18, 6, 289, 293, 270, 22],⟨areaIndex (3,4,7),false,(307273/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[19, 7, 290, 294, 232, 288, 69],⟨areaIndex (3,5,7),false,(319143/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[19, 7, 291, 41, 22, 31],⟨areaIndex (1,2,7),true,(133087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[2, 9, 10, 19, 68, 4],⟨areaIndex (2,3,8),true,(3653/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,3,5, true⟩,[3, 10, 11, 20, 291, 2],⟨areaIndex (3,5,8),false,(305781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,3, false⟩,[3, 10, 12, 20, 51, 7],⟨areaIndex (0,3,8),false,(237117/1000000)⟩⟩, .regular ⟨.polynomial 37,[295, 13],⟨areaIndex (0,2,3),true,(350927/500000)⟩⟩,
   .regular ⟨.polynomial 38,[296, 14],⟨areaIndex (2,3,4),true,(350927/500000)⟩⟩, .regular ⟨.polynomial 40,[5, 49, 9],⟨areaIndex (1,2,3),true,(113663/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(113663/250000)⟩, ⟨areaIndex (2,3,4),true,(350927/500000)⟩, ⟨areaIndex (0,2,3),true,(350927/500000)⟩,
   ⟨areaIndex (0,3,8),false,(237117/1000000)⟩, ⟨areaIndex (3,5,8),false,(305781/1000000)⟩, ⟨areaIndex (2,3,8),true,(3653/25000)⟩,
   ⟨areaIndex (1,2,7),true,(133087/1000000)⟩, ⟨areaIndex (3,5,7),false,(319143/500000)⟩, ⟨areaIndex (3,4,7),false,(307273/500000)⟩,
   ⟨areaIndex (2,7,9),true,(108121/1000000)⟩, ⟨areaIndex (2,3,7),true,(143159/1000000)⟩, ⟨areaIndex (0,3,7),false,(573287/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 41,[6, 49, 298],⟨areaIndex (1,2,8),true,(182943/500000)⟩⟩, .regular ⟨.polynomial 69,[11, 49, 18],⟨areaIndex (2,3,5),true,(711243/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[304, 300, 17],⟨areaIndex (2,4,8),true,(48659/125000)⟩⟩, .regular ⟨.polynomial 60,[305, 12, 49],⟨areaIndex (2,4,9),true,(59583/125000)⟩⟩,
   .regular ⟨.polynomial 44,[52, 302, 18],⟨areaIndex (2,5,8),true,(211041/500000)⟩⟩, .regular ⟨.polynomial 45,[30, 297, 296],⟨areaIndex (3,4,9),true,(31351/100000)⟩⟩,
   .regular ⟨.polynomial 5,[8, 308, 58, 16, 285],⟨areaIndex (0,2,7),true,(124507/1000000)⟩⟩, .regular ⟨.polynomial 46,[7, 65, 36, 8, 247],⟨areaIndex (1,2,4),true,(414173/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[37, 306, 7, 56, 34],⟨areaIndex (1,2,7),true,(134091/1000000)⟩⟩, .regular ⟨.polynomial 7,[10, 307, 14, 311, 36],⟨areaIndex (2,3,7),true,(28673/200000)⟩⟩,
   .regular ⟨.polynomial 61,[312, 23, 6, 308, 37],⟨areaIndex (2,7,9),true,(108747/1000000)⟩⟩, .regular ⟨.polynomial 70,[13, 27, 331, 1, 22],⟨areaIndex (2,3,8),true,(18517/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(18517/125000)⟩, ⟨areaIndex (2,7,9),true,(108747/1000000)⟩, ⟨areaIndex (2,3,7),true,(28673/200000)⟩,
   ⟨areaIndex (1,2,7),true,(134091/1000000)⟩, ⟨areaIndex (1,2,4),true,(414173/1000000)⟩, ⟨areaIndex (0,2,7),true,(124507/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(31351/100000)⟩, ⟨areaIndex (2,5,8),true,(211041/500000)⟩, ⟨areaIndex (2,4,9),true,(59583/125000)⟩,
   ⟨areaIndex (2,4,8),true,(48659/125000)⟩, ⟨areaIndex (2,3,5),true,(711243/1000000)⟩, ⟨areaIndex (1,2,8),true,(182943/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 74,[71, 28, 332, 30, 23],⟨areaIndex (3,4,8),true,(25563/200000)⟩⟩, .regular ⟨.polynomial 75,[68, 29, 333, 30, 24],⟨areaIndex (3,5,8),true,(124011/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[14, 8, 327, 318, 293],⟨areaIndex (1,3,9),true,(245691/1000000)⟩⟩, .regular ⟨.polynomial 49,[67, 311, 333, 16, 43],⟨areaIndex (0,3,4),true,(4791/15625)⟩⟩,
   .regular ⟨.polynomial 50,[8, 312, 326, 17, 299],⟨areaIndex (2,4,5),true,(27461/200000)⟩⟩, .regular ⟨.polynomial 63,[0, 308, 13, 40, 44],⟨areaIndex (4,5,9),true,(107687/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[344, 16, 73, 47, 300],⟨areaIndex (0,2,5),true,(24109/125000)⟩⟩, .regular ⟨.polynomial 52,[0, 315, 337, 17, 47],⟨areaIndex (0,3,5),true,(281573/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[322, 331, 318, 333, 17, 70, 306],⟨areaIndex (4,7,8),true,(26021/125000)⟩⟩, .regular ⟨.polynomial 64,[44, 6, 312, 333, 3, 332, 304],⟨areaIndex (5,8,9),true,(5599/50000)⟩⟩,
   .regular ⟨.polynomial 53,[24, 332, 23, 348, 6, 51, 304],⟨areaIndex (0,2,4),true,(9071/31250)⟩⟩, .regular ⟨.polynomial 18,[67, 20, 334, 0, 343, 15, 302],⟨areaIndex (0,1,8),true,(287139/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(287139/1000000)⟩, ⟨areaIndex (0,2,4),true,(9071/31250)⟩, ⟨areaIndex (5,8,9),true,(5599/50000)⟩,
   ⟨areaIndex (4,7,8),true,(26021/125000)⟩, ⟨areaIndex (0,3,5),true,(281573/1000000)⟩, ⟨areaIndex (0,2,5),true,(24109/125000)⟩,
   ⟨areaIndex (4,5,9),true,(107687/1000000)⟩, ⟨areaIndex (2,4,5),true,(27461/200000)⟩, ⟨areaIndex (0,3,4),true,(4791/15625)⟩,
   ⟨areaIndex (1,3,9),true,(245691/1000000)⟩, ⟨areaIndex (3,5,8),true,(124011/1000000)⟩, ⟨areaIndex (3,4,8),true,(25563/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 54,[46, 16, 332, 25, 9, 326, 302],⟨areaIndex (1,3,7),true,(182579/1000000)⟩⟩, .regular ⟨.polynomial 65,[0, 20, 41, 54, 336, 73, 265],⟨areaIndex (1,7,8),true,(146147/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[322, 17, 336, 16, 338, 328, 309],⟨areaIndex (2,5,7),true,(53373/500000)⟩⟩, .regular ⟨.polynomial 55,[27, 50, 339, 24, 56, 14, 267],⟨areaIndex (1,4,8),true,(51391/125000)⟩⟩,
   .regular ⟨.polynomial 23,[29, 336, 341, 17, 20, 50, 314],⟨areaIndex (4,7,9),true,(283851/1000000)⟩⟩, .regular ⟨.polynomial 24,[31, 320, 13, 42, 6, 321, 308],⟨areaIndex (0,8,9),true,(168773/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 350, 341],⟨areaIndex (0,1,3),true,(473139/1000000)⟩⟩, .regular ⟨.polynomial 71,[319, 51, 21],⟨areaIndex (0,2,7),false,(15169/50000)⟩⟩,
   .regular ⟨.polynomial 57,[25, 51, 330],⟨areaIndex (0,2,8),true,(5629/12500)⟩⟩, .regular ⟨.polynomial 27,[353, 3, 325],⟨areaIndex (0,3,9),true,(354773/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[25, 9, 24],⟨areaIndex (1,2,3),true,(92007/200000)⟩⟩, .regular ⟨.polynomial 58,[26, 9, 333],⟨areaIndex (1,2,8),true,(186619/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(186619/500000)⟩, ⟨areaIndex (1,2,3),true,(92007/200000)⟩, ⟨areaIndex (0,3,9),true,(354773/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(5629/12500)⟩, ⟨areaIndex (0,2,7),false,(15169/50000)⟩, ⟨areaIndex (0,1,3),true,(473139/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(168773/1000000)⟩, ⟨areaIndex (4,7,9),true,(283851/1000000)⟩, ⟨areaIndex (1,4,8),true,(51391/125000)⟩,
   ⟨areaIndex (2,5,7),true,(53373/500000)⟩, ⟨areaIndex (1,7,8),true,(146147/1000000)⟩, ⟨areaIndex (1,3,7),true,(182579/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 59,[27, 344, 25],⟨areaIndex (1,2,9),true,(167919/500000)⟩⟩, .regular ⟨.polynomial 29,[316, 27, 339],⟨areaIndex (3,4,7),false,(24517/40000)⟩⟩,
   .regular ⟨.polynomial 72,[28, 11, 55],⟨areaIndex (2,3,5),true,(178093/250000)⟩⟩, .regular ⟨.polynomial 30,[341, 337, 18],⟨areaIndex (2,4,8),true,(49271/125000)⟩⟩,
   .regular ⟨.polynomial 31,[342, 29, 11],⟨areaIndex (2,4,9),true,(242799/500000)⟩⟩, .regular ⟨.polynomial 32,[14, 339, 55],⟨areaIndex (2,5,8),true,(84601/200000)⟩⟩,
   .regular ⟨.polynomial 73,[4, 58, 21],⟨areaIndex (3,4,8),false,(302753/1000000)⟩⟩, .regular ⟨.polynomial 33,[30, 335, 334],⟨areaIndex (3,4,9),true,(62763/200000)⟩⟩,
   .regular ⟨.polynomial 68,[30, 336, 22],⟨areaIndex (3,5,9),true,(328991/1000000)⟩⟩, .regular ⟨.polynomial 34,[10],⟨areaIndex (1,2,5),true,(92007/200000)⟩⟩,
   .regular ⟨.polynomial 36,[47],⟨areaIndex (2,4,5),false,(149073/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[337, 358, 367, 23, 24, 39, 326],⟨areaIndex (2,4,8),false,(54689/100000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(54689/100000)⟩, ⟨areaIndex (2,4,5),false,(149073/500000)⟩, ⟨areaIndex (1,2,5),true,(92007/200000)⟩,
   ⟨areaIndex (3,5,9),true,(328991/1000000)⟩, ⟨areaIndex (3,4,9),true,(62763/200000)⟩, ⟨areaIndex (3,4,8),false,(302753/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(84601/200000)⟩, ⟨areaIndex (2,4,9),true,(242799/500000)⟩, ⟨areaIndex (2,4,8),true,(49271/125000)⟩,
   ⟨areaIndex (2,3,5),true,(178093/250000)⟩, ⟨areaIndex (3,4,7),false,(24517/40000)⟩, ⟨areaIndex (1,2,9),true,(167919/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[338, 359, 368, 24, 29, 2, 288],⟨areaIndex (2,5,8),false,(596561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[337, 37, 369, 16, 367, 32, 345],⟨areaIndex (4,5,8),true,(97687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,2,4, false⟩,[71, 348, 69, 43, 27, 2],⟨areaIndex (2,4,7),false,(223533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[72, 349, 70, 44, 17, 355, 343],⟨areaIndex (3,7,9),true,(65683/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,2, true⟩,[63, 68, 71, 372, 340, 20],⟨areaIndex (0,2,8),false,(314619/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,4, false⟩,[64, 69, 72, 373, 30, 332, 2],⟨areaIndex (2,4,8),false,(272509/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,3,4, false⟩,[65, 70, 73, 374, 38, 72],⟨areaIndex (3,4,8),true,(25719/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[339, 44, 363, 46, 24, 57, 21],⟨areaIndex (0,3,7),true,(219121/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[340, 45, 364, 47, 32, 23, 26],⟨areaIndex (0,7,8),true,(9639/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[341, 46, 365, 48, 370, 58, 13],⟨areaIndex (3,4,7),true,(14387/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[342, 47, 366, 49, 370, 19, 13],⟨areaIndex (3,5,7),true,(234457/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[343, 48, 367, 50, 370, 47, 351],⟨areaIndex (3,7,8),true,(102479/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(102479/1000000)⟩, ⟨areaIndex (3,5,7),true,(234457/500000)⟩, ⟨areaIndex (3,4,7),true,(14387/31250)⟩,
   ⟨areaIndex (0,7,8),true,(9639/40000)⟩, ⟨areaIndex (0,3,7),true,(219121/500000)⟩, ⟨areaIndex (3,4,8),true,(25719/200000)⟩,
   ⟨areaIndex (2,4,8),false,(272509/500000)⟩, ⟨areaIndex (0,2,8),false,(314619/500000)⟩, ⟨areaIndex (3,7,9),true,(65683/500000)⟩,
   ⟨areaIndex (2,4,7),false,(223533/1000000)⟩, ⟨areaIndex (4,5,8),true,(97687/1000000)⟩, ⟨areaIndex (2,5,8),false,(596561/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,4,8, true⟩,[344, 49, 368, 51, 32, 20, 351],⟨areaIndex (4,7,8),true,(6523/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[345, 50, 369, 52, 73, 19, 39],⟨areaIndex (5,7,8),true,(229903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[345, 7, 34, 373, 25, 366, 21],⟨areaIndex (2,8,9),true,(169777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[342, 8, 23, 51, 17, 375, 373],⟨areaIndex (1,5,8),true,(438461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[10, 3, 362, 366, 41, 31],⟨areaIndex (0,2,7),true,(31593/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,3, false⟩,[11, 4, 363, 367, 353, 49, 68],⟨areaIndex (0,3,7),false,(70897/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[12, 5, 364, 368, 67, 54],⟨areaIndex (2,3,7),true,(145039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,9, false⟩,[13, 6, 365, 369, 26, 4],⟨areaIndex (2,7,9),true,(11183/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,4, true⟩,[14, 7, 366, 370, 347, 25],⟨areaIndex (3,4,7),false,(611111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[15, 8, 367, 371, 309, 365, 73],⟨areaIndex (3,5,7),false,(316887/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,4,8, false⟩,[16, 9, 368, 372, 16],⟨areaIndex (4,7,8),false,(179509/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[22, 9, 369, 44, 25, 35],⟨areaIndex (1,2,7),true,(69251/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(69251/500000)⟩, ⟨areaIndex (4,7,8),false,(179509/500000)⟩, ⟨areaIndex (3,5,7),false,(316887/500000)⟩,
   ⟨areaIndex (3,4,7),false,(611111/1000000)⟩, ⟨areaIndex (2,7,9),true,(11183/100000)⟩, ⟨areaIndex (2,3,7),true,(145039/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(70897/125000)⟩, ⟨areaIndex (0,2,7),true,(31593/250000)⟩, ⟨areaIndex (1,5,8),true,(438461/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(169777/1000000)⟩, ⟨areaIndex (5,7,8),true,(229903/1000000)⟩, ⟨areaIndex (4,7,8),true,(6523/31250)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[3, 11, 12, 17, 73, 5],⟨areaIndex (2,3,8),true,(18527/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,3,5, true⟩,[4, 12, 13, 18, 369, 3],⟨areaIndex (3,5,8),false,(295423/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[372, 14],⟨areaIndex (2,3,4),true,(702329/1000000)⟩⟩, .regular ⟨.polynomial 76,[10, 19, 8],⟨areaIndex (0,2,3),true,(709653/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[11, 19, 374],⟨areaIndex (0,2,8),true,(460347/1000000)⟩⟩, .regular ⟨.polynomial 78,[11, 20, 17],⟨areaIndex (0,3,8),false,(111861/500000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 53, 11],⟨areaIndex (1,2,3),true,(11653/25000)⟩⟩, .regular ⟨.polynomial 41,[7, 53, 377],⟨areaIndex (1,2,8),true,(377649/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[13, 53, 21],⟨areaIndex (2,3,5),true,(720699/1000000)⟩⟩, .regular ⟨.polynomial 43,[383, 379, 20],⟨areaIndex (2,4,8),true,(24671/62500)⟩⟩,
   .regular ⟨.polynomial 60,[384, 14, 53],⟨areaIndex (2,4,9),true,(488681/1000000)⟩⟩, .regular ⟨.polynomial 44,[56, 381, 21],⟨areaIndex (2,5,8),true,(429649/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(429649/1000000)⟩, ⟨areaIndex (2,4,9),true,(488681/1000000)⟩, ⟨areaIndex (2,4,8),true,(24671/62500)⟩,
   ⟨areaIndex (2,3,5),true,(720699/1000000)⟩, ⟨areaIndex (1,2,8),true,(377649/1000000)⟩, ⟨areaIndex (1,2,3),true,(11653/25000)⟩,
   ⟨areaIndex (0,3,8),false,(111861/500000)⟩, ⟨areaIndex (0,2,8),true,(460347/1000000)⟩, ⟨areaIndex (0,2,3),true,(709653/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(702329/1000000)⟩, ⟨areaIndex (3,5,8),false,(295423/1000000)⟩, ⟨areaIndex (2,3,8),true,(18527/125000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 45,[29, 376, 375],⟨areaIndex (3,4,9),true,(62919/200000)⟩⟩, .regular ⟨.polynomial 79,[54, 395, 411, 398, 367],⟨areaIndex (0,1,4),true,(15503/125000)⟩⟩,
   .regular ⟨.polynomial 80,[63, 384, 9, 388, 32],⟨areaIndex (0,2,7),true,(128083/1000000)⟩⟩, .regular ⟨.polynomial 46,[8, 70, 41, 12, 327],⟨areaIndex (1,2,4),true,(426787/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[42, 386, 8, 61, 39],⟨areaIndex (1,2,7),true,(139291/1000000)⟩⟩, .regular ⟨.polynomial 7,[14, 387, 16, 391, 35],⟨areaIndex (2,3,7),true,(72567/500000)⟩⟩,
   .regular ⟨.polynomial 61,[392, 27, 7, 388, 36],⟨areaIndex (2,7,9),true,(112357/1000000)⟩⟩, .regular ⟨.polynomial 70,[15, 31, 411, 1, 25],⟨areaIndex (2,3,8),true,(152019/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[76, 32, 412, 34, 26],⟨areaIndex (3,4,8),true,(13089/100000)⟩⟩, .regular ⟨.polynomial 75,[73, 33, 413, 34, 27],⟨areaIndex (3,5,8),true,(127763/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[15, 9, 407, 398, 373],⟨areaIndex (1,3,9),true,(250519/1000000)⟩⟩, .regular ⟨.polynomial 49,[72, 391, 413, 20, 48],⟨areaIndex (0,3,4),true,(309619/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(309619/1000000)⟩, ⟨areaIndex (1,3,9),true,(250519/1000000)⟩, ⟨areaIndex (3,5,8),true,(127763/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(13089/100000)⟩, ⟨areaIndex (2,3,8),true,(152019/1000000)⟩, ⟨areaIndex (2,7,9),true,(112357/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(72567/500000)⟩, ⟨areaIndex (1,2,7),true,(139291/1000000)⟩, ⟨areaIndex (1,2,4),true,(426787/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(128083/1000000)⟩, ⟨areaIndex (0,1,4),true,(15503/125000)⟩, ⟨areaIndex (3,4,9),true,(62919/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 50,[8, 392, 406, 21, 379],⟨areaIndex (2,4,5),true,(69349/500000)⟩⟩, .regular ⟨.polynomial 63,[0, 388, 14, 47, 43],⟨areaIndex (4,5,9),true,(13907/125000)⟩⟩,
   .regular ⟨.polynomial 51,[424, 17, 78, 52, 380],⟨areaIndex (0,2,5),true,(50027/250000)⟩⟩, .regular ⟨.polynomial 52,[0, 395, 417, 18, 52],⟨areaIndex (0,3,5),true,(11489/40000)⟩⟩,
   .regular ⟨.polynomial 81,[402, 40, 398, 42, 29],⟨areaIndex (2,3,7),true,(145803/1000000)⟩⟩, .regular ⟨.polynomial 14,[403, 412, 399, 414, 19, 76, 387],⟨areaIndex (4,7,8),true,(211953/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[52, 7, 393, 414, 4, 413, 385],⟨areaIndex (5,8,9),true,(28237/250000)⟩⟩, .regular ⟨.polynomial 53,[27, 413, 28, 429, 7, 57, 385],⟨areaIndex (0,2,4),true,(59311/200000)⟩⟩,
   .regular ⟨.polynomial 18,[73, 22, 415, 0, 424, 16, 383],⟨areaIndex (0,1,8),true,(59823/200000)⟩⟩, .regular ⟨.polynomial 54,[53, 17, 413, 30, 10, 407, 383],⟨areaIndex (1,3,7),true,(23223/125000)⟩⟩,
   .regular ⟨.polynomial 65,[0, 22, 46, 60, 417, 79, 346],⟨areaIndex (1,7,8),true,(150929/1000000)⟩⟩, .regular ⟨.polynomial 19,[403, 18, 417, 6, 419, 409, 390],⟨areaIndex (2,5,7),true,(107619/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(107619/1000000)⟩, ⟨areaIndex (1,7,8),true,(150929/1000000)⟩, ⟨areaIndex (1,3,7),true,(23223/125000)⟩,
   ⟨areaIndex (0,1,8),true,(59823/200000)⟩, ⟨areaIndex (0,2,4),true,(59311/200000)⟩, ⟨areaIndex (5,8,9),true,(28237/250000)⟩,
   ⟨areaIndex (4,7,8),true,(211953/1000000)⟩, ⟨areaIndex (2,3,7),true,(145803/1000000)⟩, ⟨areaIndex (0,3,5),true,(11489/40000)⟩,
   ⟨areaIndex (0,2,5),true,(50027/250000)⟩, ⟨areaIndex (4,5,9),true,(13907/125000)⟩, ⟨areaIndex (2,4,5),true,(69349/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 55,[29, 58, 420, 26, 62, 15, 348],⟨areaIndex (1,4,8),true,(83997/200000)⟩⟩, .regular ⟨.polynomial 23,[34, 417, 422, 18, 21, 57, 395],⟨areaIndex (4,7,9),true,(29051/100000)⟩⟩,
   .regular ⟨.polynomial 24,[34, 401, 14, 47, 6, 402, 389],⟨areaIndex (0,8,9),true,(172077/1000000)⟩⟩, .regular ⟨.polynomial 26,[6, 431, 422],⟨areaIndex (0,1,3),true,(97023/200000)⟩⟩,
   .regular ⟨.polynomial 71,[25, 56, 11],⟨areaIndex (0,2,3),true,(11127/15625)⟩⟩, .regular ⟨.polynomial 71,[401, 57, 12],⟨areaIndex (0,2,7),false,(294979/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[27, 57, 412],⟨areaIndex (0,2,8),true,(231029/500000)⟩⟩, .regular ⟨.polynomial 27,[435, 4, 407],⟨areaIndex (0,3,9),true,(358077/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[27, 10, 15],⟨areaIndex (1,2,3),true,(235439/500000)⟩⟩, .regular ⟨.polynomial 58,[28, 10, 415],⟨areaIndex (1,2,8),true,(19161/50000)⟩⟩,
   .regular ⟨.polynomial 59,[29, 426, 27],⟨areaIndex (1,2,9),true,(43081/125000)⟩⟩, .regular ⟨.polynomial 29,[398, 18, 421],⟨areaIndex (3,4,7),false,(610487/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(610487/1000000)⟩, ⟨areaIndex (1,2,9),true,(43081/125000)⟩, ⟨areaIndex (1,2,8),true,(19161/50000)⟩,
   ⟨areaIndex (1,2,3),true,(235439/500000)⟩, ⟨areaIndex (0,3,9),true,(358077/1000000)⟩, ⟨areaIndex (0,2,8),true,(231029/500000)⟩,
   ⟨areaIndex (0,2,7),false,(294979/1000000)⟩, ⟨areaIndex (0,2,3),true,(11127/15625)⟩, ⟨areaIndex (0,1,3),true,(97023/200000)⟩,
   ⟨areaIndex (0,8,9),true,(172077/1000000)⟩, ⟨areaIndex (4,7,9),true,(29051/100000)⟩, ⟨areaIndex (1,4,8),true,(83997/200000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 72,[19, 12, 61],⟨areaIndex (2,3,5),true,(22573/31250)⟩⟩, .regular ⟨.polynomial 30,[423, 419, 19],⟨areaIndex (2,4,8),true,(397953/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[424, 31, 12],⟨areaIndex (2,4,9),true,(495867/1000000)⟩⟩, .regular ⟨.polynomial 32,[15, 421, 61],⟨areaIndex (2,5,8),true,(215261/500000)⟩⟩,
   .regular ⟨.polynomial 73,[4, 64, 22],⟨areaIndex (3,4,8),false,(59211/200000)⟩⟩, .regular ⟨.polynomial 33,[32, 417, 416],⟨areaIndex (3,4,9),true,(31689/100000)⟩⟩,
   .regular ⟨.polynomial 68,[32, 418, 23],⟨areaIndex (3,5,9),true,(333711/1000000)⟩⟩, .regular ⟨.polynomial 34,[10],⟨areaIndex (1,2,5),true,(235439/500000)⟩⟩,
   .regular ⟨.polynomial 36,[53],⟨areaIndex (2,4,5),false,(297671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[419, 440, 449, 24, 25, 41, 408],⟨areaIndex (2,4,8),false,(8508/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[420, 441, 450, 25, 31, 2, 370],⟨areaIndex (2,5,8),false,(297143/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[419, 39, 451, 16, 449, 34, 427],⟨areaIndex (4,5,8),true,(48917/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(48917/500000)⟩, ⟨areaIndex (2,5,8),false,(297143/500000)⟩, ⟨areaIndex (2,4,8),false,(8508/15625)⟩,
   ⟨areaIndex (2,4,5),false,(297671/1000000)⟩, ⟨areaIndex (1,2,5),true,(235439/500000)⟩, ⟨areaIndex (3,5,9),true,(333711/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(31689/100000)⟩, ⟨areaIndex (3,4,8),false,(59211/200000)⟩, ⟨areaIndex (2,5,8),true,(215261/500000)⟩,
   ⟨areaIndex (2,4,9),true,(495867/1000000)⟩, ⟨areaIndex (2,4,8),true,(397953/1000000)⟩, ⟨areaIndex (2,3,5),true,(22573/31250)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,2,4, false⟩,[79, 430, 75, 45, 28, 2],⟨areaIndex (2,4,7),false,(211677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[80, 431, 76, 46, 17, 437, 425],⟨areaIndex (3,7,9),true,(132177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,2, true⟩,[68, 74, 77, 454, 422, 20],⟨areaIndex (0,2,8),false,(624433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[69, 75, 78, 455, 22, 34],⟨areaIndex (2,3,8),true,(2384/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,4, false⟩,[70, 76, 79, 456, 32, 415, 3],⟨areaIndex (2,4,8),false,(268853/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,3,4, false⟩,[71, 77, 80, 457, 41, 79],⟨areaIndex (3,4,8),true,(16429/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[422, 47, 446, 49, 26, 25, 22],⟨areaIndex (0,3,7),true,(55667/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[423, 48, 447, 50, 34, 24, 28],⟨areaIndex (0,7,8),true,(776/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[424, 49, 448, 51, 453, 65, 14],⟨areaIndex (3,4,7),true,(18601/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[425, 50, 449, 52, 453, 20, 14],⟨areaIndex (3,5,7),true,(119003/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[426, 51, 450, 53, 453, 6, 434],⟨areaIndex (3,7,8),true,(51621/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[427, 52, 451, 54, 453, 46, 45],⟨areaIndex (4,5,7),true,(117317/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(117317/1000000)⟩, ⟨areaIndex (3,7,8),true,(51621/500000)⟩, ⟨areaIndex (3,5,7),true,(119003/250000)⟩,
   ⟨areaIndex (3,4,7),true,(18601/40000)⟩, ⟨areaIndex (0,7,8),true,(776/3125)⟩, ⟨areaIndex (0,3,7),true,(55667/125000)⟩,
   ⟨areaIndex (3,4,8),true,(16429/125000)⟩, ⟨areaIndex (2,4,8),false,(268853/500000)⟩, ⟨areaIndex (2,3,8),true,(2384/15625)⟩,
   ⟨areaIndex (0,2,8),false,(624433/1000000)⟩, ⟨areaIndex (3,7,9),true,(132177/1000000)⟩, ⟨areaIndex (2,4,7),false,(211677/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,4,8, true⟩,[428, 53, 452, 55, 35, 22, 435],⟨areaIndex (4,7,8),true,(213349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[429, 54, 453, 56, 81, 21, 42],⟨areaIndex (5,7,8),true,(235161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[429, 8, 37, 457, 27, 450, 23],⟨areaIndex (2,8,9),true,(172953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[426, 6, 449, 46, 475, 35, 61],⟨areaIndex (0,1,7),true,(141263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[427, 10, 26, 12, 20, 460, 458],⟨areaIndex (1,5,8),true,(88773/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[12, 4, 447, 451, 45, 34],⟨areaIndex (0,2,7),true,(131207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,3, false⟩,[13, 5, 448, 452, 438, 54, 72],⟨areaIndex (0,3,7),false,(560101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[14, 6, 449, 453, 76, 15],⟨areaIndex (2,3,7),true,(147861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,9, false⟩,[15, 7, 450, 454, 29, 5],⟨areaIndex (2,7,9),true,(115677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,4, true⟩,[16, 8, 451, 455, 432, 28],⟨areaIndex (3,4,7),false,(303357/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[17, 9, 452, 456, 394, 450, 80],⟨areaIndex (3,5,7),false,(628267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[24, 9, 453, 47, 27, 37],⟨areaIndex (1,2,7),true,(35771/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(35771/250000)⟩, ⟨areaIndex (3,5,7),false,(628267/1000000)⟩, ⟨areaIndex (3,4,7),false,(303357/500000)⟩,
   ⟨areaIndex (2,7,9),true,(115677/1000000)⟩, ⟨areaIndex (2,3,7),true,(147861/1000000)⟩, ⟨areaIndex (0,3,7),false,(560101/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(131207/1000000)⟩, ⟨areaIndex (1,5,8),true,(88773/200000)⟩, ⟨areaIndex (0,1,7),true,(141263/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(172953/1000000)⟩, ⟨areaIndex (5,7,8),true,(235161/1000000)⟩, ⟨areaIndex (4,7,8),true,(213349/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,3,5, true⟩,[2, 11, 13, 18, 452, 1],⟨areaIndex (3,5,8),false,(71151/250000)⟩⟩, .regular ⟨.polynomial 76,[7, 18, 5],⟨areaIndex (0,2,3),true,(181101/250000)⟩⟩,
   .regular ⟨.polynomial 77,[8, 18, 456],⟨areaIndex (0,2,8),true,(472527/1000000)⟩⟩, .regular ⟨.polynomial 78,[8, 19, 16],⟨areaIndex (0,3,8),false,(208539/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[9, 480, 17],⟨areaIndex (0,7,8),false,(363859/1000000)⟩⟩, .regular ⟨.polynomial 40,[5, 55, 9],⟨areaIndex (1,2,3),true,(476729/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 55, 460],⟨areaIndex (1,2,8),true,(387013/1000000)⟩⟩, .regular ⟨.polynomial 42,[11, 465, 22],⟨areaIndex (2,3,4),true,(352943/500000)⟩⟩,
   .regular ⟨.polynomial 69,[12, 56, 22],⟨areaIndex (2,3,5),true,(182873/250000)⟩⟩, .regular ⟨.polynomial 43,[467, 463, 20],⟨areaIndex (2,4,8),true,(399349/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[468, 13, 56],⟨areaIndex (2,4,9),true,(499187/1000000)⟩⟩, .regular ⟨.polynomial 44,[59, 465, 21],⟨areaIndex (2,5,8),true,(21789/50000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(21789/50000)⟩, ⟨areaIndex (2,4,9),true,(499187/1000000)⟩, ⟨areaIndex (2,4,8),true,(399349/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(182873/250000)⟩, ⟨areaIndex (2,3,4),true,(352943/500000)⟩, ⟨areaIndex (1,2,8),true,(387013/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(476729/1000000)⟩, ⟨areaIndex (0,7,8),false,(363859/1000000)⟩, ⟨areaIndex (0,3,8),false,(208539/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(472527/1000000)⟩, ⟨areaIndex (0,2,3),true,(181101/250000)⟩, ⟨areaIndex (3,5,8),false,(71151/250000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 79,[56, 478, 494, 481, 450],⟨areaIndex (0,1,4),true,(125459/1000000)⟩⟩, .regular ⟨.polynomial 80,[65, 467, 10, 471, 32],⟨areaIndex (0,2,7),true,(66509/500000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 73, 42, 6, 410],⟨areaIndex (1,2,4),true,(54921/125000)⟩⟩, .regular ⟨.polynomial 47,[43, 469, 8, 63, 40],⟨areaIndex (1,2,7),true,(143771/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[8, 470, 36, 474, 35],⟨areaIndex (2,3,7),true,(37119/250000)⟩⟩, .regular ⟨.polynomial 61,[475, 26, 6, 471, 36],⟨areaIndex (2,7,9),true,(116251/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[16, 31, 494, 1, 23],⟨areaIndex (2,3,8),true,(7909/50000)⟩⟩, .regular ⟨.polynomial 74,[79, 32, 495, 34, 24],⟨areaIndex (3,4,8),true,(33571/250000)⟩⟩,
   .regular ⟨.polynomial 75,[76, 33, 496, 34, 25],⟨areaIndex (3,5,8),true,(131981/1000000)⟩⟩, .regular ⟨.polynomial 49,[73, 473, 495, 13, 48],⟨areaIndex (0,3,4),true,(78297/250000)⟩⟩,
   .regular ⟨.polynomial 50,[7, 474, 488, 14, 461],⟨areaIndex (2,4,5),true,(140499/1000000)⟩⟩, .regular ⟨.polynomial 63,[0, 470, 12, 47, 42],⟨areaIndex (4,5,9),true,(921/8000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(921/8000)⟩, ⟨areaIndex (2,4,5),true,(140499/1000000)⟩, ⟨areaIndex (0,3,4),true,(78297/250000)⟩,
   ⟨areaIndex (3,5,8),true,(131981/1000000)⟩, ⟨areaIndex (3,4,8),true,(33571/250000)⟩, ⟨areaIndex (2,3,8),true,(7909/50000)⟩,
   ⟨areaIndex (2,7,9),true,(116251/1000000)⟩, ⟨areaIndex (2,3,7),true,(37119/250000)⟩, ⟨areaIndex (1,2,7),true,(143771/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(54921/125000)⟩, ⟨areaIndex (0,2,7),true,(66509/500000)⟩, ⟨areaIndex (0,1,4),true,(125459/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 51,[506, 15, 80, 52, 462],⟨areaIndex (0,2,5),true,(51737/250000)⟩⟩, .regular ⟨.polynomial 52,[0, 477, 499, 16, 52],⟨areaIndex (0,3,5),true,(36649/125000)⟩⟩,
   .regular ⟨.polynomial 82,[12, 39, 43, 480, 21],⟨areaIndex (2,3,7),true,(151567/1000000)⟩⟩, .regular ⟨.polynomial 14,[485, 494, 481, 496, 17, 77, 469],⟨areaIndex (4,7,8),true,(26877/125000)⟩⟩,
   .regular ⟨.polynomial 53,[26, 494, 20, 510, 6, 56, 466],⟨areaIndex (0,2,4),true,(75947/250000)⟩⟩, .regular ⟨.polynomial 16,[27, 493, 489, 37, 69, 13, 472],⟨areaIndex (1,3,7),true,(23773/125000)⟩⟩,
   .regular ⟨.polynomial 18,[74, 20, 497, 1, 506, 15, 465],⟨areaIndex (0,1,8),true,(154743/500000)⟩⟩, .regular ⟨.polynomial 65,[1, 19, 44, 59, 498, 79, 427],⟨areaIndex (1,7,8),true,(15601/100000)⟩⟩,
   .regular ⟨.polynomial 19,[484, 16, 498, 5, 500, 490, 471],⟨areaIndex (2,5,7),true,(108861/1000000)⟩⟩, .regular ⟨.polynomial 66,[27, 45, 501, 491, 61, 48, 429],⟨areaIndex (1,4,7),true,(74913/200000)⟩⟩,
   .regular ⟨.polynomial 55,[28, 58, 502, 24, 62, 14, 430],⟨areaIndex (1,4,8),true,(428077/1000000)⟩⟩, .regular ⟨.polynomial 23,[27, 499, 504, 17, 20, 57, 477],⟨areaIndex (4,7,9),true,(297883/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(297883/1000000)⟩, ⟨areaIndex (1,4,8),true,(428077/1000000)⟩, ⟨areaIndex (1,4,7),true,(74913/200000)⟩,
   ⟨areaIndex (2,5,7),true,(108861/1000000)⟩, ⟨areaIndex (1,7,8),true,(15601/100000)⟩, ⟨areaIndex (0,1,8),true,(154743/500000)⟩,
   ⟨areaIndex (1,3,7),true,(23773/125000)⟩, ⟨areaIndex (0,2,4),true,(75947/250000)⟩, ⟨areaIndex (4,7,8),true,(26877/125000)⟩,
   ⟨areaIndex (2,3,7),true,(151567/1000000)⟩, ⟨areaIndex (0,3,5),true,(36649/125000)⟩, ⟨areaIndex (0,2,5),true,(51737/250000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 24,[34, 483, 14, 45, 7, 484, 471],⟨areaIndex (0,8,9),true,(176369/1000000)⟩⟩, .regular ⟨.polynomial 83,[489, 46, 14, 485, 28, 484, 472],⟨areaIndex (5,8,9),true,(14303/125000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 514, 505],⟨areaIndex (0,1,3),true,(247743/500000)⟩⟩, .regular ⟨.polynomial 71,[25, 56, 12],⟨areaIndex (0,2,3),true,(729921/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[484, 57, 13],⟨areaIndex (0,2,7),false,(282121/1000000)⟩⟩, .regular ⟨.polynomial 57,[27, 57, 495],⟨areaIndex (0,2,8),true,(237169/500000)⟩⟩,
   .regular ⟨.polynomial 27,[518, 5, 490],⟨areaIndex (0,3,9),true,(362369/1000000)⟩⟩, .regular ⟨.polynomial 28,[27, 13, 16],⟨areaIndex (1,2,3),true,(242761/500000)⟩⟩,
   .regular ⟨.polynomial 58,[28, 12, 498],⟨areaIndex (1,2,8),true,(392781/1000000)⟩⟩, .regular ⟨.polynomial 59,[29, 509, 27],⟨areaIndex (1,2,9),true,(176511/500000)⟩⟩,
   .regular ⟨.polynomial 29,[19, 504, 61],⟨areaIndex (2,3,4),true,(88699/125000)⟩⟩, .regular ⟨.polynomial 29,[482, 20, 505],⟨areaIndex (3,4,7),false,(604723/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(604723/1000000)⟩, ⟨areaIndex (2,3,4),true,(88699/125000)⟩, ⟨areaIndex (1,2,9),true,(176511/500000)⟩,
   ⟨areaIndex (1,2,8),true,(392781/1000000)⟩, ⟨areaIndex (1,2,3),true,(242761/500000)⟩, ⟨areaIndex (0,3,9),true,(362369/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(237169/500000)⟩, ⟨areaIndex (0,2,7),false,(282121/1000000)⟩, ⟨areaIndex (0,2,3),true,(729921/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(247743/500000)⟩, ⟨areaIndex (5,8,9),true,(14303/125000)⟩, ⟨areaIndex (0,8,9),true,(176369/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 72,[21, 15, 62],⟨areaIndex (2,3,5),true,(18411/25000)⟩⟩, .regular ⟨.polynomial 30,[507, 503, 21],⟨areaIndex (2,4,8),true,(50127/125000)⟩⟩,
   .regular ⟨.polynomial 31,[508, 32, 14],⟨areaIndex (2,4,9),true,(253567/500000)⟩⟩, .regular ⟨.polynomial 32,[18, 505, 61],⟨areaIndex (2,5,8),true,(218511/500000)⟩⟩,
   .regular ⟨.polynomial 73,[4, 65, 24],⟨areaIndex (3,4,8),false,(57293/200000)⟩⟩, .regular ⟨.polynomial 33,[33, 501, 500],⟨areaIndex (3,4,9),true,(80071/250000)⟩⟩,
   .regular ⟨.polynomial 68,[33, 502, 16],⟨areaIndex (3,5,9),true,(67881/200000)⟩⟩, .regular ⟨.polynomial 34,[11],⟨areaIndex (1,2,5),true,(242761/500000)⟩⟩,
   .regular ⟨.polynomial 36,[9],⟨areaIndex (2,4,5),false,(36301/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[503, 524, 533, 26, 32, 1, 453],⟨areaIndex (2,5,8),false,(295791/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[502, 39, 534, 16, 532, 35, 510],⟨areaIndex (4,5,8),true,(3921/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,2,4, false⟩,[80, 513, 75, 45, 30, 78],⟨areaIndex (2,4,7),false,(198547/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(198547/1000000)⟩, ⟨areaIndex (4,5,8),true,(3921/40000)⟩, ⟨areaIndex (2,5,8),false,(295791/500000)⟩,
   ⟨areaIndex (2,4,5),false,(36301/125000)⟩, ⟨areaIndex (1,2,5),true,(242761/500000)⟩, ⟨areaIndex (3,5,9),true,(67881/200000)⟩,
   ⟨areaIndex (3,4,9),true,(80071/250000)⟩, ⟨areaIndex (3,4,8),false,(57293/200000)⟩, ⟨areaIndex (2,5,8),true,(218511/500000)⟩,
   ⟨areaIndex (2,4,9),true,(253567/500000)⟩, ⟨areaIndex (2,4,8),true,(50127/125000)⟩, ⟨areaIndex (2,3,5),true,(18411/25000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,2,5, false⟩,[81, 514, 76, 46, 35, 2],⟨areaIndex (2,5,7),false,(237397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[82, 515, 77, 47, 18, 521, 509],⟨areaIndex (3,7,9),true,(66559/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,2, true⟩,[67, 75, 78, 538, 506, 21],⟨areaIndex (0,2,8),false,(123577/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[68, 76, 79, 539, 23, 36],⟨areaIndex (2,3,8),true,(15971/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,4, false⟩,[69, 77, 80, 540, 35, 499, 4],⟨areaIndex (2,4,8),false,(66087/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,5, false⟩,[70, 78, 81, 541, 40, 461, 4],⟨areaIndex (2,5,8),false,(590487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,3,4, false⟩,[71, 79, 82, 542, 44, 81],⟨areaIndex (3,4,8),true,(67471/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[507, 49, 531, 51, 28, 27, 24],⟨areaIndex (0,3,7),true,(45417/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[508, 50, 532, 52, 37, 26, 31],⟨areaIndex (0,7,8),true,(256207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[509, 51, 533, 53, 538, 22, 15],⟨areaIndex (3,4,7),true,(58899/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[510, 52, 534, 54, 538, 21, 15],⟨areaIndex (3,5,7),true,(7571/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[511, 53, 535, 55, 538, 7, 519],⟨areaIndex (3,7,8),true,(104469/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(104469/1000000)⟩, ⟨areaIndex (3,5,7),true,(7571/15625)⟩, ⟨areaIndex (3,4,7),true,(58899/125000)⟩,
   ⟨areaIndex (0,7,8),true,(256207/1000000)⟩, ⟨areaIndex (0,3,7),true,(45417/100000)⟩, ⟨areaIndex (3,4,8),true,(67471/500000)⟩,
   ⟨areaIndex (2,5,8),false,(590487/1000000)⟩, ⟨areaIndex (2,4,8),false,(66087/125000)⟩, ⟨areaIndex (2,3,8),true,(15971/100000)⟩,
   ⟨areaIndex (0,2,8),false,(123577/200000)⟩, ⟨areaIndex (3,7,9),true,(66559/500000)⟩, ⟨areaIndex (2,5,7),false,(237397/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[512, 54, 536, 56, 538, 49, 48],⟨areaIndex (4,5,7),true,(24009/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, true⟩,[513, 55, 537, 57, 38, 23, 520],⟨areaIndex (4,7,8),true,(217969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[514, 56, 538, 58, 81, 22, 36],⟨areaIndex (5,7,8),true,(240689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[514, 8, 40, 542, 29, 535, 24],⟨areaIndex (2,8,9),true,(176423/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[511, 6, 534, 49, 560, 37, 63],⟨areaIndex (0,1,7),true,(71433/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[512, 10, 27, 13, 21, 545, 543],⟨areaIndex (1,5,8),true,(22487/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[13, 4, 532, 536, 49, 36],⟨areaIndex (0,2,7),true,(219/1600)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,3, false⟩,[14, 5, 533, 537, 523, 57, 75],⟨areaIndex (0,3,7),false,(551367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[15, 6, 534, 538, 33, 16],⟨areaIndex (2,3,7),true,(76457/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,9, false⟩,[16, 7, 535, 539, 30, 5],⟨areaIndex (2,7,9),true,(1503/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,4, true⟩,[17, 8, 536, 540, 517, 29],⟨areaIndex (3,4,7),false,(600893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[18, 9, 537, 541, 479, 535, 82],⟨areaIndex (3,5,7),false,(310807/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(310807/500000)⟩, ⟨areaIndex (3,4,7),false,(600893/1000000)⟩, ⟨areaIndex (2,7,9),true,(1503/12500)⟩,
   ⟨areaIndex (2,3,7),true,(76457/500000)⟩, ⟨areaIndex (0,3,7),false,(551367/1000000)⟩, ⟨areaIndex (0,2,7),true,(219/1600)⟩,
   ⟨areaIndex (1,5,8),true,(22487/50000)⟩, ⟨areaIndex (0,1,7),true,(71433/500000)⟩, ⟨areaIndex (2,8,9),true,(176423/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(240689/1000000)⟩, ⟨areaIndex (4,7,8),true,(217969/1000000)⟩, ⟨areaIndex (4,5,7),true,(24009/200000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,4,9, false⟩,[19, 10, 538, 542, 518, 531],⟨areaIndex (4,7,9),false,(488423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[19, 10, 539, 52, 29, 40],⟨areaIndex (1,2,7),true,(1861/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,3,5, true⟩,[3, 12, 14, 19, 538, 2],⟨areaIndex (3,5,8),false,(271889/1000000)⟩⟩, .regular ⟨.polynomial 76,[8, 19, 6],⟨areaIndex (0,2,3),true,(743959/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[9, 19, 542],⟨areaIndex (0,2,8),true,(243041/500000)⟩⟩, .regular ⟨.polynomial 78,[9, 20, 17],⟨areaIndex (0,3,8),false,(190691/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[10, 566, 18],⟨areaIndex (0,7,8),false,(176949/500000)⟩⟩, .regular ⟨.polynomial 40,[5, 61, 10],⟨areaIndex (1,2,3),true,(245989/500000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 60, 546],⟨areaIndex (1,2,8),true,(39789/100000)⟩⟩, .regular ⟨.polynomial 42,[12, 551, 23],⟨areaIndex (2,3,4),true,(358553/500000)⟩⟩,
   .regular ⟨.polynomial 69,[13, 61, 23],⟨areaIndex (2,3,5),true,(746319/1000000)⟩⟩, .regular ⟨.polynomial 43,[553, 549, 21],⟨areaIndex (2,4,8),true,(403969/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(403969/1000000)⟩, ⟨areaIndex (2,3,5),true,(746319/1000000)⟩, ⟨areaIndex (2,3,4),true,(358553/500000)⟩,
   ⟨areaIndex (1,2,8),true,(39789/100000)⟩, ⟨areaIndex (1,2,3),true,(245989/500000)⟩, ⟨areaIndex (0,7,8),false,(176949/500000)⟩,
   ⟨areaIndex (0,3,8),false,(190691/1000000)⟩, ⟨areaIndex (0,2,8),true,(243041/500000)⟩, ⟨areaIndex (0,2,3),true,(743959/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(271889/1000000)⟩, ⟨areaIndex (1,2,7),true,(1861/12500)⟩, ⟨areaIndex (4,7,9),false,(488423/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 60,[554, 14, 60],⟨areaIndex (2,4,9),true,(511123/1000000)⟩⟩, .regular ⟨.polynomial 44,[64, 551, 22],⟨areaIndex (2,5,8),true,(8851/20000)⟩⟩,
   .regular ⟨.polynomial 79,[59, 564, 580, 567, 536],⟨areaIndex (0,1,4),true,(63351/500000)⟩⟩, .regular ⟨.polynomial 80,[70, 553, 10, 557, 34],⟨areaIndex (0,2,7),true,(138941/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 77, 44, 6, 496],⟨areaIndex (1,2,4),true,(5751/12500)⟩⟩, .regular ⟨.polynomial 84,[0, 555, 8, 559, 36],⟨areaIndex (1,2,7),true,(3773/25000)⟩⟩,
   .regular ⟨.polynomial 61,[560, 26, 5, 556, 37],⟨areaIndex (2,7,9),true,(60471/500000)⟩⟩, .regular ⟨.polynomial 74,[81, 31, 579, 33, 23],⟨areaIndex (3,4,8),true,(138817/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[78, 32, 580, 33, 24],⟨areaIndex (3,5,8),true,(429/3125)⟩⟩, .regular ⟨.polynomial 49,[76, 557, 579, 11, 48],⟨areaIndex (0,3,4),true,(32693/100000)⟩⟩,
   .regular ⟨.polynomial 50,[5, 558, 572, 12, 545],⟨areaIndex (2,4,5),true,(144179/1000000)⟩⟩, .regular ⟨.polynomial 63,[0, 554, 10, 48, 42],⟨areaIndex (4,5,9),true,(1877/15625)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(1877/15625)⟩, ⟨areaIndex (2,4,5),true,(144179/1000000)⟩, ⟨areaIndex (0,3,4),true,(32693/100000)⟩,
   ⟨areaIndex (3,5,8),true,(429/3125)⟩, ⟨areaIndex (3,4,8),true,(138817/1000000)⟩, ⟨areaIndex (2,7,9),true,(60471/500000)⟩,
   ⟨areaIndex (1,2,7),true,(3773/25000)⟩, ⟨areaIndex (1,2,4),true,(5751/12500)⟩, ⟨areaIndex (0,2,7),true,(138941/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(63351/500000)⟩, ⟨areaIndex (2,5,8),true,(8851/20000)⟩, ⟨areaIndex (2,4,9),true,(511123/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 51,[590, 13, 82, 52, 546],⟨areaIndex (0,2,5),true,(215583/1000000)⟩⟩, .regular ⟨.polynomial 52,[0, 561, 583, 14, 52],⟨areaIndex (0,3,5),true,(154019/500000)⟩⟩,
   .regular ⟨.polynomial 82,[10, 38, 42, 564, 19],⟨areaIndex (2,3,7),true,(40091/250000)⟩⟩, .regular ⟨.polynomial 85,[77, 49, 575, 41, 26],⟨areaIndex (1,3,7),true,(38361/200000)⟩⟩,
   .regular ⟨.polynomial 86,[23, 40, 588, 566, 21],⟨areaIndex (2,3,8),true,(20991/125000)⟩⟩, .regular ⟨.polynomial 14,[571, 580, 567, 582, 17, 1, 555],⟨areaIndex (4,7,8),true,(43953/200000)⟩⟩,
   .regular ⟨.polynomial 53,[26, 580, 20, 596, 8, 58, 552],⟨areaIndex (0,2,4),true,(4979/15625)⟩⟩, .regular ⟨.polynomial 16,[27, 579, 575, 38, 72, 13, 558],⟨areaIndex (1,3,7),true,(197641/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[77, 20, 583, 1, 592, 15, 551],⟨areaIndex (0,1,8),true,(160477/500000)⟩⟩, .regular ⟨.polynomial 65,[1, 19, 45, 61, 584, 84, 513],⟨areaIndex (1,7,8),true,(163519/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[570, 16, 584, 7, 586, 576, 557],⟨areaIndex (2,5,7),true,(27697/250000)⟩⟩, .regular ⟨.polynomial 87,[60, 57, 566, 48, 11, 47, 36],⟨areaIndex (5,8,9),true,(117593/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(117593/1000000)⟩, ⟨areaIndex (2,5,7),true,(27697/250000)⟩, ⟨areaIndex (1,7,8),true,(163519/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(160477/500000)⟩, ⟨areaIndex (1,3,7),true,(197641/1000000)⟩, ⟨areaIndex (0,2,4),true,(4979/15625)⟩,
   ⟨areaIndex (4,7,8),true,(43953/200000)⟩, ⟨areaIndex (2,3,8),true,(20991/125000)⟩, ⟨areaIndex (1,3,7),true,(38361/200000)⟩,
   ⟨areaIndex (2,3,7),true,(40091/250000)⟩, ⟨areaIndex (0,3,5),true,(154019/500000)⟩, ⟨areaIndex (0,2,5),true,(215583/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 66,[28, 47, 588, 578, 64, 50, 516],⟨areaIndex (1,4,7),true,(194413/500000)⟩⟩, .regular ⟨.polynomial 55,[29, 62, 589, 25, 65, 17, 517],⟨areaIndex (1,4,8),true,(437971/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[28, 586, 591, 19, 21, 60, 564],⟨areaIndex (4,7,9),true,(15439/50000)⟩⟩, .regular ⟨.polynomial 88,[28, 587, 591, 20, 67, 61, 565],⟨areaIndex (5,7,9),true,(315163/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[36, 571, 18, 48, 9, 572, 559],⟨areaIndex (0,8,9),true,(11517/62500)⟩⟩, .regular ⟨.polynomial 89,[86, 569, 33],⟨areaIndex (0,1,2),true,(2711/25000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 602, 593],⟨areaIndex (0,1,3),true,(253477/500000)⟩⟩, .regular ⟨.polynomial 71,[27, 59, 16],⟨areaIndex (0,2,3),true,(30139/40000)⟩⟩,
   .regular ⟨.polynomial 57,[28, 59, 582],⟨areaIndex (0,2,8),true,(122037/250000)⟩⟩, .regular ⟨.polynomial 27,[605, 4, 577],⟨areaIndex (0,3,9),true,(11571/31250)⟩⟩,
   .regular ⟨.polynomial 28,[28, 14, 19],⟨areaIndex (1,2,3),true,(20357/40000)⟩⟩, .regular ⟨.polynomial 58,[29, 13, 585],⟨areaIndex (1,2,8),true,(407439/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(407439/1000000)⟩, ⟨areaIndex (1,2,3),true,(20357/40000)⟩, ⟨areaIndex (0,3,9),true,(11571/31250)⟩,
   ⟨areaIndex (0,2,8),true,(122037/250000)⟩, ⟨areaIndex (0,2,3),true,(30139/40000)⟩, ⟨areaIndex (0,1,3),true,(253477/500000)⟩,
   ⟨areaIndex (0,1,2),true,(2711/25000)⟩, ⟨areaIndex (0,8,9),true,(11517/62500)⟩, ⟨areaIndex (5,7,9),true,(315163/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(15439/50000)⟩, ⟨areaIndex (1,4,8),true,(437971/1000000)⟩, ⟨areaIndex (1,4,7),true,(194413/500000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 59,[30, 596, 29],⟨areaIndex (1,2,9),true,(182431/500000)⟩⟩, .regular ⟨.polynomial 29,[22, 591, 63],⟨areaIndex (2,3,4),true,(181139/250000)⟩⟩,
   .regular ⟨.polynomial 29,[569, 23, 592],⟨areaIndex (3,4,7),false,(297963/500000)⟩⟩, .regular ⟨.polynomial 72,[24, 16, 64],⟨areaIndex (2,3,5),true,(47231/62500)⟩⟩,
   .regular ⟨.polynomial 30,[594, 590, 22],⟨areaIndex (2,4,8),true,(81153/200000)⟩⟩, .regular ⟨.polynomial 31,[595, 34, 14],⟨areaIndex (2,4,9),true,(261361/500000)⟩⟩,
   .regular ⟨.polynomial 32,[19, 592, 63],⟨areaIndex (2,5,8),true,(444477/1000000)⟩⟩, .regular ⟨.polynomial 73,[4, 67, 25],⟨areaIndex (3,4,8),false,(67923/250000)⟩⟩,
   .regular ⟨.polynomial 33,[36, 588, 587],⟨areaIndex (3,4,9),true,(324817/1000000)⟩⟩, .regular ⟨.polynomial 68,[36, 589, 21],⟨areaIndex (3,5,9),true,(347873/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[11],⟨areaIndex (1,2,5),true,(20357/40000)⟩⟩, .regular ⟨.polynomial 36,[9],⟨areaIndex (2,4,5),false,(68861/250000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(68861/250000)⟩, ⟨areaIndex (1,2,5),true,(20357/40000)⟩, ⟨areaIndex (3,5,9),true,(347873/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(324817/1000000)⟩, ⟨areaIndex (3,4,8),false,(67923/250000)⟩, ⟨areaIndex (2,5,8),true,(444477/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(261361/500000)⟩, ⟨areaIndex (2,4,8),true,(81153/200000)⟩, ⟨areaIndex (2,3,5),true,(47231/62500)⟩,
   ⟨areaIndex (3,4,7),false,(297963/500000)⟩, ⟨areaIndex (2,3,4),true,(181139/250000)⟩, ⟨areaIndex (1,2,9),true,(182431/500000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,1,4, false⟩,[590, 611, 620, 27, 45, 583],⟨areaIndex (1,4,8),false,(16107/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[591, 612, 621, 28, 36, 2, 541],⟨areaIndex (2,5,8),false,(587551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[590, 33, 622, 17, 620, 39, 598],⟨areaIndex (4,5,8),true,(49207/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,1,4, false⟩,[84, 601, 78, 47, 48, 588, 2],⟨areaIndex (1,4,7),false,(301463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,2,4, false⟩,[85, 602, 79, 48, 33, 83],⟨areaIndex (2,4,7),false,(90967/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,2,5, false⟩,[86, 603, 80, 49, 40, 3],⟨areaIndex (2,5,7),false,(697/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[87, 604, 81, 50, 20, 610, 598],⟨areaIndex (3,7,9),true,(134733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,4, false⟩,[71, 79, 82, 627, 52, 590, 3],⟨areaIndex (1,4,8),false,(321993/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[72, 80, 83, 628, 24, 41],⟨areaIndex (2,3,8),true,(169811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,4, false⟩,[73, 81, 84, 629, 38, 588, 4],⟨areaIndex (2,4,8),false,(64429/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,5, false⟩,[74, 82, 85, 630, 45, 550, 4],⟨areaIndex (2,5,8),false,(578937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,3,4, false⟩,[75, 83, 86, 631, 49, 85],⟨areaIndex (3,4,8),true,(141421/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(141421/1000000)⟩, ⟨areaIndex (2,5,8),false,(578937/1000000)⟩, ⟨areaIndex (2,4,8),false,(64429/125000)⟩,
   ⟨areaIndex (2,3,8),true,(169811/1000000)⟩, ⟨areaIndex (1,4,8),false,(321993/500000)⟩, ⟨areaIndex (3,7,9),true,(134733/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(697/3125)⟩, ⟨areaIndex (2,4,7),false,(90967/500000)⟩, ⟨areaIndex (1,4,7),false,(301463/500000)⟩,
   ⟨areaIndex (4,5,8),true,(49207/500000)⟩, ⟨areaIndex (2,5,8),false,(587551/1000000)⟩, ⟨areaIndex (1,4,8),false,(16107/25000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,3,5, false⟩,[76, 84, 87, 632, 46, 85],⟨areaIndex (3,5,8),true,(140093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[597, 54, 621, 55, 30, 29, 27],⟨areaIndex (0,3,7),true,(93343/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[598, 55, 622, 56, 41, 29, 33],⟨areaIndex (0,7,8),true,(267077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[599, 56, 623, 57, 628, 25, 18],⟨areaIndex (3,4,7),true,(479893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[600, 57, 624, 58, 628, 24, 18],⟨areaIndex (3,5,7),true,(124019/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[601, 58, 625, 59, 628, 8, 609],⟨areaIndex (3,7,8),true,(53103/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[602, 59, 626, 60, 628, 55, 54],⟨areaIndex (4,5,7),true,(61471/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, true⟩,[603, 60, 627, 61, 41, 26, 610],⟨areaIndex (4,7,8),true,(223903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[604, 61, 628, 62, 86, 25, 44],⟨areaIndex (5,7,8),true,(248057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[604, 9, 43, 632, 32, 625, 27],⟨areaIndex (2,8,9),true,(181873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,7,9, false⟩,[605, 10, 44, 633, 630, 15, 43],⟨areaIndex (7,8,9),true,(136461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[602, 7, 625, 56, 41, 40, 68],⟨areaIndex (0,1,7),true,(77763/500000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(77763/500000)⟩, ⟨areaIndex (7,8,9),true,(136461/1000000)⟩, ⟨areaIndex (2,8,9),true,(181873/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(248057/1000000)⟩, ⟨areaIndex (4,7,8),true,(223903/1000000)⟩, ⟨areaIndex (4,5,7),true,(61471/500000)⟩,
   ⟨areaIndex (3,7,8),true,(53103/500000)⟩, ⟨areaIndex (3,5,7),true,(124019/250000)⟩, ⟨areaIndex (3,4,7),true,(479893/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(267077/1000000)⟩, ⟨areaIndex (0,3,7),true,(93343/200000)⟩, ⟨areaIndex (3,5,8),true,(140093/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[603, 8, 626, 57, 25, 636, 634],⟨areaIndex (1,5,7),true,(201109/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[15, 5, 623, 627, 54, 40],⟨areaIndex (0,2,7),true,(36393/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,3, false⟩,[16, 6, 624, 628, 614, 64, 80],⟨areaIndex (0,3,7),false,(134309/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,3, false⟩,[17, 7, 625, 629, 613, 640, 638],⟨areaIndex (1,3,7),false,(59547/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[18, 8, 626, 630, 38, 19],⟨areaIndex (2,3,7),true,(161371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,9, false⟩,[19, 9, 627, 631, 35, 7],⟨areaIndex (2,7,9),true,(12713/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,4, true⟩,[20, 10, 628, 632, 609, 34],⟨areaIndex (3,4,7),false,(118367/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[21, 11, 629, 633, 571, 627, 88],⟨areaIndex (3,5,7),false,(76497/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[22, 12, 630, 634, 636, 35, 624],⟨areaIndex (3,7,9),true,(134827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,4,9, false⟩,[23, 13, 631, 635, 611, 624],⟨areaIndex (4,7,9),false,(480951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,5,8, false⟩,[24, 14, 632, 636, 23, 31],⟨areaIndex (5,7,8),false,(44033/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[24, 14, 633, 60, 36, 47],⟨areaIndex (1,2,7),true,(79861/500000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(79861/500000)⟩, ⟨areaIndex (5,7,8),false,(44033/125000)⟩, ⟨areaIndex (4,7,9),false,(480951/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(134827/1000000)⟩, ⟨areaIndex (3,5,7),false,(76497/125000)⟩, ⟨areaIndex (3,4,7),false,(118367/200000)⟩,
   ⟨areaIndex (2,7,9),true,(12713/100000)⟩, ⟨areaIndex (2,3,7),true,(161371/1000000)⟩, ⟨areaIndex (1,3,7),false,(59547/200000)⟩,
   ⟨areaIndex (0,3,7),false,(134309/250000)⟩, ⟨areaIndex (0,2,7),true,(36393/250000)⟩, ⟨areaIndex (1,5,7),true,(201109/500000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,1,4, false⟩,[25, 15, 634, 61, 621, 646, 28],⟨areaIndex (1,4,7),false,(599301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,3,5, true⟩,[6, 17, 19, 25, 633, 5],⟨areaIndex (3,5,8),false,(31743/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[6, 17, 20, 25, 621, 648, 1],⟨areaIndex (1,4,8),false,(321977/500000)⟩⟩, .regular ⟨.polynomial 76,[13, 25, 10],⟨areaIndex (0,2,3),true,(386829/500000)⟩⟩,
   .regular ⟨.polynomial 77,[14, 25, 638],⟨areaIndex (0,2,8),true,(505649/1000000)⟩⟩, .regular ⟨.polynomial 78,[14, 26, 23],⟨areaIndex (0,3,8),false,(163953/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[15, 662, 24],⟨areaIndex (0,7,8),false,(33803/100000)⟩⟩, .regular ⟨.polynomial 40,[7, 71, 14],⟨areaIndex (1,2,3),true,(259367/500000)⟩⟩,
   .regular ⟨.polynomial 41,[8, 70, 642],⟨areaIndex (1,2,8),true,(416241/1000000)⟩⟩, .regular ⟨.polynomial 90,[9, 653, 15],⟨areaIndex (1,2,9),true,(94963/250000)⟩⟩,
   .regular ⟨.polynomial 42,[17, 648, 30],⟨areaIndex (2,3,4),true,(91783/125000)⟩⟩, .regular ⟨.polynomial 69,[18, 72, 30],⟨areaIndex (2,3,5),true,(153647/200000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(153647/200000)⟩, ⟨areaIndex (2,3,4),true,(91783/125000)⟩, ⟨areaIndex (1,2,9),true,(94963/250000)⟩,
   ⟨areaIndex (1,2,8),true,(416241/1000000)⟩, ⟨areaIndex (1,2,3),true,(259367/500000)⟩, ⟨areaIndex (0,7,8),false,(33803/100000)⟩,
   ⟨areaIndex (0,3,8),false,(163953/1000000)⟩, ⟨areaIndex (0,2,8),true,(505649/1000000)⟩, ⟨areaIndex (0,2,3),true,(386829/500000)⟩,
   ⟨areaIndex (1,4,8),false,(321977/500000)⟩, ⟨areaIndex (3,5,8),false,(31743/125000)⟩, ⟨areaIndex (1,4,7),false,(599301/1000000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 43,[650, 646, 28],⟨areaIndex (2,4,8),true,(409903/1000000)⟩⟩, .regular ⟨.polynomial 60,[651, 19, 70],⟨areaIndex (2,4,9),true,(52891/100000)⟩⟩,
   .regular ⟨.polynomial 44,[75, 648, 29],⟨areaIndex (2,5,8),true,(90369/200000)⟩⟩, .regular ⟨.polynomial 45,[39, 643, 642],⟨areaIndex (3,4,9),true,(327421/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[39, 644, 76],⟨areaIndex (3,5,9),true,(175343/500000)⟩⟩, .regular ⟨.polynomial 80,[82, 651, 12, 655, 43],⟨areaIndex (0,2,7),true,(14873/100000)⟩⟩,
   .regular ⟨.polynomial 46,[10, 91, 55, 7, 594],⟨areaIndex (1,2,4),true,(24723/50000)⟩⟩, .regular ⟨.polynomial 84,[0, 653, 10, 657, 45],⟨areaIndex (1,2,7),true,(82159/500000)⟩⟩,
   .regular ⟨.polynomial 92,[16, 652, 90, 9, 596],⟨areaIndex (0,3,4),true,(3287/10000)⟩⟩, .regular ⟨.polynomial 74,[0, 39, 677, 41, 30],⟨areaIndex (3,4,8),true,(74027/500000)⟩⟩,
   .regular ⟨.polynomial 75,[92, 40, 678, 41, 31],⟨areaIndex (3,5,8),true,(14677/100000)⟩⟩, .regular ⟨.polynomial 93,[679, 26, 73, 41, 32],⟨areaIndex (3,8,9),true,(48269/500000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(48269/500000)⟩, ⟨areaIndex (3,5,8),true,(14677/100000)⟩, ⟨areaIndex (3,4,8),true,(74027/500000)⟩,
   ⟨areaIndex (0,3,4),true,(3287/10000)⟩, ⟨areaIndex (1,2,7),true,(82159/500000)⟩, ⟨areaIndex (1,2,4),true,(24723/50000)⟩,
   ⟨areaIndex (0,2,7),true,(14873/100000)⟩, ⟨areaIndex (3,5,9),true,(175343/500000)⟩, ⟨areaIndex (3,4,9),true,(327421/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(90369/200000)⟩, ⟨areaIndex (2,4,9),true,(52891/100000)⟩, ⟨areaIndex (2,4,8),true,(409903/1000000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 9,[16, 8, 673, 664, 639],⟨areaIndex (1,3,9),true,(277843/1000000)⟩⟩, .regular ⟨.polynomial 49,[90, 657, 679, 14, 61],⟨areaIndex (0,3,4),true,(22219/62500)⟩⟩,
   .regular ⟨.polynomial 94,[7, 59, 672, 13, 23],⟨areaIndex (2,4,5),true,(75251/500000)⟩⟩, .regular ⟨.polynomial 51,[689, 15, 97, 64, 645],⟨areaIndex (0,2,5),true,(14521/62500)⟩⟩,
   .regular ⟨.polynomial 52,[0, 660, 682, 16, 64],⟨areaIndex (0,3,5),true,(337829/1000000)⟩⟩, .regular ⟨.polynomial 95,[46, 89, 62, 85, 30],⟨areaIndex (4,5,9),true,(129089/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[12, 48, 52, 664, 23],⟨areaIndex (2,3,7),true,(175133/1000000)⟩⟩, .regular ⟨.polynomial 85,[90, 34, 675, 51, 39],⟨areaIndex (4,7,9),true,(13039/40000)⟩⟩,
   .regular ⟨.polynomial 85,[40, 34, 676, 52, 91],⟨areaIndex (3,7,9),false,(253497/1000000)⟩⟩, .regular ⟨.polynomial 96,[44, 36, 677, 52, 41],⟨areaIndex (5,7,9),true,(168547/500000)⟩⟩,
   .regular ⟨.polynomial 97,[3, 51, 672, 53, 39],⟨areaIndex (2,5,7),true,(28583/250000)⟩⟩, .regular ⟨.polynomial 98,[0, 48, 669, 1, 36],⟨areaIndex (2,7,9),true,(26657/200000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(26657/200000)⟩, ⟨areaIndex (2,5,7),true,(28583/250000)⟩, ⟨areaIndex (5,7,9),true,(168547/500000)⟩,
   ⟨areaIndex (3,7,9),false,(253497/1000000)⟩, ⟨areaIndex (4,7,9),true,(13039/40000)⟩, ⟨areaIndex (2,3,7),true,(175133/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(129089/1000000)⟩, ⟨areaIndex (0,3,5),true,(337829/1000000)⟩, ⟨areaIndex (0,2,5),true,(14521/62500)⟩,
   ⟨areaIndex (2,4,5),true,(75251/500000)⟩, ⟨areaIndex (0,3,4),true,(22219/62500)⟩, ⟨areaIndex (1,3,9),true,(277843/1000000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 86,[31, 54, 692, 670, 29],⟨areaIndex (2,3,8),true,(23057/125000)⟩⟩, .regular ⟨.polynomial 99,[18, 693, 24, 90, 28, 11, 661],⟨areaIndex (1,4,8),true,(91411/200000)⟩⟩,
   .regular ⟨.polynomial 100,[19, 88, 24, 91, 28, 12, 662],⟨areaIndex (1,4,9),true,(666941/1000000)⟩⟩, .regular ⟨.polynomial 101,[76, 695, 24, 92, 30, 10, 663],⟨areaIndex (1,5,8),true,(118601/250000)⟩⟩,
   .regular ⟨.polynomial 102,[53, 11, 100, 62, 6, 696, 41],⟨areaIndex (0,3,9),true,(375663/1000000)⟩⟩, .regular ⟨.polynomial 53,[37, 687, 30, 703, 15, 78, 659],⟨areaIndex (0,2,4),true,(173217/500000)⟩⟩,
   .regular ⟨.polynomial 16,[38, 686, 682, 54, 1, 22, 50],⟨areaIndex (0,2,9),true,(124391/250000)⟩⟩, .regular ⟨.polynomial 16,[39, 687, 683, 55, 2, 23, 666],⟨areaIndex (1,3,7),true,(213461/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[33, 688, 28, 24, 684, 103, 52],⟨areaIndex (2,4,9),true,(531507/1000000)⟩⟩, .regular ⟨.polynomial 17,[29, 36, 0, 692, 685, 7, 660],⟨areaIndex (1,8,9),true,(268721/1000000)⟩⟩,
   .regular ⟨.polynomial 104,[684, 0, 680, 7, 33, 690, 666],⟨areaIndex (4,7,8),true,(231341/1000000)⟩⟩, .regular ⟨.polynomial 18,[100, 34, 694, 5, 703, 28, 662],⟨areaIndex (0,1,8),true,(336757/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(336757/1000000)⟩, ⟨areaIndex (4,7,8),true,(231341/1000000)⟩, ⟨areaIndex (1,8,9),true,(268721/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(531507/1000000)⟩, ⟨areaIndex (1,3,7),true,(213461/1000000)⟩, ⟨areaIndex (0,2,9),true,(124391/250000)⟩,
   ⟨areaIndex (0,2,4),true,(173217/500000)⟩, ⟨areaIndex (0,3,9),true,(375663/1000000)⟩, ⟨areaIndex (1,5,8),true,(118601/250000)⟩,
   ⟨areaIndex (1,4,9),true,(666941/1000000)⟩, ⟨areaIndex (1,4,8),true,(91411/200000)⟩, ⟨areaIndex (2,3,8),true,(23057/125000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 54,[51, 29, 692, 37, 23, 686, 56],⟨areaIndex (2,4,9),true,(135013/250000)⟩⟩, .regular ⟨.polynomial 65,[5, 34, 67, 86, 696, 14, 625],⟨areaIndex (1,7,8),true,(177657/1000000)⟩⟩,
   .regular ⟨.polynomial 105,[8, 27, 37, 21, 45, 682, 626],⟨areaIndex (0,4,8),true,(130291/500000)⟩⟩, .regular ⟨.polynomial 106,[9, 34, 2, 22, 8, 683, 627],⟨areaIndex (0,4,9),true,(386117/1000000)⟩⟩,
   .regular ⟨.polynomial 107,[1, 55, 679, 74, 0, 70, 57],⟨areaIndex (0,8,9),true,(201991/1000000)⟩⟩, .regular ⟨.polynomial 87,[86, 56, 680, 72, 23, 71, 58],⟨areaIndex (5,8,9),true,(123537/1000000)⟩⟩,
   .regular ⟨.polynomial 108,[700, 710, 708, 701, 716, 32, 52],⟨areaIndex (0,1,4),true,(131391/1000000)⟩⟩, .regular ⟨.polynomial 109,[51, 25, 26, 6, 27, 39, 631],⟨areaIndex (0,4,9),true,(79027/200000)⟩⟩,
   .regular ⟨.polynomial 110,[78, 683, 74, 0, 712, 24, 49],⟨areaIndex (3,4,9),true,(68447/200000)⟩⟩, .regular ⟨.polynomial 111,[19, 23, 684, 68, 11, 74, 673],⟨areaIndex (5,7,8),true,(25447/100000)⟩⟩,
   .regular ⟨.polynomial 22,[112, 61, 54, 702, 111, 22, 680],⟨areaIndex (0,7,9),true,(222483/1000000)⟩⟩, .regular ⟨.polynomial 89,[112, 683, 51],⟨areaIndex (0,1,2),true,(18333/125000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(18333/125000)⟩, ⟨areaIndex (0,7,9),true,(222483/1000000)⟩, ⟨areaIndex (5,7,8),true,(25447/100000)⟩,
   ⟨areaIndex (3,4,9),true,(68447/200000)⟩, ⟨areaIndex (0,4,9),true,(79027/200000)⟩, ⟨areaIndex (0,1,4),true,(131391/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(123537/1000000)⟩, ⟨areaIndex (0,8,9),true,(201991/1000000)⟩, ⟨areaIndex (0,4,9),true,(386117/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(130291/500000)⟩, ⟨areaIndex (1,7,8),true,(177657/1000000)⟩, ⟨areaIndex (2,4,9),true,(135013/250000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.polynomial 26,[12, 716, 707],⟨areaIndex (0,1,3),true,(522757/1000000)⟩⟩, .regular ⟨.polynomial 71,[43, 83, 30],⟨areaIndex (0,2,3),true,(395289/500000)⟩⟩,
   .regular ⟨.polynomial 67,[686, 718, 25],⟨areaIndex (0,2,8),false,(18799/31250)⟩⟩, .regular ⟨.polynomial 57,[45, 84, 697],⟨areaIndex (0,2,8),true,(508807/1000000)⟩⟩,
   .regular ⟨.polynomial 112,[73, 5, 31],⟨areaIndex (0,3,9),false,(2273/4000)⟩⟩, .regular ⟨.polynomial 27,[721, 12, 41],⟨areaIndex (0,3,9),true,(391529/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[46, 22, 35],⟨areaIndex (1,2,3),true,(34557/62500)⟩⟩, .regular ⟨.polynomial 58,[47, 17, 701],⟨areaIndex (1,2,8),true,(17399/40000)⟩⟩,
   .regular ⟨.polynomial 113,[687, 715, 46],⟨areaIndex (1,4,8),false,(80153/125000)⟩⟩, .regular ⟨.polynomial 114,[716, 29, 46],⟨areaIndex (1,3,5),true,(357087/500000)⟩⟩,
   .regular ⟨.polynomial 29,[39, 708, 90],⟨areaIndex (2,3,4),true,(374013/500000)⟩⟩, .regular ⟨.polynomial 29,[686, 40, 709],⟨areaIndex (3,4,7),false,(581157/1000000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(581157/1000000)⟩, ⟨areaIndex (2,3,4),true,(374013/500000)⟩, ⟨areaIndex (1,3,5),true,(357087/500000)⟩,
   ⟨areaIndex (1,4,8),false,(80153/125000)⟩, ⟨areaIndex (1,2,8),true,(17399/40000)⟩, ⟨areaIndex (1,2,3),true,(34557/62500)⟩,
   ⟨areaIndex (0,3,9),true,(391529/1000000)⟩, ⟨areaIndex (0,3,9),false,(2273/4000)⟩, ⟨areaIndex (0,2,8),true,(508807/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(18799/31250)⟩, ⟨areaIndex (0,2,3),true,(395289/500000)⟩, ⟨areaIndex (0,1,3),true,(522757/1000000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.polynomial 72,[41, 37, 91],⟨areaIndex (2,3,5),true,(785541/1000000)⟩⟩, .regular ⟨.polynomial 30,[711, 707, 26],⟨areaIndex (2,4,8),true,(417341/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[39, 708, 16],⟨areaIndex (2,5,8),true,(230901/500000)⟩⟩, .regular ⟨.polynomial 73,[53, 93, 28],⟨areaIndex (3,4,7),true,(485601/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[4, 94, 29],⟨areaIndex (3,4,8),false,(24361/100000)⟩⟩, .regular ⟨.polynomial 115,[54, 95, 19],⟨areaIndex (3,5,7),true,(253723/500000)⟩⟩,
   .regular ⟨.polynomial 68,[55, 54, 24],⟨areaIndex (3,5,9),true,(73369/200000)⟩⟩, .regular ⟨.polynomial 34,[12],⟨areaIndex (1,2,5),true,(34557/62500)⟩⟩,
   .regular ⟨.polynomial 36,[9],⟨areaIndex (2,4,5),false,(125987/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, false⟩,[705, 44, 737, 17, 39, 696],⟨areaIndex (2,4,8),false,(508523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,5, false⟩,[706, 45, 738, 18, 54, 658],⟨areaIndex (2,5,8),false,(14299/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[707, 46, 739, 19, 737, 56, 715],⟨areaIndex (4,5,8),true,(99083/1000000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(99083/1000000)⟩, ⟨areaIndex (2,5,8),false,(14299/25000)⟩, ⟨areaIndex (2,4,8),false,(508523/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(125987/500000)⟩, ⟨areaIndex (1,2,5),true,(34557/62500)⟩, ⟨areaIndex (3,5,9),true,(73369/200000)⟩,
   ⟨areaIndex (3,5,7),true,(253723/500000)⟩, ⟨areaIndex (3,4,8),false,(24361/100000)⟩, ⟨areaIndex (3,4,7),true,(485601/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(230901/500000)⟩, ⟨areaIndex (2,4,8),true,(417341/1000000)⟩, ⟨areaIndex (2,3,5),true,(785541/1000000)⟩] ++ state56

theorem steps57_checked : replay facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,1,4, false⟩,[21, 718, 105, 66, 29, 705, 15],⟨areaIndex (1,4,7),false,(119027/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,2,4, false⟩,[22, 719, 106, 67, 43, 3],⟨areaIndex (2,4,7),false,(150583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,2,5, false⟩,[23, 720, 107, 68, 58, 3],⟨areaIndex (2,5,7),false,(24211/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[24, 721, 108, 69, 21, 727, 63],⟨areaIndex (3,7,9),true,(70013/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,4, false⟩,[97, 106, 109, 744, 33, 707, 3],⟨areaIndex (1,4,8),false,(31609/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[98, 107, 110, 745, 27, 58],⟨areaIndex (2,3,8),true,(93303/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,4, false⟩,[99, 108, 111, 746, 48, 705, 4],⟨areaIndex (2,4,8),false,(122989/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,5, false⟩,[100, 109, 112, 747, 63, 667, 4],⟨areaIndex (2,5,8),false,(111657/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,3,4, false⟩,[101, 110, 113, 748, 66, 16],⟨areaIndex (3,4,8),true,(154341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,3,5, false⟩,[102, 111, 114, 749, 64, 15],⟨areaIndex (3,5,8),true,(38657/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[103, 112, 115, 750, 28, 6],⟨areaIndex (3,8,9),true,(2541/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[715, 59, 739, 75, 34, 33, 29],⟨areaIndex (0,3,7),true,(61559/125000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(61559/125000)⟩, ⟨areaIndex (3,8,9),true,(2541/25000)⟩, ⟨areaIndex (3,5,8),true,(38657/250000)⟩,
   ⟨areaIndex (3,4,8),true,(154341/1000000)⟩, ⟨areaIndex (2,5,8),false,(111657/200000)⟩, ⟨areaIndex (2,4,8),false,(122989/250000)⟩,
   ⟨areaIndex (2,3,8),true,(93303/500000)⟩, ⟨areaIndex (1,4,8),false,(31609/50000)⟩, ⟨areaIndex (3,7,9),true,(70013/500000)⟩,
   ⟨areaIndex (2,5,7),false,(24211/125000)⟩, ⟨areaIndex (2,4,7),false,(150583/1000000)⟩, ⟨areaIndex (1,4,7),false,(119027/200000)⟩] ++ state57

theorem steps58_checked : replay facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[716, 60, 740, 76, 48, 32, 43],⟨areaIndex (0,7,8),true,(71987/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[717, 61, 741, 77, 746, 26, 40],⟨areaIndex (3,4,7),true,(62859/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[718, 62, 742, 78, 745, 8, 3],⟨areaIndex (3,7,8),true,(55859/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[719, 63, 743, 79, 745, 72, 69],⟨areaIndex (4,5,7),true,(12681/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, true⟩,[720, 64, 744, 80, 62, 26, 727],⟨areaIndex (4,7,8),true,(59617/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[721, 65, 745, 81, 61, 26, 47],⟨areaIndex (5,7,8),true,(268149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[717, 4, 740, 71, 22, 32, 748],⟨areaIndex (1,5,7),true,(88143/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[718, 5, 741, 72, 30, 76],⟨areaIndex (2,5,7),true,(58527/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,5, true⟩,[719, 11, 30, 14, 680, 736],⟨areaIndex (3,5,8),false,(241581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[14, 4, 739, 743, 63, 41],⟨areaIndex (0,2,7),true,(6467/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,3, false⟩,[15, 5, 740, 744, 730, 80, 100],⟨areaIndex (0,3,7),false,(510469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,9, false⟩,[16, 6, 741, 745, 730, 51, 54],⟨areaIndex (0,7,9),false,(31873/100000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (0,7,9),false,(31873/100000)⟩, ⟨areaIndex (0,3,7),false,(510469/1000000)⟩, ⟨areaIndex (0,2,7),true,(6467/40000)⟩,
   ⟨areaIndex (3,5,8),false,(241581/1000000)⟩, ⟨areaIndex (2,5,7),true,(58527/500000)⟩, ⟨areaIndex (1,5,7),true,(88143/200000)⟩,
   ⟨areaIndex (5,7,8),true,(268149/1000000)⟩, ⟨areaIndex (4,7,8),true,(59617/250000)⟩, ⟨areaIndex (4,5,7),true,(12681/100000)⟩,
   ⟨areaIndex (3,7,8),true,(55859/500000)⟩, ⟨areaIndex (3,4,7),true,(62859/125000)⟩, ⟨areaIndex (0,7,8),true,(71987/250000)⟩] ++ state58

theorem steps59_checked : replay facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,1,3, false⟩,[17, 7, 742, 746, 730, 757, 755],⟨areaIndex (1,3,7),false,(139441/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[18, 8, 743, 747, 38, 19],⟨areaIndex (2,3,7),true,(44171/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,4, true⟩,[19, 9, 744, 748, 725, 33],⟨areaIndex (3,4,7),false,(574241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[20, 10, 745, 749, 687, 743, 6],⟨areaIndex (3,5,7),false,(74021/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[21, 11, 746, 750, 752, 55, 17],⟨areaIndex (3,7,9),true,(141749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[21, 11, 747, 9, 33, 45],⟨areaIndex (1,2,7),true,(22913/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,4, false⟩,[22, 12, 748, 10, 735, 760, 25],⟨areaIndex (1,4,7),false,(589393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[23, 13, 749, 11, 88, 24],⟨areaIndex (2,4,7),false,(37161/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[4, 14, 17, 22, 735, 762, 1],⟨areaIndex (1,4,8),false,(617141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 15, 18, 23, 44, 7],⟨areaIndex (2,3,8),true,(38867/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[6, 16, 19, 24, 733, 91, 2],⟨areaIndex (2,4,8),false,(119429/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,5, true⟩,[7, 17, 20, 25, 7],⟨areaIndex (3,5,8),false,(212301/1000000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(212301/1000000)⟩, ⟨areaIndex (2,4,8),false,(119429/250000)⟩, ⟨areaIndex (2,3,8),true,(38867/200000)⟩,
   ⟨areaIndex (1,4,8),false,(617141/1000000)⟩, ⟨areaIndex (2,4,7),false,(37161/250000)⟩, ⟨areaIndex (1,4,7),false,(589393/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(22913/125000)⟩, ⟨areaIndex (3,7,9),true,(141749/1000000)⟩, ⟨areaIndex (3,5,7),false,(74021/125000)⟩,
   ⟨areaIndex (3,4,7),false,(574241/1000000)⟩, ⟨areaIndex (2,3,7),true,(44171/250000)⟩, ⟨areaIndex (1,3,7),false,(139441/500000)⟩] ++ state59

theorem steps60_checked : replay facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,3,9, true⟩,[8, 18, 21, 26, 41, 7],⟨areaIndex (3,8,9),true,(53111/500000)⟩⟩, .regular ⟨.polynomial 76,[15, 25, 11],⟨areaIndex (0,2,3),true,(830831/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[746, 26, 12],⟨areaIndex (0,2,7),false,(52467/250000)⟩⟩, .regular ⟨.polynomial 76,[747, 17, 27],⟨areaIndex (2,3,7),false,(224877/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[18, 27, 758],⟨areaIndex (0,2,8),true,(542623/1000000)⟩⟩, .regular ⟨.polynomial 78,[781, 28, 26],⟨areaIndex (0,3,7),true,(246333/500000)⟩⟩,
   .regular ⟨.polynomial 78,[19, 782, 27],⟨areaIndex (0,7,8),false,(305751/1000000)⟩⟩, .regular ⟨.polynomial 116,[783, 74, 6],⟨areaIndex (0,3,9),true,(401213/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[14, 84, 18],⟨areaIndex (1,2,3),true,(573449/1000000)⟩⟩, .regular ⟨.polynomial 42,[19, 767, 31],⟨areaIndex (2,3,4),true,(193139/250000)⟩⟩,
   .regular ⟨.polynomial 43,[768, 764, 29],⟨areaIndex (2,4,8),true,(106117/250000)⟩⟩, .regular ⟨.polynomial 43,[12, 769, 765],⟨areaIndex (4,7,8),false,(72929/250000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (4,7,8),false,(72929/250000)⟩, ⟨areaIndex (2,4,8),true,(106117/250000)⟩, ⟨areaIndex (2,3,4),true,(193139/250000)⟩,
   ⟨areaIndex (1,2,3),true,(573449/1000000)⟩, ⟨areaIndex (0,3,9),true,(401213/1000000)⟩, ⟨areaIndex (0,7,8),false,(305751/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(246333/500000)⟩, ⟨areaIndex (0,2,8),true,(542623/1000000)⟩, ⟨areaIndex (2,3,7),false,(224877/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(52467/250000)⟩, ⟨areaIndex (0,2,3),true,(830831/1000000)⟩, ⟨areaIndex (3,8,9),true,(53111/500000)⟩] ++ state60

theorem steps61_checked : replay facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step :=
  [.regular ⟨.polynomial 44,[28, 766, 30],⟨areaIndex (2,5,8),true,(478203/1000000)⟩⟩, .regular ⟨.polynomial 117,[39, 34, 31],⟨areaIndex (3,5,7),true,(106899/200000)⟩⟩,
   .regular ⟨.polynomial 118,[69, 7, 790, 75, 8],⟨areaIndex (0,8,9),false,(310661/1000000)⟩⟩, .regular ⟨.polynomial 119,[75, 91, 74, 21, 757],⟨areaIndex (0,1,7),true,(91749/500000)⟩⟩,
   .regular ⟨.polynomial 80,[13, 17, 11, 774, 770],⟨areaIndex (0,2,4),false,(535413/1000000)⟩⟩, .regular ⟨.polynomial 46,[8, 110, 57, 7, 713],⟨areaIndex (1,2,4),true,(141527/250000)⟩⟩,
   .regular ⟨.polynomial 7,[8, 772, 20, 776, 19],⟨areaIndex (2,3,7),true,(18823/100000)⟩⟩, .regular ⟨.polynomial 120,[112, 773, 777, 6, 20],⟨areaIndex (2,5,7),true,(122393/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[18, 772, 111, 10, 716],⟨areaIndex (0,3,4),true,(186471/500000)⟩⟩, .regular ⟨.polynomial 121,[0, 2, 15, 11, 765],⟨areaIndex (3,4,7),true,(256427/500000)⟩⟩,
   .regular ⟨.polynomial 74,[1, 43, 798, 0, 35],⟨areaIndex (3,4,8),true,(87527/500000)⟩⟩, .regular ⟨.polynomial 75,[36, 23, 799, 9, 44],⟨areaIndex (0,3,5),false,(262559/500000)⟩⟩]

def state62 : List Endpoint :=
  [⟨areaIndex (0,3,5),false,(262559/500000)⟩, ⟨areaIndex (3,4,8),true,(87527/500000)⟩, ⟨areaIndex (3,4,7),true,(256427/500000)⟩,
   ⟨areaIndex (0,3,4),true,(186471/500000)⟩, ⟨areaIndex (2,5,7),true,(122393/1000000)⟩, ⟨areaIndex (2,3,7),true,(18823/100000)⟩,
   ⟨areaIndex (1,2,4),true,(141527/250000)⟩, ⟨areaIndex (0,2,4),false,(535413/1000000)⟩, ⟨areaIndex (0,1,7),true,(91749/500000)⟩,
   ⟨areaIndex (0,8,9),false,(310661/1000000)⟩, ⟨areaIndex (3,5,7),true,(106899/200000)⟩, ⟨areaIndex (2,5,8),true,(478203/1000000)⟩] ++ state61

theorem steps62_checked : replay facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step :=
  [.regular ⟨.polynomial 122,[89, 14, 3, 6, 763],⟨areaIndex (0,2,4),true,(177173/500000)⟩⟩, .regular ⟨.polynomial 123,[90, 118, 799, 7, 8],⟨areaIndex (1,4,5),true,(27053/200000)⟩⟩,
   .regular ⟨.polynomial 49,[1, 778, 800, 16, 65],⟨areaIndex (0,3,4),true,(415923/1000000)⟩⟩, .regular ⟨.polynomial 50,[766, 66, 9, 779, 17],⟨areaIndex (1,4,5),false,(219613/1000000)⟩⟩,
   .regular ⟨.polynomial 124,[10, 6, 797, 786, 763],⟨areaIndex (1,4,7),true,(41971/100000)⟩⟩, .regular ⟨.polynomial 11,[11, 6, 798, 18, 764],⟨areaIndex (1,4,8),true,(29503/62500)⟩⟩,
   .regular ⟨.polynomial 94,[12, 66, 4, 19, 33],⟨areaIndex (2,4,5),true,(45981/250000)⟩⟩, .regular ⟨.polynomial 125,[767, 19, 2, 778, 1],⟨areaIndex (4,7,9),false,(231271/500000)⟩⟩,
   .regular ⟨.polynomial 126,[814, 1, 806, 72, 4],⟨areaIndex (0,2,5),true,(312029/1000000)⟩⟩, .regular ⟨.polynomial 127,[815, 53, 807, 50, 5],⟨areaIndex (0,5,7),true,(240331/1000000)⟩⟩,
   .regular ⟨.polynomial 128,[1, 70, 808, 21, 73],⟨areaIndex (0,5,8),true,(74799/250000)⟩⟩, .regular ⟨.polynomial 129,[809, 21, 1, 787, 11],⟨areaIndex (4,5,7),true,(17153/125000)⟩⟩]

def state63 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(17153/125000)⟩, ⟨areaIndex (0,5,8),true,(74799/250000)⟩, ⟨areaIndex (0,5,7),true,(240331/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(312029/1000000)⟩, ⟨areaIndex (4,7,9),false,(231271/500000)⟩, ⟨areaIndex (2,4,5),true,(45981/250000)⟩,
   ⟨areaIndex (1,4,8),true,(29503/62500)⟩, ⟨areaIndex (1,4,7),true,(41971/100000)⟩, ⟨areaIndex (1,4,5),false,(219613/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(415923/1000000)⟩, ⟨areaIndex (1,4,5),true,(27053/200000)⟩, ⟨areaIndex (0,2,4),true,(177173/500000)⟩] ++ state62

theorem steps63_checked : replay facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step :=
  [.regular ⟨.polynomial 130,[20, 43, 30, 800, 47],⟨areaIndex (0,7,9),true,(257559/1000000)⟩⟩, .regular ⟨.polynomial 130,[21, 44, 31, 801, 49],⟨areaIndex (1,3,7),true,(112679/500000)⟩⟩,
   .regular ⟨.polynomial 131,[32, 18, 4, 19, 46],⟨areaIndex (0,2,7),true,(8911/50000)⟩⟩, .regular ⟨.polynomial 131,[36, 47, 5, 20, 33],⟨areaIndex (2,5,7),false,(160433/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[1, 61, 34, 794, 36],⟨areaIndex (0,7,8),true,(58457/200000)⟩⟩, .regular ⟨.polynomial 82,[2, 62, 35, 795, 34],⟨areaIndex (2,3,7),true,(214973/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[35, 38, 36, 796, 63],⟨areaIndex (0,2,7),false,(8213/40000)⟩⟩, .regular ⟨.polynomial 82,[36, 39, 37, 797, 4],⟨areaIndex (3,7,8),false,(128709/1000000)⟩⟩,
   .regular ⟨.polynomial 132,[5, 8, 10, 802, 4],⟨areaIndex (0,4,7),true,(291753/1000000)⟩⟩, .regular ⟨.polynomial 133,[0, 799, 4, 803, 2],⟨areaIndex (4,7,8),true,(132267/500000)⟩⟩,
   .regular ⟨.polynomial 133,[3, 34, 5, 804, 800],⟨areaIndex (0,4,7),false,(70353/200000)⟩⟩, .regular ⟨.polynomial 134,[13, 801, 6, 27, 4],⟨areaIndex (5,7,8),true,(70771/250000)⟩⟩]

def state64 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(70771/250000)⟩, ⟨areaIndex (0,4,7),false,(70353/200000)⟩, ⟨areaIndex (4,7,8),true,(132267/500000)⟩,
   ⟨areaIndex (0,4,7),true,(291753/1000000)⟩, ⟨areaIndex (3,7,8),false,(128709/1000000)⟩, ⟨areaIndex (0,2,7),false,(8213/40000)⟩,
   ⟨areaIndex (2,3,7),true,(214973/1000000)⟩, ⟨areaIndex (0,7,8),true,(58457/200000)⟩, ⟨areaIndex (2,5,7),false,(160433/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(8911/50000)⟩, ⟨areaIndex (1,3,7),true,(112679/500000)⟩, ⟨areaIndex (0,7,9),true,(257559/1000000)⟩] ++ state63

theorem steps64_checked : replay facts clauses state63 steps64 = some state64 := by decide +kernel

def steps65 : List Step :=
  [.regular ⟨.polynomial 135,[42, 12, 14, 26, 56],⟨areaIndex (0,4,7),true,(322307/1000000)⟩⟩, .regular ⟨.polynomial 136,[43, 3, 0, 70, 42],⟨areaIndex (3,4,7),true,(544019/1000000)⟩⟩,
   .regular ⟨.polynomial 136,[43, 59, 1, 71, 44],⟨areaIndex (4,7,8),false,(28329/100000)⟩⟩, .regular ⟨.polynomial 137,[45, 3, 17, 72, 44],⟨areaIndex (3,5,7),true,(135989/250000)⟩⟩,
   .regular ⟨.polynomial 137,[45, 60, 18, 73, 46],⟨areaIndex (5,7,8),false,(62601/200000)⟩⟩, .regular ⟨.polynomial 138,[19, 7, 12, 17, 6],⟨areaIndex (5,7,8),true,(147377/500000)⟩⟩,
   .regular ⟨.polynomial 139,[16, 18, 71, 4, 62],⟨areaIndex (1,4,7),true,(457103/1000000)⟩⟩, .regular ⟨.polynomial 85,[0, 62, 819, 5, 23],⟨areaIndex (1,3,7),true,(31183/125000)⟩⟩,
   .regular ⟨.polynomial 85,[67, 24, 820, 6, 1],⟨areaIndex (3,7,9),false,(171517/1000000)⟩⟩, .regular ⟨.polynomial 140,[1, 3, 74, 78, 65],⟨areaIndex (1,7,8),true,(51829/250000)⟩⟩,
   .regular ⟨.polynomial 96,[75, 65, 822, 6, 69],⟨areaIndex (5,7,9),true,(2027/5000)⟩⟩, .regular ⟨.polynomial 97,[17, 23, 817, 7, 68],⟨areaIndex (2,5,7),true,(69733/500000)⟩⟩]

def state65 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(69733/500000)⟩, ⟨areaIndex (5,7,9),true,(2027/5000)⟩, ⟨areaIndex (1,7,8),true,(51829/250000)⟩,
   ⟨areaIndex (3,7,9),false,(171517/1000000)⟩, ⟨areaIndex (1,3,7),true,(31183/125000)⟩, ⟨areaIndex (1,4,7),true,(457103/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(147377/500000)⟩, ⟨areaIndex (5,7,8),false,(62601/200000)⟩, ⟨areaIndex (3,5,7),true,(135989/250000)⟩,
   ⟨areaIndex (4,7,8),false,(28329/100000)⟩, ⟨areaIndex (3,4,7),true,(544019/1000000)⟩, ⟨areaIndex (0,4,7),true,(322307/1000000)⟩] ++ state64

theorem steps65_checked : replay facts clauses state64 steps65 = some state65 := by decide +kernel

def steps66 : List Step :=
  [.regular ⟨.polynomial 81,[818, 81, 814, 10, 9],⟨areaIndex (2,3,7),true,(53817/250000)⟩⟩, .regular ⟨.polynomial 81,[819, 82, 815, 11, 57],⟨areaIndex (4,7,8),true,(135593/500000)⟩⟩,
   .regular ⟨.polynomial 141,[58, 9, 2, 83, 816],⟨areaIndex (3,5,7),false,(589321/1000000)⟩⟩, .regular ⟨.polynomial 142,[2, 4, 3, 70, 0],⟨areaIndex (2,7,9),true,(18163/100000)⟩⟩,
   .regular ⟨.polynomial 143,[818, 71, 0, 85, 60],⟨areaIndex (7,8,9),true,(74427/500000)⟩⟩, .regular ⟨.polynomial 144,[823, 11, 819, 29, 14],⟨areaIndex (2,5,7),true,(35453/250000)⟩⟩,
   .regular ⟨.polynomial 98,[0, 1, 820, 7, 13],⟨areaIndex (2,7,9),true,(187893/1000000)⟩⟩, .regular ⟨.polynomial 145,[31, 2, 5, 8, 14],⟨areaIndex (4,7,9),true,(83299/200000)⟩⟩,
   .regular ⟨.polynomial 146,[844, 10, 27, 835, 24],⟨areaIndex (0,1,8),true,(360991/1000000)⟩⟩, .regular ⟨.polynomial 147,[0, 15, 34, 11, 62],⟨areaIndex (1,5,8),true,(275439/500000)⟩⟩,
   .regular ⟨.polynomial 148,[846, 16, 35, 91, 63],⟨areaIndex (3,5,8),true,(198977/1000000)⟩⟩, .regular ⟨.polynomial 149,[36, 9, 30, 107, 18],⟨areaIndex (0,4,8),true,(70349/200000)⟩⟩]

def state66 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(70349/200000)⟩, ⟨areaIndex (3,5,8),true,(198977/1000000)⟩, ⟨areaIndex (1,5,8),true,(275439/500000)⟩,
   ⟨areaIndex (0,1,8),true,(360991/1000000)⟩, ⟨areaIndex (4,7,9),true,(83299/200000)⟩, ⟨areaIndex (2,7,9),true,(187893/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(35453/250000)⟩, ⟨areaIndex (7,8,9),true,(74427/500000)⟩, ⟨areaIndex (2,7,9),true,(18163/100000)⟩,
   ⟨areaIndex (3,5,7),false,(589321/1000000)⟩, ⟨areaIndex (4,7,8),true,(135593/500000)⟩, ⟨areaIndex (2,3,7),true,(53817/250000)⟩] ++ state65

theorem steps66_checked : replay facts clauses state65 steps66 = some state66 := by decide +kernel

def steps67 : List Step :=
  [.regular ⟨.polynomial 150,[0, 7, 31, 819, 21],⟨areaIndex (0,8,9),true,(35097/125000)⟩⟩, .regular ⟨.polynomial 150,[58, 22, 32, 820, 1],⟨areaIndex (7,8,9),false,(172923/1000000)⟩⟩,
   .regular ⟨.polynomial 151,[4, 12, 16, 110, 21],⟨areaIndex (1,4,8),true,(67863/125000)⟩⟩, .regular ⟨.polynomial 152,[0, 10, 17, 822, 24],⟨areaIndex (1,8,9),true,(176663/500000)⟩⟩,
   .regular ⟨.polynomial 153,[5, 14, 97, 112, 23],⟨areaIndex (3,4,8),true,(207757/1000000)⟩⟩, .regular ⟨.polynomial 154,[0, 12, 98, 824, 26],⟨areaIndex (3,8,9),true,(1823/12500)⟩⟩,
   .regular ⟨.polynomial 155,[70, 11, 41, 838, 21],⟨areaIndex (0,2,9),true,(579173/1000000)⟩⟩, .regular ⟨.polynomial 155,[71, 12, 42, 839, 822],⟨areaIndex (3,7,9),true,(71569/500000)⟩⟩,
   .regular ⟨.polynomial 155,[823, 23, 43, 840, 13],⟨areaIndex (0,3,9),false,(31627/62500)⟩⟩, .regular ⟨.polynomial 156,[2, 3, 8, 841, 0],⟨areaIndex (2,8,9),true,(218521/1000000)⟩⟩,
   .regular ⟨.polynomial 157,[45, 4, 9, 2, 8],⟨areaIndex (0,3,9),true,(224817/500000)⟩⟩, .regular ⟨.polynomial 158,[847, 1, 7, 16, 9],⟨areaIndex (1,2,9),true,(125359/250000)⟩⟩]

def state67 : List Endpoint :=
  [⟨areaIndex (1,2,9),true,(125359/250000)⟩, ⟨areaIndex (0,3,9),true,(224817/500000)⟩, ⟨areaIndex (2,8,9),true,(218521/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(31627/62500)⟩, ⟨areaIndex (3,7,9),true,(71569/500000)⟩, ⟨areaIndex (0,2,9),true,(579173/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(1823/12500)⟩, ⟨areaIndex (3,4,8),true,(207757/1000000)⟩, ⟨areaIndex (1,8,9),true,(176663/500000)⟩,
   ⟨areaIndex (1,4,8),true,(67863/125000)⟩, ⟨areaIndex (7,8,9),false,(172923/1000000)⟩, ⟨areaIndex (0,8,9),true,(35097/125000)⟩] ++ state66

theorem steps67_checked : replay facts clauses state66 steps67 = some state67 := by decide +kernel

def steps68 : List Step :=
  [.regular ⟨.polynomial 158,[848, 2, 8, 17, 824],⟨areaIndex (7,8,9),true,(1603/10000)⟩⟩, .regular ⟨.polynomial 159,[845, 0, 18, 7, 28],⟨areaIndex (2,8,9),true,(123341/500000)⟩⟩,
   .regular ⟨.polynomial 160,[19, 833, 0, 18, 12],⟨areaIndex (2,4,9),true,(347599/500000)⟩⟩, .regular ⟨.polynomial 100,[823, 831, 0, 146, 3, 60, 4],⟨areaIndex (1,2,4),false,(226367/500000)⟩⟩]

def state68 : List Endpoint :=
  [⟨areaIndex (1,2,4),false,(226367/500000)⟩, ⟨areaIndex (2,4,9),true,(347599/500000)⟩, ⟨areaIndex (2,8,9),true,(123341/500000)⟩,
   ⟨areaIndex (7,8,9),true,(1603/10000)⟩] ++ state67

theorem steps68_checked : replay facts clauses state67 steps68 = some state68 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  have hb54 := replay_sound hs hx hr hb53 steps53_checked
  have hb55 := replay_sound hs hx hr hb54 steps54_checked
  have hb56 := replay_sound hs hx hr hb55 steps55_checked
  have hb57 := replay_sound hs hx hr hb56 steps56_checked
  have hb58 := replay_sound hs hx hr hb57 steps57_checked
  have hb59 := replay_sound hs hx hr hb58 steps58_checked
  have hb60 := replay_sound hs hx hr hb59 steps59_checked
  have hb61 := replay_sound hs hx hr hb60 steps60_checked
  have hb62 := replay_sound hs hx hr hb61 steps61_checked
  have hb63 := replay_sound hs hx hr hb62 steps62_checked
  have hb64 := replay_sound hs hx hr hb63 steps63_checked
  have hb65 := replay_sound hs hx hr hb64 steps64_checked
  have hb66 := replay_sound hs hx hr hb65 steps65_checked
  have hb67 := replay_sound hs hx hr hb66 steps66_checked
  have hb68 := replay_sound hs hx hr hb67 steps67_checked
  have hb69 := replay_sound hs hx hr hb68 steps68_checked
  exact false_of_endpoints (l := 70) (u := 0)
    (index := areaIndex (1,2,4)) (low := (141527/250000))
    (high := (226367/500000)) hb69
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmmpmpmStage0
