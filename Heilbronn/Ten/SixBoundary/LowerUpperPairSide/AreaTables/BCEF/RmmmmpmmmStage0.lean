module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmmmmpmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmmpmmmStage0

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
   Bracket.fact (1,7,9) false, Bracket.fact (4,8,9) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,2,7) true, Bracket.fact (4,7,9) true,
   Bracket.fact (5,7,9) true, Bracket.fact (2,4,8) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,3,4),false,(106161223/125000000)⟩, ⟨areaIndex (1,4,5),false,(144489/500000)⟩,
   ⟨areaIndex (1,3,5),false,(4911291567/5000000000)⟩, ⟨areaIndex (1,3,4),false,(441139/500000)⟩, ⟨areaIndex (1,2,4),false,(152771/200000)⟩,
   ⟨areaIndex (1,2,3),false,(138563297/200000000)⟩, ⟨areaIndex (0,2,3),false,(175804631673/200000000000)⟩, ⟨areaIndex (0,1,9),false,(340780088199/500000000000)⟩,
   ⟨areaIndex (0,1,4),false,(144489/500000)⟩, ⟨areaIndex (0,1,3),false,(73902460761/100000000000)⟩, ⟨areaIndex (0,1,2),false,(20494382421/40000000000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(150566603/1250000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(348561/500000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(58861/500000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(348561/500000)⟩, ⟨areaIndex (1,3,4),true,(355511/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(5733/31250)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(26097539239/100000000000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(5862728811/25000000000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(127425170769/1000000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(58861/500000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (106161223/125000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (175804631673/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (340780088199/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (20494382421/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (150566603/1250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (348561/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (58861/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (5733/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (26097539239/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 1 3 0 2 7 8

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 3 2 4 7 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 4 0 1 3 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 7 1 3 4 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,1,3,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,3,7,8)

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (1,2,3,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,3,4,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,4,7,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (3,4,7,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (3,4,8,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def terms18 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation21 : Relation := .fan (0,3,7) 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .fan (1,2,3) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (1,3,9) 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .fan (2,3,4) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (3,4,7) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 1 3 4 5 8 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 1 5 0 2 3 4

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 2 7 1 3 4 5

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 4 7 0 2 3 5

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (3,5,8,9)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (1,2,8) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (0,2,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (1,2,7,8)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (3,4,9) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 7 9 0 1 3 4

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (2,4,7,9)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (0,1,9) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 8 9 0 2 3 4

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (0,3,8,9)

def clause47 : Clause := [(relation47.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[46, 41, 31],⟨areaIndex (0,1,3),true,(12537/40000)⟩⟩, .regular ⟨.polynomial 1,[5, 32, 17],⟨areaIndex (1,4,8),false,(348139/500000)⟩⟩,
   .regular ⟨.polynomial 2,[51, 42, 49, 46, 11],⟨areaIndex (0,2,5),true,(527/5000)⟩⟩, .regular ⟨.polynomial 3,[48, 24, 47, 27, 4],⟨areaIndex (0,2,7),true,(50837/500000)⟩⟩,
   .regular ⟨.polynomial 4,[46, 35, 45, 38, 14],⟨areaIndex (3,4,8),true,(122317/1000000)⟩⟩, .regular ⟨.polynomial 5,[53, 22, 45, 39, 7],⟨areaIndex (0,3,4),true,(266709/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[53, 23, 46, 39, 8],⟨areaIndex (0,3,5),true,(6357/25000)⟩⟩, .regular ⟨.polynomial 7,[3, 38, 26, 6, 50, 39, 13],⟨areaIndex (0,7,8),true,(23293/250000)⟩⟩,
   .regular ⟨.polynomial 8,[29, 39, 27, 42, 28, 40, 14],⟨areaIndex (4,7,8),true,(145379/1000000)⟩⟩, .regular ⟨.polynomial 9,[8, 29, 40, 53, 50, 47, 10],⟨areaIndex (0,1,8),true,(148731/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[44, 29, 5, 47, 41, 31, 8],⟨areaIndex (2,3,7),true,(7733/62500)⟩⟩, .regular ⟨.polynomial 11,[1, 52, 42],⟨areaIndex (0,1,3),true,(334731/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(334731/1000000)⟩, ⟨areaIndex (2,3,7),true,(7733/62500)⟩, ⟨areaIndex (0,1,8),true,(148731/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(145379/1000000)⟩, ⟨areaIndex (0,7,8),true,(23293/250000)⟩, ⟨areaIndex (0,3,5),true,(6357/25000)⟩,
   ⟨areaIndex (0,3,4),true,(266709/1000000)⟩, ⟨areaIndex (3,4,8),true,(122317/1000000)⟩, ⟨areaIndex (0,2,7),true,(50837/500000)⟩,
   ⟨areaIndex (0,2,5),true,(527/5000)⟩, ⟨areaIndex (1,4,8),false,(348139/500000)⟩, ⟨areaIndex (0,1,3),true,(12537/40000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[53, 4, 27],⟨areaIndex (0,3,7),true,(69793/250000)⟩⟩, .regular ⟨.polynomial 13,[50, 45, 2],⟨areaIndex (1,2,3),true,(9679/31250)⟩⟩,
   .regular ⟨.polynomial 14,[15, 3, 35],⟨areaIndex (3,4,7),false,(316281/500000)⟩⟩, .regular ⟨.polynomial 15,[36, 34, 6],⟨areaIndex (2,4,8),true,(331379/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 31, 7],⟨areaIndex (3,4,7),true,(45087/125000)⟩⟩, .regular ⟨.polynomial 17,[12, 31, 29],⟨areaIndex (3,4,9),true,(308317/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[4],⟨areaIndex (1,2,5),true,(9679/31250)⟩⟩, .regular ⟨.polynomial 19,[36],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 20,[46],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,2, true⟩,[31, 52, 62, 11, 32, 27],⟨areaIndex (1,2,8),false,(582923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,1,4, false⟩,[32, 53, 63, 12, 70, 26],⟨areaIndex (1,4,8),false,(64541/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[33, 54, 64, 13, 68, 9],⟨areaIndex (2,3,8),true,(12631/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(12631/100000)⟩, ⟨areaIndex (1,4,8),false,(64541/100000)⟩, ⟨areaIndex (1,2,8),false,(582923/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(9679/31250)⟩,
   ⟨areaIndex (3,4,9),true,(308317/1000000)⟩, ⟨areaIndex (3,4,7),true,(45087/125000)⟩, ⟨areaIndex (2,4,8),true,(331379/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(316281/500000)⟩, ⟨areaIndex (1,2,3),true,(9679/31250)⟩, ⟨areaIndex (0,3,7),true,(69793/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[34, 55, 65, 14, 68, 62, 25],⟨areaIndex (2,4,8),false,(582941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[35, 56, 66, 15, 19, 59],⟨areaIndex (3,4,8),true,(123039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[36, 57, 67, 16, 19, 59],⟨areaIndex (3,5,8),true,(4789/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[37, 58, 68, 17, 67, 57, 44],⟨areaIndex (4,5,8),true,(96111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[34, 17, 60, 65, 76, 72, 22],⟨areaIndex (0,4,7),true,(76699/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[7, 48, 58, 66, 59, 51, 1],⟨areaIndex (4,5,7),true,(51721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[31, 13, 51, 19, 79, 18, 78],⟨areaIndex (0,1,7),true,(123071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[32, 5, 15, 7, 80, 19, 79],⟨areaIndex (0,1,8),true,(47749/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[33, 6, 16, 8, 29, 25, 72],⟨areaIndex (0,5,8),true,(6309/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[34, 7, 17, 9, 14, 66, 63],⟨areaIndex (1,5,8),true,(37161/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[9, 25, 53, 55, 60, 10],⟨areaIndex (2,3,7),true,(32717/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[10, 26, 54, 56, 58, 17, 49],⟨areaIndex (3,7,9),true,(2547/20000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(2547/20000)⟩, ⟨areaIndex (2,3,7),true,(32717/250000)⟩, ⟨areaIndex (1,5,8),true,(37161/100000)⟩,
   ⟨areaIndex (0,5,8),true,(6309/40000)⟩, ⟨areaIndex (0,1,8),true,(47749/250000)⟩, ⟨areaIndex (0,1,7),true,(123071/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(51721/500000)⟩, ⟨areaIndex (0,4,7),true,(76699/500000)⟩, ⟨areaIndex (4,5,8),true,(96111/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(4789/40000)⟩, ⟨areaIndex (3,4,8),true,(123039/1000000)⟩, ⟨areaIndex (2,4,8),false,(582941/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[21, 27, 51, 10, 62, 1],⟨areaIndex (2,3,8),true,(127487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[37, 49, 51, 11, 24, 8, 76],⟨areaIndex (0,7,8),true,(126041/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[6, 79, 69],⟨areaIndex (0,1,3),true,(94249/250000)⟩⟩, .regular ⟨.polynomial 21,[80, 1, 54],⟨areaIndex (0,3,7),true,(312041/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[77, 72, 5],⟨areaIndex (1,2,3),true,(79217/250000)⟩⟩, .regular ⟨.polynomial 23,[73, 69, 5],⟨areaIndex (1,3,9),true,(6267/20000)⟩⟩,
   .regular ⟨.polynomial 24,[43, 7, 63],⟨areaIndex (3,4,7),false,(312711/500000)⟩⟩, .regular ⟨.polynomial 25,[17, 58, 34],⟨areaIndex (3,4,7),true,(180709/500000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 66, 25, 70, 24],⟨areaIndex (1,2,4),true,(8721/31250)⟩⟩, .regular ⟨.polynomial 27,[71, 64, 8, 66, 20],⟨areaIndex (2,3,7),true,(8191/62500)⟩⟩,
   .regular ⟨.polynomial 28,[72, 61, 0, 20, 3],⟨areaIndex (2,3,8),true,(6449/50000)⟩⟩, .regular ⟨.polynomial 29,[91, 64, 87, 73, 26],⟨areaIndex (0,3,4),true,(282193/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(282193/1000000)⟩, ⟨areaIndex (2,3,8),true,(6449/50000)⟩, ⟨areaIndex (2,3,7),true,(8191/62500)⟩,
   ⟨areaIndex (1,2,4),true,(8721/31250)⟩, ⟨areaIndex (3,4,7),true,(180709/500000)⟩, ⟨areaIndex (3,4,7),false,(312711/500000)⟩,
   ⟨areaIndex (1,3,9),true,(6267/20000)⟩, ⟨areaIndex (1,2,3),true,(79217/250000)⟩, ⟨areaIndex (0,3,7),true,(312041/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(94249/250000)⟩, ⟨areaIndex (0,7,8),true,(126041/1000000)⟩, ⟨areaIndex (2,3,8),true,(127487/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[3, 65, 78, 74, 52],⟨areaIndex (2,4,5),true,(3813/31250)⟩⟩, .regular ⟨.polynomial 31,[96, 74, 42, 30, 52],⟨areaIndex (0,2,5),true,(146183/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 67, 90, 75, 29],⟨areaIndex (0,3,5),true,(128149/500000)⟩⟩, .regular ⟨.polynomial 8,[72, 82, 70, 85, 35, 83, 57],⟨areaIndex (4,7,8),true,(15241/100000)⟩⟩,
   .regular ⟨.polynomial 33,[24, 10, 64, 85, 65, 83, 56],⟨areaIndex (5,8,9),true,(5871/50000)⟩⟩, .regular ⟨.polynomial 34,[98, 83, 79, 100, 5, 34, 56],⟨areaIndex (0,2,4),true,(29733/125000)⟩⟩,
   .regular ⟨.polynomial 9,[15, 38, 85, 0, 95, 9, 55],⟨areaIndex (0,1,8),true,(203703/1000000)⟩⟩, .regular ⟨.polynomial 35,[72, 92, 85, 9, 88, 76, 59],⟨areaIndex (2,5,7),true,(25193/250000)⟩⟩,
   .regular ⟨.polynomial 10,[90, 75, 30, 93, 87, 77, 33],⟨areaIndex (2,3,7),true,(8349/62500)⟩⟩, .regular ⟨.polynomial 36,[102, 27, 6, 78, 7, 13, 37],⟨areaIndex (0,4,7),true,(163679/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[3, 99, 89],⟨areaIndex (0,1,3),true,(389703/1000000)⟩⟩, .regular ⟨.polynomial 13,[96, 91, 2],⟨areaIndex (1,2,3),true,(9987/31250)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(9987/31250)⟩, ⟨areaIndex (0,1,3),true,(389703/1000000)⟩, ⟨areaIndex (0,4,7),true,(163679/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(8349/62500)⟩, ⟨areaIndex (2,5,7),true,(25193/250000)⟩, ⟨areaIndex (0,1,8),true,(203703/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(29733/125000)⟩, ⟨areaIndex (5,8,9),true,(5871/50000)⟩, ⟨areaIndex (4,7,8),true,(15241/100000)⟩,
   ⟨areaIndex (0,3,5),true,(128149/500000)⟩, ⟨areaIndex (0,2,5),true,(146183/1000000)⟩, ⟨areaIndex (2,4,5),true,(3813/31250)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 14,[61, 3, 81],⟨areaIndex (3,4,7),false,(311353/500000)⟩⟩, .regular ⟨.polynomial 15,[82, 80, 9],⟨areaIndex (2,4,8),true,(33841/100000)⟩⟩,
   .regular ⟨.polynomial 16,[36, 77, 10],⟨areaIndex (3,4,7),true,(368449/1000000)⟩⟩, .regular ⟨.polynomial 37,[36, 77, 10],⟨areaIndex (3,5,9),true,(66029/200000)⟩⟩,
   .regular ⟨.polynomial 18,[4],⟨areaIndex (1,2,5),true,(9987/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[75, 96, 106, 10, 11, 20, 66],⟨areaIndex (2,4,8),false,(285243/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[76, 97, 107, 11, 16, 1, 46],⟨areaIndex (2,5,8),false,(620111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[77, 98, 108, 12, 19, 101],⟨areaIndex (3,4,8),true,(124987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[78, 99, 109, 13, 17, 101],⟨areaIndex (3,5,8),true,(119979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[77, 97, 108, 38, 36, 35, 16],⟨areaIndex (5,7,8),true,(39401/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[48, 89, 99, 107, 100, 21, 42],⟨areaIndex (4,5,7),true,(103691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[72, 8, 92, 14, 120, 12, 119],⟨areaIndex (0,1,7),true,(64689/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(64689/500000)⟩, ⟨areaIndex (4,5,7),true,(103691/1000000)⟩, ⟨areaIndex (5,7,8),true,(39401/250000)⟩,
   ⟨areaIndex (3,5,8),true,(119979/1000000)⟩, ⟨areaIndex (3,4,8),true,(124987/1000000)⟩, ⟨areaIndex (2,5,8),false,(620111/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(285243/500000)⟩, ⟨areaIndex (1,2,5),true,(9987/31250)⟩, ⟨areaIndex (3,5,9),true,(66029/200000)⟩,
   ⟨areaIndex (3,4,7),true,(368449/1000000)⟩, ⟨areaIndex (2,4,8),true,(33841/100000)⟩, ⟨areaIndex (3,4,7),false,(311353/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[73, 4, 10, 25, 121, 13, 120],⟨areaIndex (0,1,8),true,(214979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[74, 5, 11, 26, 23, 22, 113],⟨areaIndex (0,5,8),true,(82947/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[75, 6, 12, 27, 9, 107, 104],⟨areaIndex (1,5,8),true,(189149/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[9, 23, 94, 96, 101, 28],⟨areaIndex (2,3,7),true,(134161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[9, 6, 95, 20, 11, 112],⟨areaIndex (1,2,7),true,(23317/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[10, 7, 96, 21, 100, 13, 91],⟨areaIndex (3,7,9),true,(25713/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[17, 26, 93, 10, 104, 2],⟨areaIndex (2,3,8),true,(5223/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[79, 91, 93, 11, 39, 21, 118],⟨areaIndex (0,7,8),true,(8239/62500)⟩⟩,
   .regular ⟨.polynomial 0,[7, 121, 111],⟨areaIndex (0,1,3),true,(400979/1000000)⟩⟩, .regular ⟨.polynomial 21,[122, 1, 96],⟨areaIndex (0,3,7),true,(4966/15625)⟩⟩,
   .regular ⟨.polynomial 22,[5, 114, 6],⟨areaIndex (1,2,3),true,(320429/1000000)⟩⟩, .regular ⟨.polynomial 38,[6, 112, 102],⟨areaIndex (1,2,8),true,(69817/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(69817/250000)⟩, ⟨areaIndex (1,2,3),true,(320429/1000000)⟩, ⟨areaIndex (0,3,7),true,(4966/15625)⟩,
   ⟨areaIndex (0,1,3),true,(400979/1000000)⟩, ⟨areaIndex (0,7,8),true,(8239/62500)⟩, ⟨areaIndex (2,3,8),true,(5223/40000)⟩,
   ⟨areaIndex (3,7,9),true,(25713/200000)⟩, ⟨areaIndex (1,2,7),true,(23317/250000)⟩, ⟨areaIndex (2,3,7),true,(134161/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(189149/500000)⟩, ⟨areaIndex (0,5,8),true,(82947/500000)⟩, ⟨areaIndex (0,1,8),true,(214979/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 23,[116, 112, 6],⟨areaIndex (1,3,9),true,(62913/200000)⟩⟩, .regular ⟨.polynomial 24,[86, 9, 106],⟨areaIndex (3,4,7),false,(622129/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[18, 101, 34],⟨areaIndex (3,4,7),true,(370397/1000000)⟩⟩, .regular ⟨.polynomial 3,[132, 108, 33, 11, 88],⟨areaIndex (0,2,7),true,(11357/100000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 39, 23, 114, 68],⟨areaIndex (1,2,4),true,(287639/1000000)⟩⟩, .regular ⟨.polynomial 39,[24, 108, 5, 33, 22],⟨areaIndex (1,2,7),true,(93311/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[116, 109, 11, 111, 24],⟨areaIndex (2,3,7),true,(134421/1000000)⟩⟩, .regular ⟨.polynomial 28,[117, 106, 0, 23, 5],⟨areaIndex (2,3,8),true,(130749/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[38, 109, 132, 118, 71],⟨areaIndex (0,3,4),true,(283213/1000000)⟩⟩, .regular ⟨.polynomial 30,[4, 110, 123, 119, 97],⟨areaIndex (2,4,5),true,(122919/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[141, 119, 43, 29, 97],⟨areaIndex (0,2,5),true,(149391/1000000)⟩⟩, .regular ⟨.polynomial 32,[0, 112, 135, 120, 74],⟨areaIndex (0,3,5),true,(257273/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(257273/1000000)⟩, ⟨areaIndex (0,2,5),true,(149391/1000000)⟩, ⟨areaIndex (2,4,5),true,(122919/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(283213/1000000)⟩, ⟨areaIndex (2,3,8),true,(130749/1000000)⟩, ⟨areaIndex (2,3,7),true,(134421/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(93311/1000000)⟩, ⟨areaIndex (1,2,4),true,(287639/1000000)⟩, ⟨areaIndex (0,2,7),true,(11357/100000)⟩,
   ⟨areaIndex (3,4,7),true,(370397/1000000)⟩, ⟨areaIndex (3,4,7),false,(622129/1000000)⟩, ⟨areaIndex (1,3,9),true,(62913/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 8,[117, 127, 115, 130, 34, 128, 102],⟨areaIndex (4,7,8),true,(153353/1000000)⟩⟩, .regular ⟨.polynomial 33,[69, 12, 109, 130, 110, 128, 101],⟨areaIndex (5,8,9),true,(117553/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[143, 128, 124, 145, 5, 33, 101],⟨areaIndex (0,2,4),true,(241027/1000000)⟩⟩, .regular ⟨.polynomial 9,[18, 37, 130, 0, 140, 10, 100],⟨areaIndex (0,1,8),true,(43533/200000)⟩⟩,
   .regular ⟨.polynomial 35,[117, 10, 130, 9, 133, 121, 104],⟨areaIndex (2,5,7),true,(50627/500000)⟩⟩, .regular ⟨.polynomial 36,[146, 30, 5, 122, 6, 14, 81],⟨areaIndex (0,4,7),true,(166727/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[2, 143, 133],⟨areaIndex (0,1,3),true,(80733/200000)⟩⟩, .regular ⟨.polynomial 40,[15, 23, 122],⟨areaIndex (0,2,8),true,(169197/500000)⟩⟩,
   .regular ⟨.polynomial 13,[14, 136, 13],⟨areaIndex (1,2,3),true,(80183/250000)⟩⟩, .regular ⟨.polynomial 41,[15, 134, 124],⟨areaIndex (1,2,8),true,(279311/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[107, 15, 127],⟨areaIndex (3,4,7),false,(621869/1000000)⟩⟩, .regular ⟨.polynomial 15,[128, 126, 10],⟨areaIndex (2,4,8),true,(339353/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(339353/1000000)⟩, ⟨areaIndex (3,4,7),false,(621869/1000000)⟩, ⟨areaIndex (1,2,8),true,(279311/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(80183/250000)⟩, ⟨areaIndex (0,2,8),true,(169197/500000)⟩, ⟨areaIndex (0,1,3),true,(80733/200000)⟩,
   ⟨areaIndex (0,4,7),true,(166727/1000000)⟩, ⟨areaIndex (2,5,7),true,(50627/500000)⟩, ⟨areaIndex (0,1,8),true,(43533/200000)⟩,
   ⟨areaIndex (0,2,4),true,(241027/1000000)⟩, ⟨areaIndex (5,8,9),true,(117553/1000000)⟩, ⟨areaIndex (4,7,8),true,(153353/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 16,[40, 123, 11],⟨areaIndex (3,4,7),true,(18567/50000)⟩⟩, .regular ⟨.polynomial 37,[40, 123, 11],⟨areaIndex (3,5,9),true,(82633/250000)⟩⟩,
   .regular ⟨.polynomial 18,[5],⟨areaIndex (1,2,5),true,(80183/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[121, 142, 152, 11, 12, 22, 112],⟨areaIndex (2,4,8),false,(56901/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[122, 143, 153, 12, 17, 1, 92],⟨areaIndex (2,5,8),false,(619563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[123, 144, 154, 13, 20, 147],⟨areaIndex (3,4,8),true,(31279/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[124, 145, 155, 14, 18, 147],⟨areaIndex (3,5,8),true,(60051/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[123, 143, 154, 43, 41, 40, 17],⟨areaIndex (5,7,8),true,(9983/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[123, 24, 157, 12, 156, 22, 133],⟨areaIndex (4,5,8),true,(19233/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[95, 136, 146, 27, 147, 23, 0],⟨areaIndex (4,5,7),true,(1623/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[119, 9, 139, 27, 167, 15, 166],⟨areaIndex (0,1,7),true,(130931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[120, 5, 11, 27, 168, 16, 167],⟨areaIndex (0,1,8),true,(220939/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(220939/1000000)⟩, ⟨areaIndex (0,1,7),true,(130931/1000000)⟩, ⟨areaIndex (4,5,7),true,(1623/15625)⟩,
   ⟨areaIndex (4,5,8),true,(19233/200000)⟩, ⟨areaIndex (5,7,8),true,(9983/62500)⟩, ⟨areaIndex (3,5,8),true,(60051/500000)⟩,
   ⟨areaIndex (3,4,8),true,(31279/250000)⟩, ⟨areaIndex (2,5,8),false,(619563/1000000)⟩, ⟨areaIndex (2,4,8),false,(56901/100000)⟩,
   ⟨areaIndex (1,2,5),true,(80183/250000)⟩, ⟨areaIndex (3,5,9),true,(82633/250000)⟩, ⟨areaIndex (3,4,7),true,(18567/50000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[121, 6, 12, 28, 25, 24, 160],⟨areaIndex (0,5,8),true,(83473/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[122, 7, 13, 29, 10, 154, 151],⟨areaIndex (1,5,8),true,(379141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[10, 25, 141, 143, 148, 30],⟨areaIndex (2,3,7),true,(67399/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[10, 7, 142, 22, 12, 17],⟨areaIndex (1,2,7),true,(9379/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[11, 8, 143, 23, 147, 14, 138],⟨areaIndex (3,7,9),true,(64327/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[18, 28, 140, 11, 151, 2],⟨areaIndex (2,3,8),true,(130907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[126, 138, 140, 12, 44, 24, 165],⟨areaIndex (0,7,8),true,(133007/1000000)⟩⟩, .regular ⟨.polynomial 0,[7, 168, 158],⟨areaIndex (0,1,3),true,(406939/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[169, 1, 143],⟨areaIndex (0,3,7),true,(319007/1000000)⟩⟩, .regular ⟨.polynomial 22,[5, 161, 6],⟨areaIndex (1,2,3),true,(80397/250000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 159, 149],⟨areaIndex (1,2,8),true,(27979/100000)⟩⟩, .regular ⟨.polynomial 23,[163, 159, 6],⟨areaIndex (1,3,9),true,(157327/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(157327/500000)⟩, ⟨areaIndex (1,2,8),true,(27979/100000)⟩, ⟨areaIndex (1,2,3),true,(80397/250000)⟩,
   ⟨areaIndex (0,3,7),true,(319007/1000000)⟩, ⟨areaIndex (0,1,3),true,(406939/1000000)⟩, ⟨areaIndex (0,7,8),true,(133007/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(130907/1000000)⟩, ⟨areaIndex (3,7,9),true,(64327/500000)⟩, ⟨areaIndex (1,2,7),true,(9379/100000)⟩,
   ⟨areaIndex (2,3,7),true,(67399/500000)⟩, ⟨areaIndex (1,5,8),true,(379141/1000000)⟩, ⟨areaIndex (0,5,8),true,(83473/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 24,[133, 9, 153],⟨areaIndex (3,4,7),false,(155373/250000)⟩⟩, .regular ⟨.polynomial 25,[19, 148, 36],⟨areaIndex (3,4,7),true,(371469/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[179, 155, 35, 11, 135],⟨areaIndex (0,2,7),true,(457/4000)⟩⟩, .regular ⟨.polynomial 26,[5, 41, 24, 161, 115],⟨areaIndex (1,2,4),true,(288993/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[25, 155, 5, 35, 23],⟨areaIndex (1,2,7),true,(93869/1000000)⟩⟩, .regular ⟨.polynomial 27,[163, 156, 11, 158, 25],⟨areaIndex (2,3,7),true,(16853/125000)⟩⟩,
   .regular ⟨.polynomial 28,[164, 153, 0, 24, 5],⟨areaIndex (2,3,8),true,(8187/62500)⟩⟩, .regular ⟨.polynomial 29,[40, 156, 179, 165, 118],⟨areaIndex (0,3,4),true,(142087/500000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 157, 170, 166, 144],⟨areaIndex (2,4,5),true,(61531/500000)⟩⟩, .regular ⟨.polynomial 31,[188, 166, 45, 30, 144],⟨areaIndex (0,2,5),true,(150009/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 159, 182, 167, 121],⟨areaIndex (0,3,5),true,(257461/1000000)⟩⟩, .regular ⟨.polynomial 8,[164, 174, 162, 177, 35, 175, 149],⟨areaIndex (4,7,8),true,(3837/25000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(3837/25000)⟩, ⟨areaIndex (0,3,5),true,(257461/1000000)⟩, ⟨areaIndex (0,2,5),true,(150009/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(61531/500000)⟩, ⟨areaIndex (0,3,4),true,(142087/500000)⟩, ⟨areaIndex (2,3,8),true,(8187/62500)⟩,
   ⟨areaIndex (2,3,7),true,(16853/125000)⟩, ⟨areaIndex (1,2,7),true,(93869/1000000)⟩, ⟨areaIndex (1,2,4),true,(288993/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(457/4000)⟩, ⟨areaIndex (3,4,7),true,(371469/1000000)⟩, ⟨areaIndex (3,4,7),false,(155373/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 33,[27, 12, 156, 177, 157, 175, 148],⟨areaIndex (5,8,9),true,(58791/500000)⟩⟩, .regular ⟨.polynomial 34,[190, 175, 171, 192, 5, 34, 148],⟨areaIndex (0,2,4),true,(30209/125000)⟩⟩,
   .regular ⟨.polynomial 35,[163, 9, 176, 8, 179, 167, 150],⟨areaIndex (2,5,7),true,(101367/1000000)⟩⟩, .regular ⟨.polynomial 36,[192, 29, 4, 168, 5, 13, 127],⟨areaIndex (0,4,7),true,(33463/200000)⟩⟩,
   .regular ⟨.polynomial 40,[13, 21, 167],⟨areaIndex (0,2,8),true,(340257/1000000)⟩⟩, .regular ⟨.polynomial 13,[12, 181, 11],⟨areaIndex (1,2,3),true,(321693/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[13, 179, 169],⟨areaIndex (1,2,8),true,(279869/1000000)⟩⟩, .regular ⟨.polynomial 14,[152, 13, 172],⟨areaIndex (3,4,7),false,(310733/500000)⟩⟩,
   .regular ⟨.polynomial 15,[173, 171, 8],⟨areaIndex (2,4,8),true,(8487/25000)⟩⟩, .regular ⟨.polynomial 16,[39, 168, 9],⟨areaIndex (3,4,7),true,(92899/250000)⟩⟩,
   .regular ⟨.polynomial 37,[39, 168, 9],⟨areaIndex (3,5,9),true,(82671/250000)⟩⟩, .regular ⟨.polynomial 18,[5],⟨areaIndex (1,2,5),true,(321693/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(321693/1000000)⟩, ⟨areaIndex (3,5,9),true,(82671/250000)⟩, ⟨areaIndex (3,4,7),true,(92899/250000)⟩,
   ⟨areaIndex (2,4,8),true,(8487/25000)⟩, ⟨areaIndex (3,4,7),false,(310733/500000)⟩, ⟨areaIndex (1,2,8),true,(279869/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(321693/1000000)⟩, ⟨areaIndex (0,2,8),true,(340257/1000000)⟩, ⟨areaIndex (0,4,7),true,(33463/200000)⟩,
   ⟨areaIndex (2,5,7),true,(101367/1000000)⟩, ⟨areaIndex (0,2,4),true,(30209/125000)⟩, ⟨areaIndex (5,8,9),true,(58791/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[166, 187, 197, 36, 10, 20, 157],⟨areaIndex (2,4,8),false,(568759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[167, 188, 198, 37, 15, 1, 137],⟨areaIndex (2,5,8),false,(154841/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[168, 189, 199, 38, 18, 192],⟨areaIndex (3,4,8),true,(125237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[169, 190, 200, 39, 16, 192],⟨areaIndex (3,5,8),true,(60063/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[168, 188, 199, 41, 39, 38, 15],⟨areaIndex (5,7,8),true,(160007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[168, 23, 32, 26, 201, 20, 178],⟨areaIndex (4,5,7),true,(103909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[169, 23, 203, 13, 202, 21, 179],⟨areaIndex (4,5,8),true,(4809/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[164, 9, 184, 25, 212, 35, 211],⟨areaIndex (0,1,7),true,(131301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[165, 5, 11, 25, 213, 36, 212],⟨areaIndex (0,1,8),true,(222301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[166, 6, 12, 26, 23, 22, 205],⟨areaIndex (0,5,8),true,(33429/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[167, 7, 13, 27, 10, 199, 196],⟨areaIndex (1,5,8),true,(189699/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[10, 23, 186, 188, 193, 28],⟨areaIndex (2,3,7),true,(134897/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(134897/1000000)⟩, ⟨areaIndex (1,5,8),true,(189699/500000)⟩, ⟨areaIndex (0,5,8),true,(33429/200000)⟩,
   ⟨areaIndex (0,1,8),true,(222301/1000000)⟩, ⟨areaIndex (0,1,7),true,(131301/1000000)⟩, ⟨areaIndex (4,5,8),true,(4809/50000)⟩,
   ⟨areaIndex (4,5,7),true,(103909/1000000)⟩, ⟨areaIndex (5,7,8),true,(160007/1000000)⟩, ⟨areaIndex (3,5,8),true,(60063/500000)⟩,
   ⟨areaIndex (3,4,8),true,(125237/1000000)⟩, ⟨areaIndex (2,5,8),false,(154841/250000)⟩, ⟨areaIndex (2,4,8),false,(568759/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[10, 7, 187, 21, 12, 17],⟨areaIndex (1,2,7),true,(94107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[11, 8, 188, 22, 192, 14, 183],⟨areaIndex (3,7,9),true,(128689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[18, 26, 185, 11, 196, 2],⟨areaIndex (2,3,8),true,(65519/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[171, 183, 185, 12, 42, 23, 210],⟨areaIndex (0,7,8),true,(33311/250000)⟩⟩,
   .regular ⟨.polynomial 0,[7, 213, 203],⟨areaIndex (0,1,3),true,(408301/1000000)⟩⟩, .regular ⟨.polynomial 21,[214, 1, 188],⟨areaIndex (0,3,7),true,(79811/250000)⟩⟩,
   .regular ⟨.polynomial 22,[5, 206, 6],⟨areaIndex (1,2,3),true,(80501/250000)⟩⟩, .regular ⟨.polynomial 38,[6, 204, 194],⟨areaIndex (1,2,8),true,(280107/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[208, 204, 6],⟨areaIndex (1,3,9),true,(314689/1000000)⟩⟩, .regular ⟨.polynomial 24,[178, 9, 198],⟨areaIndex (3,4,7),false,(621393/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[19, 193, 34],⟨areaIndex (3,4,7),true,(371717/1000000)⟩⟩, .regular ⟨.polynomial 3,[224, 200, 33, 11, 180],⟨areaIndex (0,2,7),true,(114381/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(114381/1000000)⟩, ⟨areaIndex (3,4,7),true,(371717/1000000)⟩, ⟨areaIndex (3,4,7),false,(621393/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(314689/1000000)⟩, ⟨areaIndex (1,2,8),true,(280107/1000000)⟩, ⟨areaIndex (1,2,3),true,(80501/250000)⟩,
   ⟨areaIndex (0,3,7),true,(79811/250000)⟩, ⟨areaIndex (0,1,3),true,(408301/1000000)⟩, ⟨areaIndex (0,7,8),true,(33311/250000)⟩,
   ⟨areaIndex (2,3,8),true,(65519/500000)⟩, ⟨areaIndex (3,7,9),true,(128689/1000000)⟩, ⟨areaIndex (1,2,7),true,(94107/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 26,[5, 39, 24, 206, 160],⟨areaIndex (1,2,4),true,(72459/250000)⟩⟩, .regular ⟨.polynomial 39,[25, 200, 5, 34, 23],⟨areaIndex (1,2,7),true,(47073/500000)⟩⟩,
   .regular ⟨.polynomial 27,[208, 201, 11, 203, 25],⟨areaIndex (2,3,7),true,(26981/200000)⟩⟩, .regular ⟨.polynomial 28,[209, 198, 0, 24, 5],⟨areaIndex (2,3,8),true,(26211/200000)⟩⟩,
   .regular ⟨.polynomial 29,[38, 201, 224, 210, 163],⟨areaIndex (0,3,4),true,(28437/100000)⟩⟩, .regular ⟨.polynomial 30,[4, 202, 215, 211, 189],⟨areaIndex (2,4,5),true,(123151/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[233, 211, 43, 30, 189],⟨areaIndex (0,2,5),true,(75161/500000)⟩⟩, .regular ⟨.polynomial 32,[0, 204, 227, 212, 166],⟨areaIndex (0,3,5),true,(64389/250000)⟩⟩,
   .regular ⟨.polynomial 8,[209, 219, 207, 222, 35, 220, 194],⟨areaIndex (4,7,8),true,(153497/1000000)⟩⟩, .regular ⟨.polynomial 33,[26, 12, 201, 222, 202, 220, 193],⟨areaIndex (5,8,9),true,(117591/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[235, 220, 216, 237, 5, 34, 193],⟨areaIndex (0,2,4),true,(121007/500000)⟩⟩, .regular ⟨.polynomial 35,[208, 9, 221, 8, 224, 212, 195],⟨areaIndex (2,5,7),true,(101407/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(101407/1000000)⟩, ⟨areaIndex (0,2,4),true,(121007/500000)⟩, ⟨areaIndex (5,8,9),true,(117591/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(153497/1000000)⟩, ⟨areaIndex (0,3,5),true,(64389/250000)⟩, ⟨areaIndex (0,2,5),true,(75161/500000)⟩,
   ⟨areaIndex (2,4,5),true,(123151/1000000)⟩, ⟨areaIndex (0,3,4),true,(28437/100000)⟩, ⟨areaIndex (2,3,8),true,(26211/200000)⟩,
   ⟨areaIndex (2,3,7),true,(26981/200000)⟩, ⟨areaIndex (1,2,7),true,(47073/500000)⟩, ⟨areaIndex (1,2,4),true,(72459/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 36,[237, 30, 4, 213, 5, 13, 172],⟨areaIndex (0,4,7),true,(83761/500000)⟩⟩, .regular ⟨.polynomial 40,[13, 21, 212],⟨areaIndex (0,2,8),true,(109/320)⟩⟩,
   .regular ⟨.polynomial 13,[12, 226, 11],⟨areaIndex (1,2,3),true,(322051/1000000)⟩⟩, .regular ⟨.polynomial 41,[13, 224, 214],⟨areaIndex (1,2,8),true,(140073/500000)⟩⟩,
   .regular ⟨.polynomial 14,[197, 13, 217],⟨areaIndex (3,4,7),false,(124277/200000)⟩⟩, .regular ⟨.polynomial 15,[218, 216, 8],⟨areaIndex (2,4,8),true,(339497/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[39, 213, 9],⟨areaIndex (3,4,7),true,(185867/500000)⟩⟩, .regular ⟨.polynomial 37,[39, 213, 9],⟨areaIndex (3,5,9),true,(330717/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[5],⟨areaIndex (1,2,5),true,(322051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[211, 232, 242, 36, 10, 20, 202],⟨areaIndex (2,4,8),false,(56861/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[212, 233, 243, 37, 15, 1, 182],⟨areaIndex (2,5,8),false,(7741/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[213, 234, 244, 38, 18, 237],⟨areaIndex (3,4,8),true,(125261/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(125261/1000000)⟩, ⟨areaIndex (2,5,8),false,(7741/12500)⟩, ⟨areaIndex (2,4,8),false,(56861/100000)⟩,
   ⟨areaIndex (1,2,5),true,(322051/1000000)⟩, ⟨areaIndex (3,5,9),true,(330717/1000000)⟩, ⟨areaIndex (3,4,7),true,(185867/500000)⟩,
   ⟨areaIndex (2,4,8),true,(339497/1000000)⟩, ⟨areaIndex (3,4,7),false,(124277/200000)⟩, ⟨areaIndex (1,2,8),true,(140073/500000)⟩,
   ⟨areaIndex (1,2,3),true,(322051/1000000)⟩, ⟨areaIndex (0,2,8),true,(109/320)⟩, ⟨areaIndex (0,4,7),true,(83761/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[214, 235, 245, 39, 16, 237],⟨areaIndex (3,5,8),true,(60069/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[213, 233, 244, 41, 39, 38, 15],⟨areaIndex (5,7,8),true,(40019/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[213, 23, 32, 26, 246, 20, 223],⟨areaIndex (4,5,7),true,(2079/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[214, 23, 248, 13, 247, 21, 224],⟨areaIndex (4,5,8),true,(96189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[209, 9, 229, 25, 257, 35, 256],⟨areaIndex (0,1,7),true,(131453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[210, 5, 11, 25, 258, 36, 257],⟨areaIndex (0,1,8),true,(111427/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[211, 6, 12, 26, 23, 22, 250],⟨areaIndex (0,5,8),true,(83617/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[212, 7, 13, 27, 10, 244, 241],⟨areaIndex (1,5,8),true,(94867/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[10, 23, 231, 233, 238, 28],⟨areaIndex (2,3,7),true,(134943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[10, 7, 232, 21, 12, 17],⟨areaIndex (1,2,7),true,(94237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[11, 8, 233, 22, 237, 14, 228],⟨areaIndex (3,7,9),true,(128699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[18, 26, 230, 11, 241, 2],⟨areaIndex (2,3,8),true,(13107/100000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(13107/100000)⟩, ⟨areaIndex (3,7,9),true,(128699/1000000)⟩, ⟨areaIndex (1,2,7),true,(94237/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(134943/1000000)⟩, ⟨areaIndex (1,5,8),true,(94867/250000)⟩, ⟨areaIndex (0,5,8),true,(83617/500000)⟩,
   ⟨areaIndex (0,1,8),true,(111427/500000)⟩, ⟨areaIndex (0,1,7),true,(131453/1000000)⟩, ⟨areaIndex (4,5,8),true,(96189/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(2079/20000)⟩, ⟨areaIndex (5,7,8),true,(40019/250000)⟩, ⟨areaIndex (3,5,8),true,(60069/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[216, 228, 230, 12, 42, 23, 255],⟨areaIndex (0,7,8),true,(16663/125000)⟩⟩, .regular ⟨.polynomial 0,[7, 258, 248],⟨areaIndex (0,1,3),true,(204427/500000)⟩⟩,
   .regular ⟨.polynomial 21,[259, 1, 233],⟨areaIndex (0,3,7),true,(39913/125000)⟩⟩, .regular ⟨.polynomial 22,[5, 251, 6],⟨areaIndex (1,2,3),true,(16109/50000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 249, 239],⟨areaIndex (1,2,8),true,(280237/1000000)⟩⟩, .regular ⟨.polynomial 23,[253, 249, 6],⟨areaIndex (1,3,9),true,(314699/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[223, 9, 243],⟨areaIndex (3,4,7),false,(621347/1000000)⟩⟩, .regular ⟨.polynomial 25,[19, 238, 34],⟨areaIndex (3,4,7),true,(185879/500000)⟩⟩,
   .regular ⟨.polynomial 3,[269, 245, 33, 11, 225],⟨areaIndex (0,2,7),true,(7153/62500)⟩⟩, .regular ⟨.polynomial 26,[5, 39, 24, 251, 205],⟨areaIndex (1,2,4),true,(58033/200000)⟩⟩,
   .regular ⟨.polynomial 39,[25, 245, 5, 34, 23],⟨areaIndex (1,2,7),true,(23563/250000)⟩⟩, .regular ⟨.polynomial 27,[253, 246, 11, 248, 25],⟨areaIndex (2,3,7),true,(26989/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(26989/200000)⟩, ⟨areaIndex (1,2,7),true,(23563/250000)⟩, ⟨areaIndex (1,2,4),true,(58033/200000)⟩,
   ⟨areaIndex (0,2,7),true,(7153/62500)⟩, ⟨areaIndex (3,4,7),true,(185879/500000)⟩, ⟨areaIndex (3,4,7),false,(621347/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(314699/1000000)⟩, ⟨areaIndex (1,2,8),true,(280237/1000000)⟩, ⟨areaIndex (1,2,3),true,(16109/50000)⟩,
   ⟨areaIndex (0,3,7),true,(39913/125000)⟩, ⟨areaIndex (0,1,3),true,(204427/500000)⟩, ⟨areaIndex (0,7,8),true,(16663/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 28,[254, 243, 0, 24, 5],⟨areaIndex (2,3,8),true,(65539/500000)⟩⟩, .regular ⟨.polynomial 29,[38, 246, 269, 255, 208],⟨areaIndex (0,3,4),true,(142237/500000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 247, 260, 256, 234],⟨areaIndex (2,4,5),true,(61593/500000)⟩⟩, .regular ⟨.polynomial 31,[278, 256, 43, 30, 234],⟨areaIndex (0,2,5),true,(150447/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 249, 272, 257, 211],⟨areaIndex (0,3,5),true,(128797/500000)⟩⟩, .regular ⟨.polynomial 8,[254, 264, 252, 267, 35, 265, 239],⟨areaIndex (4,7,8),true,(153499/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[26, 12, 246, 267, 247, 265, 238],⟨areaIndex (5,8,9),true,(23519/200000)⟩⟩, .regular ⟨.polynomial 34,[280, 265, 261, 282, 5, 34, 238],⟨areaIndex (0,2,4),true,(30269/125000)⟩⟩,
   .regular ⟨.polynomial 35,[253, 9, 266, 8, 269, 257, 240],⟨areaIndex (2,5,7),true,(101423/1000000)⟩⟩, .regular ⟨.polynomial 36,[282, 30, 4, 258, 5, 13, 217],⟨areaIndex (0,4,7),true,(33523/200000)⟩⟩,
   .regular ⟨.polynomial 40,[13, 21, 257],⟨areaIndex (0,2,8),true,(21297/62500)⟩⟩, .regular ⟨.polynomial 13,[12, 271, 11],⟨areaIndex (1,2,3),true,(322197/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(322197/1000000)⟩, ⟨areaIndex (0,2,8),true,(21297/62500)⟩, ⟨areaIndex (0,4,7),true,(33523/200000)⟩,
   ⟨areaIndex (2,5,7),true,(101423/1000000)⟩, ⟨areaIndex (0,2,4),true,(30269/125000)⟩, ⟨areaIndex (5,8,9),true,(23519/200000)⟩,
   ⟨areaIndex (4,7,8),true,(153499/1000000)⟩, ⟨areaIndex (0,3,5),true,(128797/500000)⟩, ⟨areaIndex (0,2,5),true,(150447/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(61593/500000)⟩, ⟨areaIndex (0,3,4),true,(142237/500000)⟩, ⟨areaIndex (2,3,8),true,(65539/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 41,[13, 269, 259],⟨areaIndex (1,2,8),true,(70063/250000)⟩⟩, .regular ⟨.polynomial 14,[242, 13, 262],⟨areaIndex (3,4,7),false,(124269/200000)⟩⟩,
   .regular ⟨.polynomial 15,[263, 261, 8],⟨areaIndex (2,4,8),true,(339499/1000000)⟩⟩, .regular ⟨.polynomial 16,[39, 258, 9],⟨areaIndex (3,4,7),true,(4647/12500)⟩⟩,
   .regular ⟨.polynomial 37,[39, 258, 9],⟨areaIndex (3,5,9),true,(330733/1000000)⟩⟩, .regular ⟨.polynomial 18,[5],⟨areaIndex (1,2,5),true,(322197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[256, 277, 287, 36, 10, 20, 247],⟨areaIndex (2,4,8),false,(568551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[257, 278, 288, 37, 15, 1, 227],⟨areaIndex (2,5,8),false,(309623/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[258, 279, 289, 38, 18, 282],⟨areaIndex (3,4,8),true,(62637/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[257, 277, 288, 40, 38, 37, 14],⟨areaIndex (5,7,8),true,(160101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[257, 22, 31, 25, 290, 19, 267],⟨areaIndex (4,5,7),true,(20793/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[258, 22, 292, 12, 291, 20, 268],⟨areaIndex (4,5,8),true,(96193/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(96193/1000000)⟩, ⟨areaIndex (4,5,7),true,(20793/200000)⟩, ⟨areaIndex (5,7,8),true,(160101/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(62637/500000)⟩, ⟨areaIndex (2,5,8),false,(309623/500000)⟩, ⟨areaIndex (2,4,8),false,(568551/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(322197/1000000)⟩, ⟨areaIndex (3,5,9),true,(330733/1000000)⟩, ⟨areaIndex (3,4,7),true,(4647/12500)⟩,
   ⟨areaIndex (2,4,8),true,(339499/1000000)⟩, ⟨areaIndex (3,4,7),false,(124269/200000)⟩, ⟨areaIndex (1,2,8),true,(70063/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[253, 8, 273, 24, 301, 34, 300],⟨areaIndex (0,1,7),true,(26303/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[254, 4, 10, 24, 302, 35, 301],⟨areaIndex (0,1,8),true,(55769/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[255, 5, 11, 25, 22, 21, 294],⟨areaIndex (0,5,8),true,(167269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[256, 6, 12, 26, 9, 288, 285],⟨areaIndex (1,5,8),true,(189747/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[9, 22, 275, 277, 282, 27],⟨areaIndex (2,3,7),true,(134961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[9, 7, 276, 20, 11, 16],⟨areaIndex (1,2,7),true,(94289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[10, 8, 277, 21, 281, 13, 272],⟨areaIndex (3,7,9),true,(128703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[17, 25, 274, 10, 285, 2],⟨areaIndex (2,3,8),true,(26217/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[260, 272, 274, 11, 41, 22, 299],⟨areaIndex (0,7,8),true,(33331/250000)⟩⟩, .regular ⟨.polynomial 0,[7, 302, 292],⟨areaIndex (0,1,3),true,(102269/250000)⟩⟩,
   .regular ⟨.polynomial 21,[303, 1, 277],⟨areaIndex (0,3,7),true,(79831/250000)⟩⟩, .regular ⟨.polynomial 22,[5, 295, 6],⟨areaIndex (1,2,3),true,(1289/4000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(1289/4000)⟩, ⟨areaIndex (0,3,7),true,(79831/250000)⟩, ⟨areaIndex (0,1,3),true,(102269/250000)⟩,
   ⟨areaIndex (0,7,8),true,(33331/250000)⟩, ⟨areaIndex (2,3,8),true,(26217/200000)⟩, ⟨areaIndex (3,7,9),true,(128703/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(94289/1000000)⟩, ⟨areaIndex (2,3,7),true,(134961/1000000)⟩, ⟨areaIndex (1,5,8),true,(189747/500000)⟩,
   ⟨areaIndex (0,5,8),true,(167269/1000000)⟩, ⟨areaIndex (0,1,8),true,(55769/250000)⟩, ⟨areaIndex (0,1,7),true,(26303/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 38,[6, 293, 283],⟨areaIndex (1,2,8),true,(280289/1000000)⟩⟩, .regular ⟨.polynomial 23,[297, 293, 6],⟨areaIndex (1,3,9),true,(314703/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[267, 9, 287],⟨areaIndex (3,4,7),false,(621329/1000000)⟩⟩, .regular ⟨.polynomial 25,[18, 282, 33],⟨areaIndex (3,4,7),true,(371773/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[19, 282, 280],⟨areaIndex (3,4,9),true,(155637/500000)⟩⟩, .regular ⟨.polynomial 3,[314, 290, 33, 12, 270],⟨areaIndex (0,2,7),true,(4579/40000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 39, 24, 296, 250],⟨areaIndex (1,2,4),true,(290299/1000000)⟩⟩, .regular ⟨.polynomial 39,[25, 290, 6, 34, 23],⟨areaIndex (1,2,7),true,(18859/200000)⟩⟩,
   .regular ⟨.polynomial 27,[298, 291, 12, 293, 25],⟨areaIndex (2,3,7),true,(67481/500000)⟩⟩, .regular ⟨.polynomial 28,[299, 288, 0, 24, 6],⟨areaIndex (2,3,8),true,(8193/62500)⟩⟩,
   .regular ⟨.polynomial 29,[38, 291, 314, 300, 253],⟨areaIndex (0,3,4),true,(71129/250000)⟩⟩, .regular ⟨.polynomial 30,[4, 292, 305, 301, 279],⟨areaIndex (2,4,5),true,(77/625)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(77/625)⟩, ⟨areaIndex (0,3,4),true,(71129/250000)⟩, ⟨areaIndex (2,3,8),true,(8193/62500)⟩,
   ⟨areaIndex (2,3,7),true,(67481/500000)⟩, ⟨areaIndex (1,2,7),true,(18859/200000)⟩, ⟨areaIndex (1,2,4),true,(290299/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(4579/40000)⟩, ⟨areaIndex (3,4,9),true,(155637/500000)⟩, ⟨areaIndex (3,4,7),true,(371773/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(621329/1000000)⟩, ⟨areaIndex (1,3,9),true,(314703/1000000)⟩, ⟨areaIndex (1,2,8),true,(280289/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 31,[323, 301, 43, 30, 279],⟨areaIndex (0,2,5),true,(75249/500000)⟩⟩, .regular ⟨.polynomial 32,[0, 294, 317, 302, 256],⟨areaIndex (0,3,5),true,(25761/100000)⟩⟩,
   .regular ⟨.polynomial 8,[299, 309, 297, 312, 35, 310, 284],⟨areaIndex (4,7,8),true,(307/2000)⟩⟩, .regular ⟨.polynomial 33,[27, 13, 291, 312, 292, 310, 283],⟨areaIndex (5,8,9),true,(117597/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[325, 310, 306, 327, 5, 34, 283],⟨areaIndex (0,2,4),true,(7569/31250)⟩⟩, .regular ⟨.polynomial 35,[298, 9, 311, 8, 314, 302, 285],⟨areaIndex (2,5,7),true,(10143/100000)⟩⟩,
   .regular ⟨.polynomial 36,[327, 31, 4, 303, 5, 14, 262],⟨areaIndex (0,4,7),true,(41913/250000)⟩⟩, .regular ⟨.polynomial 40,[13, 22, 302],⟨areaIndex (0,2,8),true,(340799/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[12, 316, 11],⟨areaIndex (1,2,3),true,(322257/1000000)⟩⟩, .regular ⟨.polynomial 41,[13, 314, 304],⟨areaIndex (1,2,8),true,(56059/200000)⟩⟩,
   .regular ⟨.polynomial 15,[307, 305, 7],⟨areaIndex (2,4,8),true,(679/2000)⟩⟩, .regular ⟨.polynomial 16,[38, 302, 8],⟨areaIndex (3,4,7),true,(185887/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(185887/500000)⟩, ⟨areaIndex (2,4,8),true,(679/2000)⟩, ⟨areaIndex (1,2,8),true,(56059/200000)⟩,
   ⟨areaIndex (1,2,3),true,(322257/1000000)⟩, ⟨areaIndex (0,2,8),true,(340799/1000000)⟩, ⟨areaIndex (0,4,7),true,(41913/250000)⟩,
   ⟨areaIndex (2,5,7),true,(10143/100000)⟩, ⟨areaIndex (0,2,4),true,(7569/31250)⟩, ⟨areaIndex (5,8,9),true,(117597/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(307/2000)⟩, ⟨areaIndex (0,3,5),true,(25761/100000)⟩, ⟨areaIndex (0,2,5),true,(75249/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 18,[3],⟨areaIndex (1,2,5),true,(322257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[299, 320, 330, 35, 8, 18, 290],⟨areaIndex (2,4,8),false,(568527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[300, 321, 331, 36, 13, 1, 270],⟨areaIndex (2,5,8),false,(19351/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[301, 322, 332, 37, 16, 325],⟨areaIndex (3,4,8),true,(783/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[300, 320, 331, 39, 37, 36, 12],⟨areaIndex (5,7,8),true,(160111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[300, 20, 30, 23, 333, 17, 310],⟨areaIndex (4,5,7),true,(10397/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[301, 20, 335, 10, 334, 18, 311],⟨areaIndex (4,5,8),true,(19239/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[296, 7, 316, 22, 344, 33, 343],⟨areaIndex (0,1,7),true,(131539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[297, 4, 9, 22, 345, 34, 344],⟨areaIndex (0,1,8),true,(44633/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[298, 5, 10, 23, 20, 19, 337],⟨areaIndex (0,5,8),true,(167283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[299, 6, 11, 24, 9, 331, 328],⟨areaIndex (1,5,8),true,(75901/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[9, 20, 318, 320, 325, 25],⟨areaIndex (2,3,7),true,(16871/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(16871/125000)⟩, ⟨areaIndex (1,5,8),true,(75901/200000)⟩, ⟨areaIndex (0,5,8),true,(167283/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(44633/200000)⟩, ⟨areaIndex (0,1,7),true,(131539/1000000)⟩, ⟨areaIndex (4,5,8),true,(19239/200000)⟩,
   ⟨areaIndex (4,5,7),true,(10397/100000)⟩, ⟨areaIndex (5,7,8),true,(160111/1000000)⟩, ⟨areaIndex (3,4,8),true,(783/6250)⟩,
   ⟨areaIndex (2,5,8),false,(19351/31250)⟩, ⟨areaIndex (2,4,8),false,(568527/1000000)⟩, ⟨areaIndex (1,2,5),true,(322257/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[10, 21, 319, 321, 323, 31, 314],⟨areaIndex (3,7,9),true,(25741/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[10, 8, 320, 19, 12, 15],⟨areaIndex (1,2,7),true,(9431/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[302, 314, 316, 10, 39, 19, 341],⟨areaIndex (0,7,8),true,(33333/250000)⟩⟩, .regular ⟨.polynomial 0,[6, 344, 334],⟨areaIndex (0,1,3),true,(81833/200000)⟩⟩,
   .regular ⟨.polynomial 21,[345, 1, 319],⟨areaIndex (0,3,7),true,(79833/250000)⟩⟩, .regular ⟨.polynomial 22,[3, 337, 5],⟨areaIndex (1,2,3),true,(161139/500000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 335, 325],⟨areaIndex (1,2,8),true,(28031/100000)⟩⟩, .regular ⟨.polynomial 23,[339, 335, 6],⟨areaIndex (1,3,9),true,(62941/200000)⟩⟩,
   .regular ⟨.polynomial 24,[309, 8, 329],⟨areaIndex (3,4,7),false,(310661/500000)⟩⟩, .regular ⟨.polynomial 25,[17, 324, 30],⟨areaIndex (3,4,7),true,(18589/50000)⟩⟩,
   .regular ⟨.polynomial 42,[18, 324, 322],⟨areaIndex (3,4,9),true,(3891/12500)⟩⟩, .regular ⟨.polynomial 3,[356, 332, 30, 11, 312],⟨areaIndex (0,2,7),true,(57243/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(57243/500000)⟩, ⟨areaIndex (3,4,9),true,(3891/12500)⟩, ⟨areaIndex (3,4,7),true,(18589/50000)⟩,
   ⟨areaIndex (3,4,7),false,(310661/500000)⟩, ⟨areaIndex (1,3,9),true,(62941/200000)⟩, ⟨areaIndex (1,2,8),true,(28031/100000)⟩,
   ⟨areaIndex (1,2,3),true,(161139/500000)⟩, ⟨areaIndex (0,3,7),true,(79833/250000)⟩, ⟨areaIndex (0,1,3),true,(81833/200000)⟩,
   ⟨areaIndex (0,7,8),true,(33333/250000)⟩, ⟨areaIndex (1,2,7),true,(9431/100000)⟩, ⟨areaIndex (3,7,9),true,(25741/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 26,[6, 36, 23, 338, 292],⟨areaIndex (1,2,4),true,(290353/1000000)⟩⟩, .regular ⟨.polynomial 39,[24, 332, 6, 31, 22],⟨areaIndex (1,2,7),true,(94313/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[340, 329, 14, 22, 5],⟨areaIndex (2,3,8),true,(32773/250000)⟩⟩, .regular ⟨.polynomial 29,[34, 332, 355, 341, 294],⟨areaIndex (0,3,4),true,(284533/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 333, 346, 342, 320],⟨areaIndex (2,4,5),true,(24641/200000)⟩⟩, .regular ⟨.polynomial 31,[364, 342, 39, 28, 320],⟨areaIndex (0,2,5),true,(150519/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 335, 358, 343, 297],⟨areaIndex (0,3,5),true,(16101/62500)⟩⟩, .regular ⟨.polynomial 33,[24, 11, 331, 352, 332, 350, 323],⟨areaIndex (5,8,9),true,(58799/500000)⟩⟩,
   .regular ⟨.polynomial 34,[365, 350, 346, 367, 4, 31, 323],⟨areaIndex (0,2,4),true,(242231/1000000)⟩⟩, .regular ⟨.polynomial 35,[338, 7, 351, 21, 354, 342, 325],⟨areaIndex (2,5,7),true,(101433/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[367, 28, 3, 343, 4, 12, 302],⟨areaIndex (0,4,7),true,(83833/500000)⟩⟩, .regular ⟨.polynomial 43,[357, 362, 7, 351, 371, 22, 333],⟨areaIndex (4,7,9),true,(18223/125000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(18223/125000)⟩, ⟨areaIndex (0,4,7),true,(83833/500000)⟩, ⟨areaIndex (2,5,7),true,(101433/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(242231/1000000)⟩, ⟨areaIndex (5,8,9),true,(58799/500000)⟩, ⟨areaIndex (0,3,5),true,(16101/62500)⟩,
   ⟨areaIndex (0,2,5),true,(150519/1000000)⟩, ⟨areaIndex (2,4,5),true,(24641/200000)⟩, ⟨areaIndex (0,3,4),true,(284533/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(32773/250000)⟩, ⟨areaIndex (1,2,7),true,(94313/1000000)⟩, ⟨areaIndex (1,2,4),true,(290353/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 13,[10, 356, 24],⟨areaIndex (1,2,3),true,(322281/1000000)⟩⟩, .regular ⟨.polynomial 41,[11, 354, 344],⟨areaIndex (1,2,8),true,(280313/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[347, 344, 2],⟨areaIndex (2,4,9),true,(41473/125000)⟩⟩, .regular ⟨.polynomial 18,[2],⟨areaIndex (1,2,5),true,(322281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[338, 359, 369, 31, 7, 15, 329],⟨areaIndex (2,4,8),false,(568517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[339, 360, 370, 32, 11, 1, 309],⟨areaIndex (2,5,8),false,(309613/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[340, 361, 371, 33, 14, 364],⟨areaIndex (3,4,8),true,(62641/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[339, 359, 370, 35, 33, 32, 11],⟨areaIndex (5,7,8),true,(32023/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[339, 32, 27, 20, 372, 15, 349],⟨areaIndex (4,5,7),true,(25993/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[334, 23, 354, 33, 382, 29, 381],⟨areaIndex (0,1,7),true,(131549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[335, 3, 47, 19, 383, 30, 382],⟨areaIndex (0,1,8),true,(223201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[336, 4, 48, 20, 17, 16, 375],⟨areaIndex (0,5,8),true,(167289/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(167289/1000000)⟩, ⟨areaIndex (0,1,8),true,(223201/1000000)⟩, ⟨areaIndex (0,1,7),true,(131549/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(25993/250000)⟩, ⟨areaIndex (5,7,8),true,(32023/200000)⟩, ⟨areaIndex (3,4,8),true,(62641/500000)⟩,
   ⟨areaIndex (2,5,8),false,(309613/500000)⟩, ⟨areaIndex (2,4,8),false,(568517/1000000)⟩, ⟨areaIndex (1,2,5),true,(322281/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(41473/125000)⟩, ⟨areaIndex (1,2,8),true,(280313/1000000)⟩, ⟨areaIndex (1,2,3),true,(322281/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[337, 5, 49, 21, 8, 369, 366],⟨areaIndex (1,5,8),true,(379509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[8, 58, 356, 358, 363, 22],⟨areaIndex (2,3,7),true,(134971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[9, 59, 357, 359, 361, 27, 352],⟨areaIndex (3,7,9),true,(128707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[9, 7, 358, 17, 11, 13],⟨areaIndex (1,2,7),true,(94319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[31, 61, 355, 9, 363, 13, 358],⟨areaIndex (2,8,9),true,(128741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[341, 353, 355, 10, 36, 18, 380],⟨areaIndex (0,7,8),true,(26667/200000)⟩⟩,
   .regular ⟨.polynomial 0,[7, 383, 373],⟨areaIndex (0,1,3),true,(409201/1000000)⟩⟩, .regular ⟨.polynomial 21,[384, 1, 358],⟨areaIndex (0,3,7),true,(63867/200000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 376, 6],⟨areaIndex (1,2,3),true,(32229/100000)⟩⟩, .regular ⟨.polynomial 38,[5, 374, 364],⟨areaIndex (1,2,8),true,(280319/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[378, 374, 7],⟨areaIndex (1,3,9),true,(314707/1000000)⟩⟩, .regular ⟨.polynomial 24,[348, 9, 368],⟨areaIndex (3,4,7),false,(621319/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(621319/1000000)⟩, ⟨areaIndex (1,3,9),true,(314707/1000000)⟩, ⟨areaIndex (1,2,8),true,(280319/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(32229/100000)⟩, ⟨areaIndex (0,3,7),true,(63867/200000)⟩, ⟨areaIndex (0,1,3),true,(409201/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(26667/200000)⟩, ⟨areaIndex (2,8,9),true,(128741/1000000)⟩, ⟨areaIndex (1,2,7),true,(94319/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(128707/1000000)⟩, ⟨areaIndex (2,3,7),true,(134971/1000000)⟩, ⟨areaIndex (1,5,8),true,(379509/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 25,[17, 363, 69],⟨areaIndex (3,4,7),true,(185891/500000)⟩⟩, .regular ⟨.polynomial 26,[4, 32, 21, 375, 329],⟨areaIndex (1,2,4),true,(2323/8000)⟩⟩,
   .regular ⟨.polynomial 39,[22, 369, 4, 28, 20],⟨areaIndex (1,2,7),true,(1179/12500)⟩⟩, .regular ⟨.polynomial 28,[377, 366, 13, 20, 3],⟨areaIndex (2,3,8),true,(65547/500000)⟩⟩,
   .regular ⟨.polynomial 29,[31, 369, 392, 378, 331],⟨areaIndex (0,3,4),true,(14227/50000)⟩⟩, .regular ⟨.polynomial 30,[3, 370, 383, 379, 357],⟨areaIndex (2,4,5),true,(15401/125000)⟩⟩,
   .regular ⟨.polynomial 31,[401, 379, 35, 26, 357],⟨areaIndex (0,2,5),true,(150527/1000000)⟩⟩, .regular ⟨.polynomial 32,[0, 372, 395, 380, 334],⟨areaIndex (0,3,5),true,(128809/500000)⟩⟩,
   .regular ⟨.polynomial 34,[401, 386, 382, 403, 3, 28, 359],⟨areaIndex (0,2,4),true,(757/3125)⟩⟩, .regular ⟨.polynomial 35,[374, 6, 387, 19, 390, 378, 361],⟨areaIndex (2,5,7),true,(50717/500000)⟩⟩,
   .regular ⟨.polynomial 36,[403, 25, 2, 379, 3, 9, 338],⟨areaIndex (0,4,7),true,(167671/1000000)⟩⟩, .regular ⟨.polynomial 13,[8, 391, 21],⟨areaIndex (1,2,3),true,(322291/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(322291/1000000)⟩, ⟨areaIndex (0,4,7),true,(167671/1000000)⟩, ⟨areaIndex (2,5,7),true,(50717/500000)⟩,
   ⟨areaIndex (0,2,4),true,(757/3125)⟩, ⟨areaIndex (0,3,5),true,(128809/500000)⟩, ⟨areaIndex (0,2,5),true,(150527/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(15401/125000)⟩, ⟨areaIndex (0,3,4),true,(14227/50000)⟩, ⟨areaIndex (2,3,8),true,(65547/500000)⟩,
   ⟨areaIndex (1,2,7),true,(1179/12500)⟩, ⟨areaIndex (1,2,4),true,(2323/8000)⟩, ⟨areaIndex (3,4,7),true,(185891/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 41,[9, 389, 379],⟨areaIndex (1,2,8),true,(876/3125)⟩⟩, .regular ⟨.polynomial 18,[1],⟨areaIndex (1,2,5),true,(322291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[372, 393, 403, 27, 5, 12, 363],⟨areaIndex (2,4,8),false,(568513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[373, 394, 404, 28, 8, 1, 343],⟨areaIndex (2,5,8),false,(77403/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[374, 395, 405, 29, 11, 398],⟨areaIndex (3,4,8),true,(125283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[373, 393, 404, 31, 29, 28, 45],⟨areaIndex (5,7,8),true,(40029/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[367, 17, 387, 28, 415, 23, 414],⟨areaIndex (0,1,7),true,(131553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[368, 2, 80, 15, 416, 24, 415],⟨areaIndex (0,1,8),true,(13951/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[369, 3, 81, 16, 13, 12, 408],⟨areaIndex (0,5,8),true,(167291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[370, 4, 82, 17, 7, 402, 399],⟨areaIndex (1,5,8),true,(379511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[7, 91, 389, 391, 396, 18],⟨areaIndex (2,3,7),true,(33743/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[7, 5, 390, 13, 9, 10],⟨areaIndex (1,2,7),true,(47161/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(47161/500000)⟩, ⟨areaIndex (2,3,7),true,(33743/250000)⟩, ⟨areaIndex (1,5,8),true,(379511/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(167291/1000000)⟩, ⟨areaIndex (0,1,8),true,(13951/62500)⟩, ⟨areaIndex (0,1,7),true,(131553/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(40029/250000)⟩, ⟨areaIndex (3,4,8),true,(125283/1000000)⟩, ⟨areaIndex (2,5,8),false,(77403/125000)⟩,
   ⟨areaIndex (2,4,8),false,(568513/1000000)⟩, ⟨areaIndex (1,2,5),true,(322291/1000000)⟩, ⟨areaIndex (1,2,8),true,(876/3125)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[372, 384, 386, 7, 28, 13, 411],⟨areaIndex (0,7,8),true,(16667/125000)⟩⟩, .regular ⟨.polynomial 0,[5, 414, 404],⟨areaIndex (0,1,3),true,(6394/15625)⟩⟩,
   .regular ⟨.polynomial 45,[7, 413, 402],⟨areaIndex (0,1,9),true,(317553/1000000)⟩⟩, .regular ⟨.polynomial 21,[416, 2, 390],⟨areaIndex (0,3,7),true,(39917/125000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 408, 5],⟨areaIndex (1,2,3),true,(161147/500000)⟩⟩, .regular ⟨.polynomial 38,[5, 406, 396],⟨areaIndex (1,2,8),true,(140161/500000)⟩⟩,
   .regular ⟨.polynomial 24,[379, 7, 399],⟨areaIndex (3,4,7),false,(310659/500000)⟩⟩, .regular ⟨.polynomial 26,[2, 25, 17, 405, 359],⟨areaIndex (1,2,4),true,(18149/62500)⟩⟩,
   .regular ⟨.polynomial 39,[18, 399, 2, 22, 16],⟨areaIndex (1,2,7),true,(94323/1000000)⟩⟩, .regular ⟨.polynomial 28,[407, 396, 10, 16, 2],⟨areaIndex (2,3,8),true,(26219/200000)⟩⟩,
   .regular ⟨.polynomial 29,[25, 399, 422, 408, 361],⟨areaIndex (0,3,4),true,(284543/1000000)⟩⟩, .regular ⟨.polynomial 31,[430, 408, 27, 21, 386],⟨areaIndex (0,2,5),true,(15053/100000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(15053/100000)⟩, ⟨areaIndex (0,3,4),true,(284543/1000000)⟩, ⟨areaIndex (2,3,8),true,(26219/200000)⟩,
   ⟨areaIndex (1,2,7),true,(94323/1000000)⟩, ⟨areaIndex (1,2,4),true,(18149/62500)⟩, ⟨areaIndex (3,4,7),false,(310659/500000)⟩,
   ⟨areaIndex (1,2,8),true,(140161/500000)⟩, ⟨areaIndex (1,2,3),true,(161147/500000)⟩, ⟨areaIndex (0,3,7),true,(39917/125000)⟩,
   ⟨areaIndex (0,1,9),true,(317553/1000000)⟩, ⟨areaIndex (0,1,3),true,(6394/15625)⟩, ⟨areaIndex (0,7,8),true,(16667/125000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 34,[429, 414, 410, 431, 1, 22, 387],⟨areaIndex (0,2,4),true,(60561/250000)⟩⟩, .regular ⟨.polynomial 46,[430, 397, 2, 44, 0, 399, 386],⟨areaIndex (0,8,9),true,(72827/500000)⟩⟩,
   .regular ⟨.polynomial 47,[427, 0, 400],⟨areaIndex (0,3,9),true,(165827/500000)⟩⟩, .regular ⟨.polynomial 13,[6, 419, 16],⟨areaIndex (1,2,3),true,(64459/200000)⟩⟩,
   .regular ⟨.polynomial 41,[7, 417, 407],⟨areaIndex (1,2,8),true,(280323/1000000)⟩⟩, .regular ⟨.polynomial 18,[1],⟨areaIndex (1,2,5),true,(64459/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[400, 421, 431, 22, 5, 10, 391],⟨areaIndex (2,4,8),false,(8883/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[401, 422, 432, 23, 7, 1, 371],⟨areaIndex (2,5,8),false,(619223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[400, 420, 431, 25, 23, 22, 72],⟨areaIndex (5,7,8),true,(160117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[2, 114, 412, 414, 419, 11],⟨areaIndex (2,3,7),true,(134973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[2, 1, 413, 36, 4, 5],⟨areaIndex (1,2,7),true,(23581/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(23581/250000)⟩, ⟨areaIndex (2,3,7),true,(134973/1000000)⟩, ⟨areaIndex (5,7,8),true,(160117/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(619223/1000000)⟩, ⟨areaIndex (2,4,8),false,(8883/15625)⟩, ⟨areaIndex (1,2,5),true,(64459/200000)⟩,
   ⟨areaIndex (1,2,8),true,(280323/1000000)⟩, ⟨areaIndex (1,2,3),true,(64459/200000)⟩, ⟨areaIndex (0,3,9),true,(165827/500000)⟩,
   ⟨areaIndex (0,8,9),true,(72827/500000)⟩, ⟨areaIndex (0,2,4),true,(60561/250000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(6394/15625)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(317553/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,3,7),true,(39917/125000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(165827/500000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(64459/200000)⟩, ⟨areaIndex (1,2,4),false,(152771/200000)⟩, ⟨areaIndex (1,2,7),true,(23581/250000)⟩,
   ⟨areaIndex (1,2,8),true,(280323/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(314707/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,7),true,(134973/1000000)⟩, ⟨areaIndex (2,3,8),true,(26219/200000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(679/2000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(128741/1000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩]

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
  have hsub : exported.all (state32.contains) = true := by decide +kernel
  intro e he
  exact hb33 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmmpmmmStage0
