module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmmmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmmmpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7689/10000)), ((21139/200000),(201211/500000)), ((596763/1000000),(881577/1000000)), ((658597/1000000),(907/1000)), ((596763/1000000),(881577/1000000)), ((658597/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((169177/500000),(73757/100000)), ((131971/1000000),(268427/500000)), ((340423/1000000),(184393/250000)), ((185849/500000),(777767/1000000)), ((188147/250000),(1)), ((119863/1000000),(586871/1000000))]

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
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false, Bracket.fact (0,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(604951568221/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(944501041/1000000000)⟩,
   ⟨areaIndex (1,4,7),false,(141767066243/250000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,4),false,(142722272101/250000000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩, ⟨areaIndex (0,1,4),false,(1541688559/2000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,4,5),true,(107277727899/250000000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(658597/1000000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(347/500)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(1093542163/10000000000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(41138970921/250000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (604951568221/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (944501041/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,7) false false
      [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1])] (141767066243/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (142722272101/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (8906457837/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (1541688559/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (107277727899/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (658597/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (1093542163/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (41138970921/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,2,3,4,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,3,4,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,0,2,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,1,2,7,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 3 2 5 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 5 0 3 4 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 7 8 2 3 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (0,2,4,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (1,2,4,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,2,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,5,7,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (4,5,7,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def terms18 : SignedPoly := [((1),[(1,2,4),(1,3,4)]), ((-105741/100000),[(1,2,4)]), ((105741/100000),[(1,2,3)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 1 2 9 3 4 7 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms19 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation23 : Relation := .fan (0,4,7) 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .fan (1,2,4) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨7,0,2,4,8⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨7,1,2,4,8⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (1,2,3,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,2,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (1,4,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (4,5,7) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨7,2,4,5,8⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (1,2,8) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (1,4,7) 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨8,1,2,4,7⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 37, 18],⟨areaIndex (0,4,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 24, 18],⟨areaIndex (1,2,8),false,(294941/500000)⟩⟩,
   .regular ⟨.polynomial 2,[44, 35, 42, 40, 12],⟨areaIndex (0,2,5),true,(94949/1000000)⟩⟩, .regular ⟨.polynomial 3,[41, 37, 39, 38, 12],⟨areaIndex (0,4,8),true,(53361/500000)⟩⟩,
   .regular ⟨.polynomial 4,[43, 21, 40, 25, 12],⟨areaIndex (2,3,8),true,(11069/100000)⟩⟩, .regular ⟨.polynomial 5,[36, 19, 35, 22, 3],⟨areaIndex (2,4,7),true,(124077/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[26, 20, 1, 22, 6],⟨areaIndex (2,3,7),true,(61853/500000)⟩⟩, .regular ⟨.polynomial 7,[45, 18, 3, 1, 6],⟨areaIndex (2,4,8),true,(55913/500000)⟩⟩,
   .regular ⟨.polynomial 8,[33, 0, 31, 27, 14],⟨areaIndex (4,5,8),true,(18129/125000)⟩⟩, .regular ⟨.polynomial 9,[40, 20, 32, 3, 12],⟨areaIndex (2,4,8),true,(26833/200000)⟩⟩,
   .regular ⟨.polynomial 10,[26, 36, 24, 38, 25, 37, 17],⟨areaIndex (5,7,8),true,(27621/200000)⟩⟩, .regular ⟨.polynomial 11,[46, 26, 23, 8, 45, 30, 13],⟨areaIndex (0,4,8),true,(54993/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(54993/500000)⟩, ⟨areaIndex (5,7,8),true,(27621/200000)⟩, ⟨areaIndex (2,4,8),true,(26833/200000)⟩,
   ⟨areaIndex (4,5,8),true,(18129/125000)⟩, ⟨areaIndex (2,4,8),true,(55913/500000)⟩, ⟨areaIndex (2,3,7),true,(61853/500000)⟩,
   ⟨areaIndex (2,4,7),true,(124077/1000000)⟩, ⟨areaIndex (2,3,8),true,(11069/100000)⟩, ⟨areaIndex (0,4,8),true,(53361/500000)⟩,
   ⟨areaIndex (0,2,5),true,(94949/1000000)⟩, ⟨areaIndex (1,2,8),false,(294941/500000)⟩, ⟨areaIndex (0,4,7),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[33, 1, 25, 26, 32, 23, 13],⟨areaIndex (3,7,8),true,(50787/500000)⟩⟩, .regular ⟨.polynomial 13,[21, 50, 7],⟨areaIndex (0,4,7),false,(1329/2000)⟩⟩,
   .regular ⟨.polynomial 14,[20, 44, 8],⟨areaIndex (1,4,7),false,(111761/200000)⟩⟩, .regular ⟨.polynomial 15,[21, 38, 5],⟨areaIndex (1,2,8),false,(548717/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[32, 30, 5],⟨areaIndex (2,5,8),true,(64821/200000)⟩⟩, .regular ⟨.polynomial 17,[8, 28, 6],⟨areaIndex (4,5,7),true,(376137/1000000)⟩⟩,
   .support 18 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (105741/100000)⟩ [49, 23] ⟨areaIndex (1,2,3),true,(319313/1000000)⟩, .regular ⟨.polynomial 19,[0],⟨areaIndex (1,2,5),true,(319313/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[33],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[7, 32, 53, 9, 60, 42, 14],⟨areaIndex (2,3,8),true,(49963/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,0,4, true⟩,[28, 12, 45, 51, 63, 60],⟨areaIndex (0,4,8),true,(2791/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[29, 13, 46, 52, 3, 24],⟨areaIndex (2,5,8),false,(568251/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(568251/1000000)⟩, ⟨areaIndex (0,4,8),true,(2791/25000)⟩, ⟨areaIndex (2,3,8),true,(49963/250000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(319313/1000000)⟩, ⟨areaIndex (1,2,3),true,(319313/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(376137/1000000)⟩, ⟨areaIndex (2,5,8),true,(64821/200000)⟩, ⟨areaIndex (1,2,8),false,(548717/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(111761/200000)⟩, ⟨areaIndex (0,4,7),false,(1329/2000)⟩, ⟨areaIndex (3,7,8),true,(50787/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,4,5, false⟩,[30, 14, 47, 53, 49, 43],⟨areaIndex (4,5,8),true,(78693/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,2,4, false⟩,[9, 39, 47, 55, 56, 15],⟨areaIndex (2,4,7),true,(70181/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,2,4, false⟩,[11, 37, 48, 49, 57, 0],⟨areaIndex (2,4,8),true,(6943/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[28, 9, 43, 1, 35, 60],⟨areaIndex (0,4,7),false,(9897/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[29, 10, 44, 2, 59, 8],⟨areaIndex (1,2,7),true,(31013/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[30, 11, 45, 3, 30],⟨areaIndex (4,5,7),false,(129643/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,4, false⟩,[31, 5, 13, 3, 36, 55],⟨areaIndex (1,4,8),false,(300833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,4, false⟩,[7, 20, 45, 47, 37, 56, 0],⟨areaIndex (1,4,7),false,(500927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[8, 21, 46, 48, 52, 10],⟨areaIndex (2,3,7),true,(146287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[3, 22, 44, 8, 58, 1],⟨areaIndex (1,4,8),false,(260769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[4, 23, 45, 9, 55, 54, 1],⟨areaIndex (2,3,8),true,(103883/500000)⟩⟩, .regular ⟨.polynomial 21,[49, 22],⟨areaIndex (0,2,3),true,(43839/62500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(43839/62500)⟩, ⟨areaIndex (2,3,8),true,(103883/500000)⟩, ⟨areaIndex (1,4,8),false,(260769/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(146287/1000000)⟩, ⟨areaIndex (1,4,7),false,(500927/1000000)⟩, ⟨areaIndex (1,4,8),false,(300833/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(129643/200000)⟩, ⟨areaIndex (1,2,7),true,(31013/250000)⟩, ⟨areaIndex (0,4,7),false,(9897/15625)⟩,
   ⟨areaIndex (2,4,8),true,(6943/50000)⟩, ⟨areaIndex (2,4,7),true,(70181/500000)⟩, ⟨areaIndex (4,5,8),true,(78693/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 22,[50, 23],⟨areaIndex (2,3,5),true,(43839/62500)⟩⟩, .regular ⟨.polynomial 23,[14, 69, 48],⟨areaIndex (0,4,7),true,(7441/25000)⟩⟩,
   .regular ⟨.polynomial 24,[44, 9, 62],⟨areaIndex (2,4,7),false,(37283/100000)⟩⟩, .regular ⟨.polynomial 1,[45, 62, 12],⟨areaIndex (1,2,8),false,(272011/500000)⟩⟩,
   .regular ⟨.polynomial 5,[71, 54, 11, 13, 0],⟨areaIndex (2,4,7),true,(75151/500000)⟩⟩, .regular ⟨.polynomial 6,[4, 55, 6, 57, 17],⟨areaIndex (2,3,7),true,(74399/500000)⟩⟩,
   .regular ⟨.polynomial 8,[67, 15, 65, 61, 48],⟨areaIndex (4,5,8),true,(159983/1000000)⟩⟩, .regular ⟨.polynomial 9,[74, 54, 66, 2, 11],⟨areaIndex (2,4,8),true,(156749/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[84, 63, 77, 24, 48],⟨areaIndex (0,2,5),true,(106897/1000000)⟩⟩, .regular ⟨.polynomial 26,[82, 56, 7, 59, 6],⟨areaIndex (0,7,8),true,(48721/500000)⟩⟩,
   .regular ⟨.polynomial 27,[17, 57, 70, 60, 7],⟨areaIndex (1,7,8),true,(50269/500000)⟩⟩, .regular ⟨.polynomial 10,[63, 73, 61, 75, 30, 74, 54],⟨areaIndex (5,7,8),true,(2883/20000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(2883/20000)⟩, ⟨areaIndex (1,7,8),true,(50269/500000)⟩, ⟨areaIndex (0,7,8),true,(48721/500000)⟩,
   ⟨areaIndex (0,2,5),true,(106897/1000000)⟩, ⟨areaIndex (2,4,8),true,(156749/1000000)⟩, ⟨areaIndex (4,5,8),true,(159983/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(74399/500000)⟩, ⟨areaIndex (2,4,7),true,(75151/500000)⟩, ⟨areaIndex (1,2,8),false,(272011/500000)⟩,
   ⟨areaIndex (2,4,7),false,(37283/100000)⟩, ⟨areaIndex (0,4,7),true,(7441/25000)⟩, ⟨areaIndex (2,3,5),true,(43839/62500)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 11,[83, 31, 60, 3, 82, 67, 27],⟨areaIndex (0,4,8),true,(30299/250000)⟩⟩, .regular ⟨.polynomial 12,[70, 1, 62, 63, 12, 60, 50],⟨areaIndex (3,7,8),true,(103169/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[21, 77, 8],⟨areaIndex (1,2,3),true,(7317/20000)⟩⟩, .regular ⟨.polynomial 15,[57, 74, 7],⟨areaIndex (1,2,8),false,(526133/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[23, 5, 66],⟨areaIndex (1,2,8),true,(31759/100000)⟩⟩, .regular ⟨.polynomial 30,[76, 6, 64],⟨areaIndex (1,4,7),true,(143269/500000)⟩⟩,
   .regular ⟨.polynomial 16,[70, 68, 6],⟨areaIndex (2,5,8),true,(6603/20000)⟩⟩, .regular ⟨.polynomial 17,[12, 66, 7],⟨areaIndex (4,5,7),true,(397133/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[5],⟨areaIndex (1,2,5),true,(7317/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[29, 68, 11, 8, 21, 78, 15],⟨areaIndex (2,3,8),true,(209833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[64, 14, 81, 5, 1, 59],⟨areaIndex (2,5,8),false,(104779/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,5, false⟩,[65, 15, 82, 6, 84, 78],⟨areaIndex (4,5,8),true,(169877/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(169877/1000000)⟩, ⟨areaIndex (2,5,8),false,(104779/200000)⟩, ⟨areaIndex (2,3,8),true,(209833/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(7317/20000)⟩, ⟨areaIndex (4,5,7),true,(397133/1000000)⟩, ⟨areaIndex (2,5,8),true,(6603/20000)⟩,
   ⟨areaIndex (1,4,7),true,(143269/500000)⟩, ⟨areaIndex (1,2,8),true,(31759/100000)⟩, ⟨areaIndex (1,2,8),false,(526133/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(7317/20000)⟩, ⟨areaIndex (3,7,8),true,(103169/1000000)⟩, ⟨areaIndex (0,4,8),true,(30299/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,2,4, false⟩,[8, 74, 13, 31, 91, 16],⟨areaIndex (2,4,7),true,(15963/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,4, false⟩,[29, 72, 14, 84, 92, 0],⟨areaIndex (2,4,8),true,(158481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[63, 6, 78, 1, 93, 5],⟨areaIndex (1,2,7),true,(139457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[64, 7, 79, 2, 64],⟨areaIndex (4,5,7),false,(628947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,4, false⟩,[5, 16, 78, 80, 70, 89, 30],⟨areaIndex (1,4,7),false,(94107/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[6, 17, 79, 81, 28, 7],⟨areaIndex (2,3,7),true,(161763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[2, 18, 77, 6, 91, 1],⟨areaIndex (1,4,8),false,(45933/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[3, 19, 78, 7, 88, 30, 1],⟨areaIndex (2,3,8),true,(43267/200000)⟩⟩,
   .regular ⟨.polynomial 22,[82, 18],⟨areaIndex (2,3,5),true,(703019/1000000)⟩⟩, .regular ⟨.polynomial 24,[75, 6, 15],⟨areaIndex (2,4,7),false,(349887/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[76, 93, 8],⟨areaIndex (1,2,8),false,(524401/1000000)⟩⟩, .regular ⟨.polynomial 5,[102, 85, 8, 9, 0],⟨areaIndex (2,4,7),true,(165223/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(165223/1000000)⟩, ⟨areaIndex (1,2,8),false,(524401/1000000)⟩, ⟨areaIndex (2,4,7),false,(349887/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(703019/1000000)⟩, ⟨areaIndex (2,3,8),true,(43267/200000)⟩, ⟨areaIndex (1,4,8),false,(45933/200000)⟩,
   ⟨areaIndex (2,3,7),true,(161763/1000000)⟩, ⟨areaIndex (1,4,7),false,(94107/200000)⟩, ⟨areaIndex (4,5,7),false,(628947/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(139457/1000000)⟩, ⟨areaIndex (2,4,8),true,(158481/1000000)⟩, ⟨areaIndex (2,4,7),true,(15963/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 6,[3, 86, 4, 88, 13],⟨areaIndex (2,3,7),true,(102/625)⟩⟩, .regular ⟨.polynomial 8,[98, 11, 96, 92, 79],⟨areaIndex (4,5,8),true,(34167/200000)⟩⟩,
   .regular ⟨.polynomial 9,[105, 85, 97, 2, 9],⟨areaIndex (2,4,8),true,(169823/1000000)⟩⟩, .regular ⟨.polynomial 27,[12, 86, 21, 89, 5],⟨areaIndex (1,7,8),true,(113229/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[92, 102, 90, 104, 21, 103, 83],⟨areaIndex (5,7,8),true,(453/3125)⟩⟩, .regular ⟨.polynomial 12,[98, 0, 90, 91, 8, 88, 78],⟨areaIndex (3,7,8),true,(51723/500000)⟩⟩,
   .regular ⟨.polynomial 28,[15, 105, 5],⟨areaIndex (1,2,3),true,(395657/1000000)⟩⟩, .regular ⟨.polynomial 15,[85, 102, 4],⟨areaIndex (1,2,8),false,(513059/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[17, 4, 94],⟨areaIndex (1,2,8),true,(172843/500000)⟩⟩, .regular ⟨.polynomial 30,[104, 5, 92],⟨areaIndex (1,4,7),true,(299229/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[98, 96, 5],⟨areaIndex (2,5,8),true,(4137/12500)⟩⟩, .regular ⟨.polynomial 17,[9, 94, 6],⟨areaIndex (4,5,7),true,(81759/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(81759/200000)⟩, ⟨areaIndex (2,5,8),true,(4137/12500)⟩, ⟨areaIndex (1,4,7),true,(299229/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(172843/500000)⟩, ⟨areaIndex (1,2,8),false,(513059/1000000)⟩, ⟨areaIndex (1,2,3),true,(395657/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(51723/500000)⟩, ⟨areaIndex (5,7,8),true,(453/3125)⟩, ⟨areaIndex (1,7,8),true,(113229/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(169823/1000000)⟩, ⟨areaIndex (4,5,8),true,(34167/200000)⟩, ⟨areaIndex (2,3,7),true,(102/625)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 19,[5],⟨areaIndex (1,2,5),true,(395657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[91, 10, 108, 4, 0, 86],⟨areaIndex (2,5,8),false,(496351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,4,5, false⟩,[92, 11, 109, 5, 111, 105],⟨areaIndex (4,5,8),true,(177107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,2,4, false⟩,[7, 101, 11, 24, 118, 12],⟨areaIndex (2,4,7),true,(85979/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,2,4, false⟩,[23, 99, 12, 111, 119, 0],⟨areaIndex (2,4,8),true,(85577/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[90, 5, 105, 1, 120, 4],⟨areaIndex (1,2,7),true,(150387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[91, 6, 106, 2, 91],⟨areaIndex (4,5,7),false,(616619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,4, false⟩,[5, 14, 105, 107, 97, 116, 24],⟨areaIndex (1,4,7),false,(447763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[6, 15, 106, 108, 23, 24],⟨areaIndex (2,3,7),true,(5383/31250)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[2, 16, 104, 6, 118, 1],⟨areaIndex (1,4,8),false,(210247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[3, 17, 105, 7, 115, 25, 1],⟨areaIndex (2,3,8),true,(44411/200000)⟩⟩, .regular ⟨.polynomial 22,[109, 17],⟨areaIndex (2,3,5),true,(10989/15625)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(10989/15625)⟩, ⟨areaIndex (2,3,8),true,(44411/200000)⟩, ⟨areaIndex (1,4,8),false,(210247/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(5383/31250)⟩, ⟨areaIndex (1,4,7),false,(447763/1000000)⟩, ⟨areaIndex (4,5,7),false,(616619/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(150387/1000000)⟩, ⟨areaIndex (2,4,8),true,(85577/500000)⟩, ⟨areaIndex (2,4,7),true,(85979/500000)⟩,
   ⟨areaIndex (4,5,8),true,(177107/1000000)⟩, ⟨areaIndex (2,5,8),false,(496351/1000000)⟩, ⟨areaIndex (1,2,5),true,(395657/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 24,[102, 6, 14],⟨areaIndex (2,4,7),false,(163133/500000)⟩⟩, .regular ⟨.polynomial 1,[103, 120, 8],⟨areaIndex (1,2,8),false,(31983/62500)⟩⟩,
   .regular ⟨.polynomial 5,[129, 112, 8, 9, 0],⟨areaIndex (2,4,7),true,(22053/125000)⟩⟩, .regular ⟨.polynomial 6,[3, 113, 4, 115, 13],⟨areaIndex (2,3,7),true,(8669/50000)⟩⟩,
   .regular ⟨.polynomial 8,[125, 11, 123, 119, 106],⟨areaIndex (4,5,8),true,(44461/250000)⟩⟩, .regular ⟨.polynomial 9,[132, 112, 124, 2, 9],⟨areaIndex (2,4,8),true,(90393/500000)⟩⟩,
   .regular ⟨.polynomial 27,[12, 113, 20, 116, 5],⟨areaIndex (1,7,8),true,(801/6250)⟩⟩, .regular ⟨.polynomial 10,[119, 129, 117, 131, 20, 130, 110],⟨areaIndex (5,7,8),true,(36267/250000)⟩⟩,
   .regular ⟨.polynomial 12,[125, 0, 117, 118, 8, 115, 105],⟨areaIndex (3,7,8),true,(10349/100000)⟩⟩, .regular ⟨.polynomial 28,[15, 132, 5],⟨areaIndex (1,2,3),true,(416767/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[112, 129, 4],⟨areaIndex (1,2,8),false,(31381/62500)⟩⟩, .regular ⟨.polynomial 29,[17, 4, 121],⟨areaIndex (1,2,8),true,(371547/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(371547/1000000)⟩, ⟨areaIndex (1,2,8),false,(31381/62500)⟩, ⟨areaIndex (1,2,3),true,(416767/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(10349/100000)⟩, ⟨areaIndex (5,7,8),true,(36267/250000)⟩, ⟨areaIndex (1,7,8),true,(801/6250)⟩,
   ⟨areaIndex (2,4,8),true,(90393/500000)⟩, ⟨areaIndex (4,5,8),true,(44461/250000)⟩, ⟨areaIndex (2,3,7),true,(8669/50000)⟩,
   ⟨areaIndex (2,4,7),true,(22053/125000)⟩, ⟨areaIndex (1,2,8),false,(31983/62500)⟩, ⟨areaIndex (2,4,7),false,(163133/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 30,[131, 5, 119],⟨areaIndex (1,4,7),true,(3927/12500)⟩⟩, .regular ⟨.polynomial 16,[125, 123, 5],⟨areaIndex (2,5,8),true,(82767/250000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 121, 6],⟨areaIndex (4,5,7),true,(51989/125000)⟩⟩, .regular ⟨.polynomial 19,[5],⟨areaIndex (1,2,5),true,(416767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[118, 10, 135, 4, 0, 113],⟨areaIndex (2,5,8),false,(94677/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,5, false⟩,[119, 11, 136, 5, 138, 132],⟨areaIndex (4,5,8),true,(183171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,2,4, false⟩,[7, 128, 11, 24, 145, 12],⟨areaIndex (2,4,7),true,(182693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,2,5, false⟩,[8, 129, 12, 25, 3, 2],⟨areaIndex (2,5,7),false,(187677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,2,4, false⟩,[24, 127, 13, 139, 147, 1],⟨areaIndex (2,4,8),true,(22761/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,5, false⟩,[25, 128, 14, 140, 5, 118, 1],⟨areaIndex (2,5,8),false,(46779/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[119, 7, 134, 3, 149, 6],⟨areaIndex (1,2,7),true,(7979/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[120, 5, 9, 2, 120],⟨areaIndex (4,5,8),false,(368421/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(368421/1000000)⟩, ⟨areaIndex (1,2,7),true,(7979/50000)⟩, ⟨areaIndex (2,5,8),false,(46779/100000)⟩,
   ⟨areaIndex (2,4,8),true,(22761/125000)⟩, ⟨areaIndex (2,5,7),false,(187677/1000000)⟩, ⟨areaIndex (2,4,7),true,(182693/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(183171/1000000)⟩, ⟨areaIndex (2,5,8),false,(94677/200000)⟩, ⟨areaIndex (1,2,5),true,(416767/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(51989/125000)⟩, ⟨areaIndex (2,5,8),true,(82767/250000)⟩, ⟨areaIndex (1,4,7),true,(3927/12500)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,1,4, false⟩,[2, 16, 134, 136, 126, 145, 26],⟨areaIndex (1,4,7),false,(423869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[3, 17, 135, 137, 25, 26],⟨areaIndex (2,3,7),true,(91983/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[4, 18, 136, 138, 123, 2],⟨areaIndex (4,5,7),false,(120859/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[0, 19, 134, 9, 144, 27, 1],⟨areaIndex (2,3,8),true,(228301/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[138, 19],⟨areaIndex (2,3,5),true,(35167/50000)⟩⟩, .regular ⟨.polynomial 24,[131, 6, 16],⟨areaIndex (2,4,7),false,(151071/500000)⟩⟩,
   .regular ⟨.polynomial 1,[132, 149, 9],⟨areaIndex (1,2,8),false,(250397/500000)⟩⟩, .regular ⟨.polynomial 31,[13, 138, 23],⟨areaIndex (4,5,7),true,(421239/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[159, 142, 9, 11, 1],⟨areaIndex (2,4,7),true,(93451/500000)⟩⟩, .regular ⟨.polynomial 6,[4, 143, 5, 145, 11],⟨areaIndex (2,3,7),true,(2894/15625)⟩⟩,
   .regular ⟨.polynomial 9,[161, 141, 153, 1, 9],⟨areaIndex (2,4,8),true,(48319/250000)⟩⟩, .regular ⟨.polynomial 27,[12, 142, 22, 145, 5],⟨areaIndex (1,7,8),true,(72909/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(72909/500000)⟩, ⟨areaIndex (2,4,8),true,(48319/250000)⟩, ⟨areaIndex (2,3,7),true,(2894/15625)⟩,
   ⟨areaIndex (2,4,7),true,(93451/500000)⟩, ⟨areaIndex (4,5,7),true,(421239/1000000)⟩, ⟨areaIndex (1,2,8),false,(250397/500000)⟩,
   ⟨areaIndex (2,4,7),false,(151071/500000)⟩, ⟨areaIndex (2,3,5),true,(35167/50000)⟩, ⟨areaIndex (2,3,8),true,(228301/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(120859/200000)⟩, ⟨areaIndex (2,3,7),true,(91983/500000)⟩, ⟨areaIndex (1,4,7),false,(423869/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 32,[148, 143, 146, 4, 6],⟨areaIndex (5,7,8),true,(158283/1000000)⟩⟩, .regular ⟨.polynomial 28,[14, 160, 3],⟨areaIndex (1,2,3),true,(109449/250000)⟩⟩,
   .regular ⟨.polynomial 15,[140, 157, 3],⟨areaIndex (1,2,8),false,(244803/500000)⟩⟩, .regular ⟨.polynomial 29,[16, 3, 149],⟨areaIndex (1,2,8),true,(199199/500000)⟩⟩,
   .regular ⟨.polynomial 30,[159, 4, 147],⟨areaIndex (1,4,7),true,(165909/500000)⟩⟩, .regular ⟨.polynomial 19,[3],⟨areaIndex (1,2,5),true,(109449/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,1,4, false⟩,[144, 7, 161, 2, 144],⟨areaIndex (1,4,8),false,(11513/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[145, 8, 162, 3, 1, 140],⟨areaIndex (2,5,8),false,(223623/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,2,5, false⟩,[5, 154, 8, 21, 2, 0],⟨areaIndex (2,5,7),false,(36483/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,5, false⟩,[20, 152, 9, 164, 3, 142, 0],⟨areaIndex (2,5,8),false,(430691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[0, 9, 156, 158, 4, 6],⟨areaIndex (1,2,7),true,(180561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,4, false⟩,[1, 10, 157, 159, 149, 168, 4],⟨areaIndex (1,4,7),false,(96981/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(96981/250000)⟩, ⟨areaIndex (1,2,7),true,(180561/1000000)⟩, ⟨areaIndex (2,5,8),false,(430691/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(36483/250000)⟩, ⟨areaIndex (2,5,8),false,(223623/500000)⟩, ⟨areaIndex (1,4,8),false,(11513/62500)⟩,
   ⟨areaIndex (1,2,5),true,(109449/250000)⟩, ⟨areaIndex (1,4,7),true,(165909/500000)⟩, ⟨areaIndex (1,2,8),true,(199199/500000)⟩,
   ⟨areaIndex (1,2,8),false,(244803/500000)⟩, ⟨areaIndex (1,2,3),true,(109449/250000)⟩, ⟨areaIndex (5,7,8),true,(158283/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 24,[150, 1, 7],⟨areaIndex (2,4,7),false,(263503/1000000)⟩⟩, .regular ⟨.polynomial 33,[2, 13, 159],⟨areaIndex (1,2,8),true,(419379/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 169, 157],⟨areaIndex (1,7,8),false,(50481/250000)⟩⟩, .regular ⟨.polynomial 35,[9, 161, 1, 163, 5],⟨areaIndex (1,2,7),true,(185091/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[0, 159, 11, 162, 3],⟨areaIndex (1,7,8),true,(45609/250000)⟩⟩, .regular ⟨.polynomial 36,[3, 160, 172, 163, 2],⟨areaIndex (2,4,8),true,(117993/500000)⟩⟩,
   .regular ⟨.polynomial 15,[156, 173, 0],⟨areaIndex (1,2,8),false,(27931/62500)⟩⟩, .regular ⟨.polynomial 29,[0, 2, 165],⟨areaIndex (1,2,7),false,(8573/50000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,7),false,(8573/50000)⟩, ⟨areaIndex (1,2,8),false,(27931/62500)⟩, ⟨areaIndex (2,4,8),true,(117993/500000)⟩,
   ⟨areaIndex (1,7,8),true,(45609/250000)⟩, ⟨areaIndex (1,2,7),true,(185091/1000000)⟩, ⟨areaIndex (1,7,8),false,(50481/250000)⟩,
   ⟨areaIndex (1,2,8),true,(419379/1000000)⟩, ⟨areaIndex (2,4,7),false,(263503/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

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
  exact false_of_endpoints (l := 4) (u := 0)
    (index := areaIndex (1,2,7)) (low := (185091/1000000))
    (high := (8573/50000)) hb13
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmmmpmmStage0
